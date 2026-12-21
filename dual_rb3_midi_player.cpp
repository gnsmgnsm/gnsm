#include <rbpodo/rbpodo.hpp>

#include <QApplication>
#include <QCloseEvent>
#include <QDoubleSpinBox>
#include <QFileInfo>
#include <QFileDialog>
#include <QStandardPaths>
#include <QGridLayout>
#include <QGroupBox>
#include <QHBoxLayout>
#include <QLabel>
#include <QMessageBox>
#include <QPlainTextEdit>
#include <QProcess>
#include <QPushButton>
#include <QRegularExpression>
#include <QSpinBox>
#include <QTimer>
#include <QThread>
#include <QTime>
#include <QVBoxLayout>
#include <QWidget>
#include <QMetaObject>

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <functional>
#include <iterator>
#include <cmath>
#include <cerrno>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <mutex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

#include <sys/types.h>
#include <sys/wait.h>
#include <signal.h>
#include <unistd.h>

using Clock = std::chrono::steady_clock;
using Pose = std::array<double, 6>;
using Cobot = rb::podo::Cobot<>;

#ifndef DUAL_ARM_SDK_SOURCE_DIR
#define DUAL_ARM_SDK_SOURCE_DIR "."
#endif

static const std::filesystem::path ROOT(DUAL_ARM_SDK_SOURCE_DIR);

static const std::array<std::string, 2> ROBOT_IP{
    "192.168.10.21", "192.168.10.22"};

static const std::array<std::string, 2> ARM_NAME{
    "왼팔", "오른팔"};

struct Telemetry
{
    Pose q{};
    std::array<int, 6> joint_info{};
    Clock::time_point received{};
    bool valid{false};
    int operation_mode{-1};
    int init_stage{-1};
};

struct MidiEvent
{
    uint64_t tick{};
    std::vector<int> notes;
    double milliseconds{};
};

struct RawMidiNote
{
    uint64_t tick{};
    int note{};
};

struct MidiTempo
{
    uint64_t tick{};
    uint32_t us_per_quarter{500000};
};

static uint32_t read_be32(
    const std::vector<uint8_t> &b, size_t p)
{
    if (p + 4 > b.size())
        throw std::runtime_error("MIDI 파일이 잘렸습니다.");

    return (uint32_t(b[p]) << 24) |
           (uint32_t(b[p + 1]) << 16) |
           (uint32_t(b[p + 2]) << 8) |
           uint32_t(b[p + 3]);
}

static uint16_t read_be16(
    const std::vector<uint8_t> &b, size_t p)
{
    if (p + 2 > b.size())
        throw std::runtime_error("MIDI 헤더가 잘렸습니다.");

    return uint16_t(
        (uint16_t(b[p]) << 8) | b[p + 1]);
}

static uint32_t read_vlq(
    const std::vector<uint8_t> &b,
    size_t &p,
    size_t end)
{

    uint32_t value = 0;

    for (int i = 0; i < 4; ++i)
    {
        if (p >= end)
            throw std::runtime_error(
                "MIDI delta-time이 잘렸습니다.");

        const uint8_t c = b[p++];
        value = (value << 7) | (c & 0x7f);

        if (!(c & 0x80))
            return value;
    }

    throw std::runtime_error(
        "잘못된 MIDI variable-length 값입니다.");
}

static std::vector<MidiEvent> parse_midi(
    const std::filesystem::path &path,
    int &ppq,
    double &initial_bpm,
    double playback_bpm = 0.0)
{
    if (!std::isfinite(playback_bpm) || playback_bpm < 0.0)
        throw std::runtime_error("유효하지 않은 재생 BPM 값입니다.");

    std::ifstream in(path, std::ios::binary);
    if (!in)
        throw std::runtime_error("MIDI 파일을 열 수 없습니다: " + path.string());

    std::vector<uint8_t> b((std::istreambuf_iterator<char>(in)), {});
    if (b.size() < 14 || std::string(b.begin(), b.begin() + 4) != "MThd")
        throw std::runtime_error("표준 MIDI 파일이 아닙니다.");

    const uint32_t header_len = read_be32(b, 4);
    const uint16_t format = read_be16(b, 8);
    const uint16_t tracks = read_be16(b, 10);
    const uint16_t division = read_be16(b, 12);

    if (format > 1 || tracks == 0)
        throw std::runtime_error("MIDI Format 0 또는 1만 지원합니다.");
    if (division & 0x8000)
        throw std::runtime_error("SMPTE 시간 형식 MIDI는 지원하지 않습니다.");
    if (division == 0)
        throw std::runtime_error("MIDI PPQ 값이 0입니다.");

    ppq = division;
    size_t p = 8 + header_len;
    if (p > b.size())
        throw std::runtime_error("MIDI 헤더 길이가 잘못되었습니다.");

    std::vector<RawMidiNote> raw_notes;
    std::vector<MidiTempo> tempos{{0, 500000}};
    uint64_t max_tick = 0;

    for (uint16_t track = 0; track < tracks; ++track)
    {
        if (p + 8 > b.size() || std::string(b.begin() + p, b.begin() + p + 4) != "MTrk")
            throw std::runtime_error("MIDI 트랙 청크를 찾을 수 없습니다.");

        const uint32_t track_len = read_be32(b, p + 4);
        p += 8;
        if (track_len > b.size() - p)
            throw std::runtime_error("MIDI 트랙 데이터가 잘렸습니다.");
        const size_t end = p + track_len;
        uint64_t tick = 0;
        uint8_t running_status = 0;

        while (p < end)
        {
            tick += read_vlq(b, p, end);
            max_tick = std::max(max_tick, tick);
            if (p >= end)
                break;

            uint8_t status = b[p];
            if (status & 0x80)
            {
                ++p;
                if (status >= 0x80 && status <= 0xef)
                    running_status = status;
            }
            else
            {
                if (!running_status)
                    throw std::runtime_error("MIDI running status가 유효하지 않습니다.");
                status = running_status;
            }

            if (status == 0xff)
            {
                if (p >= end)
                    break;
                const uint8_t type = b[p++];
                const uint32_t len = read_vlq(b, p, end);
                if (p + len > end)
                    throw std::runtime_error("MIDI meta event가 잘렸습니다.");
                if (type == 0x51 && len == 3)
                {
                    const uint32_t tempo =
                        (uint32_t(b[p]) << 16) |
                        (uint32_t(b[p + 1]) << 8) |
                        uint32_t(b[p + 2]);
                    if (tempo > 0)
                        tempos.push_back({tick, tempo});
                }
                p += len;
                if (type == 0x2f)
                    break;
                continue;
            }

            if (status == 0xf0 || status == 0xf7)
            {
                const uint32_t len = read_vlq(b, p, end);
                if (p + len > end)
                    throw std::runtime_error("MIDI SysEx 데이터가 잘렸습니다.");
                p += len;
                running_status = 0;
                continue;
            }

            if (status < 0x80 || status > 0xef)
                throw std::runtime_error("지원하지 않는 MIDI 상태 바이트입니다.");

            const uint8_t command = status & 0xf0;
            const int data_count = (command == 0xc0 || command == 0xd0) ? 1 : 2;
            if (p + data_count > end)
                throw std::runtime_error("MIDI 채널 이벤트가 잘렸습니다.");

            const uint8_t d1 = b[p++];
            const uint8_t d2 = data_count == 2 ? b[p++] : 0;
            if (command == 0x90 && d2 > 0 &&
                (d1 == 36 || d1 == 37 || d1 == 46))
            {
                raw_notes.push_back({tick, int(d1)});
            }
        }
        p = end;
    }

    std::stable_sort(tempos.begin(), tempos.end(),
                     [](const MidiTempo &a, const MidiTempo &b)
                     { return a.tick < b.tick; });
    // 같은 tick에 tempo가 여러 개면 파일 순서상 마지막 값을 사용한다.
    std::vector<MidiTempo> tempo_map;
    for (const auto &t : tempos)
    {
        if (!tempo_map.empty() && tempo_map.back().tick == t.tick)
            tempo_map.back() = t;
        else
            tempo_map.push_back(t);
    }
    if (tempo_map.empty() || tempo_map.front().tick != 0)
        tempo_map.insert(tempo_map.begin(), {0, 500000});

    initial_bpm = 60000000.0 / tempo_map.front().us_per_quarter;

    std::stable_sort(raw_notes.begin(), raw_notes.end(),
                     [](const RawMidiNote &a, const RawMidiNote &b)
                     { return a.tick < b.tick; });

    auto tick_to_ms = [&tempo_map, ppq, playback_bpm](uint64_t target_tick)
    {
        if (playback_bpm > 0.0)
        {
            const long double ms =
                (static_cast<long double>(target_tick) * 60000.0L) /
                (static_cast<long double>(ppq) * static_cast<long double>(playback_bpm));
            return double(ms);
        }

        long double elapsed_us = 0.0;
        uint64_t segment_tick = 0;
        uint32_t tempo = 500000;
        for (const auto &t : tempo_map)
        {
            if (t.tick > target_tick)
                break;
            if (t.tick > segment_tick)
            {
                elapsed_us += (long double)(t.tick - segment_tick) * tempo / ppq;
                segment_tick = t.tick;
            }
            tempo = t.us_per_quarter;
        }
        elapsed_us += (long double)(target_tick - segment_tick) * tempo / ppq;
        return double(elapsed_us / 1000.0L);
    };

    std::vector<MidiEvent> events;
    for (const auto &n : raw_notes)
    {
        if (events.empty() || events.back().tick != n.tick)
        {
            MidiEvent e;
            e.tick = n.tick;
            e.milliseconds = tick_to_ms(n.tick);
            events.push_back(e);
        }
        events.back().notes.push_back(n.note);
    }
    (void)max_tick;
    return events;
}

static bool load_pose(
    const std::filesystem::path &path,
    const std::string &wanted,
    Pose &out)
{

    std::ifstream in(path);

    if (!in)
        return false;

    const std::string key = "  " + wanted + ":";
    const std::string prefix = "    joints:";

    std::string line;
    bool target = false;

    while (std::getline(in, line))
    {
        if (line == key)
        {
            target = true;
            continue;
        }

        if (target &&
            line.rfind("  ", 0) == 0 &&
            line.rfind("    ", 0) != 0)
        {
            target = false;
        }

        if (target && line.rfind(prefix, 0) == 0)
        {
            const auto l = line.find('[');
            const auto r = line.find(']');

            if (l == std::string::npos ||
                r == std::string::npos ||
                r <= l)
            {
                return false;
            }

            std::stringstream ss(
                line.substr(l + 1, r - l - 1));

            std::string token;
            int n = 0;

            while (std::getline(ss, token, ','))
            {
                if (n >= 6)
                    return false;

                try
                {
                    out[n] = std::stod(token);
                }
                catch (...)
                {
                    return false;
                }

                if (!std::isfinite(out[n]))
                    return false;

                ++n;
            }

            return n == 6;
        }
    }

    return false;
}

static bool send_pose(
    Cobot &cobot,
    rb::podo::ResponseCollector &responses,
    const Pose &pose,
    double duration_s)
{

    Cobot::Joint joint{};

    for (int i = 0; i < 6; ++i)
        joint[i] = pose[i];

    constexpr double t2 = 0.03;
    constexpr double gain = 1.0;
    constexpr double alpha = 0.5;

    const auto result = cobot.move_servo_j(
        responses,
        joint,
        duration_s,
        t2,
        gain,
        alpha);

    return result.is_success();
}

static void play_wav(const std::filesystem::path &path)
{
    const pid_t pid = fork();

    if (pid < 0)
        return;

    if (pid == 0)
    {
        execlp(
            "paplay",
            "paplay",
            path.c_str(),
            static_cast<char *>(nullptr));
        _exit(127);
    }

    // WAV 재생은 비동기로 실행하고 자식 프로세스 종료를 회수한다.
    std::thread([pid]
                {
        int status = 0;
        while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {
        } })
        .detach();
}

class MidiPlayerWindow final : public QWidget
{
public:
    MidiPlayerWindow()
    {
        setWindowTitle("Dual RB3 MIDI Player");
        resize(1050, 760);

        for (int i = 0; i < 2; ++i)
        {
            prepared_[i] = false;
            busy_[i] = false;
            at_hit_[i] = false;
            telemetry_running_[i] = true;

            telemetry_threads_[i] =
                std::thread([this, i]
                            { telemetry_loop(i); });
        }

        auto *root = new QVBoxLayout(this);

        auto *file_box = new QGroupBox("MP3 음악 + MIDI 로봇 연주");
        auto *file_grid = new QGridLayout(file_box);

        midi_file_ = QString::fromStdString((ROOT / "sound/drum_80.mid").string());
        midi_path_ = new QLabel(midi_file_);
        midi_path_->setTextInteractionFlags(Qt::TextSelectableByMouse);
        mp3_path_ = new QLabel("MP3 파일을 선택하세요");
        mp3_path_->setTextInteractionFlags(Qt::TextSelectableByMouse);

        bpm_spin_ = new QDoubleSpinBox;
        bpm_spin_->setRange(30.00, 300.00);
        bpm_spin_->setDecimals(2);
        bpm_spin_->setSingleStep(1.0);
        bpm_spin_->setValue(120.0);
        bpm_spin_->setSuffix(" BPM");

        bpm_label_ = new QLabel("MIDI 파일에서 자동 판독");
        bpm_label_->setTextInteractionFlags(Qt::TextSelectableByMouse);

        auto *midi_select_btn = new QPushButton("MIDI 선택...");
        auto *mp3_select_btn = new QPushButton("MP3 선택...");

        file_grid->addWidget(new QLabel("MIDI 파일"), 0, 0);
        file_grid->addWidget(midi_path_, 0, 1, 1, 2);
        file_grid->addWidget(midi_select_btn, 0, 3);
        file_grid->addWidget(new QLabel("MP3 음악"), 1, 0);
        file_grid->addWidget(mp3_path_, 1, 1, 1, 2);
        file_grid->addWidget(mp3_select_btn, 1, 3);
        file_grid->addWidget(new QLabel("재생 BPM"), 2, 0);
        file_grid->addWidget(bpm_spin_, 2, 1);
        file_grid->addWidget(bpm_label_, 2, 2, 1, 2);

        ready_hit_ms_[0] = make_time_spin(180);
        hit_ready_ms_[0] = make_time_spin(180);
        ready_hit_ms_[1] = make_time_spin(180);
        hit_ready_ms_[1] = make_time_spin(180);

        auto *motion_box =
            new QGroupBox("로봇 동작 시간 (ms)");

        auto *motion_grid =
            new QGridLayout(motion_box);

        motion_grid->addWidget(new QLabel("팔"), 0, 0);
        motion_grid->addWidget(
            new QLabel("READY → HIT"), 0, 1);
        motion_grid->addWidget(
            new QLabel("HIT → READY"), 0, 2);

        for (int i = 0; i < 2; ++i)
        {
            motion_grid->addWidget(
                new QLabel(
                    QString::fromStdString(ARM_NAME[i])),
                i + 1, 0);

            motion_grid->addWidget(
                ready_hit_ms_[i], i + 1, 1);

            motion_grid->addWidget(
                hit_ready_ms_[i], i + 1, 2);
        }

        auto *robot_box = new QGroupBox("로봇 상태");
        auto *robot_grid = new QGridLayout(robot_box);

        for (int i = 0; i < 2; ++i)
        {
            robot_status_[i] =
                new QLabel("상태 데이터 연결 대기");

            robot_grid->addWidget(
                new QLabel(
                    QString::fromStdString(ARM_NAME[i])),
                i, 0);

            robot_grid->addWidget(
                robot_status_[i], i, 1);
        }

        auto *controls = new QHBoxLayout;

        auto *prepare_btn =
            new QPushButton("양팔 준비");

        auto *start_btn =
            new QPushButton("연주 시작");

        pause_btn_ =
            new QPushButton("일시정지");

        auto *stop_btn =
            new QPushButton("정지");

        live_btn_ =
            new QPushButton("TD-02 실시간 소리 시작");

        controls->addWidget(prepare_btn);
        controls->addWidget(start_btn);
        controls->addWidget(pause_btn_);
        controls->addWidget(stop_btn);
        controls->addWidget(live_btn_);

        log_ = new QPlainTextEdit;
        log_->setReadOnly(true);
        log_->setMaximumBlockCount(2000);

        root->addWidget(file_box);
        root->addWidget(motion_box);
        root->addWidget(robot_box);
        root->addLayout(controls);
        root->addWidget(new QLabel("실행 로그"));
        root->addWidget(log_, 1);

        connect(midi_select_btn, &QPushButton::clicked, this, [this]
                {
            const QString file = QFileDialog::getOpenFileName(
                this, "MIDI 파일 선택", QString::fromStdString((ROOT / "sound").string()),
                "MIDI files (*.mid *.midi);;All files (*)");
            if (file.isEmpty()) return;
            midi_file_ = file;
            midi_path_->setText(file);
            int ppq = 0;
            double bpm = 0.0;
            try {
                const auto parsed = parse_midi(file.toStdString(), ppq, bpm, 0.0);
                if (parsed.empty()) throw std::runtime_error("지원하는 드럼 노트가 없습니다.");
                bpm_spin_->setValue(bpm);
                bpm_label_->setText(QString("원본 %1 BPM / PPQ %2 / 이벤트 %3개")
                    .arg(bpm, 0, 'f', 2).arg(ppq).arg(parsed.size()));
                append_log(QString("MIDI 선택: %1 / 원본 %2 BPM").arg(file).arg(bpm, 0, 'f', 2));
            } catch (const std::exception& e) {
                bpm_label_->setText("MIDI 분석 실패");
                QMessageBox::critical(this, "MIDI 읽기 실패", e.what());
            } });

        connect(mp3_select_btn, &QPushButton::clicked, this, [this]
                {
            const QString file = QFileDialog::getOpenFileName(
                this, "MP3 음악 선택", QString::fromStdString((ROOT / "sound").string()),
                "Audio files (*.mp3 *.wav *.ogg);;All files (*)");
            if (file.isEmpty()) return;
            mp3_file_ = file;
            mp3_path_->setText(file);
            append_log(QString("음악 파일 선택: %1").arg(file)); });

        connect(
            prepare_btn,
            &QPushButton::clicked,
            this,
            [this]
            {
                prepare_both();
            });

        connect(
            start_btn,
            &QPushButton::clicked,
            this,
            [this]
            {
                start_score();
            });

        connect(
            pause_btn_,
            &QPushButton::clicked,
            this,
            [this]
            {
                toggle_pause();
            });

        connect(
            stop_btn,
            &QPushButton::clicked,
            this,
            [this]
            {
                request_stop();
            });

        connect(
            live_btn_,
            &QPushButton::clicked,
            this,
            [this]
            {
                toggle_live_midi();
            });

        refresh_timer_ = new QTimer(this);

        connect(
            refresh_timer_,
            &QTimer::timeout,
            this,
            [this]
            {
                refresh_status();
            });

        refresh_timer_->start(200);

        {
            int ppq = 0;
            double bpm = 0.0;
            try
            {
                const auto initial_events = parse_midi(midi_file_.toStdString(), ppq, bpm, 0.0);
                bpm_spin_->setValue(bpm);
                bpm_label_->setText(QString("원본 %1 BPM / PPQ %2 / 이벤트 %3개")
                                        .arg(bpm, 0, 'f', 2)
                                        .arg(ppq)
                                        .arg(initial_events.size()));
            }
            catch (...)
            {
                bpm_label_->setText("MIDI 파일 선택 필요");
            }
        }

        append_log("새 독립 MIDI 플레이어 시작");
        append_log(
            "파일 MIDI: 36=kick.wav, 37=오른팔 로봇, 46=왼팔 로봇");
        append_log(
            "TD-02 실시간 MIDI: note 38=snare.wav, 46=hob.wav (오디오 전용)");
        append_log(
            "로봇 READY→HIT 180ms 선행 / HIT→READY 180ms (GUI에서 조정 가능)");
    }

    ~MidiPlayerWindow() override
    {
        shutting_down_ = true;
        stop_requested_ = true;
        paused_ = false;
        score_clock_started_ = true;
        pause_cv_.notify_all();
        stop_mp3();

        if (live_process_)
        {
            live_process_->kill();
            live_process_->waitForFinished(1000);
        }

        if (scheduler_thread_.joinable())
            scheduler_thread_.join();

        if (prepare_thread_.joinable())
            prepare_thread_.join();

        for (auto &t : hit_threads_)
        {
            if (t.joinable())
                t.join();
        }

        for (auto &r : telemetry_running_)
            r = false;

        for (auto &t : telemetry_threads_)
        {
            if (t.joinable())
                t.join();
        }
    }

protected:
    void closeEvent(QCloseEvent *event) override
    {
        const bool active =
            scheduler_running_ || preparing_;

        if (active)
        {
            const auto answer = QMessageBox::warning(
                this,
                "프로그램 종료",
                "진행 중인 로봇 동작은 현재 이동 구간을 마친 뒤 종료합니다.\n"
                "비상 정지가 아닙니다. 프로그램을 종료할까요?",
                QMessageBox::Yes | QMessageBox::No,
                QMessageBox::No);

            if (answer != QMessageBox::Yes)
            {
                event->ignore();
                return;
            }
        }

        event->accept();
    }

private:
    static QSpinBox *make_time_spin(int value)
    {
        auto *s = new QSpinBox;

        // 기존 250ms 최솟값 해제
        s->setRange(1, 20000);
        s->setSingleStep(10);
        s->setValue(value);
        s->setSuffix(" ms");

        return s;
    }

    void append_log(const QString &message)
    {
        if (QThread::currentThread() == thread())
        {
            log_->appendPlainText(
                QTime::currentTime().toString("HH:mm:ss.zzz") + "  " + message);

            return;
        }

        QMetaObject::invokeMethod(
            this,
            [this, message]
            {
                append_log(message);
            },
            Qt::QueuedConnection);
    }

    Telemetry snapshot(int arm)
    {
        std::lock_guard<std::mutex> lock(
            telemetry_mutex_);

        return telemetry_[arm];
    }

    int joint_error_mask(const Telemetry &s)
    {
        int mask = 0;

        for (int j = 0; j < 6; ++j)
            mask |= (s.joint_info[j] >> 8) & 0xff;

        return mask;
    }

    bool state_ready(
        int arm,
        std::string &reason)
    {

        const auto s = snapshot(arm);

        const auto age =
            std::chrono::duration_cast<
                std::chrono::milliseconds>(
                Clock::now() - s.received)
                .count();

        if (!s.valid || age < 0 || age > 500)
        {
            reason =
                "상태 데이터가 없거나 500ms보다 오래되었습니다.";
            return false;
        }

        if (s.init_stage != 6)
        {
            reason =
                "로봇 초기화 단계가 6이 아닙니다.";
            return false;
        }

        if (s.operation_mode != 0)
        {
            reason = "Real 모드가 아닙니다.";
            return false;
        }

        if (joint_error_mask(s) != 0)
        {
            reason =
                "관절 오류 비트가 감지되었습니다.";
            return false;
        }

        for (double q : s.q)
        {
            if (!std::isfinite(q))
            {
                reason = "관절값이 유효하지 않습니다.";
                return false;
            }
        }

        return true;
    }

    void telemetry_loop(int arm)
    {
        try
        {
            rb::podo::CobotData robot(
                ROBOT_IP[arm]);

            while (telemetry_running_[arm])
            {
                try
                {
                    auto state = robot.request_data(0.15);

                    if (state)
                    {
                        Telemetry t;

                        t.received = Clock::now();
                        t.valid = true;

                        t.operation_mode =
                            state->sdata.real_vs_simulation_mode;

                        t.init_stage =
                            state->sdata.init_state_info;

                        for (int j = 0; j < 6; ++j)
                        {
                            t.q[j] =
                                state->sdata.jnt_ang[j];

                            t.joint_info[j] =
                                state->sdata.jnt_info[j];

                            if (!std::isfinite(t.q[j]))
                                t.valid = false;
                        }

                        std::lock_guard<std::mutex> lock(
                            telemetry_mutex_);

                        telemetry_[arm] = t;
                    }
                }
                catch (const std::exception &e)
                {
                    append_log(
                        QString("%1 상태 수신 오류: %2")
                            .arg(QString::fromStdString(
                                ARM_NAME[arm]))
                            .arg(e.what()));
                }

                std::this_thread::sleep_for(
                    std::chrono::milliseconds(10));
            }
        }
        catch (const std::exception &e)
        {
            append_log(
                QString("%1 상태 연결 실패: %2")
                    .arg(QString::fromStdString(
                        ARM_NAME[arm]))
                    .arg(e.what()));
        }
    }

    bool wait_for_state(
        int arm,
        const std::function<bool(const Telemetry &)> &pred,
        int timeout_ms)
    {

        const auto deadline =
            Clock::now() +
            std::chrono::milliseconds(timeout_ms);

        while (Clock::now() < deadline &&
               !shutting_down_)
        {

            const auto s = snapshot(arm);

            if (s.valid && pred(s))
                return true;

            std::this_thread::sleep_for(
                std::chrono::milliseconds(100));
        }

        return false;
    }

    void prepare_both()
    {
        if (preparing_ || scheduler_running_)
            return;

        if (prepare_thread_.joinable())
            prepare_thread_.join();

        for (int i = 0; i < 2; ++i)
        {
            Pose ready{}, hit{};

            const auto pose_path =
                ROOT / "config/poses" /
                (i == 0
                     ? "left_arm.yaml"
                     : "right_arm.yaml");

            if (!load_pose(
                    pose_path, "ready", ready) ||
                !load_pose(
                    pose_path, "hit", hit))
            {

                QMessageBox::critical(
                    this,
                    "포즈 파일 오류",
                    QString("%1 READY/HIT 포즈를 읽을 수 없습니다.\n%2")
                        .arg(QString::fromStdString(
                            ARM_NAME[i]))
                        .arg(QString::fromStdString(
                            pose_path.string())));

                return;
            }

            ready_pose_[i] = ready;
            hit_pose_[i] = hit;
        }

        const auto answer = QMessageBox::warning(
            this,
            "양팔 로봇 준비 확인",
            "필요한 경우 다음 작업을 수행합니다.\n"
            "• SDK 로봇 초기화/서보 활성화\n"
            "• 실제 로봇 Real 모드 전환\n\n"
            "초기화와 Real 모드는 실제 로봇 구동을 허용합니다.\n"
            "주변 작업자를 대피시키고 양팔의 충돌·간섭이 없는지 확인했습니까?",
            QMessageBox::Yes | QMessageBox::No,
            QMessageBox::No);

        if (answer != QMessageBox::Yes)
            return;

        preparing_ = true;

        for (auto &p : prepared_)
            p = false;

        prepare_thread_ = std::thread([this]
                                      {
            try {
                for (int arm = 0; arm < 2; ++arm) {
                    append_log(
                        QString("%1 준비 절차 시작")
                            .arg(QString::fromStdString(
                                ARM_NAME[arm])));

                    Cobot cobot(ROBOT_IP[arm]);
                    rb::podo::ResponseCollector responses;

                    auto s = snapshot(arm);

                    const auto age =
                        std::chrono::duration_cast<
                            std::chrono::milliseconds>(
                                Clock::now() - s.received).count();

                    if (!s.valid || age < 0 || age > 500)
                        throw std::runtime_error(
                            "최신 로봇 상태 데이터가 없습니다.");

                    if (joint_error_mask(s) != 0)
                        throw std::runtime_error(
                            "관절 오류 비트가 감지되었습니다.");

                    if (s.init_stage != 6) {
                        append_log(
                            QString("%1 SDK activate() 실행")
                                .arg(QString::fromStdString(
                                    ARM_NAME[arm])));

                        const auto result =
                            cobot.activate(
                                responses, 90.0, true);

                        if (!result.is_success())
                            throw std::runtime_error(
                                "SDK activate() 실패");

                        if (!wait_for_state(
                                arm,
                                [](const Telemetry& x) {
                                    return x.init_stage == 6;
                                },
                                90000)) {

                            throw std::runtime_error(
                                "초기화 완료 상태 확인 시간 초과");
                        }
                    }

                    s = snapshot(arm);

                    if (joint_error_mask(s) != 0)
                        throw std::runtime_error(
                            "초기화 후 관절 오류가 발생했습니다.");

                    if (s.operation_mode != 0) {
                        append_log(
                            QString("%1 Real 모드 전환")
                                .arg(QString::fromStdString(
                                    ARM_NAME[arm])));

                        const auto result =
                            cobot.set_operation_mode(
                                responses,
                                rb::podo::OperationMode::Real,
                                8.0,
                                true);

                        if (!result.is_success())
                            throw std::runtime_error(
                                "Real 모드 전환 명령 실패");

                        if (!wait_for_state(
                                arm,
                                [](const Telemetry& x) {
                                    return
                                        x.operation_mode == 0 &&
                                        x.init_stage == 6;
                                },
                                10000)) {

                            throw std::runtime_error(
                                "Real 모드 확인 시간 초과");
                        }
                    }

                    std::string reason;

                    if (!state_ready(arm, reason)) {
                        throw std::runtime_error(
                            "최종 상태 검사 실패: " + reason);
                    }

                    prepared_[arm] = true;

                    append_log(
                        QString("%1 준비 완료")
                            .arg(QString::fromStdString(
                                ARM_NAME[arm])));
                }

                append_log("양팔 준비 완료");

            } catch (const std::exception& e) {
                for (auto& p : prepared_)
                    p = false;

                append_log(
                    QString("로봇 준비 실패: %1")
                        .arg(e.what()));
            }

            preparing_ = false; });
    }

    void refresh_status()
    {
        for (int arm = 0; arm < 2; ++arm)
        {
            const auto s = snapshot(arm);

            const auto age =
                std::chrono::duration_cast<
                    std::chrono::milliseconds>(
                    Clock::now() - s.received)
                    .count();

            if (!s.valid || age < 0 || age > 500)
            {
                robot_status_[arm]->setText(
                    "상태 데이터 연결 대기/오래됨");

                robot_status_[arm]->setStyleSheet(
                    "color:#b42318;");

                prepared_[arm] = false;
                continue;
            }

            const int errors = joint_error_mask(s);

            const QString status =
                QString("Mode %1 / Init %2 / Error 0x%3")
                    .arg(s.operation_mode)
                    .arg(s.init_stage)
                    .arg(errors, 0, 16);

            robot_status_[arm]->setText(
                prepared_[arm]
                    ? "준비 완료 / " + status
                    : status);

            robot_status_[arm]->setStyleSheet(
                errors
                    ? "color:#b42318;"
                    : (s.operation_mode == 0 &&
                               s.init_stage == 6
                           ? "color:#16803c;"
                           : "color:#8a5a00;"));
        }

        if (!preparing_ &&
            prepare_thread_.joinable())
        {
            prepare_thread_.join();
        }

        if (!scheduler_running_ &&
            scheduler_thread_.joinable())
        {
            scheduler_thread_.join();
        }
    }

    void start_score()
    {
        if (scheduler_running_ || preparing_)
            return;

        if (!prepared_[0] || !prepared_[1])
        {
            QMessageBox::warning(
                this,
                "로봇 준비 필요",
                "양팔 모두 준비 완료 상태여야 연주를 시작할 수 있습니다.");

            return;
        }

        for (int i = 0; i < 2; ++i)
        {
            std::string reason;

            if (!state_ready(i, reason))
            {
                QMessageBox::warning(
                    this,
                    "로봇 상태 확인",
                    QString("%1: %2")
                        .arg(QString::fromStdString(
                            ARM_NAME[i]))
                        .arg(QString::fromStdString(reason)));

                prepared_[i] = false;
                return;
            }
        }

        if (mp3_file_.isEmpty() || !QFileInfo::exists(mp3_file_))
        {
            QMessageBox::warning(this, "MP3 파일 필요", "함께 재생할 MP3 음악 파일을 먼저 선택하세요.");
            return;
        }
        if (QStandardPaths::findExecutable("ffplay").isEmpty())
        {
            QMessageBox::critical(this, "ffplay 없음", "MP3 재생을 위해 ffplay가 필요합니다. 컨테이너에 ffmpeg 패키지를 설치하세요.");
            return;
        }
        if (QStandardPaths::findExecutable("paplay").isEmpty())
        {
            QMessageBox::critical(this, "paplay 없음", "킥/스네어/하이햇 WAV 재생을 위해 paplay가 필요합니다.");
            return;
        }

        const double playback_bpm = bpm_spin_ ? bpm_spin_->value() : 0.0;
        if (!std::isfinite(playback_bpm) || playback_bpm < 30.0 || playback_bpm > 300.0)
        {
            QMessageBox::warning(
                this,
                "BPM 입력 오류",
                "재생 BPM은 30.00~300.00 범위의 유효한 값이어야 합니다.");
            return;
        }

        int ppq = 0;
        double midi_bpm = 0.0;
        try
        {
            events_ = parse_midi(midi_file_.toStdString(), ppq, midi_bpm, playback_bpm);
            bpm_label_->setText(QString("원본 %1 BPM / PPQ %2 / 이벤트 %3개")
                                    .arg(midi_bpm, 0, 'f', 2)
                                    .arg(ppq)
                                    .arg(events_.size()));
        }
        catch (const std::exception &e)
        {
            QMessageBox::critical(
                this,
                "MIDI 읽기 실패",
                e.what());

            return;
        }

        if (events_.empty())
        {
            QMessageBox::warning(
                this,
                "MIDI 이벤트 없음",
                "지정한 MIDI 파일에 지원하는 노트가 없습니다.");

            return;
        }

        const std::array<std::filesystem::path, 3> required_wavs{
            ROOT / "sound/kick.wav",
            ROOT / "sound/snare.wav",
            ROOT / "sound/hob.wav"};
        for (const auto &wav : required_wavs)
        {
            if (!std::filesystem::exists(wav))
            {
                QMessageBox::critical(this, "WAV 파일 누락",
                                      QString("필수 사운드 파일을 찾을 수 없습니다.\n%1")
                                          .arg(QString::fromStdString(wav.string())));
                return;
            }
        }

        if (scheduler_thread_.joinable())
            scheduler_thread_.join();

        for (int i = 0; i < 2; ++i)
        {
            ready_hit_value_[i] =
                ready_hit_ms_[i]->value();

            hit_ready_value_[i] =
                hit_ready_ms_[i]->value();
        }

        for (int i = 0; i < 2; ++i)
        {
            at_hit_[i] = false;
            busy_[i] = false;
        }

        score_ms_shared_ = 0.0;
        score_clock_started_ = false;

        stop_requested_ = false;
        paused_ = false;
        scheduler_running_ = true;

        pause_btn_->setText("일시정지");

        append_log(
            QString("연주 시작: %1 BPM / PPQ %2 / 이벤트 %3개")
                .arg(playback_bpm, 0, 'f', 2)
                .arg(ppq)
                .arg(events_.size()));

        scheduler_thread_ =
            std::thread([this]
                        { scheduler_loop(); });
    }

    // target_ms는 MIDI에서 정해진 실제 타격 시각이다.
    // 이 함수는 target_ms보다 READY→HIT 시간만큼 먼저 호출된다.
    void launch_hit(int arm, double target_ms)
    {
        bool expected = false;

        if (!busy_[arm].compare_exchange_strong(
                expected, true))
        {

            append_log(
                QString("%1 타격 건너뜀: 이전 동작 진행 중")
                    .arg(QString::fromStdString(
                        ARM_NAME[arm])));

            return;
        }

        if (hit_threads_[arm].joinable())
            hit_threads_[arm].join();

        const int to_hit =
            ready_hit_value_[arm];

        const int to_ready =
            hit_ready_value_[arm];

        at_hit_[arm] = false;

        hit_threads_[arm] =
            std::thread([this, arm, to_hit, to_ready, target_ms]
                        {
                try {
                    std::string reason;

                    if (!state_ready(arm, reason)) {
                        throw std::runtime_error(
                            "타격 전 상태 검사: " + reason);
                    }

                    Cobot cobot(ROBOT_IP[arm]);
                    rb::podo::ResponseCollector responses;

                    // 타격 예정 시각보다 먼저 HIT 이동 명령
                    if (!send_pose(
                            cobot,
                            responses,
                            hit_pose_[arm],
                            to_hit / 1000.0)) {

                        throw std::runtime_error(
                            "HIT 명령 ACK 실패");
                    }

                    // 설정한 READY→HIT 이동 시간만큼 기다림
                    std::this_thread::sleep_for(
                        std::chrono::milliseconds(to_hit));

                    // HIT 자세 도달 예정.
                    // 실제 관절 도달 판정이 아니라 설정 시간 기준이다.
                    at_hit_[arm] = true;

                    append_log(
                        QString("%1 HIT 도달 예정: MIDI %2ms")
                            .arg(QString::fromStdString(
                                ARM_NAME[arm]))
                            .arg(target_ms, 0, 'f', 1));

                    // MIDI 시계가 target_ms에 도달할 때까지 대기.
                    // 일시정지 중에는 MIDI 시계가 멈추므로
                    // 로봇도 HIT 자세에서 기다린다.
                    while (!stop_requested_) {
                        if (score_clock_started_ &&
                            score_ms_shared_.load() >= target_ms) {
                            break;
                        }

                        std::this_thread::sleep_for(
                            std::chrono::milliseconds(1));
                    }

                    if (!state_ready(arm, reason)) {
                        throw std::runtime_error(
                            "READY 복귀 전 상태 검사: " + reason);
                    }

                    // MIDI 타격 예정 시각에 READY 복귀 명령
                    if (!send_pose(
                            cobot,
                            responses,
                            ready_pose_[arm],
                            to_ready / 1000.0)) {

                        throw std::runtime_error(
                            "READY 명령 ACK 실패");
                    }

                    std::this_thread::sleep_for(
                        std::chrono::milliseconds(to_ready));

                    append_log(
                        QString("%1 READY 복귀 동작 완료")
                            .arg(QString::fromStdString(
                                ARM_NAME[arm])));

                } catch (const std::exception& e) {
                    append_log(
                        QString("%1 동작 오류: %2")
                            .arg(QString::fromStdString(
                                ARM_NAME[arm]))
                            .arg(e.what()));

                    prepared_[arm] = false;
                    stop_requested_ = true;
                    paused_ = false;
                    score_clock_started_ = true;
                    pause_cv_.notify_all();
                }

                busy_[arm] = false; });
    }

    void scheduler_loop()
    {
        struct ScheduledAction
        {
            double due_ms{};
            double target_ms{};
            int type{};
        };

        try
        {
            append_log("양팔 READY 자세 이동 시작");

            std::array<std::thread, 2> initial;
            std::array<std::atomic<bool>, 2> initial_ok{};

            for (int arm = 0; arm < 2; ++arm)
            {
                initial_ok[arm] = false;

                initial[arm] = std::thread([this, arm, &initial_ok]
                                           {
                try {
                    std::string reason;

                    if (!state_ready(arm, reason))
                        throw std::runtime_error(reason);

                    Cobot cobot(ROBOT_IP[arm]);
                    rb::podo::ResponseCollector responses;

                    if (!send_pose(
                            cobot,
                            responses,
                            ready_pose_[arm],
                            1.5)) {
                        throw std::runtime_error(
                            "READY 명령 ACK 실패");
                    }

                    std::this_thread::sleep_for(
                        std::chrono::milliseconds(1600));

                    initial_ok[arm] = true;

                } catch (const std::exception& e) {
                    append_log(
                        QString("%1 READY 이동 실패: %2")
                            .arg(QString::fromStdString(ARM_NAME[arm]))
                            .arg(e.what()));
                } });
            }

            for (auto &t : initial)
            {
                if (t.joinable())
                    t.join();
            }

            if (!initial_ok[0] || !initial_ok[1])
                throw std::runtime_error(
                    "양팔 READY 이동을 완료하지 못했습니다.");

            if (stop_requested_)
                throw std::runtime_error("사용자 정지 요청");

            /*
             * 각 팔의 첫 로봇 타격 이벤트를 찾는다.
             * 첫 타격 시각이 READY→HIT 시간보다 짧거나 같으면
             * 음악 시작 전에 HIT 자세로 이동한다.
             */
            std::array<int, 2> preroll_event_index{{-1, -1}};

            for (size_t i = 0; i < events_.size(); ++i)
            {
                const auto &e = events_[i];

                for (int note : e.notes)
                {
                    int arm = -1;

                    if (note == 37)
                        arm = 1;
                    else if (note == 46)
                        arm = 0;

                    if (arm < 0 || preroll_event_index[arm] >= 0)
                        continue;

                    if (e.milliseconds <= ready_hit_value_[arm])
                    {
                        preroll_event_index[arm] = static_cast<int>(i);
                    }
                }

                if (preroll_event_index[0] >= 0 &&
                    preroll_event_index[1] >= 0)
                    break;
            }

            append_log("첫 타격 사전 준비 검사 완료");

            std::array<bool, 2> preroll_started{{false, false}};

            for (int arm = 0; arm < 2; ++arm)
            {
                if (preroll_event_index[arm] < 0)
                    continue;

                const auto &e = events_[preroll_event_index[arm]];

                preroll_started[arm] = true;

                append_log(
                    QString("%1 첫 타격 프리롤: MIDI %2ms")
                        .arg(QString::fromStdString(ARM_NAME[arm]))
                        .arg(e.milliseconds, 0, 'f', 1));

                launch_hit(arm, e.milliseconds);
            }

            // 프리롤 이동이 HIT 예정 시점에 도달할 때까지 기다린다.
            while (!stop_requested_)
            {
                bool all_hit = true;

                for (int arm = 0; arm < 2; ++arm)
                {
                    if (preroll_started[arm] && !at_hit_[arm])
                        all_hit = false;
                }

                if (all_hit)
                    break;

                std::this_thread::sleep_for(
                    std::chrono::milliseconds(1));
            }

            if (stop_requested_)
                throw std::runtime_error("프리롤 중 정지 요청");

            append_log("프리롤 완료: MP3 및 MIDI 타임라인 시작");

            start_mp3();

            score_ms_shared_ = 0.0;
            score_clock_started_ = true;

            /*
            - 액션 종류
            - 36 : kick.wav
            - 37 : 오른팔 HIT 사전 이동
            - 46 : 왼팔 HIT 사전 이동
             */
            std::vector<ScheduledAction> actions;

            double timeline_end_ms = 0.0;

            for (size_t i = 0; i < events_.size(); ++i)
            {
                const auto &e = events_[i];

                timeline_end_ms = std::max(
                    timeline_end_ms,
                    e.milliseconds);

                bool right_robot = false;
                bool left_robot = false;
                bool kick = false;

                for (int note : e.notes)
                {
                    if (note == 36)
                        kick = true;

                    if (note == 37)
                        right_robot = true;

                    if (note == 46)
                        left_robot = true;
                }

                if (kick)
                    actions.push_back({e.milliseconds, e.milliseconds, 36});

                // 프리롤로 이미 처리한 이벤트는 이동 액션에서 제외한다.
                if (right_robot &&
                    preroll_event_index[1] != static_cast<int>(i))
                {
                    const double due = std::max(
                        0.0,
                        e.milliseconds - ready_hit_value_[1]);

                    actions.push_back({due, e.milliseconds, 37});
                }

                if (left_robot &&
                    preroll_event_index[0] != static_cast<int>(i))
                {
                    const double due = std::max(
                        0.0,
                        e.milliseconds - ready_hit_value_[0]);

                    actions.push_back({due, e.milliseconds, 46});
                }
            }

            std::stable_sort(
                actions.begin(),
                actions.end(),
                [](const ScheduledAction &a,
                   const ScheduledAction &b)
                {
                    return a.due_ms < b.due_ms;
                });

            append_log(
                QString("스케줄 생성: %1개 / 재생 길이 %2ms")
                    .arg(actions.size())
                    .arg(timeline_end_ms, 0, 'f', 1));

            size_t index = 0;
            double score_ms = 0.0;
            auto last = Clock::now();

            while (!stop_requested_ &&
                   (index < actions.size() ||
                    score_ms < timeline_end_ms))
            {

                {
                    std::unique_lock<std::mutex> lock(pause_mutex_);

                    if (paused_)
                    {
                        pause_cv_.wait(
                            lock,
                            [this]
                            {
                                return !paused_ || stop_requested_;
                            });

                        last = Clock::now();
                    }
                }

                if (stop_requested_)
                    break;

                const auto now = Clock::now();

                if (!paused_)
                {
                    score_ms +=
                        std::chrono::duration<double, std::milli>(
                            now - last)
                            .count();
                }

                last = now;

                score_ms_shared_ = score_ms;

                while (index < actions.size() &&
                       actions[index].due_ms <= score_ms &&
                       !stop_requested_)
                {

                    const auto action = actions[index];

                    switch (action.type)
                    {
                    case 36:
                        play_wav(ROOT / "sound/kick.wav");
                        append_log(
                            QString("MIDI %1ms: KICK")
                                .arg(action.target_ms, 0, 'f', 1));
                        break;

                    case 37:
                        append_log(
                            QString("MIDI %1ms: 오른팔 HIT 이동 시작")
                                .arg(action.target_ms, 0, 'f', 1));
                        launch_hit(1, action.target_ms);
                        break;

                    case 46:
                        append_log(
                            QString("MIDI %1ms: 왼팔 HIT 이동 시작")
                                .arg(action.target_ms, 0, 'f', 1));
                        launch_hit(0, action.target_ms);
                        break;
                    }

                    ++index;
                }

                std::this_thread::sleep_for(
                    std::chrono::milliseconds(1));
            }

            append_log(
                stop_requested_
                    ? "MIDI 타임라인 정지"
                    : "MIDI 파일 재생 종료");
        }
        catch (const std::exception &e)
        {
            append_log(
                QString("연주 중단: %1").arg(e.what()));
        }

        score_clock_started_ = true;

        for (auto &t : hit_threads_)
        {
            if (t.joinable())
                t.join();
        }

        stop_mp3();

        scheduler_running_ = false;

        append_log("연주 스레드 종료");
    }

    void toggle_pause()
    {
        if (!scheduler_running_)
            return;
        if (!score_clock_started_)
        {
            append_log("첫 타격 프리롤 중에는 일시정지할 수 없습니다.");
            return;
        }

        paused_ = !paused_;
        set_mp3_paused(paused_);

        pause_btn_->setText(
            paused_ ? "재개" : "일시정지");

        append_log(
            paused_
                ? "일시정지: MIDI 시계 정지, HIT 자세에서 대기"
                : "연주 재개");

        pause_cv_.notify_all();
    }

    void request_stop()
    {
        if (!scheduler_running_)
            return;

        stop_requested_ = true;
        paused_ = false;
        set_mp3_paused(false);
        stop_mp3();

        pause_cv_.notify_all();

        append_log(
            "정지 요청: 진행 중인 로봇 동작은 READY 복귀까지 진행");
    }

    void start_mp3()
    {
        stop_mp3();
        const std::string file = mp3_file_.toStdString();
        const pid_t pid = fork();
        if (pid < 0)
            throw std::runtime_error("MP3 재생 프로세스 생성 실패");
        if (pid == 0)
        {
            execlp("ffplay", "ffplay", "-nodisp", "-autoexit", "-loglevel", "error",
                   file.c_str(), static_cast<char *>(nullptr));
            _exit(127);
        }
        mp3_pid_ = pid;
        append_log(QString("MP3 재생 시작: %1").arg(mp3_file_));
    }

    void set_mp3_paused(bool pause)
    {
        const pid_t pid = mp3_pid_.load();
        if (pid > 0)
            kill(pid, pause ? SIGSTOP : SIGCONT);
    }

    void stop_mp3()
    {
        const pid_t pid = mp3_pid_.exchange(-1);
        if (pid > 0)
        {
            kill(pid, SIGCONT);
            kill(pid, SIGTERM);
            int status = 0;
            for (int i = 0; i < 20; ++i)
            {
                const pid_t r = waitpid(pid, &status, WNOHANG);
                if (r == pid || (r < 0 && errno == ECHILD))
                    return;
                std::this_thread::sleep_for(std::chrono::milliseconds(10));
            }
            kill(pid, SIGKILL);
            waitpid(pid, &status, 0);
        }
    }

    void toggle_live_midi()
    {
        if (live_process_ &&
            live_process_->state() != QProcess::NotRunning)
        {

            live_process_->terminate();

            if (!live_process_->waitForFinished(1000))
                live_process_->kill();

            live_btn_->setText(
                "TD-02 실시간 소리 시작");

            append_log(
                "TD-02 실시간 MIDI 입력 중지");

            return;
        }

        if (!live_process_)
        {
            live_process_ = new QProcess(this);

            connect(
                live_process_,
                &QProcess::readyReadStandardOutput,
                this,
                [this]
                {
                    read_live_midi();
                });

            connect(
                live_process_,
                QOverload<int, QProcess::ExitStatus>::of(
                    &QProcess::finished),
                this,
                [this](int, QProcess::ExitStatus)
                {
                    live_btn_->setText(
                        "TD-02 실시간 소리 시작");
                });
        }

        live_buffer_.clear();

        live_process_->start(
            "aseqdump",
            {"-p", "24:0"});

        if (!live_process_->waitForStarted(1500))
        {
            append_log(
                "TD-02 MIDI 입력 시작 실패");

            return;
        }

        live_btn_->setText(
            "TD-02 실시간 소리 중지");

        append_log(
            "TD-02 실시간 MIDI 입력 시작: 오디오 전용");
    }

    void read_live_midi()
    {
        live_buffer_ += QString::fromLocal8Bit(
            live_process_->readAllStandardOutput());

        while (live_buffer_.contains('\n'))
        {
            const int pos =
                live_buffer_.indexOf('\n');

            const QString line =
                live_buffer_.left(pos).trimmed();

            live_buffer_.remove(0, pos + 1);

            static const QRegularExpression re(
                "Note on\\s+\\d+,\\s*note\\s+(\\d+),\\s*velocity\\s+(\\d+)");

            const auto match = re.match(line);

            if (!match.hasMatch())
                continue;

            const int note =
                match.captured(1).toInt();

            const int velocity =
                match.captured(2).toInt();

            if (velocity <= 0)
                continue;

            if (note == 38)
            {
                play_wav(
                    ROOT / "sound/snare.wav");

                append_log(
                    "TD-02 live note 38: snare.wav");
            }
            else if (note == 46)
            {
                play_wav(
                    ROOT / "sound/hob.wav");

                append_log(
                    "TD-02 live note 46: hob.wav");
            }
        }
    }

    QLabel *midi_path_{};
    QLabel *mp3_path_{};
    QDoubleSpinBox *bpm_spin_{};
    QLabel *bpm_label_{};
    QString midi_file_;
    QString mp3_file_;

    std::array<QSpinBox *, 2> ready_hit_ms_{};
    std::array<QSpinBox *, 2> hit_ready_ms_{};

    std::array<int, 2> ready_hit_value_{{180, 180}};
    std::array<int, 2> hit_ready_value_{{180, 180}};

    std::array<QLabel *, 2> robot_status_{};

    QPlainTextEdit *log_{};

    QPushButton *pause_btn_{};
    QPushButton *live_btn_{};

    QTimer *refresh_timer_{};

    std::array<Pose, 2> ready_pose_{};
    std::array<Pose, 2> hit_pose_{};

    std::array<Telemetry, 2> telemetry_{};
    std::mutex telemetry_mutex_;

    std::array<std::atomic<bool>, 2> telemetry_running_{};
    std::array<std::thread, 2> telemetry_threads_{};

    std::array<std::atomic<bool>, 2> prepared_{};
    std::array<std::atomic<bool>, 2> busy_{};

    // 각 팔이 설정된 READY→HIT 시간만큼 이동했는지 표시
    std::array<std::atomic<bool>, 2> at_hit_{};

    std::thread prepare_thread_;
    std::thread scheduler_thread_;
    std::array<std::thread, 2> hit_threads_{};

    std::vector<MidiEvent> events_;

    std::atomic<bool> preparing_{false};
    std::atomic<bool> scheduler_running_{false};
    std::atomic<bool> stop_requested_{false};
    std::atomic<bool> paused_{false};
    std::atomic<bool> shutting_down_{false};

    // MIDI 타임라인 시계.
    // pause 중에는 score_ms_shared_ 값이 증가하지 않는다.
    std::atomic<double> score_ms_shared_{0.0};
    std::atomic<bool> score_clock_started_{false};

    std::mutex pause_mutex_;
    std::condition_variable pause_cv_;

    QProcess *live_process_{nullptr};
    QString live_buffer_;
    std::atomic<pid_t> mp3_pid_{-1};
};

int main(int argc, char *argv[])
{
    QApplication app(argc, argv);

    MidiPlayerWindow window;
    window.show();

    return app.exec();
}
