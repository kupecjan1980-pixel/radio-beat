#!/bin/bash
# Daily automatic translation of names with no Czech (tools/hand_translate.py: Claude translates, the script
# merges into titles_cs.json and releases a new version). Runs at 5:00, or at the next start when the PC was off.
#   tools/install-translate-timer.sh          install and enable
#   tools/install-translate-timer.sh --remove remove it
#   journalctl --user -u radio-beat-translate what it did
set -euo pipefail
D=~/.config/systemd/user
if [ "${1:-}" = "--remove" ]; then
    systemctl --user disable --now radio-beat-translate.timer 2>/dev/null || true
    rm -f "$D/radio-beat-translate.service" "$D/radio-beat-translate.timer"
    systemctl --user daemon-reload
    echo "removed"
    exit 0
fi
HERE=$(cd "$(dirname "$0")/.." && pwd)
CLAUDE=$(command -v claude) || { echo "claude (Claude Code) not found"; exit 1; }
GH=$(command -v gh) || { echo "gh not found"; exit 1; }
mkdir -p "$D"
cat > "$D/radio-beat-translate.service" <<EOF
[Unit]
Description=Rádio Beat: translate names that still have no Czech (Claude) and release them
After=network-online.target

[Service]
Type=oneshot
Environment=PATH=$(dirname "$CLAUDE"):$(dirname "$GH"):$HOME/.local/bin:/usr/local/bin:/usr/bin
WorkingDirectory=$HERE
ExecStart=/usr/bin/python3 $HERE/tools/hand_translate.py
TimeoutStartSec=1h
Nice=10
EOF
cat > "$D/radio-beat-translate.timer" <<'EOF'
[Unit]
Description=Rádio Beat: daily translation of new names

[Timer]
OnCalendar=*-*-* 05:00
Persistent=true
RandomizedDelaySec=10min

[Install]
WantedBy=timers.target
EOF
systemctl --user daemon-reload
systemctl --user enable --now radio-beat-translate.timer
systemctl --user list-timers radio-beat-translate.timer --no-pager
