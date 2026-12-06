# Rádio Beat player (unofficial)

A desktop player for Windows 10/11 and Linux for the Czech station [Rádio Beat](https://www.radiobeat.cz/).
Not made by or affiliated with the station; it plays the public streams.

Everything on screen is in Czech.

### Playing
- Plays as soon as it starts. Reconnects by itself when the stream ends or stalls, moves to a backup server after 3 failed tries, and restarts mpv if it crashes
- Quality pill at the bottom right: AAC 128, MP3 128 (two servers) or AAC 64; FLAC shows up automatically if the station ever offers it
- The volume slider can drive the sound card itself, so a knob on the card or the desktop's volume moves it too; the mouse wheel changes volume anywhere
- Media keys and the desktop's player widget (MPRIS) show Rádio Beat with the song and its cover
- Song recognition (optional): when the stream shows only the station name, a 12 s clip is recognised through Shazam once a minute

### The cover and the song
- The album cover fills the window or the whole screen over a blurred copy of itself. Covers come from Deezer or iTunes (up to 1920 px)
- AI upscaling (Real-ESRGAN on the GPU) keeps covers, photos and the logo sharp up to 4K. It is checked against the original so small lettering isn't redrawn into different letters
- Song box (hover over the song): about the song, its first release and studio, the band and its members with years, and the album, from Wikipedia, Wikidata and MusicBrainz
- English titles and band names get a Czech translation in brackets ("Iron Maiden (Železná panna)")
- HRÁLO, in the ⓘ panel: every song ever played, newest first, by day and show
- On air: the show playing now and the next one (picture, host, what it's about) from radiobeat.cz's programme, with curiosities about the artist or the host

### Around the cover (glass boxes that open on hover, or by themselves now and then)
- Clock and date in Czech, dressed for the season, with today's special day (Czech, US and world holidays, international days, Friday the 13th…) and decorations falling over the window
- Day box: what today is, name days with famous bearers and their photos, and holiday photos (Christmas, Advent, Hanukkah, St Nicholas…)
- Weather at the top left: the current temperature on the sky icon and the next 24 hours' range. The box has a 3-hour forecast, the next 7 days and a month ahead (Open-Meteo)
- Moon and Sun: phase, rise and set, and full-page maps of the Moon's seas, craters, landing sites and far side, toured one place at a time
- About Rádio Beat, and a computer chart: how this PC's score ranks among all computers running the app
- Together these boxes cover the cover at most 5 % of the time

### Shared between computers
- A shared server (radio_beat_hub.py) and the local network share enhanced pictures, played songs and song details, so each picture is upscaled only once

### Desktop
- Full screen: the button next to settings, a double click on the picture, or F11 (Esc leaves)
- Linux: tray icon (click shows / hides, middle or right click pauses, scroll changes volume) and start at login, playing with only the tray icon
- KDE Plasma: can open in the bottom-right corner, sitting on the taskbar
- Updates itself from GitHub (checked every 5 minutes)
- Windows 10/11: the installer brings Python, GTK 4 and mpv along. Linux-only extras (sound card volume through PipeWire, the Sound Blaster X3 SXFI button, checking the room microphone) are off there

## Download

**Windows 10/11 (64-bit):** [RadioBeat-Windows-Setup.exe](https://github.com/kupecjan1980-pixel/radio-beat/releases/download/windows/RadioBeat-Windows-Setup.exe)
— download and run it. No administrator rights needed; the app updates itself afterwards.

**Linux:** one command, below.

The numbered releases on GitHub are the changelog: each one is installed automatically by the app's updater.
Their "Source code" files are GitHub's automatic archives of the code, not something to install.

## Install on Linux

```sh
curl -fsSL https://raw.githubusercontent.com/kupecjan1980-pixel/radio-beat/master/get.sh | bash
```

Run it again to update; `./install.sh --remove` (from a checkout) removes it.
Everything goes into your home folder (`~/.local`); no sudo.

Needs Python 3 with GTK 4 and libadwaita (python-gobject) and mpv. Without a system mpv
(Bazzite and other atomic systems) the installer adds mpv from Flathub for you.
The station's logo is downloaded from radiobeat.cz when installing, for the app icon.
