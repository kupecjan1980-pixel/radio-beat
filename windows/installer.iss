; Rádio Beat for Windows (Vojta / Adalbert troglodyte edition): one setup .exe from dist\RadioBeat (windows/build.py).
; Installed for the user alone (no administrator), into their programs folder, so the app can update itself.
#define AppName "Rádio Beat"
#define Edition "Vojta / Adalbert troglodyte edition"

[Setup]
AppId={{C0B6D06D-AA4E-4E52-B0A5-2BA2FC4839C5}
AppName={#AppName}
AppVerName={#AppName} – {#Edition}
AppPublisher=Rádio Beat (neoficiální přehrávač)
DefaultDirName={localappdata}\Programs\RadioBeat
DefaultGroupName={#AppName}
DisableProgramGroupPage=yes
DisableDirPage=yes
PrivilegesRequired=lowest
OutputDir=..\dist
OutputBaseFilename=RadioBeat-Windows-Setup
SetupIconFile=radiobeat.ico
UninstallDisplayIcon={app}\radiobeat.ico
Compression=lzma2/max
SolidCompression=yes
WizardStyle=modern
ArchitecturesAllowed=x64compatible
ArchitecturesInstallIn64BitMode=x64compatible

[Languages]
Name: "cs"; MessagesFile: "compiler:Languages\Czech.isl"
Name: "en"; MessagesFile: "compiler:Default.isl"

[Tasks]
Name: "desktop"; Description: "Zástupce na ploše"
Name: "startup"; Description: "Spouštět po přihlášení"; Flags: unchecked

[Files]
Source: "..\dist\RadioBeat\*"; DestDir: "{app}"; Flags: recursesubdirs ignoreversion
Source: "radiobeat.ico"; DestDir: "{app}"; Flags: ignoreversion
; the app's fonts installed for this user (GTK reads the fonts when it starts: the app adding them later was late)
Source: "..\fonts\Anton-Regular.ttf"; DestDir: "{autofonts}"; FontInstall: "Anton"; Flags: onlyifdoesntexist uninsneveruninstall
Source: "..\fonts\Oswald.ttf"; DestDir: "{autofonts}"; FontInstall: "Oswald"; Flags: onlyifdoesntexist uninsneveruninstall

[Icons]
Name: "{autoprograms}\{#AppName}"; Filename: "{app}\runtime\bin\pythonw.exe"; Parameters: "-X utf8 ""{app}\app\radio_beat.py"""; WorkingDir: "{app}\app"; IconFilename: "{app}\radiobeat.ico"
Name: "{autodesktop}\{#AppName}"; Filename: "{app}\runtime\bin\pythonw.exe"; Parameters: "-X utf8 ""{app}\app\radio_beat.py"""; WorkingDir: "{app}\app"; IconFilename: "{app}\radiobeat.ico"; Tasks: desktop
Name: "{userstartup}\{#AppName}"; Filename: "{app}\runtime\bin\pythonw.exe"; Parameters: "-X utf8 ""{app}\app\radio_beat.py"" --autostart"; WorkingDir: "{app}\app"; IconFilename: "{app}\radiobeat.ico"; Tasks: startup

[Run]
Filename: "{app}\runtime\bin\pythonw.exe"; Parameters: "-X utf8 ""{app}\app\radio_beat.py"""; WorkingDir: "{app}\app"; Description: "Spustit {#AppName}"; Flags: postinstall nowait skipifsilent

[UninstallDelete]
Type: filesandordirs; Name: "{app}\app"
