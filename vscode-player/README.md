# Bad Apple Player for Lean

Finds the `theorem … : Plays …` line in a Lean 4 file and moves the cursor through the `play` lines below it at a fixed interval.
The cursor is placed right before the word `play`, so the infoview shows the goal and nonogram board of the same frame as the clues written under that `play`.
During playback, the current frame's numbers (from `badapple-stats.json`) are shown like inlay hints at the end of the `FitsFrom` lines of the spec file (`BadApple/Nonogram.lean`).

| Command                                          | Shortcut                         |
| ------------------------------------------------ | -------------------------------- |
| Bad Apple: Arrange screen                        | Command Palette                  |
| Bad Apple: Play from start / stop                | `Ctrl+Alt+B` (macOS `Cmd+Alt+B`) |
| Bad Apple: Play from cursor                      | Command Palette                  |
| Bad Apple: Next / previous frame                 | `Ctrl+Alt+]` / `Ctrl+Alt+[`      |
| Bad Apple: Stop                                  | `Esc` during playback            |
| Bad Apple: Clear FitsFrom number hints           | Command Palette                  |
| Bad Apple: Copy ffmpeg command for the recording | Command Palette                  |

Settings live under `badApplePlayer.*`. See the README of the bad_apple_lean pack for the full workflow.

## Development

```bash
npm test                 # node --test test/*.test.js (pure logic, runs without VS Code)
npm run package          # build the .vsix
```
