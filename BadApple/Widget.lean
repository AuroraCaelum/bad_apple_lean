/-
# Nonogram board widget

Every time `play` advances a frame, the infoview draws that frame's nonogram board (row and column
clues and the picture) as SVG. The drawing code is in `widget/nonogram.js`. Lake does not track that
JS file as a dependency; it only notices changes to `.lean` files. After editing the JS, bump
`nonogramBoardVersion` below so that this module is rebuilt.
-/
import Lean

namespace BadApple

/-- Bumped whenever the JS changes (forces a rebuild). -/
def nonogramBoardVersion : Nat := 3

open Lean Widget in
@[widget_module]
def nonogramBoard : Widget.Module where
  javascript := include_str "widget" / "nonogram.js"

end BadApple
