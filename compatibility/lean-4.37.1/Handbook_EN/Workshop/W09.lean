module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W09

-- BOOK: begin w09-solve
def sqA (x y : ℝ) := x ^ 2 + (y - 1) ^ 2
def sqB (x y : ℝ) := (x - 4) ^ 2 + (y - 3) ^ 2

theorem tie (x y : ℝ) :
    sqA x y = sqB x y ↔ 2 * x + y = 6 := by
  have h : sqA x y - sqB x y =
      4 * (2 * x + y - 6) := by
    unfold sqA sqB
    ring
  constructor <;> intro h' <;> linarith
-- BOOK: end w09-solve

end Handbook.Workshop.W09
