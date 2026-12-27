module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W03

-- BOOK: begin w03-solve
def whole (n : ℕ) := n / 2
def half (n : ℕ) := (n : ℚ) / 2

#check whole 5
#check half 5
#eval whole 5
#eval half 5

theorem lateCast : (whole 5 : ℚ) ≠ half 5 := by
  norm_num [whole, half]

theorem exactHalf (n : ℕ) : 2 * half n = n := by
  unfold half
  ring
-- BOOK: end w03-solve

end Handbook.Workshop.W03
