module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W02

-- BOOK: begin w02-solve
def guess (n : ℤ) := n ^ 2
def rival (n : ℤ) :=
  n ^ 2 + n * (n - 1) * (n - 2) * (n - 3)

theorem agrees : guess 0 = rival 0 ∧ guess 1 = rival 1 ∧
    guess 2 = rival 2 ∧ guess 3 = rival 3 := by
  decide

theorem differs : ¬ ∀ n, guess n = rival n := by
  intro h
  have bad := h 4
  norm_num [guess, rival] at bad
-- BOOK: end w02-solve

end Handbook.Workshop.W02
