module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W23

-- BOOK: begin w23-solve
theorem undoUpdate {n R : Type*} [Fintype n]
    [DecidableEq n] [Ring R] (N : Matrix n n R)
    (h : N ^ 3 = 0) :
    (1 - N) * (1 + N + N ^ 2) = 1 ∧
    (1 + N + N ^ 2) * (1 - N) = 1 := by
  have stop : 1 - N ^ 3 = 1 := by rw [h, sub_zero]
  constructor
  · calc
      _ = 1 - N ^ 3 := by noncomm_ring
      _ = 1 := stop
  · calc
      _ = 1 - N ^ 3 := by noncomm_ring
      _ = 1 := stop
-- BOOK: end w23-solve

end Handbook.Workshop.W23
