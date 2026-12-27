module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W07

-- BOOK: begin w07-solve
theorem radical (x : ℝ) :
    Real.sqrt (x + 2) = x ↔ x = 2 := by
  constructor
  · intro h
    have hx := Real.sqrt_nonneg (x + 2)
    rw [h] at hx
    have sq := Real.sq_sqrt (show 0 ≤ x + 2 by linarith)
    rw [h] at sq
    have prod : (x - 2) * (x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp prod with h₁ | h₂ <;> linarith
  · rintro rfl
    norm_num
-- BOOK: end w07-solve

end Handbook.Workshop.W07
