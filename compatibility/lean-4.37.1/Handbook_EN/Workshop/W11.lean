module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W11

-- BOOK: begin w11-solve
open Real

theorem positiveSolution (x : ℝ) (hx : 3 < x) :
    log x + log (x - 3) = log 4 ↔ x = 4 := by
  rw [← log_mul (by linarith) (by linarith)]
  have h₁ : 0 < x * (x - 3) := by
    exact mul_pos (by linarith) (by linarith)
  rw [log_injOn_pos.eq_iff h₁ (show (0 : ℝ) < 4 by norm_num)]
  constructor
  · intro h
    have e : (x - 4) * (x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp e with a | b <;> linarith
  · rintro rfl
    norm_num

theorem extra : log (-1) + log (-1 - 3) = log 4 := by
  norm_num [log_neg_eq_log]
-- BOOK: end w11-solve

end Handbook.Workshop.W11
