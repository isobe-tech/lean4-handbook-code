module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W21

-- BOOK: begin w21-solve
theorem neighborProducts (u : ℕ → ℝ)
    (hu : Summable (fun n => u n ^ 2)) :
    Summable (fun n => |u n * u (n + 1)|) := by
  have hs : Summable (fun n => u (n + 1) ^ 2) :=
    (summable_nat_add_iff 1).mpr hu
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    ?_ ((hu.add hs).div_const 2)
  intro n
  rw [abs_mul]
  nlinarith [sq_nonneg (|u n| - |u (n + 1)|),
    sq_abs (u n), sq_abs (u (n + 1))]
-- BOOK: end w21-solve

end Handbook.Workshop.W21
