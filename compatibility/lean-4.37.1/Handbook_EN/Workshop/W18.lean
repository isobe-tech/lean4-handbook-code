module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W18

-- BOOK: begin w18-solve
open Set

theorem crossing (f : ℝ → ℝ)
    (hc : ContinuousOn f (Icc 0 1))
    (hl : 0 ≤ f 0) (hr : f 1 ≤ 1) :
    ∃ x ∈ Icc (0 : ℝ) 1, f x = x := by
  have hg : ContinuousOn (fun x => x - f x) (Icc 0 1) :=
    continuousOn_id.sub hc
  have h0 : (0 : ℝ) ∈ Icc (0 - f 0) (1 - f 1) :=
    ⟨by linarith, sub_nonneg.mpr hr⟩
  obtain ⟨x, hx, he⟩ :=
    intermediate_value_Icc zero_le_one hg h0
  exact ⟨x, hx, (sub_eq_zero.mp he).symm⟩
-- BOOK: end w18-solve

end Handbook.Workshop.W18
