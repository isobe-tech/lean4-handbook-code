module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W19

-- BOOK: begin w19-solve
open Set

theorem rootError (f g : ℝ → ℝ) {a x m : ℝ}
    (hax : a < x) (hm : 0 < m) (ha : f a = 0)
    (hc : ContinuousOn f (Icc a x))
    (hd : ∀ t ∈ Ioo a x, HasDerivAt f (g t) t)
    (lower : ∀ t ∈ Ioo a x, m ≤ g t) :
    x - a ≤ f x / m := by
  obtain ⟨t, ht, he⟩ :=
    exists_hasDerivAt_eq_slope f g hax hc hd
  rw [ha, sub_zero] at he
  have h := (le_div_iff₀ (sub_pos.mpr hax)).mp
    ((lower t ht).trans_eq he)
  exact (le_div_iff₀ hm).mpr (by rwa [mul_comm])
-- BOOK: end w19-solve

end Handbook.Workshop.W19
