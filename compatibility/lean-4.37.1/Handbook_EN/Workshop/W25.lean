module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W25

-- BOOK: begin w25-solve
theorem oscillator (x v : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-x t) t) (t : ℝ) :
    x t ^ 2 + v t ^ 2 = x 0 ^ 2 + v 0 ^ 2 := by
  have hd (s : ℝ) : HasDerivAt (x ^ 2 + v ^ 2) 0 s := by
    have h := ((hx s).pow 2).add ((hv s).pow 2)
    norm_num at h
    convert! h using 1
    ring
  exact is_const_of_deriv_eq_zero
    (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
-- BOOK: end w25-solve

end Handbook.Workshop.W25
