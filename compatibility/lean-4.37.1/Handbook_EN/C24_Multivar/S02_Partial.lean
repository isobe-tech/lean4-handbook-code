module
/- English edition source: Handbook/C24_Multivar/S02_Partial.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C24

-- BOOK: begin partial-slice
-- Fixing y = b, the section t ↦ t·b is a one-variable function.
-- Its derivative b is the x partial derivative of f(x,y) = xy.
example (b x : ℝ) : HasDerivAt (fun t : ℝ => t * b) b x := by
  simpa using (hasDerivAt_id x).mul_const b
-- BOOK: end partial-slice

-- BOOK: begin partial-product
-- The total derivative of f(x,y) = xy. At (a,b) the coefficients
-- are the two partial derivatives.

example (a b : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => p.1 * p.2)
      (a • ContinuousLinearMap.snd ℝ ℝ ℝ
        + b • ContinuousLinearMap.fst ℝ ℝ ℝ) (a, b) := by
  -- the product rule; without naming the point (a, b) unification fails
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := (a, b))).mul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (a, b)))
  exact h
-- BOOK: end partial-product

-- BOOK: begin line-deriv
-- Directional derivative: the rate of change when moving from point x
-- in direction v.
#check @lineDeriv

-- Given a total derivative, the directional derivative exists in
-- every direction v, and its value is L v
example (f : ℝ × ℝ → ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (x v : ℝ × ℝ)
    (hf : HasFDerivAt f L x) : HasLineDerivAt ℝ f (L v) x v :=
  hf.hasLineDerivAt v
-- BOOK: end line-deriv

-- BOOK: begin line-deriv-zero
-- lineDeriv returns 0 when the directional derivative does not
-- exist, so a returned 0 does not mean the rate of change is 0
#check @lineDeriv_zero_of_not_lineDifferentiableAt
-- BOOK: end line-deriv-zero

-- BOOK: begin line-candidate
noncomputable def slope (p : ℝ × ℝ) : ℝ :=
  p.1^3 / (p.1^2 + p.2^2)

theorem slope_smul (t : ℝ) (v : ℝ × ℝ) :
    slope (t • v) = t * slope v := by
  by_cases ht : t = 0
  · simp [ht, slope]
  simp only [slope, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_pow, ← mul_add, ← mul_div_assoc]
  rw [show t^3 * v.1^3 = t^2 * (t * v.1^3) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ht)

theorem slope_along (v : ℝ × ℝ) :
    HasLineDerivAt ℝ slope (slope v) 0 v := by
  unfold HasLineDerivAt
  simp only [zero_add, slope_smul]
  simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (slope v)
-- BOOK: end line-candidate

-- BOOK: begin line-contradiction
example : ¬ DifferentiableAt ℝ slope 0 := by
  intro h
  have hL (v : ℝ × ℝ) : fderiv ℝ slope 0 v = slope v :=
    (h.hasFDerivAt.hasLineDerivAt v).unique (slope_along v)
  have hadd := map_add (fderiv ℝ slope 0) (1, 0) (0, 1)
  rw [hL, hL, hL] at hadd
  norm_num [slope] at hadd
-- BOOK: end line-contradiction

end Handbook.C24
