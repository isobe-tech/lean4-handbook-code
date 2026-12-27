module
/- Chapter 20: Integration
   20.3 The fundamental theorem of calculus -/
public import Mathlib

@[expose] public section

open intervalIntegral MeasureTheory

namespace Handbook.C20

-- BOOK: begin ftc
-- The fundamental theorem: integrating a derivative gives a difference
example (f f' : ℝ → ℝ) (a b : ℝ)
    (h : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (h' : IntervalIntegrable f' volume a b) :
    ∫ x in a..b, f' x = f b - f a :=
  integral_eq_sub_of_hasDerivAt h h'
-- BOOK: end ftc

-- BOOK: begin ftc-apply
-- An application: the integral of the derivative f' is the difference
-- of f at the endpoints (given an antiderivative F, ∫ F' = F b - F a)
example (F : ℝ → ℝ) (a b : ℝ)
    (hdiff : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ F x)
    (hint : IntervalIntegrable (deriv F) volume a b) :
    ∫ x in a..b, deriv F x = F b - F a :=
  integral_deriv_eq_sub hdiff hint
-- BOOK: end ftc-apply

-- BOOK: begin byparts
-- Integration by parts, in general form (mathlib's declaration)
#check @intervalIntegral.integral_mul_deriv_eq_deriv_mul
-- BOOK: end byparts

-- BOOK: begin ftc-upper
open Set Topology in
example {a b x : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x := by
  have hmem : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.1.le]
    exact hf.mono (Icc_subset_Icc_right hx.2.le)
  · exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
      isOpen_Ioo x hx
  · exact hf.continuousAt hmem
-- BOOK: end ftc-upper

-- BOOK: begin parts-exp
example : (∫ x in (0 : ℝ)..1, x * Real.exp x) = 1 := by
  have h := integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := 1) (u := fun x : ℝ => x)
    (u' := fun _ => 1) (v := Real.exp) (v' := Real.exp)
    (fun x _ => hasDerivAt_id' x) (fun x _ => Real.hasDerivAt_exp x)
    (continuous_const.intervalIntegrable 0 1)
    (Real.continuous_exp.intervalIntegrable 0 1)
  rw [h]
  simp only [one_mul, zero_mul, sub_zero, integral_exp, Real.exp_zero]
  ring
-- BOOK: end parts-exp

end Handbook.C20
