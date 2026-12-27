module
/- English edition source: Handbook/C39_AlgGeometry/S01_Varieties.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C39

-- BOOK: begin curves
-- An algebraic curve: the zero set of a polynomial.
-- The circle is x² + y² − 1 = 0.
example (x y : ℝ) : x ^ 2 + y ^ 2 - 1 = 0 ↔ x ^ 2 + y ^ 2 = 1 := by
  constructor <;> intro h <;> linarith

-- the point (0, 0) on the elliptic curve y² = x³ − x
example : (0 : ℝ) ^ 2 = 0 ^ 3 - 0 := by norm_num

-- the point (1, 0) lies on it too
example : (0 : ℝ) ^ 2 = 1 ^ 3 - 1 := by norm_num
-- BOOK: end curves

-- BOOK: begin mvpolynomial
-- The ring of polynomials in several variables; the number of
-- variables is carried by the type
#check @MvPolynomial

-- evaluating the two-variable polynomial X₀ + X₁ at (3, 4) gives 7
example :
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (3 : ℤ) else 4)
      (MvPolynomial.X 0 + MvPolynomial.X 1) = 7 := by
  simp
-- BOOK: end mvpolynomial

-- BOOK: begin same-locus
example {K : Type} [Field K] :
    {x : K | x ^ 2 = 0} = {x : K | x = 0} := by
  ext x
  simp

open Polynomial in
example {K : Type} [Field K] :
    Ideal.span ({(X : K[X]) ^ 2} : Set K[X]) ≠ Ideal.span {X} := by
  intro h
  have hm : (X : K[X]) ∈ Ideal.span ({(X : K[X]) ^ 2} : Set K[X]) := by
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hd : (X : K[X]) * X ∣ X * 1 := by
    rw [pow_two] at hm
    rw [mul_one]
    exact Ideal.mem_span_singleton.mp hm
  have h1 : (X : K[X]) ∣ 1 := (mul_dvd_mul_iff_left X_ne_zero).mp hd
  exact not_isUnit_X (isUnit_of_dvd_one h1)
-- BOOK: end same-locus

-- BOOK: begin nilpotent-test
example : (2 : ZMod 4) ^ 2 = 0 ∧ (2 : ZMod 4) ≠ 0 := by
  decide
-- BOOK: end nilpotent-test

end Handbook.C39
