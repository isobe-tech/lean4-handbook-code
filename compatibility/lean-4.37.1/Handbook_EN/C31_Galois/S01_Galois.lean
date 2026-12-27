module
/- Chapter 31: Field theory and Galois theory
   31.1 Fields and extensions / 31.9 Abel--Ruffini -/
public import Mathlib

@[expose] public section

namespace Handbook.C31

-- BOOK: begin field-ext
-- The degree of a field extension: ℂ is 2-dimensional over ℝ
example : Module.finrank ℝ ℂ = 2 :=
  Complex.finrank_real_complex

-- an intermediate field (a field partway up an extension)
#check @IntermediateField
-- BOOK: end field-ext

-- BOOK: begin minpoly
-- Lean uses zero as the default when α is transcendental.
example (K L : Type) [Field K] [Field L] [Algebra K L] (α : L) :
    (Polynomial.aeval α) (minpoly K α) = 0 :=
  minpoly.aeval K α

example (K L : Type) [Field K] [Field L] [Algebra K L] (α : L)
    (h : IsIntegral K α) : Irreducible (minpoly K α) :=
  minpoly.irreducible h
-- BOOK: end minpoly

-- BOOK: begin galois
-- Galois extensions and the Galois correspondence
-- (the order-reversing correspondence between intermediate fields
-- and subgroups)
#check @IsGalois
#check @IsGalois.intermediateFieldEquivSubgroup
-- BOOK: end galois

-- BOOK: begin abel-ruffini
-- The core of Abel--Ruffini: for an element x expressible by radicals,
-- the Galois group of its minimal polynomial is solvable.
-- Contrapositively, "not solvable ⇒ not expressible by radicals".
example (F E : Type) [Field F] [Field E] [Algebra F E]
    (x : E) (hx : x ∈ solvableByRad F E) :
    Group.IsSolvable (minpoly F x).Gal :=
  isSolvable_gal_minpoly hx
-- BOOK: end abel-ruffini

-- BOOK: begin radical-root
example {E : Type} [Field E] [Algebra ℚ E]
    (x : E) (hx : x ^ 5 = 2) :
    Group.IsSolvable (minpoly ℚ x).Gal := by
  apply isSolvable_gal_minpoly
  apply solvableByRad.rad_mem (n := 5) (by decide)
  rw [hx, ← one_add_one_eq_two]
  exact add_mem (one_mem _) (one_mem _)
-- BOOK: end radical-root

-- BOOK: begin surd-equation
example (a b : ℝ) (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) :
    (a + b) ^ 4 - 10 * (a + b) ^ 2 + 1 = 0 := by
  have h : (a + b) ^ 2 - 5 = 2 * a * b := by
    nlinarith
  have h2 : ((a + b) ^ 2 - 5) ^ 2 = 24 := by
    rw [h, mul_pow, mul_pow, ha, hb]
    norm_num
  nlinarith
-- BOOK: end surd-equation

end Handbook.C31
