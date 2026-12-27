module
/- English edition source: Handbook/C30_Rings/S01_Rings.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C30

-- BOOK: begin ring-ideal
-- An ideal is an additive subgroup closed under multiplication
-- by arbitrary ring elements.
example (R : Type) [CommRing R] (I : Ideal R) (r x : R)
    (hx : x ∈ I) : r * x ∈ I :=
  I.mul_mem_left r hx

-- the quotient ring is the quotient by an ideal
#check @Ideal.Quotient.mk
-- BOOK: end ring-ideal

-- BOOK: begin ring-hom
-- A ring homomorphism R →+* S preserves 0, 1, + and *.
example (R S : Type) [CommRing R] [CommRing S] (f : R →+* S)
    (a b : R) : f (a * b) = f a * f b :=
  f.map_mul a b

-- First isomorphism theorem: R/ker f ≅ im f (same design as in group
-- theory)
noncomputable example (R S : Type) [CommRing R] [CommRing S]
    (f : R →+* S) : (R ⧸ RingHom.ker f) ≃+* f.range :=
  RingHom.quotientKerEquivRange f
-- BOOK: end ring-hom

-- BOOK: begin polynomial
open Polynomial in
-- The polynomial ring ℚ[X]; X is the indeterminate
example : (X + 1 : Polynomial ℚ) * (X - 1) = X ^ 2 - 1 := by
  ring
-- BOOK: end polynomial

-- BOOK: begin ufd
-- ℤ is a principal ideal domain (PID) and a unique factorization
-- domain (UFD)
example : IsPrincipalIdealRing ℤ := inferInstance
example : UniqueFactorizationMonoid ℤ := inferInstance
-- BOOK: end ufd

-- BOOK: begin prime-maximal
example (R : Type) [CommRing R] (I : Ideal R) :
    I.IsMaximal ↔ IsField (R ⧸ I) :=
  Ideal.Quotient.maximal_ideal_iff_isField_quotient I
-- BOOK: end prime-maximal

-- BOOK: begin crt
-- The Chinese remainder theorem for ZMod: for coprime moduli the
-- quotient ring splits as a direct product
example (m n : ℕ) (h : m.Coprime n) :
    ZMod (m * n) ≃+* ZMod m × ZMod n :=
  ZMod.chineseRemainder h
-- BOOK: end crt

-- BOOK: begin prime-domain
example (R : Type) [CommRing R] (P : Ideal R) :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ {x y : R}, x * y ∈ P → x ∈ P ∨ y ∈ P :=
  Ideal.isPrime_iff

example (R : Type) [CommRing R] (P : Ideal R) :
    P.IsPrime ↔ IsDomain (R ⧸ P) :=
  (Ideal.Quotient.isDomain_iff_prime P).symm
-- BOOK: end prime-domain

-- BOOK: begin localize-six
abbrev powersTwo := Submonoid.powers (2 : ZMod 6)

example : (3 : ZMod 6) ≠ 0 ∧
    algebraMap (ZMod 6) (Localization powersTwo) 3 = 0 := by
  refine ⟨by decide, ?_⟩
  apply (IsLocalization.map_eq_zero_iff powersTwo _ _).2
  exact ⟨⟨2, Submonoid.mem_powers 2⟩, by decide⟩
-- BOOK: end localize-six

-- BOOK: begin localize-injective
example {R : Type} [CommRing R] [IsDomain R]
    (S : Submonoid R) (h : 0 ∉ S) :
    Function.Injective (algebraMap R (Localization S)) := by
  intro x y hxy
  have hz : algebraMap R (Localization S) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨u, hu⟩ :=
    (IsLocalization.map_eq_zero_iff S (Localization S) _).1 hz
  have hne : (u : R) ≠ 0 := by
    intro heq
    exact h (heq ▸ u.property)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hne)
-- BOOK: end localize-injective

-- BOOK: begin crt-eight
example :
    ZMod.chineseRemainder (by decide : Nat.Coprime 3 5) 8 = (2, 3) :=
  by decide
-- BOOK: end crt-eight

end Handbook.C30
