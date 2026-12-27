module
/- Chapter 30: Ring theory
   30.2 and 30.7 Domains, factorization and the existence of maximal ideals -/
public import Mathlib

@[expose] public section

namespace Handbook.C30

-- BOOK: begin domain-zero-divisor
-- ℤ/6 is not a domain: 2·3 = 0 while 2 ≠ 0 and 3 ≠ 0
example : (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧
    (2 : ZMod 6) * 3 = 0 := by decide
-- modulo a prime it becomes a field; the zero divisors disappear
example (p : ℕ) [Fact p.Prime] : Field (ZMod p) := inferInstance
-- BOOK: end domain-zero-divisor

-- BOOK: begin domain-cancel
-- A domain admits cancellation; this restates having no zero divisors
example (R : Type) [CommRing R] [IsDomain R] (a b c : R)
    (ha : a ≠ 0) (h : a * b = a * c) : b = c :=
  mul_left_cancel₀ ha h
-- BOOK: end domain-cancel

-- BOOK: begin irreducible-prime
example {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (p : R) (hp : Irreducible p) :
    Prime p :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
-- BOOK: end irreducible-prime

-- BOOK: begin maximal-exists
-- A nonzero commutative ring with identity has a maximal ideal.
#check @Ideal.exists_maximal
-- BOOK: end maximal-exists

-- BOOK: begin prime-irreducible
example {R : Type} [CommRing R] [IsDomain R] (p : R)
    (hp : Prime p) : Irreducible p :=
  hp.irreducible
-- BOOK: end prime-irreducible

end Handbook.C30
