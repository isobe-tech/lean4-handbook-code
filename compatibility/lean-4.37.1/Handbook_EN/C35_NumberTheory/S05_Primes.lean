module
/- Chapter 35: Number theory
   35.6 The distribution of the primes -/
public import Mathlib

@[expose] public section

namespace Handbook.C35

-- BOOK: begin infinitude
-- There are infinitely many primes (Euclid, about 300 BC)
example (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime :=
  Nat.exists_infinite_primes n
-- BOOK: end infinitude

-- BOOK: begin bertrand
-- Bertrand's postulate: there is always a prime between n and 2n
example (n : ℕ) (hn : n ≠ 0) : ∃ p, p.Prime ∧ n < p ∧ p ≤ 2 * n :=
  Nat.bertrand n hn

-- checking it at n = 10: 11, 13, 17, 19 fall in the range
example : Nat.Prime 11 ∧ 10 < 11 ∧ 11 ≤ 20 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩
-- BOOK: end bertrand

-- BOOK: begin prime-counting
-- The prime counting function: π(10) = 4 (namely 2, 3, 5, 7)
example : (Finset.range 11).filter Nat.Prime = {2, 3, 5, 7} := by
  decide

-- uniqueness of prime factorization
-- (the fundamental theorem of arithmetic, Chapter 14)
example (n : ℕ) (hn : n ≠ 0) :
    n = n.factorization.prod (· ^ ·) :=
  (Nat.prod_factorization_pow_eq_self hn).symm
-- BOOK: end prime-counting

-- BOOK: begin primes-in-ap
example (n : ℕ) : ∃ p > n, p.Prime ∧ p ≡ 3 [MOD 4] :=
  Nat.forall_exists_prime_gt_and_modEq n (by decide) (by decide)

example : ¬ ∃ p > 2, p.Prime ∧ p ≡ 2 [MOD 4] := by
  rintro ⟨p, hp, hprime, hmod⟩
  change p % 4 = 2 % 4 at hmod
  have hodd : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left hp.ne'
  omega
-- BOOK: end primes-in-ap

end Handbook.C35
