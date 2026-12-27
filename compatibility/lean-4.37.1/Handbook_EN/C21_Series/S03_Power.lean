module
/- English edition source: Handbook/C21_Series/S03_Power.lean. -/
public import Mathlib

@[expose] public section

open Filter Topology

namespace Handbook.C21

-- BOOK: begin alternating
-- The alternating series test: it converges if the terms decrease
-- monotonically to 0
example (f : ℕ → ℝ) (hf : Antitone f)
    (h0 : Tendsto f atTop (𝓝 0)) :
    ∃ l, Tendsto
      (fun n => ∑ i ∈ Finset.range n, (-1) ^ i * f i)
      atTop (𝓝 l) :=
  hf.tendsto_alternating_series_of_tendsto_zero h0
-- BOOK: end alternating

-- BOOK: begin tsum-ops
-- Sums may be added termwise, provided both are Summable
#check @Summable.tsum_add

-- a constant factor comes out of the sum
#check @tsum_mul_left
-- BOOK: end tsum-ops

-- BOOK: begin power-radius
-- mathlib holds a power series as a sequence of coefficients
-- (a formal multilinear series)
#check @FormalMultilinearSeries.radius

-- The predicate says that f admits a power-series expansion around a
-- with radius r.
#check @HasFPowerSeriesOnBall
-- BOOK: end power-radius

-- BOOK: begin exp-series
-- Σ xⁿ/n! converges for every x (shown by the ratio test)
#check @Real.summable_pow_div_factorial

-- e = ∑ 1/n!. mathlib defines exp by this series.
example : Real.exp 1 = ∑' n : ℕ, 1 / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp
-- BOOK: end exp-series

-- BOOK: begin basel
-- The Basel problem. The value Euler found in 1735 is recorded.
example : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6 :=
  hasSum_zeta_two.tsum_eq
-- BOOK: end basel

-- BOOK: begin tsum-sub-failure
example :
    let a (n : ℕ) : ℝ := if n = 0 then 2 else 1
    let b (_ : ℕ) : ℝ := 1
    (∑' n, (a n - b n)) ≠ (∑' n, a n) - (∑' n, b n) := by
  intro a b
  have hb : ¬ Summable b := by simp [b, summable_const_iff]
  have ha : ¬ Summable a := by
    rw [← summable_nat_add_iff 1]
    simpa [a, b] using hb
  rw [tsum_eq_zero_of_not_summable ha,
      tsum_eq_zero_of_not_summable hb, tsum_eq_single 0]
  · norm_num [a, b]
  · intro n hn
    simp [a, b, hn]
-- BOOK: end tsum-sub-failure

-- BOOK: begin alt-ordered
noncomputable def altHarm (n : ℕ) : ℝ :=
  (-1)^n * (1 / ((n : ℝ) + 1))

example : ∃ L, Tendsto
    (fun N => ∑ i ∈ Finset.range N, altHarm i) atTop (𝓝 L) := by
  have h : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro i j hij
    dsimp
    gcongr
  exact h.tendsto_alternating_series_of_tendsto_zero
    tendsto_one_div_add_atTop_nhds_zero_nat
-- BOOK: end alt-ordered

-- BOOK: begin alt-no-sum
example : ¬ Summable altHarm := by
  intro h
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  simpa [altHarm, abs_mul, abs_pow, abs_div, abs_of_pos,
    show ∀ n : ℕ, 0 < (n : ℝ) + 1 from fun n => by positivity]
    using h.abs
-- BOOK: end alt-no-sum

end Handbook.C21
