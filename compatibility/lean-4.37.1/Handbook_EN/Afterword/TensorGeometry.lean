module
/- Arithmetic tensor geometry. Finite examples for the field report. -/
public import Mathlib

@[expose] public section

namespace Handbook.TensorGeometry

-- BOOK: begin atg-contract
def wire {ι : Type} [DecidableEq ι] (i j : ι) : ℤ :=
  if i = j then 1 else 0

theorem contract {ι : Type} [Fintype ι] [DecidableEq ι] (i k : ι) :
    ∑ j, wire i j * wire j k = wire i k := by
  simp [wire]
-- BOOK: end atg-contract

-- BOOK: begin atg-width
theorem width {K : Type} [Field K] {d r : ℕ}
    (A : Matrix (Fin d) (Fin r) K)
    (B : Matrix (Fin r) (Fin d) K) (h : A * B = 1) :
    d ≤ r := by
  have hr := (Matrix.rank_mul_le_left A B).trans A.rank_le_width
  simpa [h, Matrix.rank_one] using hr
-- BOOK: end atg-width

-- BOOK: begin atg-modwidth
theorem modularWidth {d r p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin d) (Fin r) ℤ)
    (B : Matrix (Fin r) (Fin d) ℤ)
    (h : ∀ i j, (p : ℤ) ∣ (A * B) i j - wire i j) : d ≤ r := by
  apply width (A.map (fun z => (z : ZMod p)))
    (B.map (fun z => (z : ZMod p)))
  ext i j
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (h i j)
  rw [Int.cast_sub, sub_eq_zero] at hz
  simpa [wire, Matrix.one_apply, Matrix.mul_apply] using hz
-- BOOK: end atg-modwidth

-- BOOK: begin atg-zero
theorem smallMultiple {d M : ℤ} (hd : M ∣ d) (hs : |d| < M) :
    d = 0 := by
  by_contra h
  have hpos := abs_pos.mpr h
  exact (not_le_of_gt hs) (Int.le_of_dvd hpos ((dvd_abs M d).mpr hd))
-- BOOK: end atg-zero

-- BOOK: begin atg-rigidity
theorem exactEntries {ι : Type} {M : ℤ}
    (X Y : ι → ι → ℤ)
    (hd : ∀ i j, M ∣ X i j - Y i j)
    (hs : ∀ i j, |X i j - Y i j| < M) :
    X = Y := by
  funext i j
  exact sub_eq_zero.mp (smallMultiple (hd i j) (hs i j))
-- BOOK: end atg-rigidity

-- BOOK: begin atg-minor
theorem smallDet {a b c d B M : ℤ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B)
    (hm : M ∣ a * d - b * c) (hB : 2 * B ^ 2 < M) :
    a * d - b * c = 0 := by
  apply smallMultiple hm
  have hp := (abs_nonneg a).trans ha
  calc
    |a * d - b * c| ≤ |a * d| + |b * c| := abs_sub _ _
    _ ≤ B * B + B * B := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul ha hd (abs_nonneg d) hp)
        (mul_le_mul hb hc (abs_nonneg c) hp)
    _ = 2 * B ^ 2 := by ring
    _ < M := hB
-- BOOK: end atg-minor

-- BOOK: begin atg-boundary
theorem atBoundary :
    (2 : ℤ) ∣ 1 * 1 - 1 * (-1) ∧ 1 * 1 - 1 * (-1 : ℤ) ≠ 0 := by
  decide

theorem detRat :
    (!![2, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℚ).det = 5 := by
  norm_num [Matrix.det_fin_two]

theorem detMod :
    (!![2, 1; 1, 3] : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = 0 := by
  rw [Matrix.det_fin_two]
  decide
-- BOOK: end atg-boundary

-- BOOK: begin atg-extra
noncomputable def halfPerimeter {X : Type} [MetricSpace X]
    (a b c : X) : ℝ :=
  (dist a b + dist b c + dist c a) / 2

theorem extra {X : Type} [MetricSpace X] (a b c : X) :
    halfPerimeter a b c - dist a b =
      (dist a c + dist c b - dist a b) / 2 := by
  rw [halfPerimeter, dist_comm b c, dist_comm c a]
  ring

theorem noSaving {X : Type} [MetricSpace X] (a b c : X) :
    dist a b ≤ halfPerimeter a b c := by
  apply sub_nonneg.mp
  rw [extra]
  exact div_nonneg (sub_nonneg.mpr (dist_triangle a c b)) (by norm_num)
-- BOOK: end atg-extra

-- BOOK: begin atg-cut
theorem triangleCut {x y z n : ℝ}
    (ha : n ≤ x + z) (hb : n ≤ x + y) (hc : n ≤ y + z) :
    3 * n / 2 ≤ x + y + z := by
  linarith

theorem optimum (n : ℝ) :
    3 * n / 2 = n / 2 + n / 2 + n / 2 := by ring
-- BOOK: end atg-cut

-- BOOK: begin atg-sum
theorem singleChannel {K : Type} [Field K] {d r : ℕ}
    (A : Matrix (Fin d) (Fin r) K)
    (B : Matrix (Fin r) (Fin d) K)
    (h : A * B = 1) (hsmall : r < d) : False :=
  (not_le_of_gt hsmall) (width A B h)

theorem splitIdentity :
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) +
      !![0, 0; 0, 1] = 1 := by
  decide
-- BOOK: end atg-sum

-- BOOK: begin atg-count
def rowCost {d : ℕ} (L : Matrix (Fin d) (Fin d) ℤ) (i : Fin d) : ℕ :=
  ∑ j, (L i j).natAbs ^ 2

def clean {d : ℕ} (L : Matrix (Fin d) (Fin d) ℤ) :=
  Finset.univ.filter fun i => rowCost L i = 0

theorem countRows {d : ℕ} (L : Matrix (Fin d) (Fin d) ℤ) :
    d ≤ (clean L).card + ∑ i, rowCost L i := by
  calc
    d = ∑ _i : Fin d, (1 : ℕ) := by simp
    _ ≤ ∑ i, ((if rowCost L i = 0 then 1 else 0) +
        rowCost L i) := by
      apply Finset.sum_le_sum
      intro i _
      split <;> omega
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_boole, clean]
      simp
-- BOOK: end atg-count

-- BOOK: begin atg-clean
theorem cleanEntry {d : ℕ} {L : Matrix (Fin d) (Fin d) ℤ}
    {i : Fin d} (hi : i ∈ clean L) (j : Fin d) : L i j = 0 := by
  have hz := (Finset.mem_filter.mp hi).2
  unfold rowCost at hz
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _)).mp hz j (Finset.mem_univ j)
  simpa using h
-- BOOK: end atg-clean

-- BOOK: begin atg-square
theorem squareWidth {d r p k : ℕ} [Fact p.Prime]
    (A : Matrix (Fin d) (Fin r) ℤ) (B : Matrix (Fin r) (Fin d) ℤ)
    (G L : Matrix (Fin d) (Fin d) ℤ)
    (h : ∀ i j, (A * B) i j + G i j + L i j = wire i j)
    (hg : ∀ i j, (p : ℤ) ∣ G i j)
    (f : Fin k → Fin d) (hf : Function.Injective f)
    (hL : ∀ i j, L (f i) (f j) = 0) : k ≤ r := by
  apply modularWidth (p := p) (A.submatrix f id) (B.submatrix id f)
  intro i j
  have he := h (f i) (f j)
  rw [hL i j, add_zero] at he
  have hm : (A * B) (f i) (f j) - wire (f i) (f j) =
      -G (f i) (f j) := by omega
  have hp := (hg (f i) (f j)).neg_right
  rw [← hm] at hp
  simpa [wire, hf.eq_iff, Matrix.mul_apply] using hp
-- BOOK: end atg-square

-- BOOK: begin atg-noise
theorem noisyWidth {d r p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin d) (Fin r) ℤ) (B : Matrix (Fin r) (Fin d) ℤ)
    (G L : Matrix (Fin d) (Fin d) ℤ)
    (h : ∀ i j, (A * B) i j + G i j + L i j = wire i j)
    (hg : ∀ i j, (p : ℤ) ∣ G i j) :
    d ≤ r + ∑ i, rowCost L i := by
  refine (countRows L).trans (Nat.add_le_add_right ?_ _)
  let e := (clean L).equivFin.symm
  let f := fun i => (e i).val
  have hf : Function.Injective f :=
    Subtype.val_injective.comp e.injective
  apply squareWidth (p := p) A B G L h hg f hf
  exact fun i j => cleanEntry (e i).property (f j)
-- BOOK: end atg-noise

#print axioms countRows
#print axioms cleanEntry
#print axioms squareWidth
#print axioms noisyWidth

-- BOOK: begin atg-seven
theorem products {a b : ℤ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    -4 ≤ a * b ∧ a * b ≤ 4 ∧ a * b ≠ 3 ∧ a * b ≠ -3 := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  interval_cases a <;> interval_cases b <;> decide

theorem seven {a b c d : ℤ}
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2) (hd : |d| ≤ 2)
    (hm : 7 ∣ a * d - b * c) : a * d - b * c = 0 := by
  have h₁ := products ha hd
  have h₂ := products hb hc
  omega
-- BOOK: end atg-seven

#print axioms products
#print axioms seven
#print axioms contract
#print axioms width
#print axioms modularWidth
#print axioms smallMultiple
#print axioms exactEntries
#print axioms smallDet
#print axioms atBoundary
#print axioms detRat
#print axioms detMod
#print axioms extra
#print axioms noSaving
#print axioms triangleCut
#print axioms optimum
#print axioms singleChannel
#print axioms splitIdentity

end Handbook.TensorGeometry
