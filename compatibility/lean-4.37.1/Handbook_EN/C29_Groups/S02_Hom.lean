module
/- English edition source: Handbook/C29_Groups/S02_Hom.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C29

-- BOOK: begin hom
-- A bundled monoid homomorphism preserves 1 and products.
-- For groups it also preserves inverses.
example (G H : Type) [Group G] [Group H] (f : G →* H) :
    f 1 = 1 :=
  f.map_one

example (G H : Type) [Group G] [Group H] (f : G →* H) (a : G) :
    f a⁻¹ = (f a)⁻¹ :=
  f.map_inv a
-- BOOK: end hom

-- BOOK: begin lagrange
-- Lagrange's theorem: the order of a subgroup divides the order of
-- the group
example (G : Type) [Group G] [Fintype G] (H : Subgroup G) :
    Nat.card H ∣ Nat.card G :=
  Subgroup.card_subgroup_dvd_card H
-- BOOK: end lagrange

-- BOOK: begin orbit-stabilizer
-- Orbit--stabilizer: |orbit| × |stabilizer| = |group|
example (G X : Type) [Group G] [MulAction G X] [Fintype G]
    (x : X) [Fintype (MulAction.orbit G x)]
    [Fintype (MulAction.stabilizer G x)] :
    Fintype.card (MulAction.orbit G x) *
      Fintype.card (MulAction.stabilizer G x) = Fintype.card G :=
  MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := G) x
-- BOOK: end orbit-stabilizer

-- BOOK: begin sylow
-- Sylow's theorem (existence): if p^n divides the order of the group
-- there is a subgroup of that order
example (G : Type) [Group G] [Finite G] (p n : ℕ) [Fact p.Prime]
    (hdvd : p ^ n ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = p ^ n :=
  Sylow.exists_subgroup_card_pow_prime p hdvd
-- BOOK: end sylow

-- BOOK: begin first-iso
-- The first isomorphism theorem: G/ker f ≃* im f
noncomputable example (G H : Type) [Group G] [Group H] (f : G →* H) :
    (G ⧸ f.ker) ≃* f.range :=
  QuotientGroup.quotientKerEquivRange f
-- BOOK: end first-iso

-- BOOK: begin sylow-count
theorem sylowCount {p : ℕ} [Fact p.Prime] {G : Type}
    [Group G] [Finite G] (h : Nat.card G = 15) :
    Nat.card (Sylow p G) ∣ 15 ∧
    Nat.card (Sylow p G) ≡ 1 [MOD p] := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  constructor
  · rw [← h]
    exact P.card_dvd_index.trans P.1.index_dvd_card
  · exact card_sylow_modEq_one p G
-- BOOK: end sylow-count

-- BOOK: begin order-fifteen
theorem countOne {k : ℕ} (hd : k ∣ 15)
    (hm : k ≡ 1 [MOD 3] ∨ k ≡ 1 [MOD 5]) : k = 1 := by
  have h := Nat.le_of_dvd (by decide : 0 < 15) hd
  interval_cases k <;> norm_num [Nat.ModEq] at *

example (G : Type) [Group G] [Finite G] (h : Nat.card G = 15) :
    Nat.card (Sylow 3 G) = 1 ∧ Nat.card (Sylow 5 G) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨d3, m3⟩ := sylowCount (p := 3) h
  obtain ⟨d5, m5⟩ := sylowCount (p := 5) h
  exact ⟨countOne d3 (.inl m3), countOne d5 (.inr m5)⟩
-- BOOK: end order-fifteen

end Handbook.C29
