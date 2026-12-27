module
/- English edition source: Handbook/C14_Integers/S01_Division.lean. -/
public import Mathlib

@[expose] public section

namespace Handbook.C14

-- BOOK: begin div-mod
-- Euclidean division: a = b·(a/b) + a%b, remainder < b if b > 0
example (a b : ℕ) : b * (a / b) + a % b = a := Nat.div_add_mod a b

example (a b : ℕ) (hb : 0 < b) : a % b < b := Nat.mod_lt a hb
-- BOOK: end div-mod

-- BOOK: begin dvd-basic
-- Divisibility a ∣ b means “∃ c, b = a * c”
example : (3 : ℕ) ∣ 12 := ⟨4, rfl⟩

example (a b c : ℕ) (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c :=
  hab.trans hbc
-- BOOK: end dvd-basic

-- BOOK: begin div-types
example : (7 : ℕ) / 3 = 2 ∧ (7 : ℕ) % 3 = 1 := by decide
example : (-7 : ℤ) / 3 = -3 ∧ (-7 : ℤ) % 3 = 2 := by decide
example (a : ℕ) : a / 0 = 0 ∧ a % 0 = a := by simp
-- BOOK: end div-types

end Handbook.C14
