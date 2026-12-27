module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W13

-- BOOK: begin w13-solve
abbrev Draw := Fin 4 × Fin 4

def draws := Finset.univ.filter fun p : Draw =>
  p.1 ≠ p.2

def seenE := draws.filter fun p =>
  p.1 < 2 ∨ p.2 < 2

def bothE := draws.filter fun p =>
  p.1 < 2 ∧ p.2 < 2

theorem counts :
    draws.card = 12 ∧ seenE.card = 10 ∧ bothE.card = 2 := by
  decide
-- BOOK: end w13-solve

end Handbook.Workshop.W13
