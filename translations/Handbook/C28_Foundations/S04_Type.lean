/- English edition source: Handbook/C28_Foundations/S04_Type.lean. -/
import Mathlib

namespace Handbook.C28

-- BOOK: begin type-axioms
-- Three standard axioms used in the examples.
-- propositional extensionality (equivalent propositions are equal)
#check @propext

-- soundness of quotients (equivalent elements have the same class)
#check @Quot.sound

-- the axiom of choice (extracting an element of a nonempty type)
#check @Classical.choice
-- BOOK: end type-axioms

-- BOOK: begin type-prop
-- Prop is the universe of propositions. By proof irrelevance,
-- two proofs of the same proposition are definitionally equal.
example (p : Prop) (h1 h2 : p) : h1 = h2 := rfl

-- Type is the universe of data; this does not hold there
#check @Nat
#check @Prop
-- BOOK: end type-prop

-- BOOK: begin type-noncomputable
-- A definition using the axiom above has no computation procedure,
-- so it is marked noncomputable
noncomputable def pick (α : Type) (h : Nonempty α) : α :=
  Classical.choice h

-- The type of vectors depends on their element type and length.
-- Set theory can encode such dependence using indexed families.
#check @Vector
-- BOOK: end type-noncomputable

end Handbook.C28
