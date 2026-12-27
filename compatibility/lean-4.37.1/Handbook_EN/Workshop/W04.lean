module
public import Mathlib

@[expose] public section

namespace Handbook.Workshop.W04

-- BOOK: begin w04-solve
inductive Heading where
  | north | east | south | west

open Heading

def turn : Heading → Heading
  | north => east  | east => south
  | south => west  | west => north

def mirror : Heading → Heading
  | east => west | west => east | d => d

theorem undo (d : Heading) :
    mirror (turn (mirror (turn d))) = d := by
  cases d <;> rfl
-- BOOK: end w04-solve

end Handbook.Workshop.W04
