import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Ring.Fin

/-! The three lifts at the terminal sheet and the coefficients [Y], [YX], [YXX].
This part is an induction over every signed word. -/

namespace Cyclotomic15.ModThree

abbrev F := Fin 3
abbrev Triple := F × F × F

inductive Letter where
  | A | a | B | b

/-- Relative exponents on the three sheets, indexed by final sheet.
Lowercase letters are inverses. The chosen lift of B winds on sheet 1. -/
def liftStep (d : Triple) (l : Letter) : Triple :=
  let (r, s, t) := d
  match l with
  | .A => (t, r, s)
  | .a => (s, t, r)
  | .B => (r, s + 1, t)
  | .b => (r, s - 1, t)

/-- Multiplication by 1+X, 1-X+X²-X³, 1+Y or 1-Y+Y²-Y³. -/
def wordStep (d : Triple) (l : Letter) : Triple :=
  let (r, s, t) := d
  match l with
  | .A => (r, s + r, t + s)
  | .a => (r, s - r, t - s + r)
  | .B => (r + 1, s, t)
  | .b => (r - 1, s, t)

def moments (d : Triple) : Triple :=
  let (r, s, t) := d
  (r + s + t, 2 * r + t, r)

theorem step (d : Triple) (l : Letter) :
    wordStep (moments d) l = moments (liftStep d l) := by
  rcases d with ⟨r, s, t⟩
  cases l <;> revert r s t <;> decide

theorem allWords (w : List Letter) (d : Triple) :
    w.foldl wordStep (moments d) = moments (w.foldl liftStep d) := by
  induction w generalizing d with
  | nil => rfl
  | cons l w ih => rw [List.foldl_cons, List.foldl_cons, step, ih]

/-- The action of the commutator on the three sheets.
The Kummer exponents of the initial cube roots are 0,1,2. -/
def delta (c : Triple) : Triple :=
  let (r, s, t) := c
  (s - r, t - s, r - t)

theorem witness (w : List Letter)
    (h : w.foldl liftStep (0, 0, 0) = delta (0, 1, 2)) :
    w.foldl wordStep (0, 0, 0) = (0, 0, 1) := by
  change w.foldl wordStep (moments (0, 0, 0)) = _
  rw [allWords, h]
  rfl

end Cyclotomic15.ModThree

#print axioms Cyclotomic15.ModThree.witness
