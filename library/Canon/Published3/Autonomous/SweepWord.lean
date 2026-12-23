/-
The word of elementary slices of a string diagram.
-/
import Canon.Autonomous.DiagramCategory
import Canon.Lemmas.Autonomous.WordCat.Basic

/-!
# Sweeping a string diagram

A vertical line that sweeps a string diagram from left to right meets the boxes and the points where
a wire turns back one after the other.  Each of them gives an elementary slice: a box, a cup or a
cap, tensored with the identities of the wires above and below it.  The value of the diagram is the
composite of its slices.

## Main definitions

* `Published3.wireSig S`: the wires and boxes over a signature, as data for words of slices.
* `Published3.IsSweepWord D w`: the word `w` is read off the diagram `D` by a sweep.
-/

universe u

namespace Published3

open Autonomous Autonomous.WordCat

/-- The wires and the boxes over the autonomous signature `S`, as the data from which slices are
made: a wire is an object variable with a winding number, and its right dual has the next winding
number. -/
def wireSig (S : Signature.{u}) : Sig.{u} where
  Label := S.Obj × ℤ
  dual := (Equiv.refl _).prodCongr (Equiv.addRight 1)
  Box := S.Mor
  dom f := (S.dom f).wires
  cod f := (S.cod f).wires

variable {S : Signature.{u}}

/-- The wires of the diagram `D` that meet the vertical line at `x` at a height in `T` have the
labels `ws`, from top to bottom. -/
def IsCrossSection (D : Diagram S) (x : ℝ) (T : Set ℝ) (ws : List (S.Obj × ℤ)) : Prop :=
  ∃ l : List (ℝ × S.Obj × ℤ), l.map Prod.snd = ws ∧ l.Pairwise (fun a b => b.1 < a.1) ∧
    ∀ a, a ∈ l ↔ a.1 ∈ T ∧ ∃ e ∈ D.edges, e.label = a.2 ∧ (x, a.1) ∈ segment ℝ e.src e.tgt

/-- The slice `s` is seen at the point `p` of the diagram `D`: the wires above `p` are those before
the generator, the wires below `p` are those after it, and the wires that end at `p` from the left
and from the right are its inputs and its outputs. -/
def IsSliceAt (D : Diagram S) (p : ℝ × ℝ) (s : Slab (wireSig S)) : Prop :=
  IsCrossSection D p.1 (Set.Ioi p.2) s.left ∧ IsCrossSection D p.1 (Set.Iio p.2) s.right ∧
    IsFan D.edges p (-1) s.gen.dom ∧ IsFan D.edges p 1 s.gen.cod ∧
    ∀ f, (p, f) ∈ D.boxes ↔ s.gen = .box f

/-- The word `w` of elementary slices is read off the diagram `D` by **sweeping** a vertical line
across it, from left to right: the line meets the boxes and the turning points of the wires one
after the other, and `w` lists the slices seen at these points.

See more: standard textbooks
Convention: only for diagrams in general position, with no two boxes or turning points on one vertical line and no vertical piece of wire on such a line; the wires of a slice are listed from top to bottom. -/
def IsSweepWord (D : Diagram S) (w : List (Slab (wireSig S))) : Prop :=
  ∃ ps : List (ℝ × ℝ), ps.Pairwise (fun p q => p.1 < q.1) ∧
    (∀ p, p ∈ ps ↔ p ∈ D.boxes.map Prod.fst ∨ D.IsTurn p) ∧ List.Forall₂ (IsSliceAt D) ps w

end Published3
