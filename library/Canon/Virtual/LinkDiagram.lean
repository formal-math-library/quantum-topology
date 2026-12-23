/-
Virtual link diagrams, their states and the walks around their regions.
-/
import Canon.Diagram.Isthmus

/-!
# Virtual link diagrams

A virtual link diagram is a picture of closed curves in the plane with two kinds of double points:
classical crossings, with over and under strands, and virtual crossings, where two strands just
pass each other.  It is recorded here as the code `Diagram.PD` of the picture together with the
set of its virtual crossings.

The diagram lies on the surface got from a band neighbourhood of the curves, with a square at
each classical crossing and the two bands passing each other at each virtual crossing, by gluing
a disc to each boundary circle.  Going around a boundary circle one turns at a classical crossing
and goes straight on at a virtual one.

## Main definitions

* `Virtual.LinkDiagram`: a virtual link diagram.
* `Virtual.LinkDiagram.State`, `Virtual.LinkDiagram.numCircles`: the states and the numbers of
  their closed curves.
* `Virtual.LinkDiagram.nextCorner`: the walk around the regions on the surface of the diagram.
* `Virtual.LinkDiagram.IsCheckerboardColouring`: a colouring of these regions.
-/

namespace Virtual

open Diagram

/-- A virtual link diagram: the code of a generic picture of closed curves in the plane, in which
every double point is marked as a classical or as a virtual crossing.  A virtual crossing has no
over and under strands: there the code takes the fixed labels in which the darts `1` and `3` are
under, so that they carry no information.  An orientation of the diagram is one of the code,
`Diagram.PD.Orientation`; the components that meet no crossing at all are the loops of the code.

See more: dye-kauffman-virtual-crossing-number p.1
See more: standard textbooks
Convention: the plane picture is a `Diagram.PD`, so is given up to isotopy of the sphere and the places of its pieces; at a virtual crossing the labels over and under of the code are fixed, darts `1` and `3` under, and mean nothing. -/
structure LinkDiagram where
  /-- The picture, with every double point a crossing of the code. -/
  code : PD
  /-- Whether a crossing of the code is virtual. -/
  isVirtual : code.Crossing → Bool
  /-- A virtual crossing has the fixed labels: its darts `1` and `3` are under. -/
  oddOver_of_isVirtual : ∀ c, isVirtual c = true → code.oddOver c = false := by decide

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The classical crossings. -/
abbrev ClassicalCrossing : Type := {c : D.code.Crossing // D.isVirtual c = false}

/-- A state chooses one of the two smoothings at every classical crossing: `false` is the
`A`-smoothing and `true` the `B`-smoothing.  Virtual crossings get no choice. -/
abbrev State : Type := D.ClassicalCrossing → Bool

/-- The smoothing of a state as a pairing of the ends of strands at the crossings: the smoothing
arcs at a classical crossing, and the two strands themselves at a virtual crossing. -/
def smooth (s : D.State) (d : D.code.Dart) : D.code.Dart :=
  if h : D.isVirtual d.1 = false then
    D.code.smooth (fun _ => s ⟨d.1, h⟩) d
  else D.code.opp d

/-- The pairing of the ends given by a state is an involution. -/
theorem smooth_involutive (s : D.State) : Function.Involutive (D.smooth s) := by
  intro d
  by_cases h : D.isVirtual d.1 = false
  · have e : D.smooth s d = D.code.smooth (fun _ => s ⟨d.1, h⟩) d := dif_pos h
    have hfst : (D.smooth s d).1 = d.1 := by
      rw [e, PD.smooth]
      split <;> rfl
    have h' : D.isVirtual (D.smooth s d).1 = false := by rw [hfst]; exact h
    have e' : D.smooth s (D.smooth s d) =
        D.code.smooth (fun _ => s ⟨(D.smooth s d).1, h'⟩) (D.smooth s d) := dif_pos h'
    have hs : (⟨(D.smooth s d).1, h'⟩ : D.ClassicalCrossing) = ⟨d.1, h⟩ := Subtype.ext hfst
    rw [e', hs, e]
    exact D.code.smooth_involutive _ d
  · have e : D.smooth s d = D.code.opp d := dif_neg h
    have e' : D.smooth s (D.code.opp d) = D.code.opp (D.code.opp d) := dif_neg h
    rw [e, e']
    show (d.1, d.2 + 2 + 2) = d
    rw [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero]

/-- The pairing of a state, as a permutation of the ends. -/
def smoothPerm (s : D.State) : Equiv.Perm D.code.Dart := (D.smooth_involutive s).toPerm

/-- The number of closed curves of a state: smooth every classical crossing as the state says,
leave the virtual crossings as they are, and count the curves.  Passing along an arc and then
along the pairing of the state follows a curve, once in each direction; the components that meet
no crossing are added.

See more: dye-kauffman-virtual-crossing-number p.1
See more: standard textbooks
Convention: the curves may cross each other and themselves at virtual crossings, where they go straight on. -/
def numCircles (s : D.State) : ℕ :=
  numCycles (D.smoothPerm s * D.code.edgePerm) / 2 + D.code.loops

/-- The turn made at a crossing by the walk around a boundary circle of the band neighbourhood:
to the next end counterclockwise at a classical crossing, to the opposite end at a virtual one. -/
def turn : Equiv.Perm D.code.Dart where
  toFun d := if D.isVirtual d.1 then D.code.opp d else D.code.rot d
  invFun d := if D.isVirtual d.1 then D.code.opp d else (d.1, d.2 - 1)
  left_inv d := by
    cases h : D.isVirtual d.1
    · simp [PD.rot, h]
    · simp [PD.opp, h, add_assoc, show (2 : ZMod 4) + 2 = 0 by decide]
  right_inv d := by
    cases h : D.isVirtual d.1
    · simp [PD.rot, h]
    · simp [PD.opp, h, add_assoc, show (2 : ZMod 4) + 2 = 0 by decide]

/-- The walk around the regions on the surface of the diagram.  A dart `d` stands for the side on
the right of the arc leaving its crossing at `d`; at a classical crossing this is the corner
between `(c, i - 1)` and `(c, i)` for `d = (c, i)`, as for `Diagram.PD.nextCorner`.  One goes
along the arc of `d` and then turns by `Virtual.LinkDiagram.turn`.  The cycles are the boundary
circles of the band neighbourhood that pass a crossing. -/
def nextCorner : Equiv.Perm D.code.Dart := D.turn * D.code.edgePerm

/-- The colouring `χ` is a checkerboard colouring of the virtual link diagram `D`: it colours the
regions of the surface of `D`, each given by its boundary circle, black (`true`) or white
(`false`), so that the two regions on opposite sides of an arc have different colours.  `D` is
checkerboard colourable when such a `χ` exists.

A component that meets no crossing lies on a sphere of its own and cuts it into two discs; one is
black and one white in every colouring, so `χ` does not record them.

See more: standard textbooks
Convention: `χ d` is the colour of the region on the right of the arc leaving its crossing at the dart `d`; colourability is the condition on the surface of the diagram, the virtual crossings not being crossings there. -/
def IsCheckerboardColouring (χ : D.code.Dart → Bool) : Prop :=
  (∀ d, χ (D.nextCorner d) = χ d) ∧ ∀ d, χ (D.code.edge d) = !χ d

instance (χ : D.code.Dart → Bool) : Decidable (D.IsCheckerboardColouring χ) := by
  unfold IsCheckerboardColouring
  infer_instance

variable {D} {χ : D.code.Dart → Bool}

/-- Around a classical crossing the colours of the corners alternate. -/
theorem IsCheckerboardColouring.apply_add_one (hχ : D.IsCheckerboardColouring χ)
    {c : D.code.Crossing} (hc : D.isVirtual c = false) (i : ZMod 4) :
    χ (c, i + 1) = !χ (c, i) := by
  have h := hχ.1 (D.code.edge (c, i))
  have e : D.nextCorner (D.code.edge (c, i)) = (c, i + 1) := by
    show D.turn (D.code.edge (D.code.edge (c, i))) = _
    rw [D.code.edge_edge]
    show (if D.isVirtual c then D.code.opp (c, i) else D.code.rot (c, i)) = _
    rw [hc]
    rfl
  rw [e, hχ.2] at h
  exact h

/-- Opposite corners at a classical crossing have one colour. -/
theorem IsCheckerboardColouring.apply_opp (hχ : D.IsCheckerboardColouring χ)
    {d : D.code.Dart} (hd : D.isVirtual d.1 = false) : χ (D.code.opp d) = χ d := by
  obtain ⟨c, i⟩ := d
  show χ (c, i + 2) = χ (c, i)
  rw [show i + 2 = i + 1 + 1 by rw [add_assoc, one_add_one_eq_two], hχ.apply_add_one hd,
    hχ.apply_add_one hd, Bool.not_not]

end LinkDiagram

end Virtual
