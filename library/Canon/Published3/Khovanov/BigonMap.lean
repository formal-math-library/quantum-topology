/-
Khovanov's chain map for the second Reidemeister move.
-/
import Canon.Khovanov.DifferentialComponent
import Canon.Khovanov.QuantumGrading
import Canon.Khovanov.Resolution
import Canon.Khovanov.SplitOff
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The chain map of the second Reidemeister move

A second Reidemeister move pushes one strand of a link diagram over another one.  The new diagram
has two crossings more, the corners of a face with two sides.  For one choice of the smoothings of
these two crossings the smoothed diagram is the old one, and for another choice it is the old one
with a small circle in the place of the face.  Khovanov's proof of invariance under the move
compares the complexes of the two diagrams by a chain map `ρ₂` from the old diagram to the new one,
which is defined here.

## Main definitions

* `Published3.Khovanov.IsBigon D a b a'`: the first two crossings of `D` are the corners of a face
  with two sides at which a second move can be undone;
* `Published3.Khovanov.bigonMap R h o`: the chain map `ρ₂` at such a face.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

universe u

/-- The place of a second Reidemeister move in the larger diagram `D`.  The darts `b`, at the first
crossing of `D`, and `a`, at the second one, are the corners of a face with two sides, which lead
from the crossing of `a` to `b` and from that of `b` to `a`, and the strand through `a` passes over
the strand through `b` at both crossings.  When the crossing of `b` is smoothed, the crossing of `a`
becomes `a'`, the first one. -/
def IsBigon (D : PD) (a b : D.Dart) (a' : (D.resolve b.1 true).Crossing) : Prop :=
  D.edge (D.rot a) = b ∧ D.edge (D.rot b) = a ∧ D.isOver a = true ∧ D.isOver b = false ∧
    (b.1 : ℕ) = 0 ∧ (a.1 : ℕ) = 1 ∧ (a' : ℕ) = 0

variable (R : Type u) [CommRing R] {D : PD} {a b : D.Dart} {a' : (D.resolve b.1 true).Crossing}

namespace IsBigon

theorem edge_rot_left (h : IsBigon D a b a') : D.edge (D.rot a) = b := h.1

theorem edge_rot_right (h : IsBigon D a b a') : D.edge (D.rot b) = a := h.2.1

theorem isOver_left (h : IsBigon D a b a') : D.isOver a = true := h.2.2.1

theorem isOver_right (h : IsBigon D a b a') : D.isOver b = false := h.2.2.2.1

theorem val_right (h : IsBigon D a b a') : (b.1 : ℕ) = 0 := h.2.2.2.2.1

theorem val_left (h : IsBigon D a b a') : (a.1 : ℕ) = 1 := h.2.2.2.2.2.1

theorem val_resolve (h : IsBigon D a b a') : (a' : ℕ) = 0 := h.2.2.2.2.2.2

end IsBigon

/-- **Khovanov's chain map `ρ₂` of the second Reidemeister move.**  The diagram `D` has a face with
two sides, with corners at the crossings of `a` and `b`, at which a second move can be undone.  The
diagram without the two crossings is `D` with the 0-smoothing at `a` and the 1-smoothing at `b`,
with the directions `o`, and its chains are chains of `D`.  The map sends a chain `z` of
homological degree `i` of this diagram to `(-1) ^ i (z - d z ⊗ 1)`.  Here `d` is the component of
the differential of `D` that changes the smoothing of `a`, and `y ↦ y ⊗ 1` changes the smoothing of
`b` back to the 0-smoothing, which cuts off the small circle in the place of the face, and labels
this circle by `1`.

See more: plamenevskaya-transverse-knots-khovanov p.7
See more: rasmussen-slice-genus p.16
Convention: the crossing of `b` comes first and that of `a` second; for this order and the edge signs of the library, which count the 1-smoothings before a crossing, the source's `z + ι (d z)` has the other sign at its second term. -/
def bigonMap (_h : IsBigon D a b a') (o : ((D.resolve b.1 true).resolve a' false).Orientation) :
    (EnhancedState ((D.resolve b.1 true).resolve a' false) → R) →ₗ[R] (EnhancedState D → R) :=
  (LinearMap.id - splitOff R D b.1 a false ∘ₗ differentialComponent R D a.1) ∘ₗ
    resolveIncl R D b.1 true ∘ₗ resolveIncl R (D.resolve b.1 true) a' false ∘ₗ
      LinearMap.pi fun S => ((S.homologicalDegree o).negOnePow : ℤ) • LinearMap.proj S

end Published3.Khovanov
