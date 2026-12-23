import Canon.Lemmas.Links2.Farey.Dart
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The combinatorial map of a triangulation

A triangulation of a surface is recorded by two permutations of its darts, the sides of its
triangles, each directed so that the triangle lies on its left. One permutation goes round the
triangles, and the other turns over the edges. This file gives them for an ideal triangulation that
is recorded on the universal cover, as in `FareySet.IdealTriangulation`: the darts of the surface
are the orbits of the lifted darts under the group of deck transformations.

## Main definitions

* `Published2.Farey.Dart.next`: the next dart around the triangle on the left, upstairs.
* `Published2.Farey.faceNext`: the next dart around the triangle on the left, in the quotient.
* `Published2.Farey.reverse`: the same edge in the other direction, in the quotient.
* `Published2.Farey.faceSetoid`: two darts of the quotient are sides of the same triangle.
-/

namespace Published2.Farey

variable {C ι : Type*} [CircularOrder C]

/-- The **face permutation** of a lifted triangulation. It carries a dart to the next side of the
triangle on its left, in the counterclockwise direction.

See more: standard textbooks -/
def Dart.next (label : Sym2 C → Option ι) : Equiv.Perm (Dart label) where
  toFun d := ⟨d.target, d.apex, d.source, d.isCorner.1.cyclic_left, d.isCorner.2.2.1,
    d.isCorner.2.2.2, d.isCorner.2.1⟩
  invFun d := ⟨d.apex, d.source, d.target, d.isCorner.1.cyclic_right, d.isCorner.2.2.2,
    d.isCorner.2.1, d.isCorner.2.2.1⟩

variable (G : Type*) [Group G] [MulAction G C] (label : Sym2 C → Option ι)

/-- The **face permutation** of the quotient of a lifted triangulation by a group `G`. The darts of
the quotient are the orbits of the lifted darts, and each is carried to the next side of the
triangle on its left.

See more: standard textbooks -/
def faceNext : Equiv.Perm (Quotient (dartSetoid G label)) :=
  Quotient.congr (Dart.next label) fun d d' => exists_congr fun g => by
    simp only [Dart.next, Equiv.coe_fn_mk, Prod.smul_mk, Prod.mk.injEq]
    tauto

/-- Two darts of the quotient are sides of the same triangle: the **faces** of the quotient are the
cycles of its face permutation.

See more: standard textbooks -/
def faceSetoid : Setoid (Quotient (dartSetoid G label)) :=
  Equiv.Perm.SameCycle.setoid (faceNext G label)

open Classical in
/-- The **reversal** of the darts of the quotient of a lifted triangulation by a group `G`. It
carries a dart to the dart that runs along the same edge in the other direction.

See more: standard textbooks
Convention: a dart on the boundary of the surface, with no triangle on the other side of its edge, is carried to itself. -/
noncomputable def reverse (d : Quotient (dartSetoid G label)) : Quotient (dartSetoid G label) :=
  if h : ∃ a b : Dart label, Quotient.mk _ a = d ∧ b.source = a.target ∧ b.target = a.source then
    Quotient.mk _ h.choose_spec.choose
  else d

end Published2.Farey
