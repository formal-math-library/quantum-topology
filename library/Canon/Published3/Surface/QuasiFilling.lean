/-
Arcs that cut a surface with punctures into polygons and once-punctured polygons.
-/
import Canon.TopManifold.Boundary
import Mathlib.Analysis.Complex.Basic

/-!
# Quasi filling families of arcs

A finite family of disjoint arcs in a surface with boundary, each with its ends on the boundary,
quasi fills the surface if it cuts it into polygons that contain at most one puncture each.  Such
families are the cells of the arc complex that describe the moduli space of the surface, and on the
base of a Seifert fibration they reduce questions about the surface to discs with one cone point.

## Main definitions

* `Published3.QuasiFills P a`: the arcs `a i` quasi fill the surface with the set `P` of punctures.
-/

open Set

namespace Published3

variable {F : Type*} [TopologicalSpace F]

/-- The paths `a i` are disjointly embedded arcs of the surface `F`, in which `P` is the set of the
punctures, filled in.  An arc is on the boundary of the surface at its two ends, which may coincide,
and is a simple path off the boundary and the punctures in between.  Different arcs are disjoint but
for their ends. -/
def AreDisjointArcs (P : Set F) {n : ℕ} (a : Fin n → C(unitInterval, F)) : Prop :=
  (∀ i t, a i t ∈ TopManifold.boundary 2 F ↔ t = 0 ∨ t = 1) ∧ (∀ i t, a i t ∉ P) ∧
    ∀ i j s t, a i s = a j t → a i s ∉ TopManifold.boundary 2 F → i = j ∧ s = t

/-- The part of the surface off its boundary and off the arcs. -/
def arcComplement {n : ℕ} (a : Fin n → C(unitInterval, F)) : Set F :=
  (TopManifold.boundary 2 F ∪ ⋃ i, range (a i))ᶜ

/-- The arcs `a i` **quasi fill** the surface `F` with the set `P` of punctures: they are disjointly
embedded, and each component of their complement is a polygon or a once-punctured polygon.  That is,
without the points on the boundary of `F` it is an open disc, and it contains at most one point of
`P`.

See more: penner-cell-decomposition-compactification p.12
Convention: the family is given with its hypotheses. In the source, where the arcs are smooth, its ends are among finitely many fixed points of the boundary, and no arc is parallel to another one or to a part of the boundary; neither has a part in the filling, so any disjoint arcs are allowed. -/
def QuasiFills (P : Set F) {n : ℕ} (a : Fin n → C(unitInterval, F)) : Prop :=
  AreDisjointArcs P a ∧ ∀ x ∈ arcComplement a,
    Nonempty (connectedComponentIn (arcComplement a) x ≃ₜ ℂ) ∧
      (connectedComponentIn (arcComplement a) x ∩ P).Subsingleton

end Published3
