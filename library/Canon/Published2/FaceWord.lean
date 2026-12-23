import Canon.Skein.Teichmuller.Fock.RibbonGraph
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Boundary words of the faces of a combinatorial map

## Main definitions

* `Published2.facialWalk Γ h`: the half-edges met once around a face of `Γ`.
* `Published2.faceWord x h`: the product of their labels.
-/

namespace Published2

variable {Γ : CombinatorialMap}

/-- The **facial walk** of the combinatorial map `Γ` from the half-edge `h`: the half-edges that are
met when one runs once around the face beside `h`, in their order, beginning with `h`.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358, Section
23.2, Data structures; Johnson, Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 3.2.6 -/
noncomputable def facialWalk (Γ : CombinatorialMap) (h : Γ.H) : List Γ.H :=
  List.iterate Γ.facePerm h (Function.minimalPeriod Γ.facePerm h)

/-- The **boundary word** of the face of the combinatorial map `Γ` beside the half-edge `h`, for
labels `x` of the half-edges in a group: the product of the labels of the facial walk from `h`.  In
a free group the labels are the generators and their inverses, with inverse labels on the two
half-edges of an edge, and the product is a word.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358, Section
23.2 -/
noncomputable def faceWord {G : Type*} [Group G] (x : Γ.H → G) (h : Γ.H) : G :=
  ((facialWalk Γ h).map x).prod

end Published2
