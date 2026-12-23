/-
The open surface of a fat graph.
-/
import Canon.Published2.GraphRealization.Space
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The surface of a fat graph

A fat graph is the spine of an oriented surface.  The complement of the graph in the surface
consists of one cylinder for every face.  So the surface is glued from the graph and from strips:
one strip on the left of every oriented edge, which ends where the strip of the next edge of the
face begins.

## Main definitions

* `Published2.FatGraph.Thickening Γ`: the surface.
* `Published2.FatGraph.spine Γ`: the inclusion of the graph.
-/

open unitInterval NNReal

namespace Published2.FatGraph

open Graph

variable {V L : Type*}

/-- The pieces of the surface of a fat graph: the graph itself, a half-infinite strip
`[0, 1] × [0, ∞)` for every oriented edge, and a plane for every vertex without edges. -/
abbrev ThickeningPieces (Γ : FatGraph V L) : Type _ :=
  Realization Γ.toLinkGraph ⊕ (Σ _ : L, I × ℝ≥0) ⊕ Σ _ : {v : V // ∀ e, Γ.target e ≠ v}, ℂ

/-- The identifications of the pieces of the surface of a fat graph: the bottom of a strip is its
edge, the end of a strip is the beginning of the strip of the next edge of the face, and the centre
of a plane is its vertex. -/
def ThickeningGlue (Γ : FatGraph V L) (x y : ThickeningPieces Γ) : Prop :=
  (∃ e t, x = .inr (.inl ⟨e, t, 0⟩) ∧ y = .inl (Realization.edgePoint Γ.toLinkGraph e t)) ∨
    (∃ e s, x = .inr (.inl ⟨e, 1, s⟩) ∧ y = .inr (.inl ⟨Γ.facePerm e, 0, s⟩)) ∨
      ∃ v, x = .inr (.inr ⟨v, 0⟩) ∧ y = .inl (Realization.vertex Γ.toLinkGraph v)

/-- The **open surface of a fat graph**, which the graph is a spine of.  It is glued from the
geometric realization of the graph and from one half-infinite strip on the left of every oriented
edge.  The bottom of the strip is the edge, and its end is the beginning of the strip of the edge
that follows on the boundary of the face on this side.  So the strips of a face form a cylinder.  A
vertex without edges is the centre of a plane.

See more: penner-cell-decomposition-compactification p.4
See more: fock-goncharov-moduli-local-systems p.46
See more: chekhov-fock-quantum-teichmuller p.2
Convention: the interior of the source's bordered surface, with half-infinite cylinders in place of annuli; vertices of any valence; no face is filled in, whether marked or not; the cyclic order of the edges at a vertex is clockwise. -/
def Thickening (Γ : FatGraph V L) : Type _ := Quot (ThickeningGlue Γ)

instance (Γ : FatGraph V L) : TopologicalSpace (Thickening Γ) :=
  inferInstanceAs (TopologicalSpace (Quot (ThickeningGlue Γ)))

/-- The inclusion of a fat graph into its surface as the **spine**.

See more: penner-cell-decomposition-compactification p.4
See more: fock-goncharov-moduli-local-systems p.46
See more: chekhov-fock-quantum-teichmuller p.2
Convention: into the open surface `Thickening Γ`. -/
def spine (Γ : FatGraph V L) : C(Realization Γ.toLinkGraph, Thickening Γ) :=
  ⟨fun x => Quot.mk _ (.inl x), continuous_quot_mk.comp continuous_inl⟩

end Published2.FatGraph
