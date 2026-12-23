/-
The homeomorphisms induced by isomorphisms of graphs and of fat graphs.
-/
import Canon.Lemmas.Links2.Graph.Iso
import Canon.Lemmas.Links2.Graph.Thickening

/-!
# The homeomorphisms induced by isomorphisms of graphs and of fat graphs

## Main definitions

* `Published2.Graph.Iso.homeomorph`: the homeomorphism of the geometric realizations of two graphs
  that is induced by an isomorphism of the graphs.
* `Published2.FatGraph.Iso.thickeningHomeomorph`: the homeomorphism of the surfaces of two fat
  graphs that is induced by an isomorphism of the fat graphs.
-/

namespace Published2

variable {V L W K : Type*}

namespace Graph.Iso

open Realization

variable {Γ : LinkGraph V L} {Δ : LinkGraph W K} (φ : Iso Γ Δ)

private def toMap : C(Realization Γ, Realization Δ) :=
  lift (fun v => vertex Δ (φ.onVertex v)) (fun e => edgePoint Δ (φ.onEdge e))
    (fun e => by rw [edgePoint_zero, LinkGraph.source, ← φ.onEdge_reverse, φ.target_onEdge]; rfl)
    (fun e t => by rw [φ.onEdge_reverse, edgePoint_reverse]) (fun e => continuous_edgePoint _)

private theorem toMap_symm (x : Realization Γ) : φ.symm.toMap (φ.toMap x) = x := by
  rcases exists_eq x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
  · exact congrArg (vertex Γ) (φ.onVertex.symm_apply_apply v)
  · exact congrArg (edgePoint Γ · t) (φ.onEdge.symm_apply_apply e)

/-- The **homeomorphism of the geometric realizations** of two graphs that is induced by an
isomorphism `φ` of the graphs.  It carries the vertex `v` to the vertex `φ.onVertex v`, and the
point at the time `t` of the oriented edge `e` to the point at the same time of the edge
`φ.onEdge e`.

See more: standard textbooks -/
def homeomorph : Realization Γ ≃ₜ Realization Δ where
  toFun := φ.toMap
  invFun := φ.symm.toMap
  left_inv := φ.toMap_symm
  right_inv := φ.symm.toMap_symm
  continuous_toFun := φ.toMap.continuous
  continuous_invFun := φ.symm.toMap.continuous

end Graph.Iso

namespace FatGraph.Iso

open Thickening

variable {Γ : FatGraph V L} {Δ : FatGraph W K} (φ : FatGraph.Iso Γ Δ)

private def onIsolated (v : {v : V // ∀ e, Γ.target e ≠ v}) : {w : W // ∀ e, Δ.target e ≠ w} :=
  ⟨φ.onVertex v, fun e h => v.2 (φ.onEdge.symm e) (φ.onVertex.injective (by
    rw [← φ.target_onEdge, φ.onEdge.apply_symm_apply, h]))⟩

private noncomputable def toMap : C(Thickening Γ, Thickening Δ) :=
  lift ((spine Δ).comp φ.toIso.toMap)
    (fun e => ⟨fun p => strip Δ (φ.onEdge e) p.1 p.2, continuous_strip _⟩)
    (fun v => ⟨plane Δ (φ.onIsolated v), continuous_plane _⟩) (fun e t => strip_zero _ t)
    (fun e y => (strip_one _ y).trans (congrArg (strip Δ · 0 y) (by
      change Δ.reverse (Δ.next _) = φ.onEdge (Γ.reverse (Γ.next e))
      rw [← φ.onEdge_next, ← φ.onEdge_reverse])))
    (fun v => plane_zero _)

private theorem toMap_symm (x : Thickening Γ) : φ.symm.toMap (φ.toMap x) = x := by
  rcases exists_eq x with ⟨p, rfl⟩ | ⟨e, t, y, rfl⟩ | ⟨v, z, rfl⟩
  · exact congrArg (spine Γ) (φ.toIso.toMap_symm p)
  · exact congrArg (strip Γ · t y) (φ.onEdge.symm_apply_apply e)
  · exact congrArg (plane Γ · z) (Subtype.ext (φ.onVertex.symm_apply_apply v))

/-- The **homeomorphism of the surfaces** of two fat graphs that is induced by an isomorphism `φ`
of the fat graphs.  It extends the homeomorphism of their spines, and carries the strip on the left
of the oriented edge `e` to the one on the left of `φ.onEdge e`, and planes to planes, with the
same coordinates.

See more: standard textbooks -/
noncomputable def thickeningHomeomorph : Thickening Γ ≃ₜ Thickening Δ where
  toFun := φ.toMap
  invFun := φ.symm.toMap
  left_inv := φ.toMap_symm
  right_inv := φ.symm.toMap_symm
  continuous_toFun := φ.toMap.continuous
  continuous_invFun := φ.symm.toMap.continuous

end FatGraph.Iso

end Published2
