import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Relabel

/-!
# States related by a relabelling

A diffeomorphism of the carriers of two states which extends a relabelling of their surfaces
makes the relabelled state diffeomorphic to the other.

## Main results

* `Canon.DecoratedCobordism.relabel_isDiffeomorphic`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r}

/-- A diffeomorphism of the carriers which extends a relabelling, carries the graph and pulls the
class back makes the relabelled state diffeomorphic to the other. -/
theorem relabel_isDiffeomorphic (W : DecoratedCobordism (DecoratedSurface.empty r) S)
    (W' : DecoratedCobordism (DecoratedSurface.empty r) T) (L : DecoratedSurface.Relabelling S T)
    (hw : W.weight = W'.weight)
    (h : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ W'.Carrier)
    (ho : IsOrientationPreserving W.bordism.orientation W'.bordism.orientation h)
    (hface : ∀ y, h (W.bordism.outFace y) = W'.bordism.outFace (L.toDiffeomorph y))
    (hgraph : EmbeddedRibbonGraph.IsCarriedBy h W.graph W'.graph)
    (k : C(W.Complement, W'.Complement))
    (hk : MapsTo k (Subtype.val ⁻¹' W.basePoints) (Subtype.val ⁻¹' W'.basePoints))
    (hkh : ∀ p, (k p : W'.Carrier) = h p.1)
    (hω : RelativeCohomologyOne.map k hk W'.omega = W.omega) :
    (W.relabel L).IsDiffeomorphic W' := by
  refine ⟨hw, h, ho, fun x ↦ isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x,
    fun y ↦ (hface _).trans (congrArg W'.bordism.outFace (L.toDiffeomorph.apply_symm_apply y)),
    hgraph, k, fun p hp ↦ hk ((postcomp_basePoints W.bordism L).subset hp), hkh, ?_⟩
  have key : ∀ (s : Set W.Complement) (h₁ : MapsTo k s (Subtype.val ⁻¹' W'.basePoints))
      (h₂ : MapsTo (ContinuousMap.id W.Complement) s (Subtype.val ⁻¹' W.basePoints)),
      RelativeCohomologyOne.map k h₁ W'.omega =
        RelativeCohomologyOne.map (ContinuousMap.id W.Complement) h₂ W.omega := fun s h₁ h₂ ↦ by
    rw [← hω, RelativeCohomologyOne.map_map]
    rfl
  exact key _ _ fun p hp ↦ (postcomp_basePoints W.bordism L).subset hp

end Canon.DecoratedCobordism

end
