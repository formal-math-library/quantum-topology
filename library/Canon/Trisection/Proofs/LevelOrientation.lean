/-
The orientation of the surface of a configuration.
-/
import Canon.Trisection.Proofs.Standard.Sides

/-!
# The surface of a configuration

The surface of the configuration of a diagram is compact and connected, and thickened it is a
positive collar of the side `1`.

## Main results

* `HandleCalculus.IsLevelConfiguration.compactSpace_and_connectedSpace`
* `HandleCalculus.IsLevelConfiguration.isOrientationPreserving`
-/

open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open Canon

namespace Standard

/-- On the side `1` the heights are those of the coordinate line with its orientation. -/
theorem preservesOrientation_heightLine :
    PreservesOrientation (heightLine 1).toLinearEquiv.toLinearMap realOrientation
      (euclideanOrientation 1) := by
  suffices h : pushOrientation (heightLine 1).toLinearEquiv realOrientation =
      euclideanOrientation 1 from h ▸ preservesOrientation_push _ _
  have hb : ((Module.Basis.singleton (Fin 1) ℝ).map (heightLine 1).toLinearEquiv) =
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis := by
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    ext j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [heightLine_apply, sideSign]
  rw [pushOrientation, realOrientation, euclideanOrientation, ← Module.Basis.orientation_map,
    ← Module.Basis.orientation_reindex, ← hb]
  congr 1
  ext i j
  simp [Module.Basis.reindex_apply, Module.Basis.map_apply]

end Standard

namespace IsLevelConfiguration

open Standard

variable {T : Trisection.Diagram} {Y : Canon.ClosedOrientedManifold 3}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier} {H : Fin 2 → Set Y.carrier}

/-- The surface of the diagram is compact and connected. -/
theorem compactSpace_and_connectedSpace (h : IsLevelConfiguration T Y c H) :
    CompactSpace T.surface.carrier ∧ ConnectedSpace T.surface.carrier := by
  obtain ⟨S, m, hm, -⟩ := exists_sphereSide T.genus
  obtain ⟨α, -⟩ := exists_sideTransfer (h.isSmoothHandlebody 1) (h.isSideCollar 1)
    (h.closure_side 1) hm m.isSideCollar rfl
  have := m.connectedSpace
  exact ⟨α.symm.toHomeomorph.compactSpace,
    α.symm.surjective.connectedSpace α.symm.continuous⟩

/-- The thickened surface of the side `1` is positive. -/
theorem isOrientationPreserving (h : IsLevelConfiguration T Y c H) :
    IsOrientationPreserving (T.surface.orientation.toOther.prod ManifoldOrientation.real)
      Y.orientation (levelCollar c 1) := by
  have hc := (Manifold.Orientation.preserves_toOther_iff _ _ _).2 h.preserves
  rw [Manifold.Orientation.toOther_prod, Manifold.Orientation.toOther_euclidean] at hc
  have hl : MDifferentiable 𝓘(ℝ) (𝓡 1) (heightLine 1) := fun t =>
    (heightLine 1).toContinuousLinearMap.differentiableAt.mdifferentiableAt
  have hp : IsOrientationPreserving ManifoldOrientation.real (standardOrientation 1)
      (heightLine 1) := fun t => by
    rw [show differential 𝓘(ℝ) (𝓡 1) (heightLine 1) t = (heightLine 1).toContinuousLinearMap from
      mfderiv_eq_fderiv.trans (heightLine 1).fderiv]
    exact preservesOrientation_heightLine
  exact IsOrientationPreserving.comp hc
    (IsOrientationPreserving.prodMap (f := id) (fun x => by
        rw [show differential (𝓡 2) (𝓡 2) id x = ContinuousLinearMap.id ℝ _ from mfderiv_id]
        exact preservesOrientation_id _) hp
      mdifferentiable_id hl)
    (h.isLocalDiffeomorph.mdifferentiable (by simp)) (mdifferentiable_id.prodMap hl)

end IsLevelConfiguration

end HandleCalculus

end
