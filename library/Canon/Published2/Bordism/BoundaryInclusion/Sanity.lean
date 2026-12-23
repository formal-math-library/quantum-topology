/-
Tests of the inclusion of the boundary of a bordism.
-/
import Canon.Published2.Bordism.BoundaryInclusion
import Canon.Lemmas.Bordism.EndsBoundary

/-!
# Tests of the inclusion of the boundary

The inclusion of the two ends is an oriented diffeomorphism onto the boundary, the ends of the
cylinder are its bottom and its top, and equivalent bordisms have corresponding inclusions.
-/

namespace Published2.Bordism.BoundaryInclusionSanity

open scoped Manifold ContDiff
open Set BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- **Value.** On the incoming end the inclusion is the incoming collar at height zero. -/
theorem boundaryInclusion_inl (W : BordismB M N) (x : M.carrier) :
    boundaryInclusion W (Sum.inl x) = W.inCollar (Manifold.halfLineMk 0, x) :=
  rfl

/-- **Value.** On the outgoing end the inclusion is the outgoing collar at height zero. -/
theorem boundaryInclusion_inr (W : BordismB M N) (y : N.carrier) :
    boundaryInclusion W (Sum.inr y) = W.outCollar (Manifold.halfLineMk 0, y) :=
  rfl

/-- On the two summands the inclusion is that of the incoming and that of the outgoing end. -/
theorem boundaryInclusion_comp (W : BordismB M N) :
    boundaryInclusion W ∘ Sum.inl = W.inEnd ∧ boundaryInclusion W ∘ Sum.inr = W.outEnd :=
  ⟨rfl, rfl⟩

/-- **Property.** The inclusion is a smooth closed embedding of the disjoint union of the ends,
and its image is the boundary. -/
theorem isClosedEmbedding_boundaryInclusion (W : BordismB M N) :
    Topology.IsClosedEmbedding (boundaryInclusion W) ∧
      ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ (boundaryInclusion W) ∧
      range (boundaryInclusion W) = (𝓡∂ (m + 1)).boundary W.carrier :=
  ⟨W.isClosedEmbedding_sumElim_ends, W.contMDiff_sumElim_ends, W.range_sumElim_ends⟩

/-- **Property.** The incoming end with the opposite orientation and the outgoing end with its own
form the oriented boundary, outward normal first. -/
theorem isBoundary_boundaryInclusion [NeZero m] (W : BordismB M N) :
    ((-M.orientation).sum N.orientation).IsBoundary (boundaryInclusion W) W.orientation :=
  W.isBoundary_sumElim_ends

/-- **Example.** In the cylinder `[0, 1] × M` the incoming end is the bottom `{0} × M` and the
outgoing end is the top `{1} × M`. -/
theorem boundaryInclusion_cylinder (M : ClosedOrientedManifold m) (x : M.carrier) :
    cylinderDiffeomorph M (boundaryInclusion (cylinder M) (Sum.inl x)) = (0, x) ∧
      cylinderDiffeomorph M (boundaryInclusion (cylinder M) (Sum.inr x)) = (1, x) := by
  have h0 := congrArg Prod.swap (cylinderDiffeomorphSwap_inEnd M x)
  have h1 := congrArg Prod.swap (cylinderDiffeomorphSwap_outEnd M x)
  exact ⟨h0, h1⟩

/-- **Non-example.** The middle of a cylinder is no boundary point. -/
theorem middle_notMem_range_boundaryInclusion (M : ClosedOrientedManifold m) (x : M.carrier) :
    (cylinderDiffeomorph M).symm (⟨1 / 2, by norm_num, by norm_num⟩, x) ∉
      range (boundaryInclusion (cylinder M)) := by
  rintro ⟨y | y, h⟩
  · have h' := congrArg (fun p => ((cylinderDiffeomorph M p).1 : ℝ)) h
    simp only [(boundaryInclusion_cylinder M y).1, Diffeomorph.apply_symm_apply] at h'
    norm_num at h'
  · have h' := congrArg (fun p => ((cylinderDiffeomorph M p).1 : ℝ)) h
    simp only [(boundaryInclusion_cylinder M y).2, Diffeomorph.apply_symm_apply] at h'
    norm_num at h'

/-- **Property.** Equivalent bordisms are diffeomorphic by a map that commutes with the inclusions
of the ends. -/
theorem exists_comp_boundaryInclusion_eq {W W' : BordismB M N} (h : W.Equiv W') :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier,
      W.orientation.Preserves W'.orientation ψ ∧
        ∀ p, ψ (boundaryInclusion W p) = boundaryInclusion W' p := by
  obtain ⟨ψ, hψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  refine ⟨ψ, hψ, ?_⟩
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  rintro (x | y)
  · exact hin (Manifold.halfLineMk 0, x) (h0.trans_lt hε)
  · exact hout (Manifold.halfLineMk 0, y) (h0.trans_lt hδ)

end Published2.Bordism.BoundaryInclusionSanity
