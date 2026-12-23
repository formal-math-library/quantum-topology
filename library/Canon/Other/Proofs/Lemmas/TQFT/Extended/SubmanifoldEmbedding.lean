import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.SubmanifoldFamily
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SubmanifoldSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# The inclusion of a submanifold is a smooth embedding

In a finite-dimensional space the straightenings of a submanifold show that the inclusion of its
space is an immersion, hence a smooth embedding.

## Main results

* `Canon.SignedSubmanifold.isSmoothEmbedding_incl`.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Canon.SignedSubmanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ε : Type*} [InvolutiveNeg ε] {d : ℕ} (M : SignedSubmanifold ε d V)

/-- The inclusion of the space of a submanifold of a finite-dimensional space is a smooth
embedding. -/
theorem isSmoothEmbedding_incl :
    _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, V) ∞ M.incl := by
  refine ⟨_root_.Manifold.IsImmersionOfComplement.isImmersion
    (F := Fin (finrank ℝ V - d) → ℝ) fun p ↦ ?_,
    M.isEmbedding_incl⟩
  obtain ⟨e, L, hpe, hL, hs, hs', hmem⟩ :=
    (M.coordChart p).exists_straightening ⟨M.incl_mem p, M.incl_mem_source p⟩
  obtain ⟨L', hL'⟩ := Submodule.exists_isCompl L
  have hadd := Submodule.finrank_add_eq_of_isCompl hL'
  let φ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] L :=
    (LinearEquiv.ofFinrankEq _ _ (by simpa using hL.symm)).toContinuousLinearEquiv
  let ψ : (Fin (finrank ℝ V - d) → ℝ) ≃ₗ[ℝ] L' := LinearEquiv.ofFinrankEq _ _ (by simp; omega)
  let A : (EuclideanSpace ℝ (Fin d) × (Fin (finrank ℝ V - d) → ℝ)) ≃L[ℝ] V :=
    ((φ.toLinearEquiv.prodCongr ψ).trans
      (Submodule.prodEquivOfIsCompl L L' hL')).toContinuousLinearEquiv
  have hA : ∀ z, A (z, 0) = (φ z : V) := fun z ↦ by simp [A]
  let r : V →L[ℝ] L := (Submodule.projectionOnto L L' hL').toContinuousLinearMap
  have hr : ∀ z : L, r z = z := fun z ↦ Submodule.projectionOnto_apply_left hL' z
  let dom : OpenPartialHomeomorph M.Space (EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun q ↦ φ.symm (r (e (M.incl q)))
      invFun := fun z ↦ M.pointNear p (e.symm (φ z))
      source := M.incl ⁻¹' e.source
      target := (fun z ↦ (φ z : V)) ⁻¹' e.target
      map_source' := fun q hq ↦ by
        have h : e (M.incl q) = r (e (M.incl q)) :=
          (congrArg Subtype.val (hr ⟨_, (hmem _ hq).1 (M.incl_mem q)⟩)).symm
        show (φ (φ.symm (r (e (M.incl q)))) : V) ∈ e.target
        rw [φ.apply_symm_apply, ← h]
        exact e.map_source hq
      map_target' := fun z hz ↦ by
        have h : e.symm (φ z) ∈ M.carrier :=
          (hmem _ (e.map_target hz)).2 (by rw [e.right_inv hz]; exact (φ z).2)
        show M.incl (M.pointNear p (e.symm (φ z))) ∈ e.source
        rw [M.incl_pointNear p h]
        exact e.map_target hz
      left_inv' := fun q hq ↦ by
        refine M.incl_injective ?_
        have h : (φ (φ.symm (r (e (M.incl q)))) : V) = e (M.incl q) := by
          rw [φ.apply_symm_apply]
          exact congrArg Subtype.val (hr ⟨_, (hmem _ hq).1 (M.incl_mem q)⟩)
        rw [h, e.left_inv hq, M.incl_pointNear p (M.incl_mem q)]
      right_inv' := fun z hz ↦ by
        have h : e.symm (φ z) ∈ M.carrier :=
          (hmem _ (e.map_target hz)).2 (by rw [e.right_inv hz]; exact (φ z).2)
        rw [M.incl_pointNear p h, e.right_inv hz, hr, φ.symm_apply_apply]
      open_source := e.open_source.preimage M.isEmbedding_incl.continuous
      open_target := e.open_target.preimage (by fun_prop)
      continuousOn_toFun := (φ.symm.continuous.comp r.continuous).comp_continuousOn
        (e.continuousOn.comp M.isEmbedding_incl.continuous.continuousOn fun _ h ↦ h)
      continuousOn_invFun := M.isEmbedding_incl.isInducing.continuousOn_iff.2 <|
        (e.symm.continuousOn.comp (f := fun z ↦ (φ z : V)) (by fun_prop) fun _ h ↦ h).congr
          fun z hz ↦ M.incl_pointNear p ((hmem _ (e.map_target hz)).2
            (by rw [e.right_inv hz]; exact (φ z).2)) }
  have hdom : ContMDiffOn (𝓡 d) (𝓡 d) ∞ dom dom.source :=
    ((φ.symm.contDiff.comp r.contDiff).contMDiff.comp_contMDiffOn
      (hs.contMDiffOn.comp M.contMDiff_incl.contMDiffOn fun _ h ↦ h))
  have hdom' : ContMDiffOn (𝓡 d) (𝓡 d) ∞ dom.symm dom.target := fun z hz ↦ by
    refine (M.contMDiffAt_of_incl ?_).contMDiffWithinAt
    have h : ContMDiffAt (𝓡 d) 𝓘(ℝ, V) ∞ (fun z ↦ e.symm (φ z)) z :=
      ((hs'.contDiffAt (e.open_target.mem_nhds hz)).comp z
        (f := fun z ↦ (φ z : V)) (L.subtypeL.contDiff.comp φ.contDiff).contDiffAt).contMDiffAt
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [dom.open_target.mem_nhds hz] with z hz
    exact M.incl_pointNear p ((hmem _ (e.map_target hz)).2
      (by rw [e.right_inv hz]; exact (φ z).2))
  refine _root_.Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    M.isEmbedding_incl.continuous.continuousAt A dom e hpe hpe
    (dom.mem_maximalAtlas_of_contMDiffOn hdom hdom')
    (e.mem_maximalAtlas_of_contMDiffOn hs.contMDiffOn hs'.contMDiffOn) fun z hz ↦ ?_
  replace hz : z ∈ dom.target := by simpa [OpenPartialHomeomorph.extend] using hz
  show e (M.incl (M.pointNear p (e.symm (φ z)))) = A (z, 0)
  rw [M.incl_pointNear p ((hmem _ (e.map_target hz)).2 (by rw [e.right_inv hz]; exact (φ z).2)),
    e.right_inv hz, hA]

end Canon.SignedSubmanifold
