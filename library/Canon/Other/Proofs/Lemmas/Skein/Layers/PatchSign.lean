import Canon.Other.Proofs.Lemmas.Skein.Layers.VerticalCube
import Canon.Other.Proofs.Manifold.ProductOrientation

/-!
# The side of a cube over a positive patch

A positive embedding of space that is, on the model cube, the cube over a patch with its second
axis possibly reversed does not reverse it when the patch preserves orientations.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The differential at the middle of a cube over a patch with a scaled second axis. -/
lemma differential_patchCube {ψ : EuclideanSpace ℝ (Fin 2) → F} {h δ μ σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → F × openUnitInterval}
    (hψ : MDifferentiableAt (𝓡 2) I ψ 0) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hval : ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| ≤ 1) →
      φ p = patchCube ψ h δ μ !₂[p 0, σ * p 1, p 2]) (v : EuclideanSpace ℝ (Fin 3)) :
    differential (𝓡 3) (I.prod 𝓘(ℝ)) φ 0 v =
      ((differential (𝓡 2) I ψ 0 !₂[δ * v 0, δ * σ * v 1], μ * v 2) : E × ℝ) := by
  let ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![δ • EuclideanSpace.proj 0, (δ * σ) • EuclideanSpace.proj 1])
  have hℓ : ∀ q : EuclideanSpace ℝ (Fin 3), ℓ q = !₂[δ * q 0, δ * σ * q 1] := fun q => by
    ext i; fin_cases i <;> simp [ℓ]
  have hz : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => h + μ * q 2)
      (μ • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul μ).const_add h
  have hev : φ =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] fun q => ((ψ ∘ ℓ) q,
      (heightPoint ∘ fun q : EuclideanSpace ℝ (Fin 3) => h + μ * q 2) q) := by
    have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) | ∀ i, |q i| < 1} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds (show (0 : EuclideanSpace ℝ (Fin 3)) ∈ _ from
      fun i => by simp)] with q hq
    rw [hval q fun i => (hq i).le]
    simp [patchCube, hℓ, mul_assoc]
  have hh0 : h + μ * (0 : EuclideanSpace ℝ (Fin 3)) 2 ∈ Ioo (0 : ℝ) 1 := by simpa using hh
  have hψ0 : MDifferentiableAt (𝓡 2) I ψ (ℓ 0) := by rwa [map_zero]
  have hhp := (contMDiffAt_heightPoint hh0).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ)
      (heightPoint ∘ fun q : EuclideanSpace ℝ (Fin 3) => h + μ * q 2) 0 :=
    MDifferentiableAt.comp (f := fun q : EuclideanSpace ℝ (Fin 3) => h + μ * q 2)
      (0 : EuclideanSpace ℝ (Fin 3)) hhp hz.differentiableAt.mdifferentiableAt
  rw [differential, hev.mfderiv_eq,
    mfderiv_prodMk (hψ0.comp _ ℓ.differentiableAt.mdifferentiableAt)
      hc,
    mfderiv_comp _ hψ0 ℓ.differentiableAt.mdifferentiableAt,
    mfderiv_comp (f := fun q : EuclideanSpace ℝ (Fin 3) => h + μ * q 2)
      (0 : EuclideanSpace ℝ (Fin 3))
      hhp hz.differentiableAt.mdifferentiableAt,
    mfderiv_heightPoint hh0, mfderiv_eq_fderiv, mfderiv_eq_fderiv, ℓ.fderiv, hz.fderiv]
  refine Prod.ext ?_ rfl
  show mfderiv (𝓡 2) I ψ (ℓ 0) (ℓ v) = _
  rw [map_zero, hℓ]
  rfl

/-- Over a patch that preserves orientations the second axis is not reversed. -/
theorem sign_eq_one_of_patchCube {ψ : EuclideanSpace ℝ (Fin 2) → F} {h δ μ σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → F × openUnitInterval}
    (hψ : PreservesOrientationAt (standardOrientation 2) o ψ 0)
    (hd : MDifferentiableAt (𝓡 2) I ψ 0) (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hφ : IsPositiveEmbedding (thickeningOrientation o) φ)
    (hval : ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| ≤ 1) →
      φ p = patchCube ψ h δ μ !₂[p 0, σ * p 1, p 2]) :
    σ = 1 := by
  refine hσ.resolve_right fun hneg => ?_
  obtain ⟨-, -, h3, hpos⟩ := hφ
  obtain ⟨h2, hiff⟩ := hψ
  have he2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have he1 : finrank ℝ E = 2 := h2.trans he2
  -- the first two vectors of the frame, in the plane
  let w : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[δ, 0], !₂[0, δ * σ]] ∘ Fin.cast he2
  let u : Fin (finrank ℝ ℝ) → ℝ := fun _ => μ
  have hframe : (fun i => differential (𝓡 3) (I.prod 𝓘(ℝ)) φ 0
      (EuclideanSpace.single (Fin.cast h3 i) (1 : ℝ))) =
      prodFrame (frameMap (differential (𝓡 2) I ψ 0).toLinearMap h2 w) u := by
    funext i
    obtain ⟨s, rfl⟩ := (prodFrameEquiv E ℝ).surjective i
    rw [differential_patchCube hd hh hval, prodFrame, Function.comp_apply,
      Equiv.symm_apply_apply]
    rcases s with j | j
    · obtain ⟨k, rfl⟩ : ∃ k : Fin 2, j = Fin.cast he1.symm k := ⟨Fin.cast he1 j, rfl⟩
      have hk : Fin.cast h3 (prodFrameEquiv E ℝ (Sum.inl (Fin.cast he1.symm k))) =
          Fin.castLE (by omega) k := Fin.ext (by simp [prodFrameEquiv])
      rw [hk]
      refine Prod.ext ?_ (by fin_cases k <;> simp)
      show differential (𝓡 2) I ψ 0 _ = differential (𝓡 2) I ψ 0 _
      refine congrArg _ ?_
      fin_cases k <;> ext i <;> fin_cases i <;> simp [w]
    · have hk : Fin.cast h3 (prodFrameEquiv E ℝ (Sum.inr j)) = 2 := by
        have := j.isLt
        simp only [finrank_self] at this
        exact Fin.ext (by simp [prodFrameEquiv]; omega)
      rw [hk]
      refine Prod.ext ?_ (by simp [u])
      show differential (𝓡 2) I ψ 0 _ = 0
      exact (congrArg _ (by ext i; fin_cases i <;> simp)).trans (map_zero _)
  have h0 := hpos 0
  rw [hframe] at h0
  have hu : IsPositiveFrame ((heightOrientation).orient (φ 0).2) u := by
    have e : heightOrientation.orient (φ 0).2 = realOrientation :=
      ManifoldOrientation.restrict_ofVectorSpace_orient realOrientation openUnitInterval _
    rw [e, realOrientation, Basis.isPositiveFrame_orientation, Basis.det_apply]
    rw [Matrix.det_eq_elem_of_card_eq_one (by simp) ((finCongr (finrank_self ℝ).symm) 0)]
    simpa [u, Basis.toMatrix_apply] using hμ
  rcases (isPositiveFrame_prodOrientation_iff _ _ _ _).1 h0 with ⟨hv, -⟩ | ⟨-, hu'⟩
  swap
  · exact hu.not_neg hu'
  have hφ0 : (φ 0).1 = ψ 0 := by
    rw [hval 0 fun i => by simp, patchCube]
    exact congrArg ψ (by ext i; fin_cases i <;> simp)
  rw [hφ0] at hv
  have hw : IsPositiveFrame (euclideanOrientation 2) w := (hiff w).2 hv
  rw [euclideanOrientation, Basis.isPositiveFrame_orientation, Basis.det_reindex] at hw
  have hdet : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![!₂[δ, 0], !₂[0, δ * σ]] =
      δ * (δ * σ) := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply]
  have hw' : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![!₂[δ, 0], !₂[0, δ * σ]] := by
    convert hw using 2
    funext i
    simp [w]
  rw [hdet, hneg] at hw'
  nlinarith [mul_self_nonneg δ]

end Canon.Skein
