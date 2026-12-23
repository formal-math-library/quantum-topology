import Canon.Other.Proofs.Lemmas.Skein.Heights
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Skein.Thickening

/-!
# Cubes standing over a patch of a surface

A patch of the surface times an interval of heights gives positive embeddings of space that agree
on the model cube with the patch and an affine height, the second axis reversed if need be, so
that the vertical vector goes to a vertical vector.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The height `x`, read as the middle one outside the open unit interval. -/
def heightPoint (x : ℝ) : openUnitInterval :=
  if hx : x ∈ Ioo (0 : ℝ) 1 then ⟨x, hx⟩ else ⟨1 / 2, by norm_num⟩

lemma val_heightPoint {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : (heightPoint x : ℝ) = x := by
  simp [heightPoint, hx]

lemma contMDiffAt_heightPoint {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ heightPoint x := by
  refine (ContMDiffWithinAt.subtypeVal_comp_iff _ heightPoint Set.univ x).1 ?_
  exact contMDiffAt_id.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => val_heightPoint hy)

lemma mfderiv_heightPoint {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) heightPoint x = ContinuousLinearMap.id ℝ ℝ := by
  have h := mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
    (x := heightPoint x)) ((contMDiffAt_heightPoint hx).mdifferentiableAt (by simp))
  rw [mfderiv_opens_val] at h
  refine (ContinuousLinearMap.id_comp _).symm.trans (h.symm.trans ?_)
  exact (Filter.EventuallyEq.mfderiv_eq (f := id)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => val_heightPoint hy)).trans mfderiv_id

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The point over `ψ (δ • (p 0, p 1))` at the height `h + μ * p 2`. -/
def patchCube (ψ : EuclideanSpace ℝ (Fin 2) → F) (h δ μ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    F × openUnitInterval :=
  (ψ !₂[δ * p 0, δ * p 1], heightPoint (h + μ * p 2))

/-- The half turn about the first axis. -/
def flipAxis : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p 0, -p 1, -p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      invFun := fun p => !₂[p 0, -p 1, -p 2]
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext i; fin_cases i <;> simp }

lemma flipAxis_apply (p : EuclideanSpace ℝ (Fin 3)) : flipAxis p = !₂[p 0, -p 1, -p 2] := rfl

lemma isPositiveEmbedding_flipAxis :
    IsPositiveEmbedding (standardOrientation 3) flipAxis := by
  have hdet : 0 < Matrix.det (Matrix.of fun i j => flipAxis (EuclideanSpace.single j 1) i) := by
    simp [Matrix.det_fin_three, flipAxis_apply]
  refine ⟨flipAxis.toHomeomorph.isOpenEmbedding, flipAxis.contDiff.contMDiff,
    finrank_euclideanSpace_fin, fun p => ?_⟩
  have := Closure.isPositiveFrame_affine 0 flipAxis hdet finrank_euclideanSpace_fin p
  simpa using this

/-- Small cubes over a patch are the model cubes of positive embeddings with vertical third axis,
up to reversing the second axis. -/
theorem exists_isPositiveEmbedding_patchCube (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    {ψ : EuclideanSpace ℝ (Fin 2) → F} {ρ h δ μ : ℝ}
    (hψ : ContMDiffOn (𝓡 2) I ∞ ψ {p | ∀ i, |p i| < ρ}) (hinj : InjOn ψ {p | ∀ i, |p i| < ρ})
    (himm : ∀ p : EuclideanSpace ℝ (Fin 2), (∀ i, |p i| < ρ) →
      Injective (mfderiv (𝓡 2) I ψ p))
    (hδ : 0 < δ) (hμ : 0 < μ) (hδρ : 3 * δ ≤ ρ) (hμ0 : 3 * μ ≤ h) (hμ1 : 3 * μ ≤ 1 - h) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → F × openUnitInterval) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      IsPositiveEmbedding (thickeningOrientation o) φ ∧
      (∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| ≤ 1) →
        φ p = patchCube ψ h δ μ !₂[p 0, σ * p 1, p 2]) ∧
      ∀ p ∈ modelBox, mfderiv (𝓡 3) (I.prod 𝓘(ℝ)) φ p vertical = ((0, μ) : E × ℝ) := by
  let G := patchCube ψ h δ μ
  set U : Set (EuclideanSpace ℝ (Fin 3)) := {q | ∀ i, |q i| < 3}
  have hU : ∀ q ∈ U, (∀ i, |(!₂[δ * q 0, δ * q 1] : EuclideanSpace ℝ (Fin 2)) i| < ρ) ∧
      h + μ * q 2 ∈ Ioo (0 : ℝ) 1 := fun q hq => by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · show |δ * q 0| < ρ
        rw [abs_mul, abs_of_pos hδ]; nlinarith [hq 0]
      · show |δ * q 1| < ρ
        rw [abs_mul, abs_of_pos hδ]; nlinarith [hq 1]
    · have := abs_lt.1 (hq 2)
      constructor <;> nlinarith
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | ∀ i, |p i| < ρ} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hl : ContMDiff (𝓡 3) (𝓡 2) ∞
      fun q : EuclideanSpace ℝ (Fin 3) =>
        (!₂[δ * q 0, δ * q 1] : EuclideanSpace ℝ (Fin 2)) :=
    (contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop).contMDiff
  have hz : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun q : EuclideanSpace ℝ (Fin 3) => h + μ * q 2 :=
    (show ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => h + μ * q 2 by fun_prop).contMDiff
  have hψat : ∀ q ∈ U, ContMDiffAt (𝓡 2) I ∞ ψ !₂[δ * q 0, δ * q 1] := fun q hq =>
    hψ.contMDiffAt (hopen.mem_nhds (hU q hq).1)
  have hGat : ∀ q ∈ U, ContMDiffAt (𝓡 3) (I.prod 𝓘(ℝ)) ∞ G q := fun q hq =>
    ((hψat q hq).comp q hl.contMDiffAt).prodMk
      ((contMDiffAt_heightPoint (hU q hq).2).comp q hz.contMDiffAt)
  have hG' : ∀ q ∈ U, ∀ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) (I.prod 𝓘(ℝ)) G q v =
      ((mfderiv (𝓡 2) I ψ !₂[δ * q 0, δ * q 1] !₂[δ * v 0, δ * v 1], μ * v 2) : E × ℝ) :=
    fun q hq v => by
    have hl' : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) =>
        (!₂[δ * q 0, δ * q 1] : EuclideanSpace ℝ (Fin 2)))
        (δ • (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1])) q := by
      refine HasFDerivAt.congr_of_eventuallyEq (ContinuousLinearMap.hasFDerivAt _) ?_
      exact .of_forall fun p => by ext i; fin_cases i <;> simp
    have hz' : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => h + μ * q 2)
        (μ • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) q :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul μ).const_add h
    show mfderiv (𝓡 3) (I.prod 𝓘(ℝ))
      (fun q => ((ψ ∘ fun q : EuclideanSpace ℝ (Fin 3) => (!₂[δ * q 0, δ * q 1] :
        EuclideanSpace ℝ (Fin 2))) q,
          (heightPoint ∘ fun q : EuclideanSpace ℝ (Fin 3) => h + μ * q 2) q)) q v = _
    rw [mfderiv_prodMk (((hψat q hq).comp q hl.contMDiffAt).mdifferentiableAt (by simp))
      (((contMDiffAt_heightPoint (hU q hq).2).comp q hz.contMDiffAt).mdifferentiableAt (by simp)),
      mfderiv_comp q ((hψat q hq).mdifferentiableAt (by simp))
        (hl.mdifferentiableAt (by simp)),
      mfderiv_comp q ((contMDiffAt_heightPoint (hU q hq).2).mdifferentiableAt (by simp))
        (hz.mdifferentiableAt (by simp)),
      mfderiv_heightPoint (hU q hq).2, mfderiv_eq_fderiv, mfderiv_eq_fderiv, hl'.fderiv,
      hz'.fderiv]
    refine Prod.ext ?_ rfl
    show mfderiv (𝓡 2) I ψ _ _ = mfderiv (𝓡 2) I ψ _ _
    refine congrArg _ ?_
    show ((δ • (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1]))
        (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2)) = !₂[δ * v 0, δ * v 1]
    ext i; fin_cases i <;> simp
  have hGinj : InjOn G U := fun a ha b hb hab => by
    have h1 := hinj (hU a ha).1 (hU b hb).1 (congrArg Prod.fst hab)
    have h2 := congrArg (fun z : F × openUnitInterval => (z.2 : ℝ)) hab
    simp only [G, patchCube, val_heightPoint (hU a ha).2, val_heightPoint (hU b hb).2] at h2
    ext i
    fin_cases i
    exacts [by simpa [hδ.ne'] using congrArg (· 0) h1, by simpa [hδ.ne'] using congrArg (· 1) h1,
      mul_left_cancel₀ hμ.ne' (add_left_cancel h2)]
  have hGbij : ∀ q ∈ U, Bijective (mfderiv (𝓡 3) (I.prod 𝓘(ℝ)) G q) := fun q hq => by
    have hinj' : Injective (mfderiv (𝓡 3) (I.prod 𝓘(ℝ)) G q) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      let w : EuclideanSpace ℝ (Fin 3) := v
      have e := (hG' q hq w).symm.trans hv
      have h1 : (!₂[δ * w 0, δ * w 1] : EuclideanSpace ℝ (Fin 2)) = 0 :=
        himm _ (hU q hq).1 ((congrArg Prod.fst e).trans (map_zero _).symm)
      show w = 0
      ext i
      fin_cases i
      exacts [by simpa [hδ.ne'] using congrArg (· 0) h1, by simpa [hδ.ne'] using congrArg (· 1) h1,
        (mul_eq_zero.1 (congrArg Prod.snd e)).resolve_left hμ.ne']
    exact ⟨hinj', LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv (𝓡 3) (I.prod 𝓘(ℝ)) G q).toLinearMap)
      (show finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ (E × ℝ) by simp [hE]) |>.1 hinj'⟩
  obtain ⟨ν, hν, hpos⟩ := exists_sign_isPositiveEmbedding (thickeningOrientation o) three_pos
    (F := G) (fun q hq => (hGat q hq).contMDiffWithinAt) hGinj hGbij
  have hφ := hpos 1 1 one_pos one_pos (by norm_num) (by norm_num)
  have hbox : ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| ≤ 1) →
      boxMap 1 (ν * 1) p = !₂[p 0, p 1, ν * p 2] := fun p hp => by
    simp [boxMap, Torus.squash_eq_self (hp _)]
  -- the vertical vector, along a vertical line
  have hvert : ∀ (φ : EuclideanSpace ℝ (Fin 3) → F × openUnitInterval) (σ : ℝ),
      ContMDiff (𝓡 3) (I.prod 𝓘(ℝ)) ∞ φ → (∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| ≤ 1) →
        φ p = patchCube ψ h δ μ !₂[p 0, σ * p 1, p 2]) → ∀ p ∈ modelBox,
      mfderiv (𝓡 3) (I.prod 𝓘(ℝ)) φ p vertical = ((0, μ) : E × ℝ) := by
    intro φ σ hsm hval p hp
    have hline : HasDerivAt (fun s : ℝ => p + s • vertical) vertical 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add p
    have hl1 : mfderiv 𝓘(ℝ) (𝓡 3) (fun s : ℝ => p + s • vertical) 0 (1 : ℝ) = vertical := by
      rw [mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun s : ℝ => p + s • vertical)
        (x := (0 : ℝ))).trans hline.deriv
    have hc := (mfderiv_comp_apply (g := φ) (f := fun s : ℝ => p + s • vertical) (0 : ℝ)
      (hsm.mdifferentiableAt (by simp)) hline.differentiableAt.mdifferentiableAt (1 : ℝ)).trans
      (congrArg _ hl1)
    have e0 : p + (0 : ℝ) • vertical = p := by simp
    conv_lhs => rw [← e0]
    refine hc.symm.trans ?_
    set x := ψ !₂[δ * p 0, δ * (σ * p 1)]
    have hin : h + μ * p 2 ∈ Ioo (0 : ℝ) 1 := by
      have := abs_lt.1 (hp 2); constructor <;> nlinarith
    have hev : φ ∘ (fun s : ℝ => p + s • vertical) =ᶠ[𝓝 0]
        fun s => (x, (heightPoint ∘ fun s => h + μ * (p 2 + s)) s) := by
      filter_upwards [(show ContinuousAt (fun s : ℝ => |p 2 + s|) 0 by fun_prop).eventually_lt_const
        (show |p 2 + 0| < 1 by simpa using hp 2)] with s hs
      show φ _ = _
      rw [hval _ fun i => by
        fin_cases i <;> simp [vertical, (hp _).le, hs.le]]
      simp [patchCube, vertical, x]
    have hd : HasDerivAt (fun s : ℝ => h + μ * (p 2 + s)) μ 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (p 2)).const_mul μ).const_add h
    have hh : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (heightPoint ∘ fun s => h + μ * (p 2 + s)) 0 :=
      ((contMDiffAt_heightPoint (by simpa using hin)).mdifferentiableAt (by simp)).comp 0
        hd.differentiableAt.mdifferentiableAt
    rw [hev.mfderiv_eq, mfderiv_prodMk mdifferentiableAt_const hh, mfderiv_const,
      mfderiv_comp (0 : ℝ) ((contMDiffAt_heightPoint (by simpa using hin)).mdifferentiableAt
        (by simp)) hd.differentiableAt.mdifferentiableAt,
      mfderiv_heightPoint (by simpa using hin), mfderiv_eq_fderiv]
    exact Prod.ext rfl (fderiv_apply_one_eq_deriv.trans hd.deriv)
  rcases hν with rfl | rfl
  · have hval : ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| ≤ 1) →
        (G ∘ boxMap 1 (1 * 1)) p = patchCube ψ h δ μ !₂[p 0, 1 * p 1, p 2] := fun p hp => by
      rw [comp_apply, hbox p hp]
      simp [G]
    exact ⟨_, 1, .inl rfl, hφ, hval, hvert _ 1 hφ.2.1 hval⟩
  · have hφ' : IsPositiveEmbedding (thickeningOrientation o) ((G ∘ boxMap 1 (-1 * 1)) ∘ flipAxis) :=
      isPositiveEmbedding_flipAxis.comp hφ.2.1 hφ.1.injective hφ.isOrientationPreserving
    have hval : ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| ≤ 1) →
        ((G ∘ boxMap 1 (-1 * 1)) ∘ flipAxis) p = patchCube ψ h δ μ !₂[p 0, -1 * p 1, p 2] :=
      fun p hp => by
        simp only [comp_apply, flipAxis_apply]
        rw [hbox _ fun i => by fin_cases i <;> simp [hp]]
        simp [G, patchCube]
    exact ⟨_, -1, .inr rfl, hφ', hval, hvert _ (-1) hφ'.2.1 hval⟩

end Canon.Skein
