import Canon.CobordismGeneral.Generation.Proofs.Classes.Disjoint
import Canon.TangleGeneral.Higher.Proofs.Classes.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order

/-!
# Allowed data read in every chart

Some linear change of the parameters makes the velocities of a chart orthonormal for a given inner
product.  So data allowed in all orthonormal frames at a point with critical height are read in
every chart there, up to such a change.

## Main results

* `TangleGeneral.Higher.exists_orthonormal_precomp`: orthonormal velocities.
* `TangleGeneral.Higher.exists_data_of_chart`: allowed data read in a chart.
-/

open Set Filter Canon.Bordism HigherBord CobordismGeneral
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

/-- Two derivatives are among infinitely many. -/
private theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

variable {k n : ℕ}

open scoped MatrixOrder Matrix in
/-- **Orthonormal velocities**: a linear change of the parameters makes an injective linear map
send the unit vectors to vectors orthonormal for a given inner product. -/
theorem exists_orthonormal_precomp {d m : ℕ} (g : InnerProduct d)
    {A : (Fin m → ℝ) →ₗ[ℝ] Fin d → ℝ} (hA : Function.Injective A) :
    ∃ B : (Fin m → ℝ) ≃ₗ[ℝ] Fin m → ℝ, ∀ i j,
      weightedDot g (A (B (Pi.single i 1))) (A (B (Pi.single j 1))) =
        if i = j then 1 else 0 := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 g.2.posSemidef.nonneg
  have hdot : ∀ u v, weightedDot g u v = R *ᵥ u ⬝ᵥ R *ᵥ v := fun u v ↦ by
    rw [weightedDot, hR, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  let D : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp (Matrix.mulVecLin R)
  have hD : Function.Injective D := (injective_iff_map_eq_zero D).2 fun u hu ↦ by
    have h0 : R *ᵥ u = 0 := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.map_eq_zero_iff.1 hu
    by_contra hne
    have h := g.2.dotProduct_mulVec_pos hne
    rw [star_trivial, show u ⬝ᵥ g.1 *ᵥ u = R *ᵥ u ⬝ᵥ R *ᵥ u from hdot u u, h0,
      zero_dotProduct] at h
    exact h.false
  let Φ := D.comp A
  have hΦ : Function.Injective Φ := hD.comp hA
  let e := LinearEquiv.ofInjective Φ hΦ
  have hfin : Module.finrank ℝ (LinearMap.range Φ) = m := by
    rw [← e.finrank_eq, Module.finrank_fin_fun]
  let b := (stdOrthonormalBasis ℝ (LinearMap.range Φ)).reindex (finCongr hfin)
  let B := (Pi.basisFun ℝ (Fin m)).equiv (b.toBasis.map e.symm) (Equiv.refl _)
  have hB : ∀ i, Φ (B (Pi.single i 1)) = b i := fun i ↦ by
    rw [← Pi.basisFun_apply, Module.Basis.equiv_apply]
    exact congrArg Subtype.val (e.apply_symm_apply (b i))
  refine ⟨B, fun i j ↦ ?_⟩
  rw [← orthonormal_iff_ite.1 b.orthonormal i j, Submodule.coe_inner, ← hB, ← hB,
    PiLp.inner_apply]
  rw [hdot]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

/-- **Allowed data are read in every chart**, after a linear change of its parameters. -/
theorem exists_data_of_chart {Q : CriticalData (n + 1) → Prop}
    {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {w : Mark k n}
    {c : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    (hd : HasFrameData Q U ((0 : ℕ → ℝ), c 0) w) (hc : ContDiffAt ℝ ∞ c 0)
    (hci : Function.Injective (fderiv ℝ c 0)) (hmem : ∀ᶠ ξ in 𝓝 0, ((0 : ℕ → ℝ), c ξ) ∈ U)
    (hcrit : fderiv ℝ (fun ξ ↦ c ξ (Fin.natAdd k (Fin.last n))) 0 = 0) :
    ∃ (B : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] Fin (n + 1) → ℝ) (J : CriticalData (n + 1)),
      J.IsRegular ∧ Q J ∧ ∀ u z, J.hessian u z =
        fderiv ℝ (fderiv ℝ fun ξ ↦ c ξ (Fin.natAdd k (Fin.last n))) 0 (B u) (B z) := by
  obtain ⟨B, hB⟩ := exists_orthonormal_precomp w.2.1 (A := (fderiv ℝ c 0).toLinearMap) hci
  let P := prependTimesEquiv k (n + 1)
  let ι : (Fin (k + (n + 1)) → ℝ) →L[ℝ] Canon.Bordism.Ambient (n + 1) :=
    P.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (ℕ → ℝ) _)
  let B' : (Fin (n + 1) → ℝ) ≃L[ℝ] Fin (n + 1) → ℝ := B.toContinuousLinearEquiv
  let f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1) :=
    fun i ↦ ι (fderiv ℝ c 0 (B (Pi.single i 1)))
  have hcoord : ∀ i, coordVector (k := k) (f i) = fderiv ℝ c 0 (B (Pi.single i 1)) := fun i ↦ by
    simp [f, ι, P, coordVector]
  have hf : IsOrthoFrame w.2.1 f :=
    ⟨fun i j hj ↦ by simp [f, ι, P, prependTimesEquiv_fst, not_lt.2 hj],
      fun i j ↦ by simp only [hcoord]; exact hB i j⟩
  have hBc : ContDiffAt ℝ ∞ c (B' 0) := by simpa using hc
  have hγ : ContDiffAt ℝ ∞ (fun ξ ↦ c (B' ξ)) 0 := hBc.comp 0 B'.contDiff.contDiffAt
  have hγd : fderiv ℝ (fun ξ ↦ c (B' ξ)) 0 = (fderiv ℝ c 0).comp B'.toContinuousLinearMap := by
    have h := (hBc.differentiableAt (by simp)).hasFDerivAt.comp (0 : Fin (n + 1) → ℝ)
      B'.hasFDerivAt
    rw [map_zero] at h
    exact h.fderiv
  have hcomb : ∀ u : Fin (n + 1) → ℝ, ι (fderiv ℝ c 0 (B' u)) = ∑ i, u i • f i := fun u ↦ by
    conv_lhs => rw [pi_eq_sum_univ' u]
    simp [f, B', map_sum, map_smul]
  let S : ℕ → ((Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ) := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ))).comp ι
  let T : (Fin (k + (n + 1)) → ℝ) →L[ℝ] Fin (n + 1) → ℝ :=
    (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ)).comp ι
  have hγ' := (hγ.differentiableAt (by simp)).hasFDerivAt
  have hchart : IsFrameChart (P '' U) (P ((0 : ℕ → ℝ), c 0)) f fun ξ ↦ ι (c (B' ξ)) := by
    refine ⟨by simp [ι], ?_, fun j ↦ (S j).contDiff.contDiffAt.comp 0 hγ,
      T.contDiff.contDiffAt.comp 0 hγ, fun j u ↦ ?_, fun u ↦ ?_⟩
    · filter_upwards [(B'.continuous.tendsto' 0 0 (map_zero B')).eventually hmem] with ξ hξ
      exact ⟨_, hξ, rfl⟩
    · refine (DFunLike.congr_fun ((S j).hasFDerivAt.comp 0 hγ').fderiv u).trans ?_
      simp [S, hγd, hcomb]
    · refine (DFunLike.congr_fun (T.hasFDerivAt.comp 0 hγ').fderiv u).trans ?_
      simp [T, hγd, hcomb]
  set h : (Fin (n + 1) → ℝ) → ℝ := fun ξ ↦ c ξ (Fin.natAdd k (Fin.last n))
  have hlast : (fun ξ ↦ (ι (c (B' ξ))).2 (Fin.last n)) = h ∘ B' := funext fun ξ ↦ by
    simp [h, ι, P, prependTimesEquiv]
  have hfd : ∀ ξ, fderiv ℝ (fun η ↦ (ι (c (B' η))).2 (Fin.last n)) ξ =
      (fderiv ℝ h (B' ξ)).comp B'.toContinuousLinearMap := fun ξ ↦ by
    rw [hlast]
    exact B'.comp_right_fderiv
  refine ⟨B, criticalData (fun ξ ↦ ι (c (B' ξ))) (readLabels w f),
    Generation.isRegular_criticalData hchart.contDiffAt_snd _,
    hd f hf _ hchart (by rw [hfd, map_zero, hcrit, ContinuousLinearMap.zero_comp]), fun u z ↦ ?_⟩
  show fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (ι (c (B' η))).2 (Fin.last n)) ξ z) 0 u = _
  simp only [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hh : ContDiffAt ℝ ∞ h (B' 0) := (map_zero B').symm ▸ contDiffAt_pi.1 hc _
  have h1 := ((ContinuousLinearMap.apply ℝ ℝ (B' z)).hasFDerivAt.comp (0 : Fin (n + 1) → ℝ)
    (((hh.fderiv_right (m := 1) two_le_infty).differentiableAt (by norm_num)).hasFDerivAt.comp
      (0 : Fin (n + 1) → ℝ) B'.hasFDerivAt))
  rw [map_zero] at h1
  exact DFunLike.congr_fun h1.fderiv u

end TangleGeneral.Higher
