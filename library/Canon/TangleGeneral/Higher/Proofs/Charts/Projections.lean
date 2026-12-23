import Canon.TangleGeneral.Higher.Proofs.Charts.Basic
import Canon.TangleGeneral.Higher.Proofs.Members.Frame
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Local inverses of smoothly moving projections of a family

Let a linear projection move smoothly with the parameter and be injective on the vertical tangent
space at a point of a family of the dimension of its values.  Near the point the values of the
projection and the parameters are then smooth coordinates of the family, and the projection stays
injective on the tangent spaces.

## Main results

* `TangleGeneral.Higher.contDiff_toSimplex`: the projection to the extended simplex is smooth.
* `TangleGeneral.Higher.exists_projectionInverse`: the local inverse.
-/

open Set Filter Metric HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

/-- The projection of a parameter to the extended simplex is smooth. -/
theorem contDiff_toSimplex {l : ℕ} : ContDiff ℝ ∞ fun σ : Fin (l + 1) → ℝ ↦ (toSimplex σ).1 :=
  contDiff_id.add ((ContinuousLinearMap.single ℝ (fun _ : Fin (l + 1) ↦ ℝ) 0).contDiff.comp
    (contDiff_const.sub (ContDiff.sum fun i _ ↦ contDiff_apply ℝ ℝ i)))

/-- A smooth function on the extended simplex, at the projected parameters, is smooth. -/
theorem contDiff_toSimplex_of_isSmooth {l : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ExtSimplex l → F} (hf : ExtSimplex.IsSmooth f) :
    ContDiff ℝ ∞ fun σ ↦ f (toSimplex σ) := by
  obtain ⟨G, hG, hGf⟩ := hf
  simpa only [Function.comp_def, hGf] using hG.comp contDiff_toSimplex

variable {r n d l : ℕ} {K : Fin d → ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G]

/-- **Values of a moving projection and parameters are coordinates** near a point at which it is
injective on the tangent space. -/
theorem exists_projectionInverse (σ : PBordSimplex r n d K l)
    {q : (Fin (l + 1) → ℝ) → (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] G} (hq : ContDiff ℝ ∞ q)
    (hG : Module.finrank ℝ G = n) {x : Total r d l} (hx : x ∈ σ.M)
    (ht : ∀ v ∈ verticalSpace σ.M x, q x.2.2.1 v = 0 → v = 0) :
    ∃ ψ : G × (Fin (l + 1) → ℝ) → (Fin r → ℝ) × (Fin d → ℝ),
      ContDiffAt ℝ ∞ ψ (q x.2.2.1 (x.1, x.2.1), x.2.2.1) ∧
      ψ (q x.2.2.1 (x.1, x.2.1), x.2.2.1) = (x.1, x.2.1) ∧
      (∀ᶠ b in 𝓝 (q x.2.2.1 (x.1, x.2.1), x.2.2.1),
        ((ψ b).1, (ψ b).2, toSimplex b.2) ∈ σ.M ∧ q (toSimplex b.2).1 (ψ b) = b.1) ∧
      ∀ᶠ y : Total r d l in 𝓝 x, y ∈ σ.M →
        ψ (q y.2.2.1 (y.1, y.2.1), y.2.2.1) = (y.1, y.2.1) ∧
          ∀ v ∈ verticalSpace σ.M y, q y.2.2.1 v = 0 → v = 0 := by
  have : CompleteSpace G := FiniteDimensional.complete ℝ G
  let q₀ := q x.2.2.1
  let qv := q₀.toLinearMap.domRestrict (verticalSpace σ.M x)
  have hqi : Function.Injective qv :=
    (injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext (ht v.1 v.2 hv)
  have hbij : Function.Bijective qv :=
    ⟨hqi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((σ.finrank_verticalSpace hx).trans hG.symm)).1 hqi⟩
  obtain ⟨δ, ε, g, hg⟩ := exists_isSheetChart σ hx q₀ hbij
  let b₀ : G × (Fin (l + 1) → ℝ) := (q₀ (x.1, x.2.1), x.2.2.1)
  have hb₀ : b₀ ∈ ball b₀ ε := mem_ball_self hg.pos
  let P : G × (Fin (l + 1) → ℝ) → G × (Fin (l + 1) → ℝ) := fun b ↦ (b.1, (toSimplex b.2).1)
  have hP : ContDiff ℝ ∞ P := contDiff_fst.prodMk (contDiff_toSimplex.comp contDiff_snd)
  have hP₀ : P b₀ = b₀ := Prod.ext rfl (congrArg Subtype.val (toSimplex_val x.2.2))
  have hball : ∀ᶠ b in 𝓝 b₀, P b ∈ ball b₀ ε :=
    hP.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [hP₀]))
  let T : G × (Fin (l + 1) → ℝ) → G × (Fin (l + 1) → ℝ) :=
    fun b ↦ (q (P b).2 (g (P b)), b.2)
  have hgP : ContDiffAt ℝ ∞ (fun b ↦ g (P b)) b₀ :=
    ContDiffAt.comp (g := g) b₀
      (hg.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (by rwa [hP₀]))) hP.contDiffAt
  have hT : ContDiffAt ℝ ∞ T b₀ :=
    (((hq.comp (contDiff_snd.comp hP)).contDiffAt).clm_apply hgP).prodMk contDiffAt_snd
  have hT₀ : T b₀ = b₀ := by
    refine Prod.ext ?_ rfl
    show q (P b₀).2 (g (P b₀)) = b₀.1
    rw [hP₀, hg.apply_centre]
  have hinj : Function.Injective (fderiv ℝ T b₀) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have hd := (hT.differentiableAt (by simp)).hasFDerivAt
    have h2 : v.2 = 0 := by
      have hs : HasFDerivAt (fun b ↦ (T b).2)
          ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ T b₀)) b₀ := hd.snd
      have := DFunLike.congr_fun (hs.unique hasFDerivAt_snd) v
      simpa [hv] using this.symm
    have hline : HasFDerivAt (fun a ↦ (T (a, b₀.2)).1) (ContinuousLinearMap.id ℝ G) b₀.1 := by
      refine (hasFDerivAt_id b₀.1).congr_of_eventuallyEq ?_
      filter_upwards [(Continuous.prodMk_left b₀.2).continuousAt.preimage_mem_nhds hball] with a ha
      have hPa : P (a, b₀.2) = (a, x.2.2.1) := Prod.ext rfl (congrArg Subtype.val (toSimplex_val _))
      show q (P (a, b₀.2)).2 (g (P (a, b₀.2))) = a
      rw [hPa]
      exact hg.proj_apply _ (hPa ▸ ha)
    have hl : HasFDerivAt (fun a ↦ (T (a, b₀.2)).1)
        ((ContinuousLinearMap.fst ℝ _ _).comp ((fderiv ℝ T b₀).comp
          (ContinuousLinearMap.inl ℝ _ _))) b₀.1 :=
      (ContinuousLinearMap.fst ℝ G (Fin (l + 1) → ℝ)).hasFDerivAt.comp b₀.1
        (HasFDerivAt.comp (g := T) (f := fun a ↦ (a, b₀.2)) b₀.1 hd
          ((hasFDerivAt_id b₀.1).prodMk (hasFDerivAt_const b₀.2 b₀.1)))
    have h1 := DFunLike.congr_fun (hl.unique hline) v.1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.id_apply] at h1
    rw [show ((v.1, 0) : G × (Fin (l + 1) → ℝ)) = v from Prod.ext rfl h2.symm, hv, map_zero] at h1
    exact Prod.ext h1.symm h2
  let D := (LinearEquiv.ofBijective (fderiv ℝ T b₀).toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv
  have hD : HasFDerivAt T (D : _ →L[ℝ] _) b₀ := (hT.differentiableAt (by simp)).hasFDerivAt
  let Φ := hT.toOpenPartialHomeomorph T hD (by simp)
  have hmem : b₀ ∈ Φ.source := hT.mem_toOpenPartialHomeomorph_source hD (by simp)
  have hΦ₀ : Φ b₀ = b₀ := hT₀
  have hbt : b₀ ∈ Φ.target := hΦ₀ ▸ Φ.map_source hmem
  have hsymm₀ : Φ.symm b₀ = b₀ := by
    conv_lhs => rw [← hΦ₀]
    exact Φ.left_inv hmem
  have hsd : ContDiffAt ℝ ∞ Φ.symm b₀ :=
    Φ.contDiffAt_symm hbt (by rw [hsymm₀]; exact hD) (by rw [hsymm₀]; exact hT)
  refine ⟨fun b ↦ g (P (Φ.symm b)), ContDiffAt.comp (g := fun b ↦ g (P b)) b₀
      (hsymm₀.symm ▸ hgP) hsd,
    by show g (P (Φ.symm b₀)) = _; rw [hsymm₀, hP₀]; exact hg.apply_centre, ?_, ?_⟩
  · filter_upwards [Φ.open_target.mem_nhds hbt,
      hsd.continuousAt.preimage_mem_nhds (by rw [hsymm₀]; exact hball)] with b hb hbb
    have hTb : T (Φ.symm b) = b := Φ.right_inv hb
    have hb2 : (Φ.symm b).2 = b.2 := (congrArg Prod.snd hTb :)
    refine ⟨?_, ?_⟩
    · have hm := hg.apply_mem (Φ.symm b).1 (toSimplex (Φ.symm b).2) hbb
      rw [← hb2]
      exact hm
    · have h' : q (P (Φ.symm b)).2 (g (P (Φ.symm b))) = b.1 := congrArg Prod.fst hTb
      rwa [show (P (Φ.symm b)).2 = (toSimplex b.2).1 by simp only [P, hb2]] at h'
  -- points of the family near the point are values of the chart with nearly the same velocities
  let A : Total r d l → G × (Fin (l + 1) → ℝ) := fun y ↦ (q₀ (y.1, y.2.1), y.2.2.1)
  have hA : Continuous A := by fun_prop
  have hPA : ∀ y, P (A y) = A y := fun y ↦ Prod.ext rfl (congrArg Subtype.val (toSimplex_val _))
  let R : G × (Fin (l + 1) → ℝ) → G →L[ℝ] G := fun b ↦ (q b.2).comp (chartVelocity g b)
  have hR : ∀ᶠ b in 𝓝 b₀, ‖R b - 1‖ < 1 := by
    have hc : ContinuousAt R b₀ :=
      ((hq.continuous.comp continuous_snd).continuousAt).clm_comp
        ((((hg.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hb₀)).fderiv_right (m := 0)
          (by exact_mod_cast le_top)).continuousAt).clm_comp continuousAt_const)
    refine ((hc.sub continuousAt_const).norm).eventually (Iio_mem_nhds ?_)
    show ‖R b₀ - 1‖ < 1
    rw [show R b₀ = 1 from ContinuousLinearMap.ext fun w ↦ hg.proj_velocity hb₀ w, sub_self,
      norm_zero]
    exact one_pos
  filter_upwards [hA.continuousAt.preimage_mem_nhds (Filter.inter_mem
      (Filter.inter_mem (Φ.open_source.mem_nhds hmem) (isOpen_ball.mem_nhds hb₀)) hR),
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).dist
      continuous_const).continuousAt
      (x := x) |>.eventually (Iio_mem_nhds (show dist (x.1, x.2.1) (x.1, x.2.1) < δ by
        rw [dist_self]; exact hg.pos.trans_le hg.le))] with y ⟨⟨hys, hyb⟩, hyR⟩ hyd hy
  have hgy : (y.1, y.2.1) = g (A y) := (hg.mem_iff y hyb hyd).1 hy
  have hTy : T (A y) = (q y.2.2.1 (y.1, y.2.1), y.2.2.1) :=
    Prod.ext (by show q (P (A y)).2 (g (P (A y))) = _; rw [hPA, ← hgy]) rfl
  refine ⟨?_, fun v hv hv0 ↦ ?_⟩
  · show g (P (Φ.symm _)) = _
    rw [← hTy, show Φ.symm (T (A y)) = A y from Φ.left_inv hys, hPA, hgy]
  · have hy' : y = ((g (A y)).1, (g (A y)).2, y.2.2) :=
      Prod.ext (congrArg Prod.fst hgy :) (Prod.ext (congrArg Prod.snd hgy :) rfl)
    rw [hy', hg.verticalSpace_eq_range hG hyb] at hv
    obtain ⟨w, rfl⟩ := hv
    have hw : w = 0 := norm_le_zero_iff.1 (by
      have h := (R (A y) - 1).le_opNorm w
      rw [sub_apply, show R (A y) w = 0 from hv0, one_apply_eq_self, zero_sub, norm_neg] at h
      nlinarith [norm_nonneg w, show ‖R (A y) - 1‖ < 1 from hyR])
    simp [hw]

end TangleGeneral.Higher
