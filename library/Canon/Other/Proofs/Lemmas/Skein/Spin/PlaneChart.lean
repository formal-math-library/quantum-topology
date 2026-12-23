import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartBox
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.NullSets
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Planes as open parts of a surface

Around every point of a surface without boundary lies an embedded open plane, and in it a point
off a given smooth curve and off a given line through the centre.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function Module MeasureTheory

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A plane with an embedded image stays one after a smooth injective map of the plane with
bijective derivative. -/
lemma isPlane_comp {χ : ℝ × ℝ → F} (hχ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ χ) (hi : Injective χ)
    (hb : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I χ q)) {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g)
    (hgi : Injective g) (hgb : ∀ q, Bijective (fderiv ℝ g q)) :
    Topology.IsOpenEmbedding (χ ∘ g) ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (χ ∘ g) ∧
      ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (χ ∘ g) q) := by
  have hsm := hχ.comp hg.contMDiff
  have hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (χ ∘ g) q) := fun q => by
    rw [mfderiv_comp q (hχ.mdifferentiableAt (by simp))
      (hg.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (hb _).comp (hgb q)
  exact ⟨.of_continuous_injective_isOpenMap hsm.continuous (hi.comp hgi)
    (isOpenMap_of_bijective_mfderiv (hsm.of_le (by simp)) hbij), hsm, hbij⟩

variable [BoundarylessManifold I F]

/-- Around every point there is an embedded open plane, in which a given smooth curve and a given
line through the centre do not fill the plane. -/
theorem exists_plane (hE : finrank ℝ E = 2) (x : F) :
    ∃ χ : ℝ × ℝ → F, Topology.IsOpenEmbedding χ ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ χ ∧
      (∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I χ q)) ∧ χ 0 = x ∧
      ∀ γ : ℝ → F, ContMDiff 𝓘(ℝ) I ∞ γ → ∀ v : ℝ × ℝ,
        ∃ a, χ a ∉ range γ ∧ ∀ s : ℝ, a ≠ s • v := by
  have hE' : finrank ℝ (ℝ × ℝ) = finrank ℝ E := by simp [hE]
  let L : (ℝ × ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hE'
  set κ := extChartAt I x
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior (s := κ.target)) (κ x)
    (I.isInteriorPoint_iff.1 (BoundarylessManifold.isInteriorPoint' (I := I) x))
  set r : ℝ := R / (4 * (‖(L : (ℝ × ℝ) →L[ℝ] E)‖ + 1))
  have hr : 0 < r := by positivity
  let f : ℝ × ℝ → E := fun q => κ x + r • L (Torus.squashTail q.1, Torus.squashTail q.2)
  have hf : ContDiff ℝ ∞ f := contDiff_const.add ((L.contDiff.comp
    ((Torus.contDiff_squashTail.comp contDiff_fst).prodMk
      (Torus.contDiff_squashTail.comp contDiff_snd))).const_smul r)
  have hint : ∀ q, f q ∈ interior κ.target := fun q => hball (by
    rw [Metric.mem_ball, dist_eq_norm, show f q - κ x = r • L (Torus.squashTail q.1,
      Torus.squashTail q.2) from add_sub_cancel_left _ _, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    have h1 : ‖((Torus.squashTail q.1, Torus.squashTail q.2) : ℝ × ℝ)‖ ≤ 3 := by
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
      exact ⟨(Torus.squashTail_abs_lt _).le, (Torus.squashTail_abs_lt _).le⟩
    refine (mul_le_mul_of_nonneg_left (((L : (ℝ × ℝ) →L[ℝ] E).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) hr.le).trans_lt ?_
    rw [show r * (‖(L : (ℝ × ℝ) →L[ℝ] E)‖ * 3) =
      R * ((‖(L : (ℝ × ℝ) →L[ℝ] E)‖ * 3) / (4 * (‖(L : (ℝ × ℝ) →L[ℝ] E)‖ + 1))) by ring]
    refine mul_lt_of_lt_one_right hR ?_
    rw [div_lt_one (by positivity)]
    linarith [norm_nonneg (L : (ℝ × ℝ) →L[ℝ] E)])
  have hball' : ∀ q, f q ∈ κ.target := fun q => interior_subset (hint q)
  have hst : StrictMono Torus.squashTail := strictMono_of_deriv_pos Torus.deriv_squashTail_pos
  have hfi : Injective f := fun a b e => by
    have e' := L.injective (smul_right_injective E hr.ne' (add_left_cancel e))
    exact Prod.ext (hst.injective (congrArg Prod.fst e')) (hst.injective (congrArg Prod.snd e'))
  have hfb : ∀ q, Bijective (fderiv ℝ f q) := fun q => by
    have hd : ∀ t, HasFDerivAt Torus.squashTail
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv Torus.squashTail t)) t := fun t =>
      (Torus.contDiff_squashTail.differentiable (by simp) t).hasDerivAt.hasFDerivAt
    have hq : HasFDerivAt f (r • (L : (ℝ × ℝ) →L[ℝ] E).comp
        (((ContinuousLinearMap.toSpanSingleton ℝ (deriv Torus.squashTail q.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv Torus.squashTail q.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)))) q :=
      ((L.hasFDerivAt.comp q (((hd q.1).comp q hasFDerivAt_fst).prodMk
        ((hd q.2).comp q hasFDerivAt_snd))).const_smul r).const_add (κ x)
    rw [hq.fderiv]
    have hinj : Injective (r • (L : (ℝ × ℝ) →L[ℝ] E).comp
        (((ContinuousLinearMap.toSpanSingleton ℝ (deriv Torus.squashTail q.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv Torus.squashTail q.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)))) := fun a b e => by
      have e' := L.injective (smul_right_injective E hr.ne' e)
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
      exact Prod.ext (mul_right_cancel₀ (Torus.deriv_squashTail_pos _).ne' e1)
        (mul_right_cancel₀ (Torus.deriv_squashTail_pos _).ne' e2)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hE').1 hinj⟩
  set χ : ℝ × ℝ → F := κ.symm ∘ f with hχdef
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ χ := fun q => contMDiffAt_symm_comp hf.contDiffAt (hint q)
  have hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I χ q) := fun q =>
    bijective_mfderiv_symm_comp hf.contDiffAt (hint q) (hfb q)
  have hχi : Injective χ := fun a b e => hfi (by
    rw [← κ.right_inv (hball' a), ← κ.right_inv (hball' b)]; exact congrArg κ e)
  refine ⟨χ, .of_continuous_injective_isOpenMap hsm.continuous hχi
    (isOpenMap_of_bijective_mfderiv (hsm.of_le (by simp)) hbij), hsm, hbij, ?_, fun γ hγ v => ?_⟩
  · show κ.symm (f 0) = x
    have : f 0 = κ x := by simp [f, Torus.squashTail]
    rw [this]
    exact κ.left_inv (mem_extChartAt_source x)
  -- a value of `f` off two null sets
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaarMeasure (Classical.arbitrary _)
  have h1 : μ ((κ ∘ γ) '' (γ ⁻¹' κ.source)) = 0 := by
    refine null_image_of_finrank_lt μ (by simp [hE]) _ fun t ht => ?_
    have hs : γ t ∈ (chartAt H x).source := by
      rw [← extChartAt_source I]; exact ht
    exact ((((contMDiffAt_extChartAt' (n := ∞) hs).comp t (hγ t))).contDiffAt).differentiableAt
      (by simp)
  have h2 : μ ((fun s : ℝ => f (s • v)) '' univ) = 0 :=
    null_image_of_finrank_lt μ (by simp [hE]) _ fun t _ =>
      (hf.comp (contDiff_id.smul contDiff_const)).differentiable (by simp) t
  have hopen : IsOpen (range f) := by
    refine (isOpenMap_of_bijective_mfderiv (I := 𝓘(ℝ, E)) (hf.contMDiff.of_le (by simp))
      fun q => ?_).isOpen_range
    rw [mfderiv_eq_fderiv]
    exact hfb q
  obtain ⟨y, ⟨a, rfl⟩, ha⟩ := exists_mem_notMem_of_null μ hopen (range_nonempty f)
    (measure_union_null h1 h2)
  refine ⟨a, fun ⟨t, ht⟩ => ha (.inl ⟨t, ?_, ?_⟩), fun s hs => ha (.inr ⟨s, trivial, ?_⟩)⟩
  · show γ t ∈ κ.source
    rw [ht]
    exact κ.map_target (hball' a)
  · show κ (γ t) = f a
    rw [ht]
    exact κ.right_inv (hball' a)
  · simp [hs]

end Canon.Skein

end
