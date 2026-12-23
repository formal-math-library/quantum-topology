import Canon.Other.Proofs.Lemmas.Manifold.Plane.Circle
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.Chart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Round loops around a puncture

In a plane chart whose only point outside the open set `U` is the centre, the circles around the
origin are peripheral loops at the centre, and any two of them are isotopic in `U`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Metric Function TopologicalSpace

namespace Canon.Skein

open SimpleClosedCurve (unitCircle)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A plane chart at `v` whose only point outside `U` is `v`. -/
structure IsPunctureChart (I : ModelWithCorners ℝ E H) (U : Opens S) (e : ℂ → S) (v : S) : Prop
    extends IsPlaneChartAt I e v where
  range_diff : range e \ U = {v}

lemma norm_unitCircle (t : ℝ) : ‖unitCircle t‖ = 1 := by
  simp [unitCircle, Complex.norm_exp]

lemma exists_unitCircle_eq {w : ℂ} (hw : ‖w‖ = 1) : ∃ t, unitCircle t = w := by
  refine ⟨Complex.arg w / (2 * Real.pi), ?_⟩
  have h : (2 * Real.pi : ℂ) * ((Complex.arg w / (2 * Real.pi) : ℝ) : ℂ) = Complex.arg w := by
    push_cast; field_simp
  simp only [unitCircle, h]
  simpa [hw] using Complex.norm_mul_exp_arg_mul_I w

namespace IsPunctureChart

variable {U : Opens S} {e : ℂ → S} {v : S} (h : IsPunctureChart I U e v)

include h in
lemma mem_of_ne_zero {z : ℂ} (hz : z ≠ 0) : e z ∈ U := by
  by_contra hU
  have : e z ∈ range e \ U := ⟨mem_range_self z, hU⟩
  rw [h.range_diff, mem_singleton_iff, ← h.apply_zero] at this
  exact hz (h.isOpenEmbedding.injective this)

include h in
lemma notMem : v ∉ U := (h.range_diff.ge (mem_singleton v)).2

lemma smul_unitCircle_ne_zero {r : ℝ} (hr : 0 < r) (t : ℝ) : r • unitCircle t ≠ 0 :=
  smul_ne_zero hr.ne' fun h => by simpa [h] using norm_unitCircle t

/-- The circle of radius `r` around the origin of a puncture chart, as a curve in `U`. -/
def loop {r : ℝ} (hr : 0 < r) : SimpleClosedCurve I U where
  toFun t := ⟨e (r • unitCircle t), h.mem_of_ne_zero (smul_unitCircle_ne_zero hr t)⟩
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U _).1
    (h.contMDiff.comp (contDiff_const_smul r |>.contMDiff.comp unitCircle.contMDiff_toFun))
  periodic t := Subtype.ext (congrArg (fun w => e (r • w)) (unitCircle.periodic t))
  injective_mod s t hst := unitCircle.injective_mod s t
    (smul_right_injective ℂ hr.ne' (h.isOpenEmbedding.injective (congrArg Subtype.val hst)))
  immersion t h0 := by
    have hd : ContMDiff 𝓘(ℝ, ℝ) I ∞
        fun u => (⟨e (r • unitCircle u), h.mem_of_ne_zero (smul_unitCircle_ne_zero hr u)⟩ : U) :=
      (ContMDiff.subtypeVal_comp_iff U _).1
        (h.contMDiff.comp (contDiff_const_smul r |>.contMDiff.comp unitCircle.contMDiff_toFun))
    have h1 : mfderiv 𝓘(ℝ, ℝ) I (fun u => e (r • unitCircle u)) t (1 : ℝ) = 0 := by
      rw [show (fun u => e (r • unitCircle u)) = Subtype.val ∘
          fun u => (⟨e (r • unitCircle u), h.mem_of_ne_zero (smul_unitCircle_ne_zero hr u)⟩ : U)
          from rfl,
        mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
          (hd.mdifferentiableAt (by simp))]
      exact (congrArg (fun w => mfderiv I I (Subtype.val : U → S) _ w) h0).trans
        (ContinuousLinearMap.map_zero _)
    have hu : DifferentiableAt ℝ unitCircle.toFun t :=
      (unitCircle.contMDiff_toFun.mdifferentiableAt (by simp)).differentiableAt
    rw [show (fun u => e (r • unitCircle u)) = e ∘ fun u => r • unitCircle u from rfl,
      mfderiv_comp t (h.contMDiff.mdifferentiableAt (by simp))
        (show DifferentiableAt ℝ (fun u => r • unitCircle u) t from hu.const_smul
            r).mdifferentiableAt,
      mfderiv_eq_fderiv] at h1
    have h2 : fderiv ℝ (fun u => r • unitCircle u) t (1 : ℝ) = 0 :=
      h.injective_mfderiv _ (h1.trans (ContinuousLinearMap.map_zero _).symm)
    rw [fderiv_fun_const_smul hu] at h2
    refine unitCircle.immersion t ?_
    rw [mfderiv_eq_fderiv]
    exact (smul_eq_zero.1 h2).resolve_left hr.ne'

lemma loop_apply {r : ℝ} (hr : 0 < r) (t : ℝ) : (h.loop hr t : S) = e (r • unitCircle t) := rfl

/-- The points of a round loop are the images of the points of norm `r`. -/
lemma image_range_loop {r : ℝ} (hr : 0 < r) :
    Subtype.val '' (h.loop hr).range = e '' sphere 0 r := by
  ext x
  constructor
  · rintro ⟨-, ⟨t, rfl⟩, rfl⟩
    exact ⟨r • unitCircle t, by simp [norm_unitCircle, abs_of_pos hr], rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨t, ht⟩ := exists_unitCircle_eq (w := r⁻¹ • w) (by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hw, norm_inv, Real.norm_of_nonneg hr.le,
        inv_mul_cancel₀ hr.ne'])
    refine ⟨h.loop hr t, ⟨t, rfl⟩, ?_⟩
    rw [loop_apply, ht, smul_inv_smul₀ hr.ne']

/-- A round loop is a peripheral loop at the centre. -/
theorem isPeripheralAt_loop {r : ℝ} (hr : 0 < r) : (h.loop hr).IsPeripheralAt v := by
  have hcont : Continuous fun z : closedBall (0 : ℂ) 1 => r • (z : ℂ) := by fun_prop
  refine ⟨fun z => e (r • (z : ℂ)), h.isOpenEmbedding.isEmbedding.comp
    (hcont.isClosedEmbedding fun a b hab =>
      Subtype.ext (smul_right_injective ℂ hr.ne' hab)).isEmbedding, ?_, ?_⟩
  · rw [image_range_loop]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, by simp [abs_of_pos hr, show ‖(z : ℂ)‖ = 1 from hz], rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hn : ‖r⁻¹ • w‖ = 1 := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hw, norm_inv, Real.norm_of_nonneg hr.le,
          inv_mul_cancel₀ hr.ne']
      exact ⟨⟨r⁻¹ • w, mem_closedBall_zero_iff.2 hn.le⟩, hn,
        congrArg e (smul_inv_smul₀ hr.ne' w)⟩
  · refine Subset.antisymm (fun x hx => h.range_diff.subset ⟨?_, hx.2⟩) ?_
    · obtain ⟨z, rfl⟩ := hx.1
      exact mem_range_self _
    · rintro x rfl
      exact ⟨⟨⟨0, by simp⟩, by simp [h.apply_zero]⟩, h.notMem⟩

/-- Round loops of different radii are isotopic. -/
theorem loop_isIsotopic {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    (h.loop hr).IsIsotopic (h.loop hr') := by
  set ρ : ℝ → ℝ := fun s => r + Real.smoothTransition s * (r' - r) with hρ
  have hpos : ∀ s, 0 < ρ s := fun s => by
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    rcases le_total r r' with hrr | hrr
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 hrr)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hrr)]
  have hρd : ContDiff ℝ ∞ ρ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  refine ⟨fun s => h.loop (hpos s), ?_, ?_, ?_⟩
  · refine (ContMDiff.subtypeVal_comp_iff U _).1 ?_
    exact h.contMDiff.comp ((hρd.contMDiff.comp contMDiff_fst).smul
      (unitCircle.contMDiff_toFun.comp contMDiff_snd))
  · funext t
    exact Subtype.ext (by simp [loop_apply, hρ])
  · ext x
    simp only [SimpleClosedCurve.range, mem_range]
    constructor <;> rintro ⟨t, rfl⟩ <;> exact ⟨t, Subtype.ext (by simp [loop_apply, hρ])⟩

end IsPunctureChart

/-- An isolated point outside `U` of a surface without boundary has a puncture chart. -/
theorem exists_isPunctureChart [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2)
    [IsManifold I ∞ S] [BoundarylessManifold I S] [T1Space S] {U : Opens S}
        (hU : (U : Set S)ᶜ.Finite)
    {v : S} (hv : v ∉ U) : ∃ e : ℂ → S, IsPunctureChart I U e v := by
  obtain ⟨e, he, hsub⟩ := exists_isPlaneChartAt hE I v
    BoundarylessManifold.isInteriorPoint (O := ((U : Set S)ᶜ \ {v})ᶜ)
    ((hU.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun hx => hx.2 rfl)
  refine ⟨e, he, Subset.antisymm (fun x hx => ?_) ?_⟩
  · by_contra hne
    exact hsub hx.1 ⟨hx.2, hne⟩
  · rintro x rfl
    exact ⟨⟨0, he.apply_zero⟩, hv⟩

end Canon.Skein

end
