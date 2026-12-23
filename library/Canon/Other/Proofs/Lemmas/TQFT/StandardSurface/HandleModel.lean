import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarSeparation
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Squeeze
import Canon.Other.Proofs.Lemmas.Skein.Curve.CrossingTorus
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.PunctureClass
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ChordCurve
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleCut
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleRing
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.PolarModel
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The part of the standard surface cut off by the chord as a punctured torus

Pushed into the polar region of the first handle, the punctured torus is embedded in the standard
surface. The pushes move the curves of the region inside it, so the longitude goes to the class of
a circle of the upper sheet about the hole and the meridian to that of the curve across it on the
negative side. The curve over the chord is a level curve of the abscissa round the puncture, so it
bounds a disc with the puncture in it and has the class of the peripheral loop.

## Main results

* `Canon.StandardSurface.exists_handleModel`
-/

noncomputable section

open Set Filter Function Real Metric
open scoped Manifold ContDiff Topology
open Canon.Skein Canon.Skein.Torus Canon.Skein.Plumbing

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- A linear map of the plane of negative determinant reverses orientation. -/
theorem preservesOrientation_neg_of_det_neg {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (h : LinearMap.det L.toLinearMap < 0) :
    PreservesOrientation L.toLinearMap planeOrientation (-planeOrientation) :=
  (preservesOrientation_or_neg
    ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 h.ne.isUnit)) _ _
    ).resolve_left fun hp =>
      absurd ((preservesOrientation_self_iff_det_pos _ _).1 hp) (not_lt.2 h.le)

/-- The reflection of the strip in its core reverses orientation. -/
theorem preservesOrientationAt_flip (q : ℝ × ℝ) :
    PreservesOrientationAt planeManifoldOrientation (-planeManifoldOrientation)
      (fun v : ℝ × ℝ => (v.1, -v.2)) q := by
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ q).toLinearMap
    planeOrientation (-planeOrientation)
  have hd : HasFDerivAt (fun v : ℝ × ℝ => (v.1, -v.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
  rw [differential, mfderiv_eq_fderiv, hd.fderiv]
  refine preservesOrientation_neg_of_det_neg ?_
  rw [det_of_apply_fst (a := 1) (by simp)]
  simp

/-- The abscissa is at most four on the two axes. -/
private theorem polarPoint_axes (hg : 0 < g) {z : Canon.Torus} (hz : z.1 = 1 ∨ z.2 = 1) :
    polarPoint g z 0 ≤ 4 := by
  obtain ⟨ht, -⟩ := rayDist_mem hg z
  have h := Circle.normSq_coe z.1
  rw [Complex.normSq_apply] at h
  rcases hz with hz | hz
  · simp [polarPoint, polarSpace, hz] at ht ⊢
    linarith
  · simp [polarPoint, polarSpace, hz, rayDist] at ht ⊢
    nlinarith

/-- A curve of the punctured torus left of `19 / 4`, in the polar region. -/
private def intoRegion (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured)
    (h : ∀ t, γ t ∈ polarRegion g) : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) (polarRegion g) where
  toFun t := ⟨γ t, h t⟩
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1 γ.contMDiff_toFun
  periodic t := Subtype.ext (γ.periodic t)
  injective_mod s t e := γ.injective_mod s t (congrArg Subtype.val e)
  immersion t h0 := γ.immersion t <| by
    have hd : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun u => (⟨γ u, h u⟩ : polarRegion g) :=
      (ContMDiff.subtypeVal_comp_iff _ _).1 γ.contMDiff_toFun
    change mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1))
      (Subtype.val ∘ fun u => (⟨γ u, h u⟩ : polarRegion g)) t (1 : ℝ) = 0
    rw [mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (n := ∞) (by simp))]
    exact (congrArg
        (fun v => mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
          (Subtype.val : polarRegion g → punctured) ⟨γ t, h t⟩ v) h0).trans
      (ContinuousLinearMap.map_zero _)

/-- The curve of the surface with the angles of a curve of the region. -/
private def polarCurve (hg : 0 < g) (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured)
    (h : ∀ t, γ t ∈ polarRegion g) : SimpleClosedCurve (𝓡 2) (Surface g) :=
  (intoRegion γ h).map (contMDiff_polarMap hg) (injective_polarMap hg)
    fun z => (bijective_mfderiv_polarMap hg z).1

/-- The pushes keep the region. -/
private theorem onPunctured_mem (hg : 0 < g) (P : Push) (s : ℝ) {z : punctured}
    (hz : z ∈ polarRegion g) : P.onPunctured s z ∈ polarRegion g := by
  obtain ⟨h₁, h₂⟩ := P.re_le_re_onPunctured s z
  rw [mem_polarRegion hg] at hz ⊢
  exact (polarPoint_le_max hg h₁ h₂).trans_lt (max_lt (by norm_num) hz)

/-- Pushing moves the curve of the surface by an isotopy. -/
private theorem isIsotopic_push (hg : 0 < g) (P : Push)
    (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) (h : ∀ t, γ t ∈ polarRegion g)
    (δ : SimpleClosedCurve (𝓡 2) (Surface g))
    (hδ : ∀ t, δ t = polarMap g ⟨P.onPunctured 1 (γ t), onPunctured_mem hg P 1 (h t)⟩) :
    δ.IsIsotopic (polarCurve hg γ h) := by
  refine ⟨fun u => polarCurve hg (γ.map (P.contMDiff_onPunctured_time (1 - u))
    (P.onPunctured_injective (1 - u))
    fun x => (P.isOrientationPreserving_onPunctured (1 - u) x).bijective.injective)
    fun t => onPunctured_mem hg P (1 - u) (h t), ?_, funext fun t => ?_, ?_⟩
  · refine (contMDiff_polarMap hg).comp ((ContMDiff.subtypeVal_comp_iff _ _).1 ?_)
    exact P.contMDiff_onPunctured.comp (((contDiff_const.sub contDiff_id).contMDiff.comp
      contMDiff_fst).prodMk (γ.contMDiff_toFun.comp contMDiff_snd))
  · show polarMap g ⟨P.onPunctured (1 - 0) (γ t), _⟩ = δ t
    simp [hδ]
  · refine congrArg range (funext fun t => congrArg (polarMap g) (Subtype.ext ?_))
    show P.onPunctured (1 - 1) (γ t) = γ t
    rw [sub_self, P.onPunctured_zero]

/-- Squares of the coordinates in the square about the puncture order the abscissae. -/
private theorem squareAbscissa_le (hg : 0 < g) {v w : ℝ × ℝ} (h₁ : v.1 ^ 2 ≤ w.1 ^ 2)
    (h₂ : v.2 ^ 2 ≤ w.2 ^ 2) :
    polarPoint g (squareChart w) 0 ≤ max 3 (polarPoint g (squareChart v) 0) := by
  refine polarPoint_le_max hg ?_ ?_ <;>
    rw [squareChart_apply, squareChart_apply, re_exp_pi_add_two_arctan,
      re_exp_pi_add_two_arctan] <;> gcongr

/-- A curve of the punctured torus over the chord bounds a disc with the puncture in it. -/
private theorem isPeripheralAt_of_range_eq (hg : 0 < g)
    (δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured)
    (hδ : δ.range = {z | polarPoint g z.1 0 = 9 / 2}) : δ.IsPeripheralAt puncture := by
  obtain ⟨f, hfc, hfi, hfr⟩ := δ.exists_circleMap
  have hf9 : ∀ u, polarPoint g (f u).1 0 = 9 / 2 := fun u =>
    hδ.subset (hfr.subset ⟨u, rfl⟩)
  have hf : ∀ u, (f u).1 ∈ range squareChart := fun u => mem_range_squareChart.2
    ⟨fun h => by linarith [polarPoint_axes hg (.inl h), hf9 u],
      fun h => by linarith [polarPoint_axes hg (.inr h), hf9 u]⟩
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  set κ : Circle → ℂ := fun u => e.symm (squareCoord (f u).1)
  have hκe : ∀ u, squareChart (e (κ u)) = (f u).1 := fun u => by
    obtain ⟨w, hw⟩ := hf u
    simp [κ, ← hw, squareCoord_squareChart]
  have hκc : Continuous κ := continuous_iff_continuousAt.2 fun u => by
    obtain ⟨w, hw⟩ := hf u
    exact e.symm.continuous.continuousAt.comp (ContinuousAt.comp
      (g := squareCoord) (hw ▸ (contMDiffAt_squareCoord w).continuousAt)
      (continuous_subtype_val.comp hfc).continuousAt)
  have hκi : Injective κ := fun u v h => hfi (Subtype.ext (by rw [← hκe, ← hκe, h]))
  obtain ⟨F, hFc, hFi, hFs, hFo, hFb, -, hFf⟩ := exists_jordan_disc hκc hκi
  -- on the open disc the abscissa is nowhere `9 / 2`
  set ab : ℂ → ℝ := fun z => polarPoint g (squareChart (e z)) 0
  have h0 : 5 ≤ ab 0 := by
    simp only [ab, map_zero, squareChart_eq_puncture.2 rfl]
    exact five_le_polarPoint_puncture hg
  have hlevel : ∀ z, ab z = 9 / 2 → z ∈ range κ := fun z hz => by
    have hne : squareChart (e z) ∈ punctured := fun h => by
      have := squareChart_eq_puncture.1 h
      rw [e.map_eq_zero_iff] at this
      rw [this] at hz
      linarith
    obtain ⟨u, hu⟩ : (⟨_, hne⟩ : punctured) ∈ range f := hfr.symm.subset (hδ.symm.subset hz)
    exact ⟨u, e.injective (squareChart_injective ((hκe u).trans (congrArg Subtype.val hu)))⟩
  have hmono : ∀ (k : ℝ) (z : ℂ), 1 ≤ k → ab (k • z) ≤ max 3 (ab z) := fun k z hk => by
    refine squareAbscissa_le hg ?_ ?_ <;>
      simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow] <;>
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hk)
  have hstay : ∀ {s : Set ℂ}, IsPreconnected s → (∀ z ∈ s, ab z ≠ 9 / 2) →
      (s ∩ F '' ball 0 1).Nonempty → s ⊆ F '' ball 0 1 := fun {s} hs hne hmeet => by
    refine hs.subset_left_of_subset_union hFo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_) hmeet
    by_cases h : z ∈ closure (F '' ball 0 1)
    · refine .inl (by_contra fun hz' => ?_)
      have hzf : z ∈ frontier (F '' ball 0 1) := ⟨h, fun hi => hz' (interior_subset hi)⟩
      obtain ⟨u, rfl⟩ := hFf.subset hzf
      exact hne _ hz (by simp only [ab, hκe, hf9])
    · exact .inr h
  have hzero : (0 : ℂ) ∈ F '' ball 0 1 := by
    have hq : F 0 ∈ F '' ball 0 1 := mem_image_of_mem _ (mem_ball_self one_pos)
    have hne : ab (F 0) ≠ 9 / 2 := fun h => by
      obtain ⟨y, hy, e⟩ := hFs.symm.subset (hlevel _ h)
      obtain rfl := hFi (sphere_subset_closedBall hy) (mem_closedBall_self zero_le_one) e
      simp at hy
    rcases lt_or_gt_of_ne hne with h | h
    · exfalso
      have hsub : (fun k : ℝ => k • F 0) '' Ici 1 ⊆ F '' ball 0 1 := by
        refine hstay ((convex_Ici (1 : ℝ)).isPreconnected.image _ (by fun_prop)) ?_
          ⟨F 0, ⟨1, self_mem_Ici, one_smul ℝ _⟩, hq⟩
        rintro _ ⟨k, hk, rfl⟩ he
        exact ((hmono k (F 0) hk).trans_lt (max_lt (by norm_num) h)).ne he
      obtain ⟨C, hC⟩ := hFb.exists_norm_le
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ hq)
      have hn : 0 < ‖F 0‖ := norm_pos_iff.2 fun h' => by rw [h'] at h; linarith
      have hk : (1 : ℝ) ≤ C / ‖F 0‖ + 1 := by linarith [div_nonneg hC0 hn.le]
      have hbd := hC _ (hsub ⟨_, hk, rfl⟩)
      rw [norm_smul, Real.norm_of_nonneg (by linarith), add_mul, div_mul_cancel₀ _ hn.ne'] at hbd
      linarith
    · refine hstay ((convex_Icc (0 : ℝ) 1).isPreconnected.image (fun k : ℝ => k • F 0)
        (by fun_prop)) ?_ ⟨F 0, ⟨1, right_mem_Icc.2 zero_le_one, one_smul ℝ _⟩, hq⟩
        ⟨0, left_mem_Icc.2 zero_le_one, zero_smul ℝ _⟩
      rintro _ ⟨k, hk, rfl⟩ he
      rcases hk.1.eq_or_lt with rfl | hk0
      · simp only [zero_smul] at he
        linarith
      have := hmono k⁻¹ (k • F 0) ((one_le_inv₀ hk0).2 hk.2)
      rw [smul_smul, inv_mul_cancel₀ hk0.ne', one_smul, he] at this
      linarith [this.trans (max_le (by norm_num) le_rfl)]
  let D : closedBall (0 : ℂ) 1 → Canon.Torus := fun z => squareChart (e (F z))
  have hDc : Continuous D := contMDiff_squareChart.continuous.comp
    (e.continuous.comp (hFc.comp_continuous continuous_subtype_val fun z => z.2))
  have hDi : Injective D := fun z w h =>
    Subtype.ext (hFi z.2 w.2 (e.injective (squareChart_injective h)))
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨D, (hDc.isClosedEmbedding hDi).isEmbedding, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨u, hu⟩ := hFs.subset ⟨z.1, mem_sphere_zero_iff_norm.2 hz, rfl⟩
      exact ⟨f u, hfr.subset ⟨u, rfl⟩, by simp only [D, ← hu, hκe]⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨u, rfl⟩ := hfr.symm.subset hq
      obtain ⟨z, hz, e'⟩ := hFs.symm.subset (mem_range_self u)
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz,
        by simp only [D, e', hκe]⟩
  · ext p
    constructor
    · rintro ⟨-, hp⟩
      simpa [punctured] using hp
    · rintro rfl
      obtain ⟨z, hz, e'⟩ := hzero
      exact ⟨⟨⟨z, ball_subset_closedBall hz⟩, by simp [D, e', squareChart_eq_puncture]⟩,
        fun h => h rfl⟩

/-- The peripheral loop bounds the round disc about the puncture. -/
private theorem isPeripheralAt_boundaryLoop : boundaryLoop.IsPeripheralAt puncture := by
  have hb : ∀ s, (boundaryLoop s : Canon.Torus) = angleMap 1
      (π + (Circle.exp (2 * π * s) : ℂ).re, π + (Circle.exp (2 * π * s) : ℂ).im) := fun s => by
    show loopAroundPuncture s = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp [loopAroundPuncture, angleMap]
  let D : closedBall (0 : ℂ) 1 → Canon.Torus := fun z =>
    angleMap 1 (π + (z : ℂ).re, π + (z : ℂ).im)
  have hDc : Continuous D := (contMDiff_angleMap 1).continuous.comp (by fun_prop)
  have hDi : Injective D := fun z w h => by
    have hre : ∀ y : closedBall (0 : ℂ) 1, |(y : ℂ).re| ≤ 1 ∧ |(y : ℂ).im| ≤ 1 := fun y =>
      have hy : ‖(y : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
      ⟨(Complex.abs_re_le_norm _).trans hy, (Complex.abs_im_le_norm _).trans hy⟩
    have key : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → ∀ m : ℤ,
        π + a = π + b + m * (2 * π) → a = b := fun {a b} ha hb m hm => by
      have hπ := Real.pi_gt_three
      have h1 : |(m : ℝ)| < 1 := by
        have : |(m : ℝ) * (2 * π)| ≤ 2 := by
          rw [show (m : ℝ) * (2 * π) = a - b by linarith]
          exact (abs_sub _ _).trans (by linarith)
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at this
        nlinarith [abs_nonneg (m : ℝ)]
      have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      subst this
      simp at hm
      linarith
    obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 h
    exact Subtype.ext (Complex.ext (key (hre z).1 (hre w).1 m hm) (key (hre z).2 (hre w).2 n hn))
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨D, (hDc.isClosedEmbedding hDi).isEmbedding, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Circle)
      refine ⟨boundaryLoop (θ / (2 * π)), ⟨_, rfl⟩, ?_⟩
      rw [hb, mul_div_cancel₀ _ Real.two_pi_pos.ne', hθ]
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨⟨(Circle.exp (2 * π * t) : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩,
        Circle.norm_coe _, (hb t).symm⟩
  · ext p
    constructor
    · rintro ⟨-, hp⟩
      simpa [punctured] using hp
    · rintro rfl
      exact ⟨⟨⟨0, by simp⟩, by simp [D, puncture, angleMap]⟩, fun h => h rfl⟩

/-- The curve over the chord, read in the punctured torus. -/
private theorem exists_chordAngles (hg : 0 < g) :
    ∃ (δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) (h : ∀ t, δ t ∈ polarRegion g),
      δ.range = {z | polarPoint g z.1 0 = 9 / 2} ∧
      (polarCurve hg δ h).range = (chordCurve g hg).range := by
  set c := chordCurve g hg
  have hc : ∀ t, incl (c t) 0 < 19 / 4 := fun t => by
    simp [c, incl_chordCurve, chordPoint]; norm_num
  choose z hz using fun t => exists_polarMap_eq hg (hc t)
  let d : ℝ → Canon.Torus := fun t => (z t).1.1
  have hd : ∀ t, polarAngles g (incl (c t)) = (((d t).1 : ℂ), ((d t).2 : ℂ)) := fun t => by
    rw [← hz, incl_polarMap hg, polarAngles_polarPoint hg]
  have hpos : ∀ t, 0 < (incl (c t) 0 - 3) ^ 2 + incl (c t) 1 ^ 2 := fun t => by
    simp [c, incl_chordCurve, chordPoint]; positivity
  have hG : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ fun t => (((d t).1 : ℂ), ((d t).2 : ℂ)) := fun t => by
    rw [show (fun t => (((d t).1 : ℂ), ((d t).2 : ℂ))) = polarAngles g ∘ incl ∘ c.toFun from
      funext fun t => (hd t).symm]
    exact (contDiffAt_polarAngles hg (hpos t)).contMDiffAt.comp t
      (contMDiff_incl.comp c.contMDiff_toFun).contMDiffAt
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hdC : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun t => (z t).1 := by
    refine (ContMDiff.subtypeVal_comp_iff _ _).1 ?_
    exact ((((ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff).contMDiff.comp hG).codRestrict_sphere
      fun t => mem_sphere_zero_iff_norm.2 (Circle.norm_coe (d t).1)).prodMk
      ((((ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff).contMDiff.comp hG).codRestrict_sphere
        fun t => mem_sphere_zero_iff_norm.2 (Circle.norm_coe (d t).2))
  have hzC : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ z :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 hdC
  have hinj : ∀ {s t}, z s = z t ↔ c s = c t := fun {s t} => by
    rw [← hz s, ← hz t, (injective_polarMap hg).eq_iff]
  let δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured :=
    { toFun := fun t => (z t).1
      contMDiff_toFun := hdC
      periodic := fun t => congrArg Subtype.val (hinj.2 (c.periodic t))
      injective_mod := fun s t h => c.injective_mod s t (hinj.1 (Subtype.ext h))
      immersion := fun t h0 => c.immersion t <| by
        have e : c.toFun = polarMap g ∘ z := funext fun t => (hz t).symm
        have h1 := mfderiv_comp t ((contMDiff_subtype_val (n := ∞) (U := polarRegion g)
          (I := (𝓡 1).prod (𝓡 1))).mdifferentiableAt (by simp))
            (hzC.mdifferentiableAt (by simp))
        rw [show Subtype.val ∘ z = fun t => (z t).1 from rfl] at h1
        rw [e, mfderiv_comp t ((contMDiff_polarMap hg).mdifferentiableAt (by simp))
          (hzC.mdifferentiableAt (by simp))]
        have hzero : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) z t (1 : ℝ) = 0 :=
          ((polarRegion g).isLocalDiffeomorph_val (n := ∞) (I := (𝓡 1).prod (𝓡 1))
            (z t)).mfderivToContinuousLinearEquiv (by simp) |>.injective
              (by rw [map_zero]; exact (DFunLike.congr_fun h1 (1 : ℝ)).symm.trans h0)
        exact (congrArg (fun v => mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) (polarMap g) (z t) v) hzero
          ).trans (ContinuousLinearMap.map_zero _) }
  refine ⟨δ, fun t => (z t).2, Subset.antisymm ?_ fun w hw => ?_, congrArg range (funext hz)⟩
  · rintro _ ⟨t, rfl⟩
    show polarPoint g (z t).1.1 0 = 9 / 2
    rw [← incl_polarMap hg, hz]
    simp [c, incl_chordCurve, chordPoint]
  · have hw' : w ∈ polarRegion g := (mem_polarRegion hg).2 (by
      rw [show polarPoint g w.1 0 = 9 / 2 from hw]; norm_num)
    obtain ⟨t, ht⟩ : polarMap g ⟨w, hw'⟩ ∈ (chordCurve g hg).range := by
      rw [range_chordCurve hg, chordAbscissa_zero]
      show incl (polarMap g ⟨w, hw'⟩) 0 = 9 / 2
      rw [incl_polarMap hg]
      exact hw
    exact ⟨t, congrArg Subtype.val (injective_polarMap hg ((hz t).trans ht))⟩

/-- The circle of the upper sheet of given radius about the hole, read in the punctured torus. -/
private theorem exists_ringAngles (hg : 0 < g) :
    ∃ (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) (h : ∀ t, γ t ∈ polarRegion g),
      x₁.IsIsotopic γ ∧ (polarCurve hg γ h).range = range (fun x => holeRing g 0 (x, -1)) := by
  set r := ringRadius (-1) with hr
  have hr1 : 1 < r := (ringRadius_mem _).1
  have hr2 : r < 2 := (ringRadius_mem _).2
  let T : ℝ → ℝ := fun t => rayRim g (-Real.cos (2 * π * t))
  have hT : ∀ t, 2 ≤ T t := fun t => by
    have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have hc := Real.abs_cos_le_one (2 * π * t)
    obtain ⟨hc1, hc2⟩ := abs_le.1 hc
    have : 2 - 3 * Real.cos (2 * π * t) ≤
        √((3 * (g : ℝ) + 2) ^ 2 - 9 + 9 * Real.cos (2 * π * t) ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    simp [T, rayRim]
    linarith
  let q : ℝ → ℝ := fun t => (1 + T t - 2 * r) / (T t - 1)
  have hq : ∀ t, -1 < q t ∧ q t < 1 := fun t => by
    have := hT t
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_one (by linarith)]; linarith
  let H : ℝ → ℝ := fun t => Real.arccos (q t)
  have hTd : ContDiff ℝ ∞ T :=
    (contDiff_rayRim hg).comp (Real.contDiff_cos.comp (by fun_prop)).neg
  have hH : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.2 fun t =>
    (Real.contDiffAt_arccos (hq t).1.ne' (hq t).2.ne).comp t
      (((contDiff_const.add hTd).sub contDiff_const).contDiffAt.div
        (hTd.sub contDiff_const).contDiffAt (by have := hT t; linarith))
  have hHp : ∀ t, H (t + 1) = H t := fun t => by
    simp only [H, q, T, mul_add, mul_one, Real.cos_add_two_pi]
  let G : ℝ → SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured := fun u => restrictToPunctured
    { toFun := fun t => angleMap 1 (2 * π * t, smoothTransition u * H t)
      contMDiff_toFun := (contMDiff_angleMap 1).comp
        ((contDiff_const.mul contDiff_id).prodMk (contDiff_const.mul hH)).contMDiff
      periodic := fun t => angleMap_one_eq_iff.2 ⟨⟨1, by push_cast; ring⟩, 0, by simp [hHp]⟩
      injective_mod := fun s t h => by
        obtain ⟨⟨m, hm⟩, -⟩ := angleMap_one_eq_iff.1 h
        exact ⟨-m, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linear_combination -hm)⟩
      immersion := fun t => by
        refine mfderiv_ne_zero_of_deriv ((contMDiff_angleMap 1).comp
          ((contDiff_const.mul contDiff_id).prodMk (contDiff_const.mul hH)).contMDiff) (Or.inl ?_)
        have he : (fun s => ((angleMap 1 (2 * π * s, smoothTransition u * H s)).1 : ℂ)) =
            fun s : ℝ => (Circle.exp (2 * π * s) : ℂ) := funext fun s => by simp [angleMap]
        show deriv (fun s => ((angleMap 1 (2 * π * s, smoothTransition u * H s)).1 : ℂ)) t ≠ 0
        have hl : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * π)
        rw [he, (hasDerivAt_coe_circleExp hl).deriv]
        simp [Real.pi_ne_zero] }
    fun t => angleMap_mem_punctured fun a b _ hb => by
      have h0 : 0 ≤ smoothTransition u * H t :=
        mul_nonneg (smoothTransition.nonneg _) (Real.arccos_nonneg _)
      have h1 : smoothTransition u * H t < π :=
        lt_of_le_of_lt (mul_le_of_le_one_left (Real.arccos_nonneg _) (smoothTransition.le_one _))
          (lt_of_le_of_ne (Real.arccos_le_pi _) fun h => (hq t).1.not_ge (Real.arccos_eq_pi.1 h))
      have hπ := Real.pi_pos
      have hb1 : (b : ℝ) < 0 := by nlinarith
      have hb2 : (-1 : ℝ) < b := by nlinarith
      have e1 : b < 0 := by exact_mod_cast hb1
      have e2 : -1 < b := by exact_mod_cast hb2
      omega
  have hmem : ∀ t, polarPoint g (G 1 t).1 = !₂[3 - r * Real.cos (2 * π * t),
      -(r * Real.sin (2 * π * t)), Real.sqrt (1 - q t ^ 2) * ((T t - 1) / 2) *
        rayStretch g (-Real.cos (2 * π * t)) r] := fun t => by
    have hd : rayDist g (-Real.cos (2 * π * t)) (Circle.exp (H t) : ℂ) = r := by
      have := hT t
      simp only [rayDist, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, H,
        Real.cos_arccos (hq t).1.le (hq t).2.le, q, T] at this ⊢
      have hne : rayRim g (-Real.cos (2 * π * t)) - 1 ≠ 0 := by linarith
      field_simp
      ring
    have e : (G 1 t).1 = (Circle.exp (2 * π * t), Circle.exp (H t)) := by
      show angleMap 1 (2 * π * t, smoothTransition 1 * H t) = _
      simp [angleMap, smoothTransition.one]
    rw [e]
    simp only [polarPoint, polarSpace, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] at hd ⊢
    rw [hd]
    ext i
    fin_cases i <;> simp [H, Real.sin_arccos, T] <;> ring
  have hreg : ∀ t, G 1 t ∈ polarRegion g := fun t => (mem_polarRegion hg).2 (by
    have := ringRadius_half.2 ▸ strictMono_ringRadius (show (-1 : ℝ) < -(1 / 2) by norm_num)
    rw [hmem]
    simp
    nlinarith [Real.neg_one_le_cos (2 * π * t), Real.cos_le_one (2 * π * t)])
  refine ⟨G 1, hreg, ⟨G, ?_, funext fun t => Subtype.ext ?_, rfl⟩,
    congrArg range (funext fun t => ?_)⟩
  · refine (ContMDiff.subtypeVal_comp_iff _ _).1 ?_
    exact (contMDiff_angleMap 1).comp ((contMDiff_const.mul contMDiff_snd).prodMk_space
      (((smoothTransition.contDiff.contMDiff.comp contMDiff_fst)).mul
        (hH.contMDiff.comp contMDiff_snd)))
  · show angleMap 1 (2 * π * t, smoothTransition 0 * H t) = _
    rw [coe_x₁]
    simp
  · show polarMap g ⟨G 1 t, hreg t⟩ = holeRing g 0 (t, -1)
    have hz : 0 ≤ sign true * incl (polarMap g ⟨G 1 t, hreg t⟩) 2 := by
      have := hT t
      rw [incl_polarMap hg, hmem]
      simp [sign]
      have hS := (rayStretch_pos (g := g) hg (c := -Real.cos (2 * π * t))
        (by nlinarith [Real.sin_sq_add_cos_sq (2 * π * t), sq_nonneg (Real.sin (2 * π * t))])
        (show (0 : ℝ) < r by linarith)).2
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) hS.le
    rw [← lift_plane hz]
    refine congrArg (lift g true) (Prod.ext ?_ ?_) <;>
      simp [plane, incl_polarMap hg, hmem, ringPlane, holeAbscissa, hr]

/-- The curve across the hole on the negative side, read in the punctured torus. -/
private theorem exists_arcAngles (hg : 0 < g) :
    ∃ (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) (h : ∀ t, γ t ∈ polarRegion g),
      x₂.IsIsotopic γ ∧ (polarCurve hg γ h).range = (arcCurve g false hg).range := by
  let L : ℝ → SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured := fun u => restrictToPunctured
    (curve (Circle.exp (smoothTransition u * (π / 2)), 1) 0 1 isCoprime_one_right) fun t h => by
      have h1 := congrArg Prod.fst h
      simp only [curve, line, puncture, Int.cast_zero, mul_zero, zero_mul, Circle.exp_zero,
        mul_one] at h1
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
      have := smoothTransition.nonneg u
      have := smoothTransition.le_one u
      have hπ := Real.pi_pos
      have hb1 : (m : ℝ) < 0 := by nlinarith
      have hb2 : (-1 : ℝ) < m := by nlinarith
      have e1 : m < 0 := by exact_mod_cast hb1
      have e2 : -1 < m := by exact_mod_cast hb2
      omega
  have e : ∀ t, (L 1 t).1 = (Circle.exp (π / 2), Circle.exp (2 * π * t)) := fun t => by
    show line _ 0 1 t = _
    simp [line, smoothTransition.one]
  have hx : ∀ t, polarPoint g (L 1 t).1 0 = 3 ∧ polarPoint g (L 1 t).1 1 < 0 := fun t => by
    rw [e]
    have := (rayDist_mem hg (Circle.exp (π / 2), Circle.exp (2 * π * t))).1
    simp [polarPoint, polarSpace, Circle.coe_exp] at this ⊢
    linarith
  have hreg : ∀ t, L 1 t ∈ polarRegion g := fun t =>
    (mem_polarRegion hg).2 (by rw [(hx t).1]; norm_num)
  refine ⟨L 1, hreg, ⟨L, ?_, funext fun t => Subtype.ext ?_, rfl⟩, ?_⟩
  · refine (ContMDiff.subtypeVal_comp_iff _ _).1 ?_
    refine ((contMDiff_angleMap 1).comp
      (((smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
        (contMDiff_const (c := π / 2))).prodMk_space
          ((contMDiff_const (c := 2 * π)).mul contMDiff_snd))).congr fun p => ?_
    show line _ 0 1 p.2 = _
    simp [line, angleMap]
  · show line _ 0 1 t = _
    rw [coe_x₂]
    simp [line, angleMap]
  · rw [show (arcCurve g false hg).range = {p | incl p 0 = holeAbscissa 0 ∧
      0 < sign false * incl p 1} from range_arcBand_zero hg false]
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨t, rfl⟩
      show incl (polarMap g ⟨L 1 t, hreg t⟩) 0 = _ ∧
        _ < sign false * incl (polarMap g ⟨L 1 t, hreg t⟩) 1
      rw [incl_polarMap hg]
      simpa [holeAbscissa, sign] using hx t
    · obtain ⟨hp0, hp1⟩ := hp
      simp [holeAbscissa] at hp0
      simp [sign] at hp1
      obtain ⟨w, rfl⟩ := exists_polarMap_eq hg (p := p) (by rw [hp0]; norm_num)
      rw [incl_polarMap hg] at hp0 hp1
      have ht := (rayDist_mem hg w.1.1).1
      simp [polarPoint, polarSpace] at hp0 hp1
      have hre : (w.1.1.1 : ℂ).re = 0 := hp0.resolve_right (by linarith)
      have him : 0 < (w.1.1.1 : ℂ).im := by
        by_contra hn
        nlinarith
      have h1 : w.1.1.1 = Circle.exp (π / 2) := by
        have hn := Circle.normSq_coe w.1.1.1
        rw [Complex.normSq_apply, hre] at hn
        refine Subtype.ext (Complex.ext ?_ ?_) <;> simp [hre, Circle.coe_exp]
        nlinarith
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective w.1.1.2
      refine ⟨θ / (2 * π), congrArg (polarMap g) (Subtype.ext (Subtype.ext ?_))⟩
      show (L 1 (θ / (2 * π))).1 = _
      rw [e, mul_div_cancel₀ _ Real.two_pi_pos.ne', ← h1, hθ]

/-- The reflection of the meridians of the punctured torus. -/
private theorem exists_reflection :
    ∃ ρ : punctured → punctured, ∃ _ : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ ρ,
      Injective ρ ∧ IsOrientationPreserving puncturedOrientation (-puncturedOrientation) ρ ∧
      ρ '' x₁.range = x₁.range ∧ ρ '' x₂.range = x₂.range ∧
      ρ '' boundaryLoop.range = boundaryLoop.range := by
  let M : Canon.Torus → Canon.Torus := fun z => (z.1, z.2⁻¹)
  have hM : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ M :=
    contMDiff_fst.prodMk ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_snd)
  have hp : ∀ z : punctured, M z ∈ punctured := fun z h => z.2 (by
    have h' : M (M z.1) = M puncture := congrArg M h
    simp only [M, inv_inv] at h'
    show (z : Canon.Torus) = puncture
    refine (show (z : Canon.Torus) = _ from h').trans (Prod.ext rfl ?_)
    show (Circle.exp π)⁻¹ = Circle.exp π
    rw [← Circle.exp_neg]
    exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩)
  let ρ : punctured → punctured := fun z => ⟨M z, hp z⟩
  have hρ : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ ρ :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (hM.comp contMDiff_subtype_val)
  have hMo : IsOrientationPreserving orientation (-orientation) M := fun y => by
    obtain ⟨v, rfl⟩ : ∃ v, angleMap 1 v = y := ⟨(Plumbing.angle y.1, Plumbing.angle y.2),
      Prod.ext (by simp [angleMap, exp_angle]) (by simp [angleMap, exp_angle])⟩
    have hF : HasFDerivAt (fun v : ℝ × ℝ => (v.1, -v.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) v :=
      hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
    have e : M ∘ angleMap 1 = angleMap 1 ∘ fun v : ℝ × ℝ => (v.1, -v.2) := funext fun v => by
      simp [M, angleMap, Circle.exp_neg]
    refine PreservesOrientationAt.of_comp_right (f := angleMap 1) (x := v)
      (isOrientationPreserving_angleMap v) ?_ (hM.mdifferentiableAt (by simp))
      ((contMDiff_angleMap 1).mdifferentiableAt (by simp))
    rw [e]
    exact PreservesOrientationAt.comp
      (preservesOrientationAt_neg_neg_iff.2 (isOrientationPreserving_angleMap _))
      (preservesOrientationAt_flip v)
      ((contMDiff_angleMap 1).mdifferentiableAt (by simp))
      (hF.differentiableAt.mdifferentiableAt)
  have hv : ∀ z : punctured,
      PreservesOrientationAt puncturedOrientation orientation Subtype.val z :=
    fun z => orientation.isOrientationPreserving_comap _ _ _ z
  have hvd : ∀ z : punctured, MDifferentiableAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
      (Subtype.val : punctured → Canon.Torus) z := fun z =>
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  refine ⟨ρ, hρ, fun a b h => ?_, fun z => ?_, ?_, ?_, ?_⟩
  · have := congrArg (fun p : punctured => M p.1) h
    simpa [ρ, M] using this
  · refine (preservesOrientationAt_neg_neg_iff.2 (hv _)).of_comp_left ?_ (hvd _)
      (hρ.mdifferentiableAt (by simp))
    exact PreservesOrientationAt.comp (g := M) (f := Subtype.val) (hMo z.1) (hv z)
      (hM.mdifferentiableAt (by simp)) (hvd z)
  · rw [SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext fun t => Subtype.ext (by
      show M (x₁ t).1 = (x₁ t).1
      simp [M, coe_x₁, angleMap]))
  · rw [SimpleClosedCurve.range, ← range_comp]
    conv_rhs => rw [← (Equiv.neg ℝ).surjective.range_comp x₂.toFun]
    exact congrArg range (funext fun t => Subtype.ext (by
      show M (x₂ t).1 = (x₂ (-t)).1
      simp [M, coe_x₂, angleMap, Circle.exp_neg]))
  · rw [SimpleClosedCurve.range, ← range_comp]
    conv_rhs => rw [← (Equiv.neg ℝ).surjective.range_comp boundaryLoop.toFun]
    exact congrArg range (funext fun t => Subtype.ext (by
      show M (loopAroundPuncture t) = loopAroundPuncture (-t)
      simp only [M, loopAroundPuncture, mul_neg, Real.cos_neg, Real.sin_neg, ← Circle.exp_neg]
      exact Prod.ext rfl (Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩)))

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The punctured torus is embedded left of the chord so that the longitude has the class of a
circle of the upper sheet about the first hole, the meridian that of the curve across it on the
negative side and the peripheral loop that of the curve over the chord. -/
theorem exists_handleModel (hg : 0 < g) {N : ℕ} (hN : Odd N) (hA : (-A) ^ N = 1) :
    ∃ (Φ : punctured → Surface g) (hΦ : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ Φ)
      (hi : Injective Φ)
      (ho : IsOrientationPreserving puncturedOrientation (StandardCollar.orientation g) Φ),
      let E := SkeinAlgebra.inducedMap R A hΦ hi ho
      (∀ a : SimpleClosedCurve (𝓡 2) (Surface g),
          a.range = range (fun x => holeRing g 0 (x, -1)) →
          E (puncturedClass A x₁) =
            SkeinAlgebra.mk (StandardCollar.orientation g) R A a.flatLift) ∧
        E (puncturedClass A x₂) =
            SkeinAlgebra.mk (StandardCollar.orientation g) R A (arcCurve g false hg).flatLift ∧
        E (puncturedClass A boundaryLoop) =
            SkeinAlgebra.mk (StandardCollar.orientation g) R A (chordCurve g hg).flatLift := by
  set o := StandardCollar.orientation g
  obtain ⟨P, hP⟩ := exists_push_into (polarRegion g).isOpen fun z hz =>
    (mem_polarRegion hg).2 ((polarPoint_axes hg hz).trans_lt (by norm_num))
  set Φ : punctured → Surface g := fun z => polarMap g ⟨P.onPunctured 1 z, hP z⟩
  have hin : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      fun z => (⟨P.onPunctured 1 z, hP z⟩ : polarRegion g) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (P.contMDiff_onPunctured_time 1)
  have hΦ : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ Φ := (contMDiff_polarMap hg).comp hin
  have hi : Injective Φ := fun a b h =>
    P.onPunctured_injective 1 (congrArg Subtype.val (injective_polarMap hg h))
  have hb : ∀ z, Bijective (differential ((𝓡 1).prod (𝓡 1)) (𝓡 2) Φ z) := fun z => by
    rw [show Φ = polarMap g ∘ fun z => (⟨P.onPunctured 1 z, hP z⟩ : polarRegion g) from rfl,
      differential_comp ((contMDiff_polarMap hg).mdifferentiableAt (by simp))
        (hin.mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp]
    refine (bijective_mfderiv_polarMap hg _).comp ?_
    have h := (P.isOrientationPreserving_onPunctured 1 z).bijective
    rw [show P.onPunctured 1 = Subtype.val ∘ fun z => (⟨P.onPunctured 1 z, hP z⟩ : polarRegion g)
      from rfl, differential_comp ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hin.mdifferentiableAt (by simp))] at h
    exact (Bijective.of_comp_iff' (((polarRegion g).isLocalDiffeomorph_val (n := ∞)
      (I := (𝓡 1).prod (𝓡 1)) _).mfderivToContinuousLinearEquiv (by simp)).bijective _).1 h
  -- one of the two orientations of the source is preserved
  obtain ⟨o', ho', ρ', hρ', hρi, hρo, hρ₁, hρ₂, hρb⟩ :
      ∃ (o' : ManifoldOrientation ((𝓡 1).prod (𝓡 1)) punctured)
        (_ : IsOrientationPreserving o' o Φ) (ρ : punctured → punctured)
        (_ : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ ρ),
        Injective ρ ∧ IsOrientationPreserving puncturedOrientation o' ρ ∧
        ρ '' x₁.range = x₁.range ∧ ρ '' x₂.range = x₂.range ∧
        ρ '' boundaryLoop.range = boundaryLoop.range := by
    have hall : ∀ {o₁ o₂}, PreservesOrientationAt o₁ o₂ Φ (x₁ 0) →
        IsOrientationPreserving o₁ o₂ Φ := fun {o₁ o₂} h z =>
      PreservesOrientationAt.of_isPreconnected isPreconnected_punctured
        (fun y _ => (hΦ.of_le (by simp)) y) (fun y _ => hb y) (mem_univ _) h (mem_univ z)
    rcases preservesOrientationAt_or_neg (o := puncturedOrientation) (o' := o) (hb (x₁ 0)) with
      h | h
    · refine ⟨_, hall h, id, contMDiff_id, injective_id, fun z => ?_, image_id _, image_id _,
        image_id _⟩
      exact Canon.isOrientationPreserving_id _ z
    · obtain ⟨ρ, hρ, h1, h2, h3⟩ := exists_reflection
      exact ⟨-puncturedOrientation,
        hall (preservesOrientationAt_neg_left_iff.2 h), ρ, hρ, h1, h2, h3⟩
  -- the classes of the curves of the region
  have key : ∀ (x γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured)
      (h : ∀ t, γ t ∈ polarRegion g) (c : SimpleClosedCurve (𝓡 2) (Surface g)),
      SkeinAlgebra.mk o' R A x.flatLift = SkeinAlgebra.mk o' R A γ.flatLift →
      (polarCurve hg γ h).range = c.range →
      SkeinAlgebra.inducedMap R A hΦ hi ho' (SkeinAlgebra.mk o' R A x.flatLift) =
        SkeinAlgebra.mk o R A c.flatLift := by
    intro x γ h c hx hc
    rw [hx, SkeinAlgebra.map_mk_flatLift_of_range_eq A hΦ hi ho' γ
      (γ.map hΦ hi fun z => (hb z).1) (SimpleClosedCurve.range_map _ hΦ hi fun z => (hb z).1).symm,
      SkeinAlgebra.mk_eq_of_isIsotopic o R A (SimpleClosedCurve.IsIsotopic.flatLift
        (isIsotopic_push hg P γ h _ fun t => rfl))]
    exact SkeinAlgebra.mk_eq_of_isIsotopic o R A
      (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq hc)
  refine ⟨Φ ∘ ρ', hΦ.comp hρ', hi.comp hρi, ho'.comp hρo (hΦ.mdifferentiable (by simp))
    (hρ'.mdifferentiable (by simp)), ?_⟩
  have hcomp : ∀ x : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured, ρ' '' x.range = x.range →
      SkeinAlgebra.inducedMap R A (hΦ.comp hρ') (hi.comp hρi) (ho'.comp hρo
        (hΦ.mdifferentiable (by simp)) (hρ'.mdifferentiable (by simp))) (puncturedClass A x) =
      SkeinAlgebra.inducedMap R A hΦ hi ho' (SkeinAlgebra.mk o' R A x.flatLift) := fun x hx => by
    rw [SkeinAlgebra.map_mk_flatLift_of_range_eq A hΦ hi ho' x (x.map hΦ hi fun z => (hb z).1)
      (SimpleClosedCurve.range_map _ hΦ hi fun z => (hb z).1).symm]
    refine SkeinAlgebra.map_mk_flatLift_of_range_eq A _ _ _ x _ ?_
    rw [image_comp, hx]
    exact (SimpleClosedCurve.range_map _ hΦ hi fun z => (hb z).1).symm
  obtain ⟨γ₁, h₁, hi₁, hr₁⟩ := exists_ringAngles hg
  obtain ⟨γ₂, h₂, hi₂, hr₂⟩ := exists_arcAngles hg
  obtain ⟨δ, hδ, hδ9, hδr⟩ := exists_chordAngles hg
  refine ⟨fun a ha => (hcomp x₁ hρ₁).trans (key _ γ₁ h₁ a
      (SkeinAlgebra.mk_eq_of_isIsotopic o' R A hi₁.flatLift) (hr₁.trans ha.symm)),
    (hcomp x₂ hρ₂).trans (key _ γ₂ h₂ _
      (SkeinAlgebra.mk_eq_of_isIsotopic o' R A hi₂.flatLift) hr₂),
    (hcomp boundaryLoop hρb).trans (key _ δ hδ _ ?_ hδr)⟩
  exact Skein.mk_flatLift_eq_of_isPeripheralAt (by simp) o' hN hA isPeripheralAt_boundaryLoop
    (isPeripheralAt_of_range_eq hg δ hδ9)

end Canon.StandardSurface

end
