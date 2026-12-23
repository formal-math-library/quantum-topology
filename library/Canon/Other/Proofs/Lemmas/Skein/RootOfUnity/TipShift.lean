import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipStraighten

/-!
# Shifting the ends of a crossing tip

A tip that crosses the core by `b`, framed along it, is isotopic to the standard tip by the step
`(1, b)` above a piece of its second leg that winds back once along the core.

## Main results

* `Canon.Skein.ShellTip.exists_shifted`
-/

noncomputable section

open Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.ShellTip

open LineKink (Space)

/-- The path of the crossing tip by `b` with its middle turned to the step `(s, b)` and the second
leg winding back. -/
def shiftPath (p : ℝ × ℝ) (b s t : ℝ) : ℝ × ℝ :=
  p + progress t • (s, b) - (s * smoothTransition (2 * t - 6), 0)

/-- The crossing tip on the way to the standard tip by `(1, b)`. -/
def shiftTip (p : ℝ × ℝ) (b : ℝ) (q : ℝ × ℝ) : Space × Space :=
  tipArc (shiftPath p b q.1) (stepAngle (q.1, b))
    (legAngle (firstAngle (q.1, b)) (-stepAngle (q.1, b))) q.2

/-- The angle of a step that is not horizontal is smooth. -/
lemma contDiff_stepAngle_left {b : ℝ} (hb : b ≠ 0) : ContDiff ℝ ∞ fun s => stepAngle (s, b) := by
  have hq : ContDiff ℝ ∞ fun s : ℝ => (s : ℂ) + b * Complex.I :=
    Complex.ofRealCLM.contDiff.add contDiff_const
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  have hmem : (s : ℂ) + b * Complex.I ∈ Complex.slitPlane := .inr (by simpa using hb)
  have hlog : ContDiffAt ℝ ∞ Complex.log ((s : ℂ) + b * Complex.I) :=
    (Complex.contDiffAt_log hmem).restrict_scalars ℝ
  refine (Complex.imCLM.contDiff.contDiffAt.comp s (hlog.comp s hq.contDiffAt))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp [stepAngle, Complex.log_im, ← Complex.mk_eq_add_mul_I]

lemma contDiff_shiftPath (p : ℝ × ℝ) (b : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => shiftPath p b q.1 q.2 :=
  (contDiff_const.add ((contDiff_progress.comp contDiff_snd).smul
    (contDiff_fst.prodMk contDiff_const))).sub
    ((contDiff_fst.mul (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_snd).sub contDiff_const))).prodMk contDiff_const)

lemma deriv_shiftPath (p : ℝ × ℝ) (b s : ℝ) {t : ℝ} (ht : |t| < 2) :
    deriv (shiftPath p b s) t = deriv progress t • (s, b) := by
  have he : shiftPath p b s =ᶠ[𝓝 t] fun t => p + progress t • (s, b) := by
    filter_upwards [eventually_lt_nhds (show t < 3 by linarith [(abs_lt.1 ht).2])] with x hx
    simp [shiftPath, smoothTransition.zero_of_nonpos (show 2 * x - 6 ≤ 0 by linarith)]
  rw [he.deriv_eq, deriv_progress_smul]

/-- A crossing tip by half a turn is a tip all the way to the standard one. -/
lemma isTip_shiftTip {R : ℝ} (p : ℝ × ℝ) {b : ℝ} (hb : b = 1 / 2 ∨ b = -(1 / 2)) (s : ℝ) :
    IsTip R fun t => shiftTip p b (s, t) := by
  have hb0 : b ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  have hN : 0 < ‖(⟨s, b⟩ : ℂ)‖ :=
    norm_pos_iff.2 fun h => hb0 (by simpa using congrArg Complex.im h)
  have hγ : ContDiff ℝ ∞ (fun t => shiftPath p b s t) :=
    ContDiff.comp (g := fun q : ℝ × ℝ => shiftPath p b q.1 q.2) (f := fun t : ℝ => (s, t))
      (contDiff_shiftPath p b) (contDiff_prodMk_right s)
  show IsTip R (tipArc (shiftPath p b s) (stepAngle (s, b))
    (legAngle (firstAngle (s, b)) (-stepAngle (s, b))))
  refine isTip_tipArc hγ (contDiff_legAngle _ _)
    (fun t ht => .inr ⟨deriv progress t * ‖(⟨s, b⟩ : ℂ)‖,
      mul_pos (deriv_progress_pos ht) hN, ?_⟩) fun r t _ _ hL _ hn => ?_
  · show deriv (shiftPath p b s) t = _
    rw [deriv_shiftPath p b s ht]
    conv_lhs => rw [step_eq (s, b)]
    simp [mul_assoc]
  obtain ⟨n, hn⟩ := hn
  have h0 : progress r = progress t := by
    have e : ((progress r - progress t) * (2 * b)) = ((2 * n : ℤ) : ℝ) := by
      simp [shiftPath] at hn; push_cast; linarith
    have hlt : |((2 * n : ℤ) : ℝ)| < 2 := by
      rw [← e, abs_mul, show |2 * b| = 1 by rcases hb with rfl | rfl <;> norm_num, mul_one, abs_lt]
      constructor <;> linarith [progress_nonneg r, progress_le_one r, progress_nonneg t,
        progress_le_one t]
    have hn0 : n = 0 := by
      have : |2 * n| < 2 := by exact_mod_cast hlt
      obtain ⟨h1, h2⟩ := abs_lt.1 this
      omega
    rw [hn0] at e
    simp at e
    rcases e with e | e
    · linarith
    · exact absurd e hb0
  have hmem : ∀ {x : ℝ}, |x| ≤ 2 → x ∈ Icc (-2 : ℝ) 2 := fun h => abs_le.1 h
  rcases legHeight_eq_cases hL with ⟨h1, h2⟩ | rfl | ⟨ht, rfl⟩
  · exact progress_strictMonoOn.injOn (hmem (by linarith)) (hmem (by linarith)) h0
  · rfl
  · exfalso
    have := reach_le_abs_progress_sub_half ht.le
    rw [progress_neg] at h0
    rw [show progress t - 1 / 2 = 0 by linarith, abs_zero] at this
    linarith [reach_mem.1]

lemma contDiff_shiftTip (p : ℝ × ℝ) {b : ℝ} (hb : b ≠ 0) : ContDiff ℝ ∞ (shiftTip p b) := by
  have hφ := contDiff_stepAngle_left hb
  refine contDiff_tipArc (γ := shiftPath p b) (f := fun s => stepAngle (s, b))
    (θ := fun s => legAngle (firstAngle (s, b)) (-stepAngle (s, b))) (contDiff_shiftPath p b) hφ ?_
  · have ha : ContDiff ℝ ∞ fun s => firstAngle (s, b) :=
      hφ.sub (contDiff_const (c := if 0 < b then π else -π))
    exact ((ha.comp contDiff_fst).mul
      (smoothTransition.contDiff.comp (contDiff_snd.neg.sub contDiff_const))).add
      (((hφ.comp contDiff_fst).neg).mul
        (smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const)))

/-- Both legs of a shifted tip are framed along the core. -/
lemma shiftTip_frame (p : ℝ × ℝ) (b s : ℝ) {t : ℝ} (h : 2 ≤ |t|) :
    (shiftTip p b (s, t)).2 = coreDir :=
  (isLegFraming_std (s, b)).tipFrame_eq h

/-- In the cap of half length `3` a shifted tip is the standard tip. -/
lemma shiftTip_one (p : ℝ × ℝ) (b : ℝ) {t : ℝ} (h : t ≤ 3) :
    shiftTip p b (1, t) = stdTip p (1, b) t := by
  simp [shiftTip, stdTip, straightTip, tipArc, shiftPath,
    smoothTransition.zero_of_nonpos (show 2 * t - 6 ≤ 0 by linarith)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {𝕜 : Type*} [CommRing 𝕜] {A : 𝕜ˣ}
  {ι : Torus × openUnitInterval → M}

variable (I) in
/-- The legs of the two shifted tips below the cap of half length `3`. -/
def shiftedLegs (ι : Torus × openUnitInterval → M) (p : ℝ × ℝ) : Set (TangentBundle I M) :=
  (fun t => shellFramed I ι (shiftTip p (1 / 2) (1, t))) '' {t ∈ Ioo (-4 : ℝ) 4 | 3 ≤ |t|}

variable (hs : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ ι) (hi : Function.Injective ι)
  (ho : IsOrientationPreserving (thickeningOrientation Torus.orientation) o ι)
include hs hi ho

/-- **Shifting.** A crossing tip by half a turn has the class of a standard tip by `(1, b)`. -/
theorem exists_shifted {C : Set (TangentBundle I M)} {p : ℝ × ℝ} {b : ℝ}
    (hb : b = 1 / 2 ∨ b = -(1 / 2)) {L : FramedLink I M}
    (hL : HoldsArc (cap ι 4) C 4 (fun t => shellFramed I ι (crossArc p b t)) L) :
    ∃ L' : FramedLink I M, HoldsArc (cap ι 3) (C ∪ shiftedLegs I ι p) 3
        (fun t => shellFramed I ι (stdTip p (1, b) t)) L' ∧
      SkeinModule.mk o 𝕜 A L = SkeinModule.mk o 𝕜 A L' := by
  have hd : ∀ x, Function.Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ι x) :=
    fun x => (ho x).bijective.injective
  have hb0 : b ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  have hb1 : |b| = 1 / 2 := by rcases hb with rfl | rfl <;> norm_num
  -- the crossing tip is a straight tip with a constant angle
  have hw : IsStep ((0 : ℝ), b) := fun r hr _ ⟨n, hn⟩ => by
    have : |(n : ℝ)| < 1 := by
      rw [← hn, abs_mul, hb1]; linarith
    have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    simpa [hn0, hb0] using hn
  set φ := stepAngle ((0 : ℝ), b)
  obtain ⟨hφc, hφf, hφs⟩ : cos φ = 0 ∧ firstAngle ((0 : ℝ), b) = -φ ∧ sin φ ^ 2 = 1 := by
    rcases hb with rfl | rfl
    · have : φ = π / 2 := Complex.arg_eq_pi_div_two_iff.2 ⟨rfl, by norm_num⟩
      rw [firstAngle, if_pos (by norm_num),
        show stepAngle ((0 : ℝ), (1 / 2 : ℝ)) = φ from rfl, this]
      exact ⟨cos_pi_div_two, by ring, by simp⟩
    · have : φ = -(π / 2) := Complex.arg_eq_neg_pi_div_two_iff.2 ⟨rfl, by norm_num⟩
      rw [firstAngle, if_neg (by norm_num),
        show stepAngle ((0 : ℝ), (-(1 / 2) : ℝ)) = φ from rfl, this]
      exact ⟨by simp, by ring, by simp⟩
  have hcross : ∀ t, crossArc p b t = straightTip p (0, b) φ (fun _ => -φ) t := fun t => by
    refine Prod.ext ?_ ?_
    · ext k; fin_cases k <;> simp [crossArc, straightTip, tipArc]
    · show EuclideanSpace.single 0 1 = tipFrame φ (-φ) t
      rw [← coreDir, coreDir_eq, tipFrame]
      ext k
      fin_cases k <;> simp [hφc]
      linear_combination -hφs
  have hzero : ∀ t, shiftTip p b (0, t) =
      straightTip p (0, b) φ (legAngle (firstAngle (0, b)) (-φ)) t := fun t => by
    simp [shiftTip, straightTip, tipArc, shiftPath, φ]
  have hLc : HoldsArc (cap ι 4) C 4
      (fun t => shellFramed I ι (straightTip p (0, b) φ (fun _ => -φ) t)) L := by
    simpa only [← hcross] using hL
  have hpol : ((0 : ℝ), b) = (‖(⟨0, b⟩ : ℂ)‖ * cos φ, ‖(⟨0, b⟩ : ℂ)‖ * sin φ) := step_eq _
  have hN : 0 < ‖(⟨0, b⟩ : ℂ)‖ :=
    norm_pos_iff.2 fun h => hb0 (by simpa using congrArg Complex.im h)
  have hend : ∀ t, (4 : ℝ) - 1 / 4 ≤ |t| →
      legAngle (firstAngle (0, b)) (-φ) t = -φ := fun t ht => by
    rcases le_abs.1 ht with h | h
    · exact legAngle_of_two_le _ _ (by linarith)
    · rw [legAngle_of_le_neg_two _ _ (by linarith), hφf]
  have harc : ∀ {θ : ℝ → ℝ}, ContDiff ℝ ∞ θ →
      IsArc (cap ι 4) 4 fun t => shellFramed I ι (straightTip p (0, b) φ θ t) := fun hθ =>
    (isTip_straightTip hw hθ hN hpol).isArc hs hi hd (by norm_num) le_rfl
  obtain ⟨L₀, hL₀⟩ := (harc contDiff_const).exists_holdsArc
    (harc (θ := legAngle (firstAngle (0, b)) (-φ)) (contDiff_legAngle _ _)) hLc
    fun t ht => by simp only [straightTip, tipArc, hend t ht]
  rw [mk_eq_mk_of_angle hs hi ho (by norm_num) le_rfl hw hN hpol contDiff_const
    (contDiff_legAngle _ _) (fun t ht => (hend t ht).symm) hLc hL₀]
  -- winding the middle round
  have hfam := isArcFamily_tip hs hi hd (by norm_num) le_rfl (contDiff_shiftTip p hb0)
    (isTip_shiftTip (R := 4) p hb) fun s t ht => by
      refine ⟨congrArg shellPoint ?_, (shiftTip_frame p b s (by linarith)).trans
        (shiftTip_frame p b 0 (by linarith)).symm⟩
      show (!₂[_, _, legHeight t] : Space) = !₂[_, _, legHeight t]
      rcases le_abs.1 ht with h | h
      · simp [shiftPath, progress_of_ge (show 2 ≤ t by linarith),
          smoothTransition.one_of_one_le (show 1 ≤ 2 * t - 6 by linarith)]
      · simp [shiftPath, progress_of_le (show t ≤ -2 by linarith),
          smoothTransition.zero_of_nonpos (show 2 * t - 6 ≤ 0 by linarith)]
  have hL₀' : HoldsArc (cap ι 4) C 4 (fun t => shellFramed I ι (shiftTip p b (0, t))) L₀ := by
    simpa only [hzero] using hL₀
  obtain ⟨L₁, hL₁⟩ :=
    (hfam.isArc 0).exists_holdsArc (hfam.isArc 1) hL₀' fun σ hσ => hfam.ends 1 σ hσ
  refine ⟨L₁, ⟨?_, ?_⟩, SkeinModule.mk_eq_mk_of_isIsotopic (hfam.isIsotopic hL₀' hL₁)⟩
  · refine disjoint_left.2 ?_
    rintro x ⟨z, hz, rfl⟩ hx
    rcases hz with hz | ⟨t, ⟨ht, h3⟩, rfl⟩
    · refine hL₁.1.notMem_of_mem_left (mem_image_of_mem _ hz) ?_
      obtain ⟨q, hq, e⟩ := hx
      refine ⟨q, ?_, e⟩
      simp only [mem_ofPred_eq, Torus.Window.height] at hq ⊢
      linarith
    · have habs : |legHeight t| < 1 :=
        abs_legHeight_lt_one (R := 4) (by norm_num) le_rfl (abs_lt.2 ht).le
      have := (mem_cap_iff hi (show |((shiftTip p (1 / 2) (1, t)).1) 2| ≤ 1 from habs.le)).1 hx
      change -((3 : ℝ) - 1) / 4 < legHeight t at this
      rw [legHeight_of_two_le (by linarith)] at this
      linarith
  · rw [hL₁.2, union_assoc]
    congr 1
    have hlow : ∀ t ∈ {t ∈ Ioo (-4 : ℝ) 4 | 3 ≤ |t|},
        shellFramed I ι (shiftTip p b (1, t)) = shellFramed I ι (shiftTip p (1 / 2) (1, t)) := by
      intro t ⟨_, h3⟩
      rw [← Prod.mk.eta (p := shiftTip p b (1, t)), ← Prod.mk.eta (p := shiftTip p (1 / 2) (1, t)),
        shiftTip_frame p b 1 (by linarith), shiftTip_frame p (1 / 2) 1 (by linarith)]
      refine shellFramed_congr hs (shellPoint_eq_iff.2 ⟨⟨⟨0, ?_⟩, ?_⟩, rfl⟩)
      · simp [shiftTip, tipArc, shiftPath]
      · rcases hb with rfl | rfl
        · exact ⟨0, by simp⟩
        rcases le_abs.1 h3 with h | h
        · exact ⟨-1, by
            simp [shiftTip, tipArc, shiftPath, progress_of_ge (show 2 ≤ t by linarith)]; ring⟩
        · exact ⟨0, by
            simp [shiftTip, tipArc, shiftPath, progress_of_le (show t ≤ -2 by linarith)]⟩
    rw [shiftedLegs, ← image_congr hlow,
      show (fun t => shellFramed I ι (stdTip p (1, b) t)) '' Ioo (-3) 3 =
        (fun t => shellFramed I ι (shiftTip p b (1, t))) '' Ioo (-3) 3 from
        image_congr fun t ht => by rw [shiftTip_one p b ht.2.le], ← image_union]
    congr 1
    ext t
    simp only [mem_Ioo, mem_union, mem_ofPred_eq]
    constructor
    · intro h
      by_cases h3 : 3 ≤ |t|
      · exact .inl ⟨h, h3⟩
      · exact .inr (abs_lt.1 (not_le.1 h3))
    · rintro (⟨h, -⟩ | ⟨h1, h2⟩)
      · exact h
      · exact ⟨by linarith, by linarith⟩

end Canon.Skein.ShellTip
