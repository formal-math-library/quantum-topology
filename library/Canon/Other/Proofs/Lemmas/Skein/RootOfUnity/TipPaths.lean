import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipArcs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Straight tips

The straight tip by a step `w` runs over the segment from `p` to `p + w`. Its class depends only
on the angles of its framing on the two legs.

## Main definitions

* `Canon.Skein.ShellTip.straightTip`, `Canon.Skein.ShellTip.stdTip`

## Main results

* `Canon.Skein.ShellTip.mk_eq_mk_of_angle`: angles that agree on the legs give one class.
-/

noncomputable section

open Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.ShellTip

open LineKink (Space framed)
open Torus (squash toHeight angleMap)
open Torus.Window (height)

/-- The unit vector along the core, which frames the legs. -/
def coreDir : Space := EuclideanSpace.single 0 1

/-- The tip over the segment from `p` to `p + w` with the direction `φ` and the angle `θ`. -/
def straightTip (p w : ℝ × ℝ) (φ : ℝ) (θ : ℝ → ℝ) : ℝ → Space × Space :=
  tipArc (fun t => p + progress t • w) φ θ

/-- The angle of a step of the plane. -/
def stepAngle (w : ℝ × ℝ) : ℝ := Complex.arg ⟨w.1, w.2⟩

/-- The angle on the first leg that makes the framing point along the core. -/
def firstAngle (w : ℝ × ℝ) : ℝ := stepAngle w - if 0 < w.2 then π else -π

/-- The straight tip whose framing turns by less than half a turn between its legs. -/
def stdTip (p w : ℝ × ℝ) : ℝ → Space × Space :=
  straightTip p w (stepAngle w) (legAngle (firstAngle w) (-stepAngle w))

/-- A step whose multiples by at most one meet a whole number of turns only at zero. -/
def IsStep (w : ℝ × ℝ) : Prop :=
  ∀ r : ℝ, |r| ≤ 1 → (∃ m : ℤ, r * w.1 = m) → (∃ n : ℤ, r * w.2 = n) → r = 0

lemma IsStep.ne_zero {w : ℝ × ℝ} (h : IsStep w) : w ≠ 0 := fun h0 =>
  one_ne_zero (h 1 (by norm_num) ⟨0, by simp [h0]⟩ ⟨0, by simp [h0]⟩)

/-- The first coordinate of a step is its length times the cosine of its angle. -/
lemma step_eq (w : ℝ × ℝ) : w = (‖(⟨w.1, w.2⟩ : ℂ)‖ * cos (stepAngle w),
    ‖(⟨w.1, w.2⟩ : ℂ)‖ * sin (stepAngle w)) :=
  Prod.ext (Complex.norm_mul_cos_arg ⟨w.1, w.2⟩).symm (Complex.norm_mul_sin_arg ⟨w.1, w.2⟩).symm

@[fun_prop]
lemma contDiff_legAngle (a b : ℝ) : ContDiff ℝ ∞ (legAngle a b) := by
  unfold legAngle
  exact (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))).add
    (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))

lemma legAngle_of_two_le (a b : ℝ) {t : ℝ} (h : 2 ≤ t) : legAngle a b t = b := by
  simp [legAngle, smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith),
    smoothTransition.zero_of_nonpos (show -t - 1 ≤ 0 by linarith)]

lemma legAngle_of_le_neg_two (a b : ℝ) {t : ℝ} (h : t ≤ -2) : legAngle a b t = a := by
  simp [legAngle, smoothTransition.one_of_one_le (show 1 ≤ -t - 1 by linarith),
    smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]

lemma legAngle_of_abs_le_one (a b : ℝ) {t : ℝ} (h : |t| ≤ 1) : legAngle a b t = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [legAngle, smoothTransition.zero_of_nonpos (show -t - 1 ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]

lemma tipFrame_of_two_le (φ a : ℝ) {t : ℝ} (h : 2 ≤ t) :
    tipFrame φ a t = !₂[cos (a + φ), sin (a + φ), 0] := by
  ext k; fin_cases k <;> simp [tipFrame, side_of_two_le h, cos_add, sin_add]
  ring

lemma tipFrame_of_le_neg_two (φ a : ℝ) {t : ℝ} (h : t ≤ -2) :
    tipFrame φ a t = !₂[-cos (a - φ), sin (a - φ), 0] := by
  ext k; fin_cases k <;> simp [tipFrame, side_of_le_neg_two h, cos_sub, sin_sub] <;> ring

lemma coreDir_eq : coreDir = !₂[1, 0, 0] := by ext k; fin_cases k <;> simp [coreDir]

lemma tipFrame_of_two_le_eq {φ a t : ℝ} (h : 2 ≤ t) (hc : cos (a + φ) = 1) :
    tipFrame φ a t = coreDir := by
  have hs : sin (a + φ) = 0 := by
    have := sin_sq_add_cos_sq (a + φ)
    rw [hc] at this
    simpa using this
  rw [tipFrame_of_two_le φ a h, hc, hs, coreDir_eq]

lemma tipFrame_of_le_neg_two_eq {φ a t : ℝ} (h : t ≤ -2) (hc : cos (a - φ) = -1) :
    tipFrame φ a t = coreDir := by
  have hs : sin (a - φ) = 0 := by
    have := sin_sq_add_cos_sq (a - φ)
    rw [hc] at this
    simpa using this
  rw [tipFrame_of_le_neg_two φ a h, hc, hs, coreDir_eq, neg_neg]

/-- Angles that frame both legs along the core. -/
structure IsLegFraming (φ : ℝ) (θ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  first : ∀ t, t ≤ -2 → cos (θ t - φ) = -1
  second : ∀ t, 2 ≤ t → cos (θ t + φ) = 1

lemma isLegFraming_legAngle {φ a b : ℝ} (ha : cos (a - φ) = -1) (hb : cos (b + φ) = 1) :
    IsLegFraming φ (legAngle a b) :=
  ⟨contDiff_legAngle a b, fun t h => by rwa [legAngle_of_le_neg_two a b h],
    fun t h => by rwa [legAngle_of_two_le a b h]⟩

lemma isLegFraming_std (w : ℝ × ℝ) :
    IsLegFraming (stepAngle w) (legAngle (firstAngle w) (-stepAngle w)) :=
  isLegFraming_legAngle (by rw [firstAngle]; split_ifs <;> simp) (by simp)

lemma IsLegFraming.tipFrame_eq {φ : ℝ} {θ : ℝ → ℝ} (h : IsLegFraming φ θ) {t : ℝ}
    (ht : 2 ≤ |t|) : tipFrame φ (θ t) t = coreDir := by
  rcases le_abs.1 ht with h' | h'
  · exact tipFrame_of_two_le_eq h' (h.second t h')
  · exact tipFrame_of_le_neg_two_eq (by linarith) (h.first t (by linarith))

lemma deriv_progress_smul (p w : ℝ × ℝ) (t : ℝ) :
    deriv (fun t => p + progress t • w) t = deriv progress t • w :=
  ((((contDiff_progress.differentiable (by simp) t).hasDerivAt).smul_const w).const_add p).deriv

/-- A straight tip by a step is a tip. -/
lemma isTip_straightTip {R φ : ℝ} {p w : ℝ × ℝ} {θ : ℝ → ℝ} (hw : IsStep w) (hθ : ContDiff ℝ ∞ θ)
    {ρ : ℝ} (hρ : 0 < ρ) (hdir : w = (ρ * cos φ, ρ * sin φ)) :
    IsTip R (straightTip p w φ θ) := by
  refine isTip_tipArc (contDiff_const.add (contDiff_progress.smul contDiff_const)) hθ
    (fun t ht => .inr ⟨deriv progress t * ρ, mul_pos (deriv_progress_pos ht) hρ, ?_⟩)
    fun s t _ _ hL ⟨m, hm⟩ ⟨n, hn⟩ => ?_
  · rw [deriv_progress_smul]
    nth_rewrite 1 [hdir]
    simp [Prod.ext_iff]
    constructor <;> ring
  have h0 : progress s - progress t = 0 :=
    hw _ (abs_le.2 ⟨by linarith [progress_nonneg s, progress_le_one t],
        by linarith [progress_le_one s, progress_nonneg t]⟩)
      ⟨m, by simp at hm; linarith⟩ ⟨n, by simp at hn; linarith⟩
  rcases legHeight_eq_cases hL with ⟨hs, ht⟩ | rfl | ⟨ht, rfl⟩
  · obtain ⟨hs1, hs2⟩ := abs_le.1 hs
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    exact progress_strictMonoOn.injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  · rfl
  · exfalso
    rcases le_or_gt |t| 2 with h2 | h2
    · obtain ⟨a, b⟩ := abs_le.1 h2
      have := progress_strictMonoOn.injOn (show -t ∈ Icc (-2 : ℝ) 2 from
        ⟨by linarith, by linarith⟩) (show t ∈ Icc (-2 : ℝ) 2 from ⟨a, b⟩) (by linarith)
      rw [show t = 0 by linarith, abs_zero] at ht
      linarith
    · rcases lt_abs.1 h2 with h3 | h3
      · rw [progress_of_le (show -t ≤ -2 by linarith), progress_of_ge h3.le] at h0
        norm_num at h0
      · rw [progress_of_ge (show 2 ≤ -t by linarith),
          progress_of_le (show t ≤ -2 by linarith)] at h0
        norm_num at h0

/-- The standard tip by a step is a tip. -/
lemma isTip_stdTip {R : ℝ} {p w : ℝ × ℝ} (hw : IsStep w) : IsTip R (stdTip p w) :=
  isTip_straightTip hw (contDiff_legAngle _ _)
    (norm_pos_iff.2 fun h => hw.ne_zero (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)))
    (step_eq w)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {𝕜 : Type*} [CommRing 𝕜] {A : 𝕜ˣ}
  {ι : Torus × openUnitInterval → M}
  (hs : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ ι) (hi : Function.Injective ι)
  (ho : IsOrientationPreserving (thickeningOrientation Torus.orientation) o ι)
include hs hi ho

/-- Angles that agree on the legs give one class. -/
theorem mk_eq_mk_of_angle {R : ℝ} (hR : 3 ≤ R) (hR' : R ≤ 4) {C : Set (TangentBundle I M)}
    {p w : ℝ × ℝ} {φ ρ : ℝ} (hw : IsStep w) (hρ : 0 < ρ) (hdir : w = (ρ * cos φ, ρ * sin φ))
    {θ₀ θ₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ θ₀) (h₁ : ContDiff ℝ ∞ θ₁)
    (hend : ∀ t, R - 1 / 4 ≤ |t| → θ₀ t = θ₁ t) {L₀ L₁ : FramedLink I M}
    (hL₀ : HoldsArc (cap ι R) C R (fun t => shellFramed I ι (straightTip p w φ θ₀ t)) L₀)
    (hL₁ : HoldsArc (cap ι R) C R (fun t => shellFramed I ι (straightTip p w φ θ₁ t)) L₁) :
    SkeinModule.mk o 𝕜 A L₀ = SkeinModule.mk o 𝕜 A L₁ := by
  let θ : ℝ → ℝ → ℝ := fun s t => (1 - s) * θ₀ t + s * θ₁ t
  have hθ : ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 q.2 :=
    ((contDiff_const.sub contDiff_fst).mul (h₀.comp contDiff_snd)).add
      (contDiff_fst.mul (h₁.comp contDiff_snd))
  let β : ℝ × ℝ → Space × Space := fun q => straightTip p w φ (θ q.1) q.2
  have hγ : ContDiff ℝ ∞ fun q : ℝ × ℝ => p + progress q.2 • w :=
    contDiff_const.add ((contDiff_progress.comp contDiff_snd).smul contDiff_const)
  have hβ : ContDiff ℝ ∞ β :=
    contDiff_tipArc (P := ℝ) (γ := fun _ t => p + progress t • w) (f := fun _ => φ) (θ := θ) hγ
      contDiff_const hθ
  have htip : ∀ s, IsTip R fun t => β (s, t) := fun s =>
    isTip_straightTip (p := p) (θ := θ s) hw
      (((contDiff_const.mul h₀).add (contDiff_const.mul h₁))) hρ hdir
  have hsame : ∀ s t, R - 1 / 4 ≤ |t| → shellPoint (β (s, t)).1 = shellPoint (β (0, t)).1 ∧
      (β (s, t)).2 = (β (0, t)).2 := fun s t ht => by
    refine ⟨rfl, congrArg (tipFrame φ · t) ?_⟩
    simp only [θ, hend t ht]
    ring
  have hfam : IsArcFamily (cap ι R) R fun q : ℝ × ℝ => shellFramed I ι (β q) :=
    isArcFamily_tip hs hi (fun q => (ho q).bijective.injective) (by linarith) hR' hβ htip hsame
  exact SkeinModule.mk_eq_mk_of_isIsotopic (hfam.isIsotopic (by simpa [β, θ] using hL₀)
    (by simpa [β, θ] using hL₁))

end Canon.Skein.ShellTip
