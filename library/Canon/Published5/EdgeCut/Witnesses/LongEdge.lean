/-
An edge between two disk-leaves and the two edges into which it is cut.
-/
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.LeafEdge
import Canon.Lemmas.Clasper.YTree
import Canon.Lemmas.Manifold.RadialStretch
import Canon.Published5.EdgeCut.Witnesses.Window

/-!
# A cut of an edge between two disk-leaves

The edge runs along the real axis, and each of the two disk-leaves is crossed by a vertical line.
Cutting it in the standard window gives two edges, each from a disk-leaf to one of two linked
leaves.

## Main definitions and results

* `Published5.EdgeCutSanity.longEdge`: the edge with its disk-leaves.
* `Published5.EdgeCutSanity.twoEdges`: the two edges with their leaves and disk-leaves.
-/

namespace Published5.EdgeCutSanity

open Clasper Set
open scoped Manifold ContDiff Topology

noncomputable section

/-! ### The two halves of a cut band -/

/-- A smooth increasing profile which takes `1/2` to `19/10` and fixes the numbers near `0` and
from `2` on. -/
theorem exists_holeProfile : ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ s, 0 < deriv η s) ∧
    (∃ s₀ > 0, ∀ s ≤ s₀, η s = s) ∧ (∀ s, 2 ≤ s → η s = s) ∧ η (1 / 2) = 19 / 10 ∧
    3 / 2 ≤ η (2 / 5) := by
  obtain ⟨h, h1, h2, ⟨s₀, hs₀, h3⟩, h4, h5⟩ := Manifold.exists_stretchProfile
    (δ := 2 / 5) (L := 2) (a := 19 / 10) (by norm_num) (by norm_num) (by norm_num)
  have hm := strictMono_of_deriv_pos h2
  have h6 : h (2 / 5) < h (1 / 2) := hm (by norm_num)
  have h7 : h (1 / 2) < 2 := (hm (by norm_num : (1 / 2 : ℝ) < 2)).trans_eq (h4 2 le_rfl)
  have hpos : 0 < h (1 / 2) - 1 / 2 := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t * (h (1 / 2) - 1 / 2) = 7 / 5 := ⟨_, div_mul_cancel₀ _ hpos.ne'⟩
  have ht0 : 0 < t := by
    by_contra h0
    nlinarith
  have ht1 : t ≤ 1 := by nlinarith
  have ht2 : 14 / 15 ≤ t := by nlinarith
  have hd : ∀ s, HasDerivAt (fun s => s + t * (h s - s)) (1 + t * (deriv h s - 1)) s := fun s =>
    (hasDerivAt_id s).add
      ((((h1.differentiable (by simp)) s).hasDerivAt.sub (hasDerivAt_id s)).const_mul t)
  refine ⟨fun s => s + t * (h s - s), contDiff_id.add (contDiff_const.mul (h1.sub contDiff_id)),
    fun s => ?_, ⟨s₀, hs₀, fun s hs => by simp [h3 s hs]⟩, fun s hs => by simp [h4 s hs], ?_, ?_⟩
  · rw [(hd s).deriv]
    nlinarith [mul_pos ht0 (h2 s)]
  · change 1 / 2 + t * (h (1 / 2) - 1 / 2) = _
    rw [ht]
    norm_num
  · change _ ≤ 2 / 5 + t * (h (2 / 5) - 2 / 5)
    nlinarith

/-- A smooth increasing profile which takes `1/2` to `19/10`. -/
def holeProfile : ℝ → ℝ := exists_holeProfile.choose

theorem strictMono_holeProfile : StrictMono holeProfile :=
  strictMono_of_deriv_pos exists_holeProfile.choose_spec.2.1

theorem holeProfile_zero : holeProfile 0 = 0 := by
  obtain ⟨s₀, hs₀, h⟩ := exists_holeProfile.choose_spec.2.2.1
  exact h 0 hs₀.le

theorem holeProfile_of_two_le {s : ℝ} (hs : 2 ≤ s) : holeProfile s = s :=
  exists_holeProfile.choose_spec.2.2.2.1 s hs

/-- The stretch of the plane along the rays which widens the hole of the standard annulus to the
radius `19/10`. -/
def holeStretch (p : ℝ × ℂ) : ℝ × ℂ := (p.1, ((holeProfile ‖p.2‖ / ‖p.2‖ : ℝ) : ℂ) * p.2)

theorem norm_holeStretch (p : ℝ × ℂ) : ‖(holeStretch p).2‖ = holeProfile ‖p.2‖ := by
  rcases eq_or_ne p.2 0 with h | h
  · simp [holeStretch, h, holeProfile_zero]
  · have hp : 0 < ‖p.2‖ := norm_pos_iff.2 h
    rw [holeStretch, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (holeProfile_zero ▸ (strictMono_holeProfile hp).le) hp.le),
      div_mul_cancel₀ _ hp.ne']

theorem holeStretch_of_two_le {p : ℝ × ℂ} (hp : 2 ≤ ‖p.2‖) : holeStretch p = p := by
  rw [holeStretch, holeProfile_of_two_le hp, div_self (by linarith), Complex.ofReal_one, one_mul]

theorem holeStretch_injective : Function.Injective holeStretch := by
  intro p q h
  have h1 : p.1 = q.1 := congrArg (fun z => z.1) h
  have h2 : ‖p.2‖ = ‖q.2‖ := strictMono_holeProfile.injective <| by
    rw [← norm_holeStretch, ← norm_holeStretch, h]
  refine Prod.ext h1 ?_
  rcases eq_or_ne q.2 0 with h0 | h0
  · rw [h0, ← norm_eq_zero, h2, h0, norm_zero]
  · have hq : 0 < ‖q.2‖ := norm_pos_iff.2 h0
    have h3 : ((holeProfile ‖p.2‖ / ‖p.2‖ : ℝ) : ℂ) * p.2 =
        ((holeProfile ‖q.2‖ / ‖q.2‖ : ℝ) : ℂ) * q.2 := congrArg (fun z => z.2) h
    rw [h2] at h3
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (div_pos ?_ hq).ne') h3
    exact holeProfile_zero ▸ strictMono_holeProfile hq

theorem smoothPosAt_holeStretch (p : ℝ × ℂ) : SmoothPosAt holeStretch p := by
  obtain ⟨h1, h2, ⟨s₀, hs₀, h3⟩, -⟩ := exists_holeProfile.choose_spec
  have hs : ContDiffAt ℝ ∞ (fun z : ℂ => ((holeProfile ‖z‖ / ‖z‖ : ℝ) : ℂ) * z) p.2 := by
    rcases eq_or_ne p.2 0 with h0 | h0
    · have hev : (fun z : ℂ => ((holeProfile ‖z‖ / ‖z‖ : ℝ) : ℂ) * z) =ᶠ[𝓝 p.2] id := by
        rw [h0]
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hs₀] with z hz
        rcases eq_or_ne z 0 with rfl | hz0
        · simp
        · change ((exists_holeProfile.choose ‖z‖ / ‖z‖ : ℝ) : ℂ) * z = z
          rw [h3 _ (mem_ball_zero_iff.1 hz).le, div_self (norm_ne_zero_iff.2 hz0),
            Complex.ofReal_one, one_mul]
      exact contDiffAt_id.congr_of_eventuallyEq hev
    · have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) p.2 := contDiffAt_norm ℝ h0
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        ((h1.contDiffAt.comp _ hn).div hn (norm_ne_zero_iff.2 h0))).mul contDiffAt_id
  refine ⟨contDiffAt_fst.prodMk (hs.comp p contDiffAt_snd), ?_⟩
  obtain ⟨hd, c, hc, hcc⟩ := Manifold.exists_fderiv_stretch h1 h2 (h3 0 hs₀.le)
    ⟨1, by
      filter_upwards [Iio_mem_nhds hs₀] with s hs
      rw [h3 s (le_of_lt hs), one_mul]⟩ p.2
  have hF : HasFDerivAt holeStretch _ p :=
    hasFDerivAt_fst.prodMk (HasFDerivAt.comp (f := Prod.snd) p hd.hasFDerivAt hasFDerivAt_snd)
  have h4 := hcc 1 Complex.I
  rw [hF.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]
  simp at h4
  linarith

/-- The stretch of the plane along the real axis between `2` and `3` by the length `a`, and its
translation by `b`. -/
def bandStretch (a b : ℝ) : ℝ × ℂ → ℝ × ℂ :=
  updRe fun p => p.2.re + a * Real.smoothTransition (p.2.re - 2) + b

theorem strictMono_bandStretch {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    StrictMono fun x : ℝ => x + a * Real.smoothTransition (x - 2) + b := fun x y hxy => by
  have := mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (by linarith : x - 2 ≤ y - 2)) ha
  change x + _ + b < y + _ + b
  linarith

theorem smoothPosAt_bandStretch {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (p : ℝ × ℂ) :
    SmoothPosAt (bandStretch a b) p := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  refine smoothPosAt_updRe one_pos ((hre.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (hre.sub contDiff_const)))).add
      contDiff_const).contDiffAt ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h1 := mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
    (by linarith [mem_Ioi.1 ht] : p.2.re - 2 ≤ p.2.re + t - 2)) ha
  simp only [Complex.add_re, Complex.ofReal_re]
  linarith

theorem bandStretch_injective {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Function.Injective (bandStretch a b) := fun p q h =>
  prod_complex_ext (congrArg (fun z => z.1) h)
    ((strictMono_bandStretch ha b).injective <| by
      have := congrArg (fun z => z.2.re) h
      simpa only [bandStretch, updRe_snd_re] using this)
    (by
      have := congrArg (fun z => z.2.im) h
      simpa only [bandStretch, updRe_snd_im] using this)

/-- The half turn of `ℝ × ℂ` about the vertical axis through `c / 2`. -/
def turnAbout (c : ℂ) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, c - p.2)

theorem turnAbout_injective (c : ℂ) : Function.Injective (turnAbout c) := fun _ _ h =>
  Prod.ext (congrArg (fun z => z.1) h) (sub_right_injective (congrArg (fun z => z.2) h))

theorem smoothPosAt_turnAbout (c : ℂ) (p : ℝ × ℂ) : SmoothPosAt (turnAbout c) p := by
  have hd : HasFDerivAt (turnAbout c)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (0 - ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_const _ _).sub hasFDerivAt_snd)
  refine ⟨(contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contDiffAt, ?_⟩
  rw [hd.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]

/-- The height of the first stub and of the first new leaf over a point of the window. -/
def tiltHeight (w : ℂ) : ℝ := Real.smoothTransition (w.re + 4) * (w.im / 4)

/-- The flat layer of thickness `1/50` about the surface that the first stub and the first new leaf
lie on. -/
def tilt : ℝ × ℂ → ℝ × ℂ := updFst fun p => p.1 / 100 + tiltHeight p.2

theorem tilt_injective : Function.Injective tilt := fun p q h => by
  have h2 : p.2 = q.2 := congrArg (fun z => z.2) h
  have h1 : p.1 / 100 + tiltHeight p.2 = q.1 / 100 + tiltHeight q.2 := congrArg (fun z => z.1) h
  rw [h2] at h1
  exact Prod.ext (by linarith) h2

theorem smoothPosAt_tilt (p : ℝ × ℂ) : SmoothPosAt tilt p := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  refine smoothPosAt_updFst_of_hasDerivAt (d := 1 / 100) (by norm_num)
    ((contDiff_fst.div_const _).add ((Real.smoothTransition.contDiff.comp
      (hre.add contDiff_const)).mul (him.div_const _))).contDiffAt ?_
  change HasDerivAt (fun t : ℝ => t / 100 + tiltHeight p.2) (1 / 100) p.1
  exact ((hasDerivAt_id' p.1).div_const 100).add_const _

/-- The standard model of an edge from a leaf to a disk-leaf, placed so that the leaf is the new
leaf `b` of the window and the edge runs through the stub `b`. -/
def half (b : Bool) (p : ℝ × ℂ) : ℝ × ℂ :=
  cutTurn b (tilt (turnAbout (-1) (bandStretch 2 0 (holeStretch p))))

theorem cutTurn_true : cutTurn true = turnAbout 0 := by
  funext p
  exact Prod.ext rfl (zero_sub p.2).symm

theorem half_injective (b : Bool) : Function.Injective (half b) := by
  have h : Function.Injective (cutTurn b) := by
    cases b
    · exact Function.injective_id
    · rw [cutTurn_true]
      exact turnAbout_injective 0
  exact h.comp (tilt_injective.comp ((turnAbout_injective _).comp
    ((bandStretch_injective zero_le_two 0).comp holeStretch_injective)))

theorem smoothPosAt_half (b : Bool) (p : ℝ × ℂ) : SmoothPosAt (half b) p := by
  have h : ∀ q, SmoothPosAt (cutTurn b) q := fun q => by
    cases b
    · refine ⟨contDiffAt_id, ?_⟩
      change 0 < (fderiv ℝ id q).det
      rw [fderiv_id]
      simp [ContinuousLinearMap.det]
    · rw [cutTurn_true]
      exact smoothPosAt_turnAbout 0 q
  exact SmoothPosAt.comp (G := cutTurn b) (h _) (SmoothPosAt.comp (smoothPosAt_tilt _)
    (SmoothPosAt.comp (smoothPosAt_turnAbout _ _)
      (SmoothPosAt.comp (smoothPosAt_bandStretch zero_le_two 0 _) (smoothPosAt_holeStretch p))))

theorem bandStretch_of_le (a b : ℝ) {p : ℝ × ℂ} (hp : p.2.re ≤ 2) :
    bandStretch a b p = (p.1, p.2 + b) := by
  refine prod_complex_ext rfl ?_ ?_
  · rw [bandStretch, updRe_snd_re, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · rw [bandStretch, updRe_snd_im]
    simp

theorem bandStretch_of_ge (a b : ℝ) {p : ℝ × ℂ} (hp : 3 ≤ p.2.re) :
    bandStretch a b p = (p.1, p.2 + (a + b : ℝ)) := by
  refine prod_complex_ext rfl ?_ ?_
  · rw [bandStretch, updRe_snd_re, Real.smoothTransition.one_of_one_le (by linarith)]
    simp
    ring
  · rw [bandStretch, updRe_snd_im]
    simp

theorem snd_bandStretch_eq_iff {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (p q : ℝ × ℂ) :
    (bandStretch a b p).2 = (bandStretch a b q).2 ↔ p.2 = q.2 := by
  have h0 : ∀ p : ℝ × ℂ, (bandStretch a b p).2 = (bandStretch a b (0, p.2)).2 := fun _ => rfl
  constructor
  · intro h
    exact congrArg (fun z => z.2) (bandStretch_injective ha b
      (Prod.ext rfl h : bandStretch a b (0, p.2) = bandStretch a b (0, q.2)))
  · intro h
    rw [h0 p, h0 q, h]

/-- The planar part of the placement does not depend on the height. -/
theorem snd_half_eq_iff (b : Bool) (p q : ℝ × ℂ) : (half b p).2 = (half b q).2 ↔ p.2 = q.2 := by
  have h0 : ∀ p : ℝ × ℂ, (half b p).2 = (half b (0, p.2)).2 := fun p => by cases b <;> rfl
  constructor
  · intro h
    rw [h0 p, h0 q] at h
    have h1 : half b (0, p.2) = half b (0, q.2) := by
      refine Prod.ext ?_ h
      have key : ∀ z : ℂ, (half b (0, z)).1 = tiltHeight (cutTurn b (0, (half b (0, z)).2)).2 :=
        fun z => by
          cases b
          · change (0 : ℝ) / 100 + _ = _
            rw [zero_div, zero_add]
            rfl
          · change (0 : ℝ) / 100 + _ = tiltHeight (- -_)
            rw [zero_div, zero_add, neg_neg]
            rfl
      rw [key, key, h]
    exact congrArg (fun z => z.2) (half_injective b h1)
  · intro h
    rw [h0 p, h0 q, h]

/-- The vertical lines through the centres of the two disk-leaves of the example. -/
def twoLines : Set (ℝ × ℂ) := {p | p.2 = 41 / 5 ∨ p.2 = -(41 / 5)}

/-- The two lines in the coordinates of the standard model. -/
theorem half_mem_twoLines (b : Bool) (p : ℝ × ℂ) :
    half b p ∈ twoLines ↔ p.2 = 26 / 5 ∨ p.2 = -(46 / 5) := by
  have h1 : (turnAbout (-1) (bandStretch 2 0 (holeStretch (0, 26 / 5)))).2 = -(41 / 5) := by
    rw [holeStretch_of_two_le (by norm_num), bandStretch_of_ge _ _ (by norm_num)]
    change -1 - (26 / 5 + ((2 + 0 : ℝ) : ℂ)) = _
    push_cast
    norm_num
  have h2 : (turnAbout (-1) (bandStretch 2 0 (holeStretch (0, -(46 / 5))))).2 = 41 / 5 := by
    rw [holeStretch_of_two_le (by norm_num), bandStretch_of_le _ _ (by norm_num)]
    change -1 - (-(46 / 5) + ((0 : ℝ) : ℂ)) = _
    push_cast
    norm_num
  rw [← snd_half_eq_iff b p (0, 26 / 5), ← snd_half_eq_iff b p (0, -(46 / 5))]
  cases b
  · change _ ∨ _ ↔ _ = (turnAbout (-1) (bandStretch 2 0 (holeStretch (0, 26 / 5)))).2 ∨
      _ = (turnAbout (-1) (bandStretch 2 0 (holeStretch (0, -(46 / 5))))).2
    rw [h1, h2]
    exact or_comm
  · change _ ∨ _ ↔ _ = -(turnAbout (-1) (bandStretch 2 0 (holeStretch (0, 26 / 5)))).2 ∨
      _ = -(turnAbout (-1) (bandStretch 2 0 (holeStretch (0, -(46 / 5))))).2
    rw [h1, h2, neg_neg]

/-- The two lines miss the neighbourhood of the new leaf. -/
theorem half_notMem_twoLines (b : Bool) {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    half b p ∉ twoLines := by
  rw [half_mem_twoLines]
  rintro (h | h) <;> rcases hp with ⟨-, h2⟩ | ⟨-, h2, h3, -⟩
  · rw [h] at h2
    norm_num at h2
  · rw [h] at h3
    norm_num at h3
  · rw [h] at h2
    norm_num at h2
  · rw [h] at h2
    norm_num at h2

/-- One of the two lines runs through the disk-leaf at its centre, and the other misses it. -/
theorem half_stdFlip_mem_twoLines (b : Bool) : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, half b (stdFlip false p) ∈ twoLines ↔ p.2 ∈ F := by
  refine ⟨{0}, fun ζ hζ => by rw [Finset.mem_singleton.1 hζ]; norm_num, fun p hp => ?_⟩
  rw [half_mem_twoLines, Finset.mem_singleton, stdFlip_false]
  constructor
  · rintro (h | h)
    · exact sub_eq_self.1 h
    · exfalso
      have h1 : (26 / 5 - p.2).re = -(46 / 5) := by
        rw [show 26 / 5 - p.2 = -(46 / 5) from h]
        norm_num
      rw [Complex.sub_re] at h1
      have h2 : p.2.re = 72 / 5 := by norm_num at h1; linarith
      rcases hp with ⟨-, h3⟩ | ⟨-, -, h3, -⟩
      · linarith [Complex.re_le_norm p.2]
      · linarith
  · intro h
    left
    rw [h, sub_zero]

theorem contMDiff_of_smoothPosAt {j : ℝ × ℂ → ℝ × ℂ} (h : ∀ p, SmoothPosAt j p) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ j := fun p => (h p).contMDiffAt

theorem preserves_of_smoothPosAt {j : ℝ × ℂ → ℝ × ℂ} (h : ∀ p, SmoothPosAt j p) :
    stdOr.Preserves stdOr j := fun p => (h p).preservesAt

theorem mem_interior_model (p : ℝ × ℂ) : p ∈ 𝓘(ℝ, ℝ × ℂ).interior (ℝ × ℂ) := by
  rw [ModelWithCorners.interior_eq_univ]
  exact mem_univ p

/-- The two disk-leaves joined by a long edge, each of them crossed by one of the two lines. -/
def longEdge : GraphClasper stdOr twoLines :=
  stdTree.map stdOr twoLines (bandStretch (56 / 5) (-(41 / 5)))
    (contMDiff_of_smoothPosAt (smoothPosAt_bandStretch (by norm_num) _))
    (bandStretch_injective (by norm_num) _)
    (preserves_of_smoothPosAt (smoothPosAt_bandStretch (by norm_num) _))
    (fun p => mem_interior_model _)
    (fun p => by
      have h1 : (bandStretch (56 / 5) (-(41 / 5)) (0, 0)).2 = -(41 / 5) := by
        rw [bandStretch_of_le _ _ (by norm_num)]
        push_cast
        norm_num
      have h2 : (bandStretch (56 / 5) (-(41 / 5)) (0, 26 / 5)).2 = 41 / 5 := by
        rw [bandStretch_of_ge _ _ (by norm_num)]
        push_cast
        norm_num
      change _ ∨ _ ↔ p.2 = ((0 : ℝ), (0 : ℂ)).2 ∨ p.2 = ((0 : ℝ), (26 / 5 : ℂ)).2
      rw [← snd_bandStretch_eq_iff (a := 56 / 5) (by norm_num) _ p (0, 0),
        ← snd_bandStretch_eq_iff (a := 56 / 5) (by norm_num) _ p (0, 26 / 5), h1, h2]
      exact or_comm)

/-- The edge from the new leaf `b` to a disk-leaf. -/
def halfEdge (b : Bool) : GraphClasper stdOr twoLines :=
  (leafEdge (half b ⁻¹' twoLines) (fun _ hp => half_notMem_twoLines b hp.1)
    (half_stdFlip_mem_twoLines b)).map stdOr twoLines (half b)
    (contMDiff_of_smoothPosAt (smoothPosAt_half b)) (half_injective b)
    (preserves_of_smoothPosAt (smoothPosAt_half b)) (fun _ => mem_interior_model _)
    (fun _ => Iff.rfl)

/-- The neighbourhood of the edge from a leaf to a disk-leaf stays away from the axis of the
leaf. -/
theorem bounds_of_mem_nhd {p : ℝ × ℂ} (hp : p ∈ leafDomain ∪ stdFlip false '' diskLeafDomain) :
    |p.1| < 1 ∧ 2 / 5 < ‖p.2‖ ∧ (‖p.2‖ < 3 ∨ 0 < p.2.re) := by
  rcases hp with ⟨h | h, h'⟩ | ⟨q, hq, rfl⟩
  · exact ⟨h.1, h', Or.inl h.2⟩
  · exact ⟨h.1, h', Or.inr h.2.1⟩
  · have h1 : |q.1| < 1 ∧ q.2.re < 7 / 2 := by
      rcases hq with h | h
      · exact ⟨h.1, by linarith [Complex.re_le_norm q.2, h.2]⟩
      · exact ⟨h.1, h.2.2.1⟩
    have h2 : (stdFlip false q).2.re = 26 / 5 - q.2.re := by
      rw [stdFlip_false]
      norm_num
    refine ⟨by rw [stdFlip_false]; exact h1.1, ?_, Or.inr (by linarith)⟩
    exact lt_of_lt_of_le (by linarith) (Complex.re_le_norm _)

/-- So does its image under the two stretches. -/
theorem bounds_stretch {p : ℝ × ℂ} (hp : p ∈ leafDomain ∪ stdFlip false '' diskLeafDomain) :
    -3 < (bandStretch 2 0 (holeStretch p)).2.re ∧
      (9 / 4 < (bandStretch 2 0 (holeStretch p)).2.re ^ 2 +
          (bandStretch 2 0 (holeStretch p)).2.im ^ 2 ∨
        2 < (bandStretch 2 0 (holeStretch p)).2.re) := by
  obtain ⟨-, h1, h2⟩ := bounds_of_mem_nhd hp
  have h3 : 3 / 2 < ‖(holeStretch p).2‖ := by
    rw [norm_holeStretch]
    exact exists_holeProfile.choose_spec.2.2.2.2.2.trans_lt (strictMono_holeProfile h1)
  have h4 : -3 < (holeStretch p).2.re := by
    rcases h2 with h2 | h2
    · have h5 : ‖(holeStretch p).2‖ < 3 := by
        rw [norm_holeStretch]
        exact (strictMono_holeProfile h2).trans_eq (holeProfile_of_two_le (by norm_num))
      linarith [(abs_le.1 (Complex.abs_re_le_norm (holeStretch p).2)).1]
    · have h5 : (holeStretch p).2.re = holeProfile ‖p.2‖ / ‖p.2‖ * p.2.re := by
        rw [holeStretch, Complex.re_ofReal_mul]
      have h6 : 0 < ‖p.2‖ := by linarith
      have h7 : 0 < holeProfile ‖p.2‖ := holeProfile_zero ▸ strictMono_holeProfile h6
      rw [h5]
      linarith [mul_pos (div_pos h7 h6) h2]
  have h5 : (bandStretch 2 0 (holeStretch p)).2.re = (holeStretch p).2.re +
      2 * Real.smoothTransition ((holeStretch p).2.re - 2) + 0 := updRe_snd_re _ _
  have h6 : (bandStretch 2 0 (holeStretch p)).2.im = (holeStretch p).2.im := updRe_snd_im _ _
  have h7 := Real.smoothTransition.nonneg ((holeStretch p).2.re - 2)
  refine ⟨by linarith, ?_⟩
  rcases le_or_gt (holeStretch p).2.re 2 with h8 | h8
  · left
    rw [h5, h6, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero, add_zero]
    have h9 := Complex.sq_norm (holeStretch p).2
    rw [Complex.normSq_apply] at h9
    nlinarith
  · right
    linarith

/-- The neighbourhoods of the two halves are disjoint. -/
theorem half_ne {p q : ℝ × ℂ} (hp : p ∈ leafDomain ∪ stdFlip false '' diskLeafDomain)
    (hq : q ∈ leafDomain ∪ stdFlip false '' diskLeafDomain) : half false p ≠ half true q := by
  intro h
  obtain ⟨h1, h2⟩ := bounds_stretch hp
  obtain ⟨h3, h4⟩ := bounds_stretch hq
  have h5 := abs_lt.1 (bounds_of_mem_nhd hp).1
  have h6 := abs_lt.1 (bounds_of_mem_nhd hq).1
  have e1 : p.1 / 100 + tiltHeight (-1 - (bandStretch 2 0 (holeStretch p)).2) =
      q.1 / 100 + tiltHeight (-1 - (bandStretch 2 0 (holeStretch q)).2) :=
    congrArg (fun z => z.1) h
  have e2 : -1 - (bandStretch 2 0 (holeStretch p)).2 =
      -(-1 - (bandStretch 2 0 (holeStretch q)).2) := congrArg (fun z => z.2) h
  generalize (bandStretch 2 0 (holeStretch p)).2 = z at *
  generalize (bandStretch 2 0 (holeStretch q)).2 = w at *
  have hre : w.re = -2 - z.re := by
    have := congrArg Complex.re e2
    simp at this
    linarith
  have him : w.im = -z.im := by
    have := congrArg Complex.im e2
    simp at this
    linarith
  simp only [tiltHeight, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, hre, him] at e1
  rw [hre] at h3 h4
  rw [him] at h4
  have h7 := Real.smoothTransition.nonneg (-1 - z.re + 4)
  have h8 := Real.smoothTransition.nonneg (-1 - (-2 - z.re) + 4)
  have h9 : 1 ≤ Real.smoothTransition (-1 - z.re + 4) +
      Real.smoothTransition (-1 - (-2 - z.re) + 4) := by
    rcases le_total z.re 0 with h0 | h0
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -1 - z.re + 4)]
      linarith
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -1 - (-2 - z.re) + 4)]
      linarith
  have h10 : |z.im| < 8 / 100 := by
    rw [abs_lt]
    constructor <;> by_contra h11 <;> nlinarith
  have h12 : z.im ^ 2 < 1 / 100 := by
    have := sq_lt_sq' (abs_lt.1 h10).1 (abs_lt.1 h10).2
    linarith
  rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4
  · have : (-z.im) ^ 2 = z.im ^ 2 := neg_sq _
    nlinarith
  · nlinarith
  · nlinarith
  · linarith

/-- The two new edges with their leaves and disk-leaves. -/
def twoEdges : GraphClasper stdOr twoLines :=
  (halfEdge false).sum (halfEdge true) ⟨_, _, _, _, isSurgeryTube_leafEdge.map _ _ _ _ _,
    isSurgeryTube_leafEdge.map _ _ _ _ _, by
      rw [disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      exact half_ne hp hq e.symm⟩

/-! ### The pieces of the example -/

/-- The stretch carries the standard band onto a longer one. -/
theorem bandStretch_image_stdBand {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : bandStretch a b '' stdBand =
    {p | p.1 = 0 ∧ 2 + b ≤ p.2.re ∧ p.2.re ≤ 16 / 5 + a + b ∧ |p.2.im| ≤ 21 / 10} := by
  have h0 : (2 : ℝ) + a * Real.smoothTransition (2 - 2) + b = 2 + b := by
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero, add_zero]
  have h1 : (16 / 5 : ℝ) + a * Real.smoothTransition (16 / 5 - 2) + b = 16 / 5 + a + b := by
    rw [Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
  have hm := (strictMono_bandStretch ha b).monotone
  ext p
  constructor
  · rintro ⟨q, ⟨h2, h3, h4, h5⟩, rfl⟩
    refine ⟨h2, ?_, ?_, ?_⟩
    · rw [bandStretch, updRe_snd_re, ← h0]
      exact hm h3
    · rw [bandStretch, updRe_snd_re, ← h1]
      exact hm h4
    · rwa [bandStretch, updRe_snd_im]
  · rintro ⟨h2, h3, h4, h5⟩
    have hc : Continuous fun x : ℝ => x + a * Real.smoothTransition (x - 2) + b :=
      (continuous_id.add (continuous_const.mul (Real.smoothTransition.continuous.comp
        (continuous_id.sub continuous_const)))).add continuous_const
    obtain ⟨x, ⟨hx, hx'⟩, e⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 16 / 5)
      hc.continuousOn (show p.2.re ∈ Icc _ _ from ⟨h0.trans_le h3, h4.trans_eq h1.symm⟩)
    refine ⟨(0, ⟨x, p.2.im⟩), ⟨rfl, hx, hx', h5⟩, prod_complex_ext h2.symm ?_ ?_⟩
    · rw [bandStretch, updRe_snd_re]
      exact e
    · rw [bandStretch, updRe_snd_im]

theorem re_le_two_of_mem_stdDisc {p : ℝ × ℂ} (hp : p ∈ stdDisc) : p.2.re ≤ 2 := by
  have h := hp.2.2 0
  rwa [slotDir_zero, map_one, one_mul] at h

theorem holeStretch_mem_stdDisc {p : ℝ × ℂ} (hp : p ∈ stdDisc) : holeStretch p ∈ stdDisc := by
  rcases le_total 2 ‖p.2‖ with h | h
  · rwa [holeStretch_of_two_le h]
  · have h1 : ‖(holeStretch p).2‖ ≤ 2 := by
      rw [norm_holeStretch]
      exact (strictMono_holeProfile.monotone h).trans_eq (holeProfile_of_two_le le_rfl)
    have h2 := stdDisc_mem_of_norm_le_two h1
    rwa [← hp.1] at h2

/-- The annulus with the wide hole is the image of the standard annulus. -/
theorem exists_holeStretch {z : ℂ} (hz : ((0 : ℝ), z) ∈ stdDisc) (h : 19 / 10 ≤ ‖z‖) :
    ∃ q ∈ stdAnnulus, holeStretch q = (0, z) := by
  rcases le_total 2 ‖z‖ with h2 | h2
  · exact ⟨(0, z), ⟨hz, by linarith⟩, holeStretch_of_two_le h2⟩
  · have hη := exists_holeProfile.choose_spec
    obtain ⟨t, ⟨ht, ht'⟩, e⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 2)
      hη.1.continuous.continuousOn (show ‖z‖ ∈ Icc _ _ from
        ⟨hη.2.2.2.2.1.trans_le h, h2.trans_eq (hη.2.2.2.1 2 le_rfl).symm⟩)
    have hz0 : 0 < ‖z‖ := by linarith
    have ht0 : 0 < t := by linarith
    have hn : ‖((t / ‖z‖ : ℝ) : ℂ) * z‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hz0.ne']
    refine ⟨(0, ((t / ‖z‖ : ℝ) : ℂ) * z), ⟨stdDisc_mem_of_norm_le_two (hn.trans_le ht'),
      ht.trans_eq hn.symm⟩, Prod.ext rfl ?_⟩
    change ((holeProfile ‖((t / ‖z‖ : ℝ) : ℂ) * z‖ / ‖((t / ‖z‖ : ℝ) : ℂ) * z‖ : ℝ) : ℂ) * _ = z
    rw [hn, ← mul_assoc, ← Complex.ofReal_mul, show holeProfile t = ‖z‖ from e,
      show ‖z‖ / t * (t / ‖z‖) = 1 by field_simp, Complex.ofReal_one, one_mul]

/-- The leaf of the half `b` is the new leaf `b`. -/
theorem half_image_stdAnnulus (b : Bool) : half b '' stdAnnulus = cutLeaf b := by
  have key : ∀ p ∈ stdDisc, tilt (turnAbout (-1) (bandStretch 2 0 p)) =
      ((-1 - p.2).im / 4, -1 - p.2) := fun p hp => by
    have h := re_le_two_of_mem_stdDisc hp
    rw [bandStretch_of_le _ _ h]
    refine Prod.ext ?_ ?_
    · change p.1 / 100 + Real.smoothTransition ((-1 - (p.2 + ((0 : ℝ) : ℂ))).re + 4) *
        ((-1 - (p.2 + ((0 : ℝ) : ℂ))).im / 4) = _
      rw [Complex.ofReal_zero, add_zero, hp.1, zero_div, zero_add,
        Real.smoothTransition.one_of_one_le, one_mul]
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re]
      linarith
    · change -1 - (p.2 + ((0 : ℝ) : ℂ)) = _
      rw [Complex.ofReal_zero, add_zero]
  rw [show half b = cutTurn b ∘ fun p => tilt (turnAbout (-1) (bandStretch 2 0 (holeStretch p)))
    from rfl, image_comp, cutLeaf]
  congr 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h1 := holeStretch_mem_stdDisc hq.1
    beta_reduce
    rw [key _ h1]
    refine ⟨rfl, ?_, ?_⟩
    · rw [show -((-1 - (holeStretch q).2) + 1) = (holeStretch q).2 by ring]
      rwa [← h1.1]
    · rw [show (-1 - (holeStretch q).2) + 1 = -(holeStretch q).2 by ring, norm_neg,
        norm_holeStretch]
      exact exists_holeProfile.choose_spec.2.2.2.2.1.symm.trans_le
        (strictMono_holeProfile.monotone hq.2)
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨q, hq, e⟩ := exists_holeStretch h2 (by rwa [norm_neg])
    refine ⟨q, hq, ?_⟩
    beta_reduce
    rw [e, key _ h2, show -1 - -(p.2 + 1) = p.2 by ring]
    exact Prod.ext h1.symm rfl

/-- The edge of the half `b` leads from the disk-leaf through the stub `b`. -/
theorem half_image_stdBand (b : Bool) : half b '' stdBand =
    cutTurn b '' {p | p.1 = tiltHeight p.2 ∧ -(31 / 5) ≤ p.2.re ∧ p.2.re ≤ -3 ∧
      |p.2.im| ≤ 21 / 10} := by
  have h0 : (fun p => tilt (turnAbout (-1) (bandStretch 2 0 (holeStretch p)))) '' stdBand =
      (tilt ∘ turnAbout (-1)) '' (bandStretch 2 0 '' stdBand) := by
    rw [← image_comp]
    refine image_congr fun p hp => ?_
    have h1 : 2 ≤ ‖p.2‖ := hp.2.1.trans (Complex.re_le_norm _)
    rw [holeStretch_of_two_le h1]
    rfl
  rw [show half b = cutTurn b ∘ fun p => tilt (turnAbout (-1) (bandStretch 2 0 (holeStretch p)))
    from rfl, image_comp, h0, bandStretch_image_stdBand zero_le_two]
  congr 1
  ext p
  constructor
  · rintro ⟨q, ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change q.1 / 100 + tiltHeight (-1 - q.2) = tiltHeight (-1 - q.2)
      rw [h1, zero_div, zero_add]
    · change -(31 / 5) ≤ (-1 - q.2).re
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re]
      linarith
    · change (-1 - q.2).re ≤ -3
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re]
      linarith
    · change |(-1 - q.2).im| ≤ 21 / 10
      rwa [Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, zero_sub, abs_neg]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(0, -1 - p.2), ⟨rfl, ?_, ?_, ?_⟩, Prod.ext ?_ ?_⟩
    · change 2 + 0 ≤ (-1 - p.2).re
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re]
      linarith
    · change (-1 - p.2).re ≤ 16 / 5 + 2 + 0
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re]
      linarith
    · change |(-1 - p.2).im| ≤ 21 / 10
      rwa [Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, zero_sub, abs_neg]
    · change (0 : ℝ) / 100 + tiltHeight (-1 - (-1 - p.2)) = p.1
      rw [zero_div, zero_add, sub_sub_cancel, h1]
    · exact sub_sub_cancel _ _

/-- The disk-leaf of the half `b` is a disk-leaf of the long edge. -/
theorem half_image_stdFlip_stdDisc (b : Bool) : half b '' (stdFlip false '' stdDisc) =
    bandStretch (56 / 5) (-(41 / 5)) '' ((if b then stdFlip false else id) '' stdDisc) := by
  rw [← image_comp, ← image_comp]
  refine image_congr fun p hp => ?_
  have h := re_le_two_of_mem_stdDisc hp
  have h1 : 16 / 5 ≤ (26 / 5 - p.2).re := by
    rw [Complex.sub_re]
    norm_num
    linarith
  have h2 : tilt (turnAbout (-1) (bandStretch 2 0 (holeStretch (stdFlip false p)))) =
      (0, p.2 - 41 / 5) := by
    rw [stdFlip_false, holeStretch_of_two_le
      (le_trans (by linarith) (Complex.re_le_norm (26 / 5 - p.2))),
      bandStretch_of_ge _ _ (by change 3 ≤ (26 / 5 - p.2).re; linarith)]
    have e : -1 - ((26 / 5 - p.2) + ((2 + 0 : ℝ) : ℂ)) = p.2 - 41 / 5 := by
      push_cast
      ring
    refine Prod.ext ?_ e
    change p.1 / 100 + tiltHeight (-1 - ((26 / 5 - p.2) + ((2 + 0 : ℝ) : ℂ))) = 0
    rw [e, hp.1, tiltHeight, Real.smoothTransition.zero_of_nonpos, zero_mul, zero_div, zero_add]
    rw [Complex.sub_re]
    norm_num
    linarith
  cases b
  · change tilt (turnAbout (-1) (bandStretch 2 0 (holeStretch (stdFlip false p)))) =
      bandStretch (56 / 5) (-(41 / 5)) p
    rw [h2, bandStretch_of_le _ _ h, hp.1]
    push_cast
    rw [sub_eq_add_neg]
  · change cutTurn true (tilt (turnAbout (-1) (bandStretch 2 0 (holeStretch (stdFlip false p))))) =
      bandStretch (56 / 5) (-(41 / 5)) (stdFlip false p)
    rw [h2, stdFlip_false, bandStretch_of_ge _ _ (by change 3 ≤ (26 / 5 - p.2).re; linarith), hp.1]
    refine Prod.ext rfl ?_
    change -(p.2 - 41 / 5) = 26 / 5 - p.2 + _
    push_cast
    ring

/-- The long edge in the example. -/
theorem longEdge_edge (e : Fin 1) : longEdge.edge e =
    {p | p.1 = 0 ∧ |p.2.re| ≤ 31 / 5 ∧ |p.2.im| ≤ 21 / 10} := by
  change bandStretch (56 / 5) (-(41 / 5)) '' stdBand = _
  rw [bandStretch_image_stdBand (by norm_num)]
  ext p
  simp only [mem_ofPred_eq, abs_le]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, ⟨by linarith, by linarith⟩, h4⟩
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨h1, by linarith, by linarith, h4⟩

theorem isWindowChart_id : IsWindowChart stdOr (id : ℝ × ℂ → ℝ × ℂ) :=
  ⟨contMDiffOn_id, injOn_id _, fun p _ => Manifold.Orientation.preservesAt_id stdOr p⟩

theorem longEdge_carrier : longEdge.carrier = bandStretch (56 / 5) (-(41 / 5)) ''
    (stdDisc ∪ stdFlip false '' stdDisc ∪ stdBand) :=
  (GraphClasper.carrier_map _ _ _ _ _ _).trans
    (congrArg _ (edgeTree_carrier stdLines exChart_mem_stdLines))

theorem halfEdge_leaf (b : Bool) (l : Fin 1) : (halfEdge b).leaf l = cutLeaf b :=
  (congrArg (half b '' ·) (leafEdge_leaf l)).trans (half_image_stdAnnulus b)

theorem halfEdge_diskLeaf (b : Bool) (d : Fin 1) : (halfEdge b).diskLeaf d =
    bandStretch (56 / 5) (-(41 / 5)) '' ((if b then stdFlip false else id) '' stdDisc) :=
  (congrArg (half b '' ·) (leafEdge_diskLeaf d)).trans (half_image_stdFlip_stdDisc b)

theorem halfEdge_edge (b : Bool) (e : Fin 1) : (halfEdge b).edge e =
    cutTurn b '' {p | p.1 = tiltHeight p.2 ∧ -(31 / 5) ≤ p.2.re ∧ p.2.re ≤ -3 ∧
      |p.2.im| ≤ 21 / 10} :=
  (congrArg (half b '' ·) (leafEdge_edge e)).trans (half_image_stdBand b)

/-- The pieces of one kind of the two halves. -/
theorem range_append_const {S : Bool → Set (ℝ × ℂ)} {u v : Fin 1 → Set (ℝ × ℂ)}
    (hu : ∀ i, u i = S false) (hv : ∀ i, v i = S true) : range (Fin.append u v) = range S := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact ⟨false, by rw [Fin.append_left, hu]⟩
    | right i => exact ⟨true, by rw [Fin.append_right, hv]⟩
  · rintro ⟨b, rfl⟩
    cases b
    · exact ⟨Fin.castAdd 1 0, by rw [Fin.append_left, hu]⟩
    · exact ⟨Fin.natAdd 1 0, by rw [Fin.append_right, hv]⟩

end

end Published5.EdgeCutSanity
