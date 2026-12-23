import Canon.Other.Proofs.Lemmas.Analysis.PeriodicGluing
import Canon.Other.Proofs.Lemmas.Skein.Slide.CornerArcs
import Canon.Other.Proofs.Lemmas.Skein.Slide.PlumbedSides
import Canon.Other.Proofs.Lemmas.Skein.Slide.TorusLinking
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Basic

/-!
# The diagonal as a staircase along the two plumbed tubes

In an embedded thickened punctured torus the diagonal at height `3/4` moves, above the longitude at
height `1/4`, to a staircase at height `1/2` that follows the two axes with rounded corners. In the
plumbing at a band that is the curve that runs along the finger and along the side `x = 1`, with
the two rounded corners at their crossing.

## Main definitions

* `Canon.Skein.Slide.stairLengths`: the staircase in the two lengths.
* `Canon.Skein.Slide.stairLayer`: the curves of the family.

## Main results

* `Canon.Skein.Slide.SlideData.stairLayer_one`: the staircase is the plumbing of `stairLengths`.
* `Canon.Skein.Slide.SlideData.plumb_stair_top`, `Canon.Skein.Slide.SlideData.plumb_stair_bottom`,
  `Canon.Skein.Slide.SlideData.plumb_stair_finger`, `Canon.Skein.Slide.SlideData.plumb_stair_side`:
  its parts.
-/

noncomputable section

open Real Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Slide

open Torus WritheForm

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### The staircase -/

/-- Half the gap between the two lengths along the staircase, over one period. -/
def stairRaw (σ t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then roundAbs σ t
  else if t ≤ 3 / 4 then 1 / 2 - roundAbs σ (t - 1 / 2) else roundAbs σ (t - 1)

/-- Half the gap between the two lengths along the staircase. -/
def stairShare (σ : ℝ) : ℝ → ℝ := periodicContinuation one_pos (stairRaw σ)

/-- The staircase in the two lengths. -/
def stairLengths (σ t : ℝ) : ℝ × ℝ := (t - stairShare σ t, t + stairShare σ t)

lemma periodic_stairShare (σ : ℝ) : Periodic (stairShare σ) 1 :=
  periodicContinuation_periodic one_pos _

lemma stairLengths_add_int (σ t : ℝ) (n : ℤ) :
    stairLengths σ (t + n) = ((stairLengths σ t).1 + n, (stairLengths σ t).2 + n) := by
  have h : stairShare σ (t + n) = stairShare σ t := by
    simpa using ((periodic_stairShare σ).int_mul n) t
  simp only [stairLengths, h, Prod.mk.injEq]
  constructor <;> ring

variable {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1 / 8)
include hσ hσ'

lemma stairRaw_eventually : ∀ᶠ t in 𝓝 (0 : ℝ), stairRaw σ (t + 1) = stairRaw σ t := by
  filter_upwards [Ioo_mem_nhds (show -(1 / 4) < (0 : ℝ) by norm_num)
    (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
  rw [stairRaw, if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1]), stairRaw,
    if_pos ht.2.le]
  ring_nf

lemma contDiff_stairShare : ContDiff ℝ ∞ (stairShare σ) := by
  refine contDiff_periodicContinuation one_pos ?_ (stairRaw_eventually hσ hσ')
  refine contDiff_ite_le (contDiff_roundAbs σ) (contDiff_ite_le
    (contDiff_const.sub ((contDiff_roundAbs σ).comp (contDiff_id.sub contDiff_const)))
    ((contDiff_roundAbs σ).comp (contDiff_id.sub contDiff_const)) ?_) ?_
  · filter_upwards [Ioo_mem_nhds (show 3 / 4 - 1 / 8 < (3 / 4 : ℝ) by norm_num)
      (show (3 / 4 : ℝ) < 3 / 4 + 1 / 8 by norm_num)] with t ht
    change 1 / 2 - roundAbs σ (t - 1 / 2) = roundAbs σ (t - 1)
    rw [roundAbs_of_le hσ, roundAbs_of_le hσ, abs_of_nonneg (by linarith [ht.1]),
      abs_of_nonpos (by linarith [ht.2])]
    · ring
    · rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
    · rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
  · filter_upwards [Ioo_mem_nhds (show 1 / 4 - 1 / 8 < (1 / 4 : ℝ) by norm_num)
      (show (1 / 4 : ℝ) < 1 / 4 + 1 / 8 by norm_num)] with t ht
    change roundAbs σ t = if t ≤ 3 / 4 then 1 / 2 - roundAbs σ (t - 1 / 2) else roundAbs σ (t - 1)
    rw [if_pos (by linarith [ht.2]), roundAbs_of_le hσ, roundAbs_of_le hσ,
      abs_of_nonneg (by linarith [ht.1]), abs_of_nonpos (by linarith [ht.2])]
    · ring
    · rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
    · rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]

/-- The share near the integer corners. -/
lemma stairShare_near {t : ℝ} (h : |t| ≤ 1 / 4) : stairShare σ t = roundAbs σ t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_or_gt 0 t with ht | ht
  · rw [stairShare, periodicContinuation_eq one_pos _ ⟨ht, by linarith⟩, stairRaw, if_pos h2]
  · rw [← periodic_stairShare σ t, stairShare,
      periodicContinuation_eq one_pos _ ⟨by linarith, by linarith⟩, stairRaw,
      if_neg (by linarith)]
    split_ifs with h3
    · rw [show t + 1 - 1 / 2 = t + 1 / 2 by ring, show t = -(1 / 4) by linarith]
      norm_num
      rw [roundAbs_of_le hσ (by norm_num; linarith), roundAbs_of_le hσ (by norm_num; linarith)]
      norm_num
    · rw [add_sub_cancel_right]

/-- The share near the other corners. -/
lemma stairShare_near_half {t : ℝ} (h : |t - 1 / 2| ≤ 1 / 4) :
    stairShare σ t = 1 / 2 - roundAbs σ (t - 1 / 2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [stairShare, periodicContinuation_eq one_pos _ ⟨by linarith, by linarith⟩, stairRaw]
  split_ifs with h3 h4
  · rw [show t = 1 / 4 by linarith]
    norm_num
    rw [roundAbs_of_le hσ (by norm_num; linarith), roundAbs_of_le hσ (by norm_num; linarith)]
    norm_num
  · rfl
  · linarith

lemma stairShare_mem (t : ℝ) : stairShare σ t ∈ Ioo (0 : ℝ) (1 / 2) := by
  obtain ⟨u, hu, e⟩ := (periodic_stairShare σ).exists_mem_Ico one_pos t (-(1 / 4))
  rw [e]
  rcases le_or_gt u (1 / 4) with h | h
  · rw [stairShare_near hσ hσ' (abs_le.2 ⟨hu.1, h⟩)]
    exact ⟨roundAbs_pos hσ u,
      (roundAbs_le hσ (r := 1 / 4) (by linarith) (abs_le.2 ⟨hu.1, h⟩)).trans_lt (by norm_num)⟩
  · have h' : |u - 1 / 2| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith [hu.2]⟩
    have := roundAbs_pos hσ (u - 1 / 2)
    have := roundAbs_le hσ (r := 1 / 4) (by linarith) h'
    rw [stairShare_near_half hσ hσ' h']
    constructor <;> linarith

omit hσ hσ'

/-- The rounding scales. -/
lemma stairLengths_scale {k : ℝ} (hk : k ≠ 0) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1 / 8)
    (hkσ : 0 < k * σ) (hkσ' : k * σ < 1 / 8) {t : ℝ} (ht : |t| ≤ 1 / 4) (ht' : |k * t| ≤ 1 / 4) :
    stairLengths (k * σ) (k * t) = (k * (stairLengths σ t).1, k * (stairLengths σ t).2) := by
  simp only [stairLengths, stairShare_near hσ hσ' ht, stairShare_near hkσ hkσ' ht',
    roundAbs_scale hk, mul_sub, mul_add]

/-! ### The family of layers -/

/-- The share of the family at the time `s`, from that of the diagonal to the staircase. -/
def layerShare (σ s t : ℝ) : ℝ :=
  (1 - smoothTransition s) * (1 / 4) + smoothTransition s * stairShare σ t

/-- The angles of the family. -/
def layerAngles (σ s t : ℝ) : ℝ × ℝ :=
  (2 * π * (t - layerShare σ s t), 2 * π * (t + layerShare σ s t))

/-- The height of the family. -/
def layerHeight (s : ℝ) : ℝ := 3 / 4 - smoothTransition s / 4

/-- The family of layers from the diagonal to the staircase. -/
def stairLayer (Ψ : punctured × openUnitInterval → E) (σ s t : ℝ) : E :=
  Ψ (toPunctured (layerAngles σ s t), toHeight (layerHeight s))

lemma layerHeight_mem (s : ℝ) : layerHeight s ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
  have := smoothTransition.nonneg s
  have := smoothTransition.le_one s
  simp only [layerHeight, mem_Icc]
  constructor <;> linarith

lemma layerHeight_mem' (s : ℝ) : layerHeight s ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := layerHeight_mem s
  constructor <;> linarith

lemma periodic_layerShare (σ s : ℝ) : Periodic (layerShare σ s) 1 := fun t => by
  simp only [layerShare, periodic_stairShare σ t]

include hσ hσ'

lemma layerShare_mem (s t : ℝ) : layerShare σ s t ∈ Ioo (0 : ℝ) (1 / 2) := by
  obtain ⟨h0, h1⟩ := stairShare_mem hσ hσ' t
  have a := smoothTransition.nonneg s
  have b := smoothTransition.le_one s
  simp only [layerShare, mem_Ioo]
  rcases a.eq_or_lt with h | h
  · rw [← h]; norm_num
  · have := mul_pos h h0
    have := mul_lt_mul_of_pos_left h1 h
    constructor <;> linarith

lemma contDiff_layerAngles : ContDiff ℝ ∞ (uncurry (layerAngles σ)) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => layerShare σ p.1 p.2 :=
    (((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst))).mul contDiff_const).add
      ((smoothTransition.contDiff.comp contDiff_fst).mul
        ((contDiff_stairShare hσ hσ').comp contDiff_snd))
  exact (contDiff_const.mul (contDiff_snd.sub hs)).prodMk
    (contDiff_const.mul (contDiff_snd.add hs))

lemma layerAngles_mem (s t : ℝ) : angleMap 1 (layerAngles σ s t) ∈ punctured := by
  refine angleMap_mem_punctured fun m n hm hn => ?_
  obtain ⟨h0, h1⟩ := layerShare_mem hσ hσ' s t
  simp only [layerAngles] at hm hn
  have hπ := pi_pos
  have e : ((n - m : ℤ) : ℝ) = 2 * layerShare σ s t := by
    push_cast
    nlinarith
  have h2 : ((0 : ℤ) : ℝ) < ((n - m : ℤ) : ℝ) := by rw [e]; push_cast; linarith
  have h3 : ((n - m : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by rw [e]; push_cast; linarith
  have := Int.cast_lt.1 h2
  have := Int.cast_lt.1 h3
  omega

lemma isAngleLink_layerAngles (s : ℝ) :
    IsAngleLink (n := 1) (fun _ => layerAngles σ s) fun _ _ => layerHeight s := by
  have hs : ContDiff ℝ ∞ (layerAngles σ s) :=
    (contDiff_layerAngles hσ hσ').comp ((contDiff_const (c := s)).prodMk contDiff_id)
  refine ⟨fun _ => hs, fun _ => contDiff_const, fun _ _ => layerHeight_mem' s, fun _ t => ?_,
    fun _ _ => rfl, fun i j x y hxy _ => ⟨Subsingleton.elim i j, ?_⟩, fun _ t h => ?_⟩
  · refine angleMap_one_eq_iff.2 ⟨⟨1, ?_⟩, 1, ?_⟩ <;>
    · simp only [layerAngles, periodic_layerShare σ s t]; push_cast; ring
  · obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 hxy
    simp only [layerAngles] at hm hn
    have hπ := pi_pos
    have e1 : x - layerShare σ s x - (y - layerShare σ s y) = m := by nlinarith
    have e2 : x + layerShare σ s x - (y + layerShare σ s y) = n := by nlinarith
    obtain ⟨a0, a1⟩ := layerShare_mem hσ hσ' s x
    obtain ⟨b0, b1⟩ := layerShare_mem hσ hσ' s y
    have h2 : ((-1 : ℤ) : ℝ) < ((n - m : ℤ) : ℝ) := by push_cast; linarith
    have h3 : ((n - m : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 h2
    have := Int.cast_lt.1 h3
    obtain rfl : n = m := by omega
    exact ⟨-n, by push_cast; linarith⟩
  · have hd := (hs.differentiable (by simp) t).hasDerivAt
    rw [h] at hd
    have h1 : HasDerivAt (fun x => (layerAngles σ s x).1 + (layerAngles σ s x).2) 0 t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        |>.comp_hasDerivAt t hd).congr_deriv (map_zero _)
    have h2 : HasDerivAt (fun x : ℝ => 4 * π * x) (4 * π) t := by
      simpa using (hasDerivAt_id' t).const_mul (4 * π)
    have := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      simp [layerAngles]; ring))
    linarith [pi_pos]

variable {Ψ : punctured × openUnitInterval → E}

/-- The family is smooth. -/
lemma contDiff_stairLayer (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) :
    ContDiff ℝ ∞ (uncurry (stairLayer Ψ σ)) := by
  have hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ fun p : ℝ × ℝ => toHeight (layerHeight p.1) := by
    refine contMDiff_iff_val.2 ?_
    rw [show (fun p : ℝ × ℝ => ((toHeight (layerHeight p.1) : openUnitInterval) : ℝ)) =
      fun p => layerHeight p.1 from funext fun p => coe_toHeight (layerHeight_mem' _)]
    exact ((contDiff_const.sub (smoothTransition.contDiff.div_const _)).comp contDiff_fst).contMDiff
  exact (hΨ.comp ((contMDiff_toPunctured (contDiff_layerAngles hσ hσ').contMDiff
    fun p => layerAngles_mem hσ hσ' p.1 p.2).prodMk hh)).contDiff

/-- Every member is an embedded closed curve. -/
lemma stairLayer_embedded (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ)
    (hinj : Injective Ψ)
    (himm : ∀ x, Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) Ψ x)) (s : ℝ) :
    Periodic (stairLayer Ψ σ s) 1 ∧ (∀ t, deriv (stairLayer Ψ σ s) t ≠ 0) ∧
      ∀ x y, stairLayer Ψ σ s x = stairLayer Ψ σ s y → ∃ k : ℤ, y = x + k := by
  set F := toSpatial ((puncturedLink 1 one_ne_zero (isAngleLink_layerAngles hσ hσ' s)
    fun _ t => layerAngles_mem hσ hσ' s t).map hΨ hinj himm)
  have e : F.curve (0 : Fin 1) = stairLayer Ψ σ s := rfl
  exact ⟨e ▸ F.periodic _, fun t => e ▸ F.deriv_ne_zero (0 : Fin 1) t,
    fun x y h => (F.eq_imp (0 : Fin 1) (0 : Fin 1) x y (by rw [e]; exact h)).2⟩

omit hσ hσ' in
/-- The family stays above the layers at height `1/4`. -/
lemma stairLayer_ne (hinj : Injective Ψ) (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured)
    (s t u : ℝ) : stairLayer Ψ σ s t ≠ layer Ψ γ (1 / 4) u := fun h => by
  have h2 := congrArg Subtype.val (Prod.ext_iff.1 (hinj h)).2
  rw [coe_toHeight (layerHeight_mem' s), coe_toHeight (by norm_num : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1)]
    at h2
  linarith [(layerHeight_mem s).1]

omit hσ hσ' in
/-- The family starts at the diagonal. -/
lemma stairLayer_zero (Ψ : punctured × openUnitInterval → E) (σ t : ℝ) :
    stairLayer Ψ σ 0 t = layer Ψ x₃ (3 / 4) (t - 1 / 4) := by
  have hz : layerHeight 0 = 3 / 4 := by simp [layerHeight]
  have hv : toPunctured (layerAngles σ 0 t) = x₃ (t - 1 / 4) := by
    refine Subtype.ext ?_
    have e : layerAngles σ 0 t = (2 * π * (t - 1 / 4), π + 2 * π * (t - 1 / 4)) := by
      simp only [layerAngles, layerShare, smoothTransition.zero, Prod.mk.injEq]
      constructor <;> ring
    rw [e, coe_toPunctured (coe_x₃ (t - 1 / 4) ▸ (x₃ (t - 1 / 4)).2), coe_x₃]
  rw [stairLayer, layer, hz, hv]

omit hσ hσ'

/-! ### The staircase in the plumbing at a band -/

namespace SlideData

variable {S : Set E} (D : SlideData S) {η δ : ℝ}

/-- The staircase in the plumbing of the two tubes at the band. -/
def plumbStair (η δ σ t : ℝ) : E :=
  plumb D.sideTube (D.fingerTube η) δ (stairLengths σ t, 0)

lemma periodic_plumbStair (hη : η ∈ Ioc (0 : ℝ) 2) (δ σ : ℝ) :
    Periodic (D.plumbStair η δ σ) 1 := fun t => by
  rw [plumbStair, plumbStair, show t + 1 = t + ((1 : ℤ) : ℝ) by simp, stairLengths_add_int]
  exact (D.isPlumbed hη).plumb_add_int δ _ _ 0 1 1

lemma plumb_near (hδ : 0 < δ) (hδ' : δ ≤ 1 / 256) {a c : ℝ} (ha : |a| ≤ 1 / 256)
    (hc : |c| < δ) :
    plumb D.sideTube (D.fingerTube η) δ ((a, c), 0) = D.φ (squareMap ((a, c), 0)) := by
  have hn : nearInt c = c := by
    rw [nearInt_of_abs_sub_lt (k := 0) (by rw [Int.cast_zero, sub_zero]; linarith), Int.cast_zero,
      sub_zero]
  simp only [plumb, hn, if_pos hc]
  rw [sideTube, IsBlendable.near ha]
  simp [sideLocal, crossingChart]

lemma plumb_side (hδ : 0 < δ) (a : ℝ) :
    plumb D.sideTube (D.fingerTube η) δ ((a, 0), 0) = D.b (a + 3 / 16) := by
  simp only [plumb, show nearInt (0 : ℝ) = 0 by simp [nearInt], abs_zero, if_pos hδ, neg_zero]
  simpa using D.sideTube_line a 0

lemma plumb_finger (hη : η ∈ Ioc (0 : ℝ) 2) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 256) (c : ℝ) :
    plumb D.sideTube (D.fingerTube η) δ ((0, c), 0) = D.fingerPath η 1 (c + 1 / 16) := by
  by_cases hc : |nearInt c| < δ
  · have e := D.plumb_near (η := η) hδ hδ' (a := 0) (by norm_num) (c := nearInt c) hc
    have h := (D.isPlumbed hη).plumb_add_int δ 0 (nearInt c) 0 0 (round c)
    rw [show nearInt c + (round c : ℝ) = c by rw [nearInt]; ring, Int.cast_zero, add_zero] at h
    rw [h, e, ← (D.finger_near η (u := nearInt c) (by linarith)).1, nearInt,
      show c - (round c : ℝ) + 1 / 16 = c + 1 / 16 - (round c : ℤ) * 1 by ring,
      (D.periodic_fingerPath η 1).sub_int_mul_eq]
  · simp only [plumb, if_neg hc, show nearInt (0 : ℝ) = 0 by simp [nearInt]]
    simpa using D.fingerTube_line η c 0

/-- On the closed quarter the bent finger is read in the chart. -/
lemma fingerPath_of_mem (η : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 4)) :
    D.fingerPath η 1 u = D.φ (fingerCurve η 1 (16 * u - 2)) := by
  rcases hu.2.eq_or_lt with h | h
  · have hfr : ¬Int.fract u < 1 / 4 := by
      rw [h, Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩]; norm_num
    rw [fingerPath, periodicPatch, if_neg hfr, (D.side_a u hu).1,
      fingerCurve_of_ends η 1 (.inr (by linarith))]
  · exact periodicPatch_of_mem ⟨hu.1, h⟩

lemma squareMap_eq_squarePlane (v : ℝ × ℝ) :
    squareMap (v, 0) = !₂[(squarePlane v).1, (squarePlane v).2, 0] := rfl

/-- Along the side: the staircase between the corners. -/
lemma plumb_stair_side (hη : η ∈ Ioc (0 : ℝ) 2) (hδ : 0 < δ) {σ : ℝ} (hσ : 0 < σ)
    (hσ' : σ < 1 / 8) {t : ℝ} (ht : t ∈ Icc (1 / 2 + σ) (1 - σ)) :
    D.plumbStair η δ σ t = D.b (2 * t + 3 / 16) := by
  have hper : D.b (2 * t + 3 / 16) = D.b (2 * (t - 1) + 3 / 16) := by
    rw [show 2 * t + 3 / 16 = 2 * (t - 1) + 3 / 16 + (2 : ℤ) * 1 by push_cast; ring]
    exact (D.periodic_b.int_mul 2) _
  have hp := (D.periodic_plumbStair hη δ σ).sub_eq t
  rcases le_or_gt t (3 / 4) with h | h
  · have hA : stairShare σ t = 1 - t := by
      rw [stairShare_near_half hσ hσ' (abs_le.2 ⟨by linarith [ht.1], by linarith⟩),
        roundAbs_of_le hσ (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]),
        abs_of_nonneg (by linarith [ht.1])]
      ring
    rw [plumbStair, stairLengths, hA, show (t - (1 - t), t + (1 - t)) =
      (2 * t - 1 + ((0 : ℤ) : ℝ), (0 : ℝ) + ((1 : ℤ) : ℝ)) by ext <;> push_cast <;> ring,
      (D.isPlumbed hη).plumb_add_int, D.plumb_side hδ, show 2 * t - 1 + 3 / 16 =
      2 * t + 3 / 16 - 1 by ring, D.periodic_b.sub_eq]
  · rw [← hp, hper, plumbStair, stairLengths,
      stairShare_near hσ hσ' (abs_le.2 ⟨by linarith, by linarith [ht.2]⟩),
      roundAbs_of_le hσ (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]),
      abs_of_nonpos (by linarith [ht.2]),
      show (t - 1 - -(t - 1), t - 1 + -(t - 1)) = (2 * (t - 1), (0 : ℝ)) by ext <;> ring,
      D.plumb_side hδ]

/-- Along the finger: the staircase between the corners. -/
lemma plumb_stair_finger (hη : η ∈ Ioc (0 : ℝ) 2) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 256) {σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1 / 8) {t : ℝ} (ht : t ∈ Icc σ (1 / 2 - σ)) :
    D.plumbStair η δ σ t = D.fingerPath η 1 (2 * t + 1 / 16) := by
  have hA : stairShare σ t = t := by
    rcases le_or_gt t (1 / 4) with h | h
    · rw [stairShare_near hσ hσ' (abs_le.2 ⟨by linarith [ht.1], h⟩),
        roundAbs_of_le hσ (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1),
        abs_of_nonneg (by linarith [ht.1])]
    · rw [stairShare_near_half hσ hσ' (abs_le.2 ⟨by linarith, by linarith [ht.2]⟩),
        roundAbs_of_le hσ (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]),
        abs_of_nonpos (by linarith [ht.2])]
      ring
  rw [plumbStair, stairLengths, hA, sub_self, show t + t = 2 * t by ring,
    D.plumb_finger hη hδ hδ']

/-- **The upper corner of the staircase** in the chart of the band. -/
theorem plumb_stair_top (hη : η ∈ Ioc (0 : ℝ) 2) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 256) {σ : ℝ}
    (hσ : 0 < σ) (hσδ : 4 * σ < δ) {t : ℝ} (ht : |t| ≤ 3 / 32) :
    D.plumbStair η δ σ t = D.φ !₂[(squarePlane (t - roundAbs σ t, t + roundAbs σ t)).1,
      (squarePlane (t - roundAbs σ t, t + roundAbs σ t)).2,
      fingerHeight η (-1 + 16 * (t + roundAbs σ t))] := by
  obtain ⟨t0, t1⟩ := abs_le.1 ht
  rw [plumbStair, stairLengths, stairShare_near hσ (by linarith) (ht.trans (by norm_num))]
  rcases le_or_gt |t| σ with hs | hs
  · have hG := roundAbs_le hσ le_rfl hs
    have hG0 := roundAbs_pos hσ t
    obtain ⟨s0, s1⟩ := abs_le.1 hs
    rw [D.plumb_near hδ hδ' (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by linarith, by linarith⟩), squareMap_eq_squarePlane,
      fingerHeight_of_nonpos (by linarith)]
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at hs
    rw [roundAbs_of_le hσ (by rw [abs_of_nonneg h]; exact hs.le), abs_of_nonneg h, sub_self,
      D.plumb_finger hη hδ hδ', D.fingerPath_of_mem η ⟨by linarith, by linarith⟩]
    refine congrArg D.φ ?_
    simp only [fingerCurve, squarePlane]
    ring_nf
  · rw [abs_of_neg h] at hs
    rw [roundAbs_of_le hσ (by rw [abs_of_neg h]; exact hs.le), abs_of_neg h, add_neg_cancel,
      D.plumb_side hδ, (D.side_b _ ⟨by linarith, by linarith⟩).1]
    refine congrArg D.φ ?_
    simp only [squarePlane, mul_zero, add_zero, (fingerBump_eq_two_iff (-1)).2 (.inr rfl),
      fingerHeight_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]
    ext i
    fin_cases i <;> simp <;> ring

/-- **The lower corner of the staircase** in the chart of the band. -/
theorem plumb_stair_bottom (hη : η ∈ Ioc (0 : ℝ) 2) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 256) {σ : ℝ}
    (hσ : 0 < σ) (hσδ : 4 * σ < δ) {t : ℝ} (ht : |t| ≤ 1 / 32) :
    D.plumbStair η δ σ (1 / 2 + t) = D.φ !₂[(squarePlane (t + roundAbs σ t, t - roundAbs σ t)).1,
      (squarePlane (t + roundAbs σ t, t - roundAbs σ t)).2, 0] := by
  obtain ⟨t0, t1⟩ := abs_le.1 ht
  rw [plumbStair, stairLengths, stairShare_near_half hσ (by linarith)
    (by rw [add_sub_cancel_left]; linarith), add_sub_cancel_left,
    show ((1 / 2 : ℝ) + t - (1 / 2 - roundAbs σ t), 1 / 2 + t + (1 / 2 - roundAbs σ t)) =
      (t + roundAbs σ t + ((0 : ℤ) : ℝ), t - roundAbs σ t + ((1 : ℤ) : ℝ)) by
      ext <;> push_cast <;> ring,
    (D.isPlumbed hη).plumb_add_int]
  rcases le_or_gt |t| σ with hs | hs
  · have hG := roundAbs_le hσ le_rfl hs
    have hG0 := roundAbs_pos hσ t
    obtain ⟨s0, s1⟩ := abs_le.1 hs
    rw [D.plumb_near hδ hδ' (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by linarith, by linarith⟩), squareMap_eq_squarePlane]
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at hs
    rw [roundAbs_of_le hσ (by rw [abs_of_nonneg h]; exact hs.le), abs_of_nonneg h, sub_self,
      D.plumb_side hδ, (D.side_b _ ⟨by linarith, by linarith⟩).1]
    refine congrArg D.φ ?_
    simp only [squarePlane, mul_zero, add_zero, (fingerBump_eq_two_iff (-1)).2 (.inr rfl)]
    ext i
    fin_cases i <;> simp <;> ring
  · rw [abs_of_neg h] at hs
    rw [roundAbs_of_le hσ (by rw [abs_of_neg h]; exact hs.le), abs_of_neg h, add_neg_cancel,
      D.plumb_finger hη hδ hδ', D.fingerPath_of_mem η ⟨by linarith, by linarith⟩]
    refine congrArg D.φ ?_
    simp only [fingerCurve, squarePlane]
    rw [fingerHeight_of_nonpos (by linarith)]
    ring_nf

/-- The time of the staircase in the plumbing at the time of the staircase in the angles. -/
def stairTime (ρ t : ℝ) : ℝ := squeeze ρ (4 * π * t) / (4 * π)

/-- The change of parameter to the staircase in the plumbing. -/
def stairReparam {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) : CircleReparam where
  toFun := stairTime ρ
  smooth := ((contDiff_squeeze ρ).comp (contDiff_const.mul contDiff_id)).div_const _
  deriv_pos t := by
    have h : HasDerivAt (stairTime ρ)
        (deriv (squeeze ρ) (4 * π * t) * (4 * π * 1) / (4 * π)) t :=
      ((((contDiff_squeeze ρ).differentiable (by simp) _).hasDerivAt.comp t
        ((hasDerivAt_id' t).const_mul (4 * π))).div_const _)
    rw [h.deriv, mul_one, mul_div_assoc, div_self (by positivity), mul_one]
    exact deriv_squeeze_pos hρ hρ' _
  map_add_one t := by
    simp only [stairTime]
    rw [show 4 * π * (t + 1) = 4 * π * t + ((2 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      squeeze_add_int]
    push_cast
    field_simp
    ring

/-- **The end of the family**: the staircase in the plumbing, in another time. -/
theorem stairLayer_one (hη : η ∈ Ioc (0 : ℝ) 2) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 64)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hρδ : ρ = 4 * π * δ / 3) (t : ℝ) :
    stairLayer (plumbEmbedding D.sideTube (D.fingerTube η) δ) σ 1 t =
      D.plumbStair η δ (ρ * σ) (stairTime ρ t) := by
  have hσ8 : σ < 1 / 8 := by linarith
  have hρσ : ρ * σ < 1 / 8 := by nlinarith
  set Ψ := plumbEmbedding D.sideTube (D.fingerTube η) δ
  have hperiodic : Periodic (fun t => D.plumbStair η δ (ρ * σ) (stairTime ρ t)) 1 := fun x => by
    simp only [show stairTime ρ (x + 1) = stairTime ρ x + 1 from
      (stairReparam hρ hρ').map_add_one x]
    exact D.periodic_plumbStair hη δ _ _
  have hL : Periodic (stairLayer Ψ σ 1) 1 := fun x => by
    refine congrArg (fun z => Ψ (z, toHeight (layerHeight 1))) (Subtype.ext ?_)
    rw [coe_toPunctured (layerAngles_mem hσ hσ8 _ _), coe_toPunctured (layerAngles_mem hσ hσ8 _ _)]
    exact (isAngleLink_layerAngles hσ hσ8 1).periodic (0 : Fin 1) x
  obtain ⟨u, hu, e⟩ := (hL.sub hperiodic).exists_mem_Ico one_pos t (-(1 / 4))
  refine sub_eq_zero.1 (e.trans ?_)
  simp only [Pi.sub_apply, sub_eq_zero]
  set v := stairLengths σ u with hv
  have hang : layerAngles σ 1 u = (2 * π * v.1, 2 * π * v.2) := by
    simp [layerAngles, layerShare, hv, stairLengths]
  have hmem := layerAngles_mem hσ hσ8 1 u
  have hΨ : stairLayer Ψ σ 1 u = plumb D.sideTube (D.fingerTube η) δ
      (((crossLift ρ (layerAngles σ 1 u)).1 / (2 * π),
        (crossLift ρ (layerAngles σ 1 u)).2 / (2 * π)), 0) := by
    simp only [stairLayer, Ψ, plumbEmbedding, ← hρδ]
    rw [crossSquash_eq ρ (coe_toPunctured hmem)]
    refine ((D.isPlumbed hη).plumbTorus_angleCover (_, toHeight (layerHeight 1))).trans ?_
    rw [plumbAngles, coe_toHeight (layerHeight_mem' 1), show layerHeight 1 = 1 / 2 by
      simp [layerHeight]; norm_num]
    norm_num
  rw [hΨ, plumbStair, hang]
  have h2π := two_pi_pos
  have sq_small : ∀ x : ℝ, |4 * π * x| ≤ 3 / 2 → stairTime ρ x = ρ * x := fun x hx => by
    rw [stairTime, squeeze_of_abs_le hx]; field_simp
  have hπ4 := pi_lt_four
  by_cases hcorner : |u| < σ
  · -- the corner at the crossing
    have hG := roundAbs_le hσ le_rfl hcorner.le
    have hG0 := roundAbs_pos hσ u
    obtain ⟨u0, u1⟩ := abs_lt.1 hcorner
    have hv' : v = (u - roundAbs σ u, u + roundAbs σ u) := by
      rw [hv, stairLengths, stairShare_near hσ hσ8 (by linarith)]
    have hb : ∀ x : ℝ, |x| ≤ 2 * σ → |2 * π * x| ≤ 1 / 2 := fun x hx => by
      rw [abs_mul, abs_of_pos h2π]; nlinarith [abs_nonneg x, pi_pos]
    have b1 := hb v.1 (by rw [hv']; exact abs_le.2 ⟨by linarith, by linarith⟩)
    have b2 := hb v.2 (by rw [hv']; exact abs_le.2 ⟨by linarith, by linarith⟩)
    rw [crossLift_of_abs_fst_le b1, squeeze_of_abs_le (b2.trans (by norm_num)),
      sq_small u (by rw [abs_mul, abs_of_pos (by positivity)]; nlinarith [pi_pos]),
      stairLengths_scale hρ.ne' hσ hσ8 (by positivity) hρσ (by linarith)
        (by rw [abs_mul, abs_of_pos hρ]; nlinarith [abs_nonneg u]), hv]
    congr 2
    ext <;> field_simp
  by_cases hcorner' : |u - 1 / 2| < σ
  · -- the other corner
    have hG := roundAbs_le hσ le_rfl hcorner'.le
    have hG0 := roundAbs_pos hσ (u - 1 / 2)
    obtain ⟨u0, u1⟩ := abs_lt.1 hcorner'
    set w := u - 1 / 2 with hw
    have hsh : stairShare σ u = 1 / 2 - roundAbs σ w :=
      stairShare_near_half hσ hσ8 (by linarith)
    have hv' : (2 * π * v.1, 2 * π * v.2) =
        (2 * π * (w + roundAbs σ w), 2 * π * (w - roundAbs σ w)) +
          (((0 : ℤ) : ℝ) * (2 * π), ((1 : ℤ) : ℝ) * (2 * π)) := by
      simp only [hv, stairLengths, hsh, hw, Prod.mk_add_mk, Prod.mk.injEq]
      push_cast
      constructor <;> ring
    have hb : ∀ x : ℝ, |x| ≤ 2 * σ → |2 * π * x| ≤ 1 / 2 := fun x hx => by
      rw [abs_mul, abs_of_pos h2π]; nlinarith [abs_nonneg x, pi_pos]
    have b1 := hb (w + roundAbs σ w) (abs_le.2 ⟨by linarith, by linarith⟩)
    have b2 := hb (w - roundAbs σ w) (abs_le.2 ⟨by linarith, by linarith⟩)
    have hT : stairTime ρ u = 1 / 2 + ρ * w := by
      rw [← sq_small w
          (by rw [abs_mul, abs_of_pos (by positivity)]; nlinarith [pi_pos, abs_nonneg w]),
        stairTime, stairTime, show 4 * π * u = 4 * π * w + ((1 : ℤ) : ℝ) * (2 * π) by
          push_cast; rw [hw]; ring, squeeze_add_int]
      push_cast
      field_simp
      ring
    have hρw : |ρ * w| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos hρ]; nlinarith [abs_nonneg w]
    rw [hv', crossLift_add_int, crossLift_of_abs_fst_le b1,
      squeeze_of_abs_le (b2.trans (by norm_num)), hT, stairLengths,
      stairShare_near_half (by positivity) hρσ (by rw [add_sub_cancel_left]; exact hρw),
      add_sub_cancel_left, roundAbs_scale hρ.ne']
    congr 2
    ext <;> simp <;> field_simp; ring
  -- the axes
  simp only [not_lt] at hcorner hcorner'
  have hsq : ∀ {x y : ℝ}, x ≤ y → stairTime ρ x ≤ stairTime ρ y := fun h =>
    (stairReparam hρ hρ').strictMono.monotone h
  have h4 : ∀ x : ℝ, |x| = σ → |4 * π * x| ≤ 3 / 2 := fun x hx => by
    rw [abs_mul, abs_of_pos (by positivity), hx]; nlinarith [pi_pos]
  have hhalf : ∀ x : ℝ, stairTime ρ (x + 1 / 2) = stairTime ρ x + 1 / 2 := fun x => by
    rw [stairTime, stairTime, show 4 * π * (x + 1 / 2) = 4 * π * x + ((1 : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, squeeze_add_int]
    push_cast
    field_simp
    ring
  have hρσ0 : 0 < ρ * σ := by positivity
  set T := stairTime ρ u with hT
  have hneg : stairTime ρ (-σ) = -(ρ * σ) := by
    rw [sq_small _ (h4 _ (by rw [abs_neg, abs_of_pos hσ]))]; ring
  have hpos : stairTime ρ σ = ρ * σ := sq_small _ (h4 _ (abs_of_pos hσ))
  have hTsq : ∀ m : ℤ, squeeze ρ (2 * π * (2 * u + m)) / (2 * π) = 2 * T + m := fun m => by
    rw [show 2 * π * (2 * u + (m : ℝ)) = 4 * π * u + (m : ℝ) * (2 * π) by ring, squeeze_add_int,
      hT, stairTime]
    field_simp
    ring
  rcases lt_or_ge u 0 with hu0 | hu0
  · -- the side before the crossing
    rw [abs_of_neg hu0] at hcorner
    have hTu : T ≤ -(ρ * σ) := hneg ▸ hsq (by linarith)
    have hTl : -(1 / 4) ≤ T := by
      have h := hsq hu.1
      have hq : stairTime ρ (-(1 / 4)) = -(1 / 4) := by
        rw [stairTime, show 4 * π * -(1 / 4) = -π by ring,
          show (-π : ℝ) = π + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring, squeeze_add_int,
          squeeze_of_two_le (by rw [wrap_eq_self ⟨by linarith [pi_pos], le_rfl⟩,
            abs_of_pos pi_pos]; linarith [pi_gt_three])]
        field_simp
        push_cast
        ring
      linarith
    have hvu : v = (2 * u, 0) := by
      rw [hv, stairLengths, stairShare_near hσ hσ8 (abs_le.2 ⟨hu.1, by linarith⟩),
        roundAbs_of_le hσ (by rw [abs_of_neg hu0]; linarith), abs_of_neg hu0]
      ext <;> ring
    have hlen : stairLengths (ρ * σ) T = (2 * T, 0) := by
      rw [stairLengths, stairShare_near hρσ0 hρσ (abs_le.2 ⟨hTl, by linarith⟩),
        roundAbs_of_le hρσ0 (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]
      ext <;> ring
    rw [hvu, crossLift_of_abs_snd_le (by simp), hlen]
    congr 2
    ext
    · simpa using hTsq 0
    · simp
  rcases lt_or_ge u (1 / 2) with hu2 | hu2
  · -- the finger
    rw [abs_of_nonneg hu0] at hcorner
    rw [abs_of_nonpos (by linarith)] at hcorner'
    have hTl : ρ * σ ≤ T := hpos ▸ hsq hcorner
    have hTu : T ≤ 1 / 2 - ρ * σ := by
      have := hsq (show u ≤ -σ + 1 / 2 by linarith)
      rw [hhalf, hneg] at this
      linarith
    have hA : ∀ {σ' x : ℝ}, 0 < σ' → σ' < 1 / 8 → σ' ≤ x → x ≤ 1 / 2 - σ' →
        stairLengths σ' x = (0, 2 * x) := fun {σ' x} h h' hx hx' => by
      have : stairShare σ' x = x := by
        rcases le_or_gt x (1 / 4) with h4 | h4
        · rw [stairShare_near h h' (abs_le.2 ⟨by linarith, h4⟩),
            roundAbs_of_le h (by rw [abs_of_nonneg (by linarith)]; exact hx),
            abs_of_nonneg (by linarith)]
        · rw [stairShare_near_half h h' (abs_le.2 ⟨by linarith, by linarith⟩),
            roundAbs_of_le h (by rw [abs_of_nonpos (by linarith)]; linarith),
            abs_of_nonpos (by linarith)]
          ring
      rw [stairLengths, this]
      ext <;> ring
    rw [hv, hA hσ hσ8 hcorner (by linarith), crossLift_of_abs_fst_le (by simp),
      hA hρσ0 hρσ hTl hTu]
    congr 2
    ext
    · simp
    · simpa using hTsq 0
  · -- the side after the other corner
    rw [abs_of_nonneg (by linarith)] at hcorner'
    have hTl : 1 / 2 + ρ * σ ≤ T := by
      have := hsq (show σ + 1 / 2 ≤ u by linarith)
      rw [hhalf, hpos] at this
      linarith
    have hTu : T ≤ 3 / 4 := by
      have h := hsq hu.2.le
      have hq : stairTime ρ (-(1 / 4) + 1) = 3 / 4 := by
        rw [stairTime, show 4 * π * (-(1 / 4) + 1) = π + ((1 : ℤ) : ℝ) * (2 * π) by
          push_cast; ring, squeeze_add_int, squeeze_of_two_le (by
            rw [wrap_eq_self ⟨by linarith [pi_pos], le_rfl⟩, abs_of_pos pi_pos]
            linarith [pi_gt_three])]
        push_cast
        field_simp
        ring
      linarith
    have hA : ∀ {σ' x : ℝ}, 0 < σ' → σ' < 1 / 8 → 1 / 2 + σ' ≤ x → x ≤ 3 / 4 →
        stairLengths σ' x = (2 * x - 1, 1) := fun {σ' x} h h' hx hx' => by
      rw [stairLengths, stairShare_near_half h h' (abs_le.2 ⟨by linarith, by linarith⟩),
        roundAbs_of_le h (by rw [abs_of_nonneg (by linarith)]; linarith),
        abs_of_nonneg (by linarith)]
      ext <;> ring
    have hu3 : u ≤ 3 / 4 := by linarith [hu.2]
    rw [hv, hA hσ hσ8 (by linarith) hu3, hA hρσ0 hρσ hTl hTu,
      show (2 * π * (2 * u - 1, (1 : ℝ)).1, 2 * π * (2 * u - 1, (1 : ℝ)).2) =
        (2 * π * (2 * u + ((-1 : ℤ) : ℝ)), (0 : ℝ)) +
          (((0 : ℤ) : ℝ) * (2 * π), ((1 : ℤ) : ℝ) * (2 * π)) by
        simp; ring, crossLift_add_int, crossLift_of_abs_snd_le (by simp)]
    congr 2
    ext
    · simpa [sub_eq_add_neg] using hTsq (-1)
    · simp [pi_ne_zero]

end SlideData

end Canon.Skein.Slide

end
