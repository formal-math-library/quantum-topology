/-
The fold of a collared cap over a corner.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Shift
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic

/-!
# Folding a collared cap over a corner

In coordinates `(z, s)`, `z` in the plane of a disc and `s` a height in `[0, 2]`, the fold takes
the cylinder onto the part where `‖z‖ ≥ 1` or the height is at least `1`.  The bottom of the cap
goes onto the boundary of that part: the wall over the circle up to the height `1` and the cap at
that height.  Near the axis it only changes the height, and it is the identity from the radius two
on, at the top, and at the bottom outside the cap.

## Main definitions

* `BordismPresentation.ModularFunctor.axisHeight`: the height over the axis, less one.
* `BordismPresentation.ModularFunctor.foldCap`: the fold.

## Main results

* `BordismPresentation.ModularFunctor.bijOn_foldCap`.
* `BordismPresentation.ModularFunctor.foldCap_mem_wall_iff`: where the wall comes from.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The heights `[0, 2]` onto `[0, 1]`: the identity below `13/16`, one less from `15/8`. -/
def axisHeight (s : ℝ) : ℝ :=
  (shiftIso (13 / 16) (by norm_num : (0 : ℝ) < 1 / 16)).symm s

/-- Low heights are kept. -/
theorem axisHeight_of_le {s : ℝ} (hs : s ≤ 13 / 16) : axisHeight s = s := by
  exact (OrderIso.symm_apply_eq _).2 (shiftUp_of_le (by norm_num) hs).symm

/-- High heights are lowered by one. -/
theorem axisHeight_of_ge {s : ℝ} (hs : 15 / 8 ≤ s) : axisHeight s = s - 1 := by
  exact (OrderIso.symm_apply_eq _).2 ((shiftUp_of_ge (by norm_num) (by linarith)).trans
    (sub_add_cancel s 1)).symm

/-- The change of heights is smooth. -/
theorem contDiff_axisHeight : ContDiff ℝ ∞ axisHeight :=
  contDiff_shiftIso_symm _

/-- It increases strictly. -/
theorem strictMono_axisHeight : StrictMono axisHeight :=
  (shiftIso (13 / 16) (by norm_num : (0 : ℝ) < 1 / 16)).symm.strictMono

/-- The height of the ledge over the radius `ρ`: `1` up to `3/4` and `0` from `1` on. -/
def ledge (ρ : ℝ) : ℝ :=
  max 0 (min 1 (4 * (1 - ρ)))

theorem ledge_nonneg (ρ : ℝ) : 0 ≤ ledge ρ := le_max_left _ _

theorem ledge_le_one (ρ : ℝ) : ledge ρ ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ledge_of_le {ρ : ℝ} (h : ρ ≤ 3 / 4) : ledge ρ = 1 := by
  rw [ledge, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem ledge_of_ge {ρ : ℝ} (h : 1 ≤ ρ) : ledge ρ = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem ledge_of_mem {ρ : ℝ} (h : ρ ∈ Icc (3 / 4 : ℝ) 1) : ledge ρ = 4 * (1 - ρ) := by
  rw [ledge, min_eq_right (by linarith [h.1]), max_eq_right (by linarith [h.2])]

/-- The radius which is to go to `1` at the height `t`. -/
def cornerRadius (t : ℝ) : ℝ :=
  3 / 4 + min |t - 1| 1 / 4

theorem cornerRadius_mem (t : ℝ) : cornerRadius t ∈ Icc (3 / 4 : ℝ) 1 := by
  have h0 : 0 ≤ min |t - 1| 1 := le_min (abs_nonneg _) zero_le_one
  have h1 := min_le_right |t - 1| 1
  constructor <;> unfold cornerRadius <;> linarith

theorem cornerRadius_eq_of_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : cornerRadius t = 1 - t / 4 := by
  rw [cornerRadius, abs_of_nonpos (by linarith [ht.2]), min_eq_left (by linarith [ht.1])]
  ring

theorem cornerRadius_zero : cornerRadius 0 = 1 := by norm_num [cornerRadius]

theorem cornerRadius_two : cornerRadius 2 = 1 := by norm_num [cornerRadius]

/-- The piecewise linear tent on `[1/2, 2]` with top `1` at `c`. -/
def tent (c ρ : ℝ) : ℝ :=
  max 0 (min ((ρ - 1 / 2) / (c - 1 / 2)) ((2 - ρ) / (2 - c)))

theorem tent_of_le_half {c ρ : ℝ} (hc : 1 / 2 < c) (h : ρ ≤ 1 / 2) : tent c ρ = 0 :=
  max_eq_left ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)))

theorem tent_of_two_le {c ρ : ℝ} (hc : c < 2) (h : 2 ≤ ρ) : tent c ρ = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)))

/-- The moved radius: `c` goes to `1`, linearly on both sides within `[1/2, 2]`. -/
def spreadRadius (c ρ : ℝ) : ℝ :=
  ρ + (1 - c) * tent c ρ

/-- The moved radius increases strictly. -/
theorem strictMono_spreadRadius {c : ℝ} (hc : c ∈ Icc (3 / 4 : ℝ) 1) :
    StrictMono (spreadRadius c) := by
  intro ρ σ h
  obtain ⟨hc₁, hc₂⟩ := hc
  have hd : (0 : ℝ) < 2 - c := by linarith
  -- the tent falls at the slope `1 / (2 - c)` at most
  have key : tent c ρ - (σ - ρ) / (2 - c) ≤ tent c σ := by
    have e : (2 - σ) / (2 - c) = (2 - ρ) / (2 - c) - (σ - ρ) / (2 - c) := by
      rw [← sub_div]; ring_nf
    have h1 : (ρ - 1 / 2) / (c - 1 / 2) ≤ (σ - 1 / 2) / (c - 1 / 2) := by
      gcongr
      linarith
    have h2 : 0 ≤ (σ - ρ) / (2 - c) := div_nonneg (by linarith) hd.le
    simp only [tent, e]
    rcases le_total 0 (min ((ρ - 1 / 2) / (c - 1 / 2)) ((2 - ρ) / (2 - c))) with h0 | h0
    · rw [max_eq_right h0]
      refine le_max_of_le_right (le_min ?_ ?_)
      · linarith [min_le_left ((ρ - 1 / 2) / (c - 1 / 2)) ((2 - ρ) / (2 - c))]
      · linarith [min_le_right ((ρ - 1 / 2) / (c - 1 / 2)) ((2 - ρ) / (2 - c))]
    · rw [max_eq_left h0]
      exact le_max_of_le_left (by linarith)
  have h3 : (1 - c) * ((σ - ρ) / (2 - c)) < σ - ρ := by
    rw [mul_div_assoc', div_lt_iff₀ hd]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left key (sub_nonneg.2 hc₂)
  rw [mul_sub] at h4
  simp only [spreadRadius]
  linarith

theorem spreadRadius_self {c : ℝ} (hc : c ∈ Icc (3 / 4 : ℝ) 1) : spreadRadius c c = 1 := by
  have h1 : c - 1 / 2 ≠ 0 := by linarith [hc.1]
  have h2 : 2 - c ≠ 0 := by linarith [hc.2]
  rw [spreadRadius, tent, div_self h1, div_self h2, min_self, max_eq_right zero_le_one]
  ring

theorem spreadRadius_of_le_half {c ρ : ℝ} (hc : 1 / 2 < c) (h : ρ ≤ 1 / 2) :
    spreadRadius c ρ = ρ := by
  rw [spreadRadius, tent_of_le_half hc h, mul_zero, add_zero]

theorem spreadRadius_of_two_le {c ρ : ℝ} (hc : c < 2) (h : 2 ≤ ρ) : spreadRadius c ρ = ρ := by
  rw [spreadRadius, tent_of_two_le hc h, mul_zero, add_zero]

/-- The moved point over `z` at the height `t`. -/
def pushOut (p : ℂ × ℝ) : ℂ × ℝ :=
  ((1 + (1 - cornerRadius p.2) * tent (cornerRadius p.2) ‖p.1‖ / max ‖p.1‖ (1 / 2)) • p.1, p.2)

/-- The height of the fold over `z`. -/
def liftHeight (p : ℂ × ℝ) : ℂ × ℝ :=
  (p.1, ledge ‖p.1‖ * (1 + axisHeight p.2) + (1 - ledge ‖p.1‖) * p.2)

/-- **The fold.** -/
def foldCap (p : ℂ × ℝ) : ℂ × ℝ :=
  pushOut (liftHeight p)

/-- The moved radius is the absolute value of the moved point. -/
theorem norm_pushOut_fst (p : ℂ × ℝ) :
    ‖(pushOut p).1‖ = spreadRadius (cornerRadius p.2) ‖p.1‖ := by
  obtain ⟨z, t⟩ := p
  obtain ⟨hc, hc'⟩ := cornerRadius_mem t
  have ht : 0 ≤ tent (cornerRadius t) ‖z‖ := le_max_left _ _
  have hc'' : 0 ≤ 1 - cornerRadius t := sub_nonneg.2 hc'
  show ‖(1 + (1 - cornerRadius t) * tent (cornerRadius t) ‖z‖ / max ‖z‖ (1 / 2)) • z‖ = _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases le_or_gt ‖z‖ (1 / 2) with h | h
  · rw [tent_of_le_half (by linarith) h, spreadRadius_of_le_half (by linarith) h]
    simp
  · rw [max_eq_left h.le, spreadRadius, add_mul, one_mul, div_mul_cancel₀ _ (by linarith)]

theorem continuous_ledge : Continuous ledge := by
  unfold ledge
  fun_prop

theorem continuous_spreadRadius (c : ℝ) : Continuous (spreadRadius c) := by
  unfold spreadRadius tent
  fun_prop

/-- The push is continuous. -/
theorem continuous_pushOut : Continuous pushOut := by
  have hc : Continuous fun p : ℂ × ℝ => cornerRadius p.2 := by unfold cornerRadius; fun_prop
  have ht : Continuous fun p : ℂ × ℝ => tent (cornerRadius p.2) ‖p.1‖ :=
    continuous_const.max ((Continuous.div (continuous_fst.norm.sub continuous_const)
        (hc.sub continuous_const) fun p =>
          sub_ne_zero.2 (show cornerRadius p.2 ≠ 1 / 2 by linarith [(cornerRadius_mem p.2).1])).min
      (Continuous.div (continuous_const.sub continuous_fst.norm) (continuous_const.sub hc)
        fun p => sub_ne_zero.2
          (show (2 : ℝ) ≠ cornerRadius p.2 by linarith [(cornerRadius_mem p.2).2])))
  exact ((continuous_const.add (((continuous_const.sub hc).mul ht).div
    (continuous_fst.norm.max continuous_const) fun p => by positivity)).smul
      continuous_fst).prodMk continuous_snd

/-- The push does nothing near the axis. -/
theorem pushOut_of_le_half {p : ℂ × ℝ} (h : ‖p.1‖ ≤ 1 / 2) : pushOut p = p := by
  obtain ⟨z, t⟩ := p
  have hc : (1 : ℝ) / 2 < cornerRadius t := by linarith [(cornerRadius_mem t).1]
  have e : tent (cornerRadius t) ‖z‖ = 0 := tent_of_le_half hc h
  simp [pushOut, e]

/-- The push does nothing from the radius two on. -/
theorem pushOut_of_two_le {p : ℂ × ℝ} (h : 2 ≤ ‖p.1‖) : pushOut p = p := by
  obtain ⟨z, t⟩ := p
  have hc : cornerRadius t < 2 := by linarith [(cornerRadius_mem t).2]
  have e : tent (cornerRadius t) ‖z‖ = 0 := tent_of_two_le hc h
  simp [pushOut, e]

/-- The push at each height is a bijection of the plane. -/
theorem bijective_pushOut : Function.Bijective pushOut := by
  constructor
  · rintro ⟨z, t⟩ ⟨w, u⟩ h
    obtain rfl : t = u := congrArg Prod.snd h
    have hn := congrArg (fun p : ℂ × ℝ => ‖p.1‖) h
    simp only [norm_pushOut_fst] at hn
    have e : ‖z‖ = ‖w‖ := (strictMono_spreadRadius (cornerRadius_mem t)).injective hn
    have h1 := congrArg Prod.fst h
    simp only [pushOut, e] at h1
    have hpos : 0 < 1 + (1 - cornerRadius t) * tent (cornerRadius t) ‖w‖ / max ‖w‖ (1 / 2) := by
      have : 0 ≤ tent (cornerRadius t) ‖w‖ := le_max_left _ _
      have := sub_nonneg.2 (cornerRadius_mem t).2
      positivity
    exact Prod.ext (smul_right_injective ℂ hpos.ne' h1) rfl
  · rintro ⟨w, t⟩
    have hc := cornerRadius_mem t
    obtain ⟨ρ, hρ, e⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ max 2 ‖w‖ by positivity)
      (continuous_spreadRadius (cornerRadius t)).continuousOn
      (show ‖w‖ ∈ Icc _ _ from ⟨by
        rw [spreadRadius_of_le_half (by linarith [hc.1]) (by norm_num)]
        exact norm_nonneg w, by
        rw [spreadRadius_of_two_le (by linarith [hc.2]) (le_max_left _ _)]
        exact le_max_right _ _⟩)
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨(0, t), by simp [pushOut]⟩
    · have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
      set z : ℂ := (ρ / ‖w‖) • w with hz
      have hnz : ‖z‖ = ρ := by
        rw [hz, norm_smul, Real.norm_of_nonneg (div_nonneg hρ.1 (norm_nonneg w)),
          div_mul_cancel₀ _ hw']
      refine ⟨(z, t), Prod.ext ?_ rfl⟩
      have hn := norm_pushOut_fst (z, t)
      simp only [hnz, e] at hn
      simp only [pushOut, hz, smul_smul] at hn ⊢
      rw [norm_smul, Real.norm_of_nonneg] at hn
      · rw [mul_eq_right₀ hw'] at hn
        rw [hn, one_smul]
      · have : 0 ≤ tent (cornerRadius t) ‖(ρ / ‖w‖) • w‖ := le_max_left _ _
        have := sub_nonneg.2 (cornerRadius_mem t).2
        have := hρ.1
        positivity

/-- The fold is continuous. -/
theorem continuous_foldCap : Continuous foldCap := by
  refine continuous_pushOut.comp (continuous_fst.prodMk ?_)
  have hl : Continuous fun p : ℂ × ℝ => ledge ‖p.1‖ := continuous_ledge.comp continuous_fst.norm
  exact (hl.mul (continuous_const.add (contDiff_axisHeight.continuous.comp continuous_snd))).add
    ((continuous_const.sub hl).mul continuous_snd)

/-- Near the axis the fold changes only the height. -/
theorem foldCap_of_le_half {p : ℂ × ℝ} (h : ‖p.1‖ ≤ 1 / 2) :
    foldCap p = (p.1, 1 + axisHeight p.2) := by
  rw [foldCap, pushOut_of_le_half (by exact h), liftHeight, ledge_of_le (h.trans (by norm_num))]
  simp

/-- From the radius two on the fold is the identity. -/
theorem foldCap_of_two_le {p : ℂ × ℝ} (h : 2 ≤ ‖p.1‖) : foldCap p = p := by
  rw [foldCap, pushOut_of_two_le (by exact h), liftHeight, ledge_of_ge (by linarith)]
  simp

theorem axisHeight_zero : axisHeight 0 = 0 := axisHeight_of_le (by norm_num)

theorem axisHeight_two : axisHeight 2 = 1 := by
  rw [axisHeight_of_ge (by norm_num)]
  norm_num

/-- The height over `z` increases strictly. -/
theorem strictMono_liftHeight (z : ℂ) : StrictMono fun s => (liftHeight (z, s)).2 := by
  intro s u h
  have h0 := ledge_nonneg ‖z‖
  have h1 := ledge_le_one ‖z‖
  have h2 := strictMono_axisHeight h
  simp only [liftHeight]
  rcases h0.lt_or_eq with h0 | h0
  · nlinarith [mul_lt_mul_of_pos_left h2 h0, mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 h1)]
  · rw [← h0]
    linarith

/-- The height at the bottom. -/
theorem liftHeight_zero (z : ℂ) : liftHeight (z, 0) = (z, ledge ‖z‖) := by
  simp [liftHeight, axisHeight_zero]

/-- The height at the top. -/
theorem liftHeight_two (z : ℂ) : liftHeight (z, 2) = (z, 2) := by
  refine Prod.ext rfl ?_
  simp only [liftHeight, axisHeight_two]
  ring

/-- The top is kept. -/
theorem foldCap_two (z : ℂ) : foldCap (z, 2) = (z, 2) := by
  simp [foldCap, liftHeight_two, pushOut, cornerRadius_two]

/-- The bottom outside the cap is kept. -/
theorem foldCap_zero {z : ℂ} (h : 1 ≤ ‖z‖) : foldCap (z, 0) = (z, 0) := by
  simp [foldCap, liftHeight_zero, ledge_of_ge h, pushOut, cornerRadius_zero]

/-- The heights onto which the fold takes the cylinder and the points over the ledge agree. -/
theorem ledge_le_iff {z : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    ledge ‖z‖ ≤ t ↔ 1 ≤ t ∨ 1 ≤ ‖(pushOut (z, t)).1‖ := by
  rcases le_or_gt 1 t with h | h
  · exact iff_of_true ((ledge_le_one _).trans h) (Or.inl h)
  · have hc := cornerRadius_mem t
    rw [or_iff_right h.not_ge, norm_pushOut_fst, ← spreadRadius_self hc,
      (strictMono_spreadRadius hc).le_iff_le, cornerRadius_eq_of_le ⟨ht.1, h.le⟩]
    rcases le_or_gt ‖z‖ (3 / 4) with h1 | h1
    · rw [ledge_of_le h1]
      constructor <;> intro h2 <;> linarith [ht.1]
    rcases le_or_gt ‖z‖ 1 with h2 | h2
    · rw [ledge_of_mem ⟨h1.le, h2⟩]
      constructor <;> intro h3 <;> linarith
    · rw [ledge_of_ge h2.le]
      constructor <;> intro h3 <;> linarith [ht.1]

/-- **The fold takes the cylinder onto the part off the cap below the height `1`.** -/
theorem bijOn_foldCap :
    BijOn foldCap (univ ×ˢ Icc (0 : ℝ) 2)
      {w | w.2 ∈ Icc (0 : ℝ) 2 ∧ (1 ≤ w.2 ∨ 1 ≤ ‖w.1‖)} := by
  have hmem : ∀ (z : ℂ), ∀ s ∈ Icc (0 : ℝ) 2, (liftHeight (z, s)).2 ∈ Icc (ledge ‖z‖) 2 :=
    fun z s hs => ⟨by
      simpa [liftHeight_zero] using (strictMono_liftHeight z).monotone hs.1, by
      simpa [liftHeight_two] using (strictMono_liftHeight z).monotone hs.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨z, s⟩ ⟨-, hs⟩
    obtain ⟨h1, h2⟩ := hmem z s hs
    have ht : (liftHeight (z, s)).2 ∈ Icc (0 : ℝ) 2 := ⟨(ledge_nonneg _).trans h1, h2⟩
    exact ⟨ht, (ledge_le_iff (z := z) ht).1 h1⟩
  · rintro ⟨z, s⟩ - ⟨w, u⟩ - h
    have h' := bijective_pushOut.injective h
    obtain rfl : z = w := congrArg Prod.fst h'
    exact Prod.ext rfl ((strictMono_liftHeight z).injective (congrArg Prod.snd h'))
  · rintro ⟨w, t⟩ ⟨ht, hw⟩
    obtain ⟨⟨z, t'⟩, he⟩ := bijective_pushOut.surjective (w, t)
    obtain rfl : t' = t := congrArg Prod.snd he
    have hz : ledge ‖z‖ ≤ t' := (ledge_le_iff ht).2 (by rw [he]; exact hw)
    have hc : Continuous fun s => (liftHeight (z, s)).2 := by
      have := contDiff_axisHeight.continuous
      simp only [liftHeight]
      fun_prop
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc zero_le_two hc.continuousOn
      (show t' ∈ Icc _ _ from ⟨by simpa [liftHeight_zero] using hz, by
        simpa [liftHeight_two] using ht.2⟩)
    refine ⟨(z, s), ⟨trivial, hs⟩, ?_⟩
    rw [foldCap, show liftHeight (z, s) = (z, t') from Prod.ext rfl e, he]

/-- **The wall and the cap at the height `1` come from the bottom of the cap.** -/
theorem foldCap_mem_wall_iff {p : ℂ × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 2) :
    (‖(foldCap p).1‖ = 1 ∧ (foldCap p).2 ≤ 1 ∨ ‖(foldCap p).1‖ ≤ 1 ∧ (foldCap p).2 = 1) ↔
      p.2 = 0 ∧ ‖p.1‖ ≤ 1 := by
  obtain ⟨z, s⟩ := p
  obtain ⟨ht, -⟩ := bijOn_foldCap.mapsTo (show (z, s) ∈ univ ×ˢ Icc (0 : ℝ) 2 from ⟨trivial, hp⟩)
  set t := (liftHeight (z, s)).2 with htd
  have hft : (foldCap (z, s)).2 = t := rfl
  have hc := cornerRadius_mem t
  have hfn : ‖(foldCap (z, s)).1‖ = spreadRadius (cornerRadius t) ‖z‖ :=
    norm_pushOut_fst (liftHeight (z, s))
  have hs0 : t = ledge ‖z‖ → s = 0 := fun h => (strictMono_liftHeight z).injective
    (show (liftHeight (z, s)).2 = (liftHeight (z, 0)).2 by rw [← htd, h, liftHeight_zero])
  have hm := strictMono_spreadRadius hc
  have hsc := spreadRadius_self hc
  rw [hft] at ht ⊢
  rw [hfn]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have e : ‖z‖ = 1 - t / 4 :=
        (hm.injective (h1.trans hsc.symm)).trans (cornerRadius_eq_of_le ⟨ht.1, h2⟩)
      refine ⟨hs0 ?_, show ‖z‖ ≤ 1 by linarith [ht.1]⟩
      rw [ledge_of_mem ⟨by linarith, by linarith [ht.1]⟩, e]
      ring
    · rw [← hsc, hm.le_iff_le, h2, cornerRadius_eq_of_le ⟨zero_le_one, le_rfl⟩] at h1
      exact ⟨hs0 (by rw [ledge_of_le (by linarith), h2]), show ‖z‖ ≤ 1 by linarith⟩
  · rintro ⟨h1, hz⟩
    change ‖z‖ ≤ 1 at hz
    obtain rfl : s = 0 := h1
    have e : t = ledge ‖z‖ := by rw [htd, liftHeight_zero]
    rcases le_or_gt ‖z‖ (3 / 4) with h | h
    · rw [ledge_of_le h] at e
      refine Or.inr ⟨?_, e⟩
      rw [← hsc, hm.le_iff_le, e, cornerRadius_eq_of_le ⟨zero_le_one, le_rfl⟩]
      linarith
    · rw [ledge_of_mem ⟨h.le, hz⟩] at e
      have ht1 : t ≤ 1 := by linarith
      refine Or.inl ⟨?_, ht1⟩
      rw [show ‖z‖ = cornerRadius t by
        rw [cornerRadius_eq_of_le ⟨ht.1, ht1⟩, e]
        ring, hsc]

/-- The fold commutes with norm-preserving real-linear maps of the plane. -/
theorem foldCap_equivariant (f : ℂ →ₗᵢ[ℝ] ℂ) (p : ℂ × ℝ) :
    foldCap (f p.1, p.2) = (f (foldCap p).1, (foldCap p).2) := by
  simp [foldCap, pushOut, liftHeight, -Complex.real_smul]

end BordismPresentation.ModularFunctor

end
