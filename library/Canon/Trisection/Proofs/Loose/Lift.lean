/-
Curves that lie close to the core of a band.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.LocalConstancy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels

/-!
# Curves near the core of a band

A curve is within `δ` of the core of a band when in the band it is the graph of two periodic
functions, the shift of the angle and the height, which are smaller than `δ` with their
derivatives.  Nearness passes to the neighbouring members of a smooth family.

## Main definitions and results

* `HandleCalculus.IsSmallLift`, `HandleCalculus.IsNearCore`.
* `HandleCalculus.IsSmallLift.exists_band`: the band of the parallel copies.
* `HandleCalculus.IsNearCore.eventually`: the neighbours are near as well.
-/

open Set Function Filter Canon Canon.CodeValue
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

/-- The periodic smooth functions `ξ`, `η` and their derivatives are smaller than `δ`. -/
structure IsSmallLift (δ : ℝ) (ξ η : ℝ → ℝ) : Prop where
  /-- The shift is smooth. -/
  contDiff_shift : ContDiff ℝ ∞ ξ
  /-- The height is smooth. -/
  contDiff_height : ContDiff ℝ ∞ η
  /-- The shift is periodic. -/
  periodic_shift : Periodic ξ 1
  /-- The height is periodic. -/
  periodic_height : Periodic η 1
  /-- They are small. -/
  abs_lt : ∀ t, |ξ t| < δ ∧ |η t| < δ ∧ |deriv ξ t| < δ ∧ |deriv η t| < δ

namespace IsSmallLift

variable {δ δ' : ℝ} {ξ η : ℝ → ℝ}

theorem mono (h : IsSmallLift δ ξ η) (hδ : δ ≤ δ') : IsSmallLift δ' ξ η :=
  ⟨h.contDiff_shift, h.contDiff_height, h.periodic_shift, h.periodic_height, fun t =>
    ⟨(h.abs_lt t).1.trans_le hδ, (h.abs_lt t).2.1.trans_le hδ, (h.abs_lt t).2.2.1.trans_le hδ,
      (h.abs_lt t).2.2.2.trans_le hδ⟩⟩

/-- With a small shift the angle increases. -/
theorem strictMono_angle (h : IsSmallLift δ ξ η) (hδ : δ ≤ 1) :
    StrictMono fun t => t + ξ t :=
  strictMono_of_deriv_pos fun t => by
    rw [deriv_fun_add differentiableAt_fun_id (h.contDiff_shift.differentiable (by simp) t),
      deriv_id'']
    have h1 := (h.abs_lt t).2.2.1
    rw [_root_.abs_lt] at h1
    linarith [h1.1]

/-- A shifted height is small if it is small. -/
theorem add_const (h : IsSmallLift δ ξ η) {s : ℝ} (hs : |s| ≤ δ' - δ) :
    IsSmallLift δ' ξ fun t => η t + s := by
  have hle : δ ≤ δ' := by linarith [abs_nonneg s]
  refine ⟨h.contDiff_shift, h.contDiff_height.add contDiff_const, h.periodic_shift,
    fun t => by simp only [h.periodic_height t], fun t => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.abs_lt t
  refine ⟨h1.trans_le hle, ?_, h3.trans_le hle, ?_⟩
  · exact (abs_add_le _ _).trans_lt (by linarith)
  · rw [deriv_add_const]
    exact h4.trans_le hle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {f : ℝ × ℝ → F}

/-- The parallel copies of a graph in a band, of any height, make a band. -/
theorem exists_band (h : IsSmallLift δ ξ η) (hδ : δ ≤ 1) (hf : IsAnnularBand (𝓡 2) f)
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζp : Periodic ζ 1) :
    IsAnnularBand (𝓡 2) fun q : ℝ × ℝ => f (q.1 + ξ q.1, ζ q.1 + q.2) := by
  set φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 + ξ q.1, ζ q.1 + q.2)
  have hφ : ContDiff ℝ ∞ φ :=
    (contDiff_fst.add (h.contDiff_shift.comp contDiff_fst)).prodMk
      ((hζ.comp contDiff_fst).add contDiff_snd)
  refine ⟨hf.contMDiff.comp hφ.contMDiff, fun x s => ?_, fun p q he => ?_, fun q => ?_⟩
  · show f (x + 1 + ξ (x + 1), ζ (x + 1) + s) = f (x + ξ x, ζ x + s)
    rw [h.periodic_shift x, hζp x, show x + 1 + ξ x = x + ξ x + 1 by ring]
    exact hf.periodic _ _
  · obtain ⟨h2, m, h1⟩ := hf.injective_mod _ _ he
    have hξ : ∀ (x : ℝ), ξ (x + m) = ξ x ∧ ζ (x + m) = ζ x := fun x => by
      constructor
      · simpa using h.periodic_shift.int_mul m x
      · simpa using hζp.int_mul m x
    have hq : q.1 = p.1 + m := (h.strictMono_angle hδ).injective (by
      show q.1 + ξ q.1 = p.1 + m + ξ (p.1 + m)
      rw [(hξ p.1).1]
      linarith [show q.1 + ξ q.1 = p.1 + ξ p.1 + m from h1])
    refine ⟨?_, m, hq⟩
    have h2' : ζ p.1 + p.2 = ζ q.1 + q.2 := h2
    rw [hq, (hξ p.1).2] at h2'
    linarith
  · have hd1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 + ξ q.1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ + (ContinuousLinearMap.toSpanSingleton ℝ (deriv ξ q.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
      hasFDerivAt_fst.add (((h.contDiff_shift.differentiable (by simp) q.1).hasDerivAt
        ).hasFDerivAt.comp q hasFDerivAt_fst)
    have hd2 : HasFDerivAt (fun q : ℝ × ℝ => ζ q.1 + q.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv ζ q.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ) + ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      (((hζ.differentiable (by simp) q.1).hasDerivAt
        ).hasFDerivAt.comp q hasFDerivAt_fst).add hasFDerivAt_snd
    have hd := hd1.prodMk hd2
    show Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (f ∘ φ) q)
    rw [mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) q (hf.contMDiff.mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
    refine (hf.bijective_mfderiv _).comp ?_
    have hne : 1 + deriv ξ q.1 ≠ 0 := by
      have h1 := (h.abs_lt q.1).2.2.1
      rw [_root_.abs_lt] at h1
      linarith [h1.1]
    show Bijective fun v : ℝ × ℝ =>
      ((v.1 + v.1 * deriv ξ q.1, v.1 * deriv ζ q.1 + v.2) : ℝ × ℝ)
    refine ⟨fun v w he => ?_, fun w => ?_⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨e1, e2⟩ := he
      have e1' : v.1 = w.1 := mul_left_cancel₀ hne (by linarith)
      rw [e1'] at e2
      exact Prod.ext e1' (by linarith)
    · refine ⟨(w.1 / (1 + deriv ξ q.1), w.2 - w.1 / (1 + deriv ξ q.1) * deriv ζ q.1), ?_⟩
      refine Prod.ext ?_ (by simp)
      show w.1 / (1 + deriv ξ q.1) + w.1 / (1 + deriv ξ q.1) * deriv ξ q.1 = w.1
      field_simp

/-- A graph in a band is a curve. -/
theorem exists_curve (h : IsSmallLift δ ξ η) (hδ : δ ≤ 1) (hf : IsAnnularBand (𝓡 2) f)
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζp : Periodic ζ 1) :
    ∃ g : SimpleClosedCurve (𝓡 2) F, ∀ t, g t = f (t + ξ t, ζ t) :=
  ⟨(h.exists_band hδ hf hζ hζp).parallel 0, fun t => by
    show f (t + ξ t, ζ t + 0) = f (t + ξ t, ζ t)
    rw [add_zero]⟩

end IsSmallLift

section NearCore

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {f : ℝ × ℝ → F} {δ : ℝ}

/-- The curve `g` is within `δ` of the core of the band `f`. -/
def IsNearCore (f : ℝ × ℝ → F) (δ : ℝ) (g : SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∃ ξ η, IsSmallLift δ ξ η ∧ ∀ t, g t = f (t + ξ t, η t)

theorem IsNearCore.range_subset {g : SimpleClosedCurve (𝓡 2) F} (h : IsNearCore f δ g) :
    g.range ⊆ Set.range f := by
  obtain ⟨ξ, η, -, hg⟩ := h
  rintro _ ⟨t, rfl⟩
  exact ⟨_, (hg t).symm⟩

/-- The core is near itself. -/
theorem isNearCore_parallel_zero (hf : IsAnnularBand (𝓡 2) f) (hδ : 0 < δ) :
    IsNearCore f δ (hf.parallel 0) :=
  ⟨fun _ => 0, fun _ => 0, ⟨contDiff_const, contDiff_const, fun _ => rfl, fun _ => rfl,
    fun t => by simp [hδ]⟩, fun t => by simp [IsAnnularBand.parallel]⟩

/-- Near a member within `δ` of the core all members of a smooth family are. -/
theorem IsNearCore.eventually {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hf : IsAnnularBand (𝓡 2) f) (hδ : δ ≤ 1 / 4) {B : P → SimpleClosedCurve (𝓡 2) F}
    (hB : ContMDiff 𝓘(ℝ, P × ℝ) (𝓡 2) ∞ fun z : P × ℝ => B z.1 z.2) {p₀ : P}
    (h : IsNearCore f δ (B p₀)) : ∀ᶠ p in 𝓝 p₀, IsNearCore f δ (B p) := by
  obtain ⟨ξ₀, η₀, h₀, he₀⟩ := h
  set ξ : P → ℝ → ℝ := fun p t => bandAngle f (t - 1 / 2) (B p t) - t with hξ
  set η : P → ℝ → ℝ := fun p t => bandHeight f (B p t) with hη
  have hb : ∀ t, |ξ₀ t| < 1 / 4 := fun t => (h₀.abs_lt t).1.trans_le hδ
  have hξ₀ : ξ p₀ = ξ₀ := funext fun t => by
    simp only [hξ, he₀, bandAngle_apply hf]
    rw [(toIcoMod_eq_self one_pos).2]
    · ring
    · constructor <;> linarith [(_root_.abs_lt.1 (hb t)).1, (_root_.abs_lt.1 (hb t)).2]
  have hη₀ : η p₀ = η₀ := funext fun t => by simp only [hη, he₀, hf.bandHeight_apply]
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ t ∈ Icc (0 : ℝ) 1, B p t ∈ range f ∧
      ContDiffAt ℝ ∞ (ξ p) t ∧ ContDiffAt ℝ ∞ (η p) t ∧
      |ξ p t| < δ ∧ |η p t| < δ ∧ |deriv (ξ p) t| < δ ∧ |deriv (η p) t| < δ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hr : B p₀ t ∈ range f := ⟨_, (he₀ t).symm⟩
    set c := t - 1 / 2 with hc
    have hA0 : bandAngle f c (B p₀ t) = t + ξ₀ t := by
      have := congrFun hξ₀ t
      simp only [hξ] at this
      linarith
    have hA : ContDiffAt ℝ ∞ (fun w : P × ℝ => bandAngle f c (B w.1 w.2)) (p₀, t) :=
      contDiffAt_bandAngle_comp hf (hB (p₀, t)) hr (by
        rw [hA0]; intro h'; linarith [(_root_.abs_lt.1 (hb t)).1])
    have hH : ContDiffAt ℝ ∞ (fun w : P × ℝ => η w.1 w.2) (p₀, t) :=
      contDiffAt_bandHeight_comp hf (hB (p₀, t)) hr
    have hA' : ContDiffAt ℝ ∞ (fun w : P × ℝ => bandAngle f c (B w.1 w.2) - w.2) (p₀, t) :=
      hA.sub contDiffAt_snd
    have hR : ∀ᶠ w : P × ℝ in 𝓝 (p₀, t), B w.1 w.2 ∈ range f :=
      hB.continuous.continuousAt.eventually (hf.isOpen_range.mem_nhds hr)
    have heq : ∀ᶠ w : P × ℝ in 𝓝 (p₀, t), ξ w.1 w.2 = bandAngle f c (B w.1 w.2) - w.2 := by
      filter_upwards [hR, hA.continuousAt.eventually (isOpen_Ioo.mem_nhds
          (show bandAngle f c (B p₀ t) ∈ Ioo (t - 1 / 4) (t + 1 / 4) by
            rw [hA0]
            constructor <;> linarith [(_root_.abs_lt.1 (hb t)).1, (_root_.abs_lt.1 (hb t)).2])),
        continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds
          (show ((p₀, t) : P × ℝ).2 ∈ Ioo (t - 1 / 4) (t + 1 / 4) by
            constructor <;> simp))] with w hw hwA hwt
      simp only [hξ]
      rw [bandAngle_eq_of_mem hf hw
        ⟨by linarith [hwA.1, hwt.2], by linarith [hwA.2, hwt.1]⟩]
    have hξsm : ContDiffAt ℝ ∞ (fun w : P × ℝ => ξ w.1 w.2) (p₀, t) :=
      hA'.congr_of_eventuallyEq heq
    have hξev : ∀ᶠ w : P × ℝ in 𝓝 (p₀, t),
        ContDiffAt ℝ ∞ (fun s => ξ w.1 s) w.2 ∧ ContDiffAt ℝ ∞ (fun s => η w.1 s) w.2 := by
      filter_upwards [hR.eventually_nhds, heq.eventually_nhds, hA.continuousAt.eventually
          (isOpen_ne.mem_nhds (show bandAngle f c (B p₀ t) ≠ c by
            rw [hA0]; intro h'; linarith [(_root_.abs_lt.1 (hb t)).1]))] with w hw hwe hwc
      refine ⟨?_, ?_⟩
      · refine ((contDiffAt_bandAngle_comp hf ((B w.1).contMDiff_toFun w.2) hw.self_of_nhds
          hwc).sub contDiffAt_id).congr_of_eventuallyEq ?_
        exact (Continuous.tendsto (continuous_const.prodMk continuous_id) w.2).eventually hwe
      · exact contDiffAt_bandHeight_comp hf ((B w.1).contMDiff_toFun w.2) hw.self_of_nhds
    obtain ⟨b1, b2, b3, b4⟩ := h₀.abs_lt t
    filter_upwards [hR, hξev,
      hξsm.continuousAt.abs.eventually (gt_mem_nhds (by
        show |ξ p₀ t| < δ
        rw [hξ₀]; exact b1)),
      hH.continuousAt.abs.eventually (gt_mem_nhds (by
        show |η p₀ t| < δ
        rw [hη₀]; exact b2)),
      (continuousAt_deriv_snd hξsm).abs.eventually (gt_mem_nhds (by
        show |deriv (ξ p₀) t| < δ
        rw [hξ₀]; exact b3)),
      (continuousAt_deriv_snd hH).abs.eventually (gt_mem_nhds (by
        show |deriv (η p₀) t| < δ
        rw [hη₀]; exact b4))] with w h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2.1, h2.2, h3, h4, h5, h6⟩
  filter_upwards [hev] with p hp
  have hrange : ∀ t, B p t ∈ range f := fun t => by
    rw [← Int.fract_add_floor t, apply_add_int]
    exact (hp _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).1
  have hperξ : Periodic (ξ p) 1 := fun t => by
    have := bandAngle_add_int hf (t - 1 / 2) 1 (hrange t)
    simp only [hξ, Int.cast_one] at this ⊢
    rw [(B p).periodic t, show t + 1 - 1 / 2 = t - 1 / 2 + 1 by ring, this]
    ring
  have hperη : Periodic (η p) 1 := fun t => congrArg (bandHeight f) ((B p).periodic t)
  have hshift : ∀ {φ : ℝ → ℝ}, Periodic φ 1 → ∀ t : ℝ,
      φ = fun s => φ (s + -(⌊t⌋ : ℝ)) := fun {φ} hφ t => funext fun s => by
    have := hφ.int_mul (-⌊t⌋) s
    push_cast at this
    simpa using this.symm
  have hsm : ∀ {φ : ℝ → ℝ}, Periodic φ 1 → (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ φ t) →
      ContDiff ℝ ∞ φ := fun {φ} hφ hc => contDiff_iff_contDiffAt.2 fun t => by
    rw [hshift hφ t]
    exact (hc (t + -(⌊t⌋ : ℝ)) ⟨by simp [Int.floor_le], by
      linarith [Int.lt_floor_add_one t]⟩).comp t (contDiffAt_id.add contDiffAt_const)
  refine ⟨ξ p, η p, ⟨hsm hperξ fun t ht => (hp t ht).2.1, hsm hperη fun t ht => (hp t ht).2.2.1,
    hperξ, hperη, fun t => ?_⟩, fun t => ?_⟩
  · have key : ∀ {φ : ℝ → ℝ}, Periodic φ 1 →
        φ t = φ (Int.fract t) ∧ deriv φ t = deriv φ (Int.fract t) := fun {φ} hφ => by
      have he := hshift hφ t
      have hf' : t + -(⌊t⌋ : ℝ) = Int.fract t := by rw [Int.fract]; ring
      refine ⟨(congrFun he t).trans (congrArg φ hf'), ?_⟩
      conv_lhs => rw [he]
      rw [deriv_comp_add_const, hf']
    obtain ⟨-, -, -, k1, k2, k3, k4⟩ := hp _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [(key hperξ).1, (key hperξ).2, (key hperη).1, (key hperη).2]
    exact ⟨k1, k2, k3, k4⟩
  · simp only [hξ, hη, add_sub_cancel]
    exact (apply_bandAngle_bandHeight hf _ (hrange t)).symm

end NearCore

end HandleCalculus

end
