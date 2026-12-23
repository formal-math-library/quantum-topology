import Canon.Other.Proofs.Lemmas.Skein.Slide.FingerPath
import Canon.Other.Proofs.Lemmas.Skein.Slide.Plumbing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Tubes about the finger and the curve it crosses

Each of the two curves has a tube that is affine along the framing: it is the curve plus a multiple
of the framing plus a multiple of a third field, blended near the crossing into the chart of the
band. The two tubes are plumbed.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace Canon.Skein.Slide

/-- A third vector completing two independent ones to a positive frame. -/
def frameNormal (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The third vector makes the frame positive. -/
lemma det_frameNormal_pos {a b : EuclideanSpace ℝ (Fin 3)} (h : LinearIndependent ℝ ![a, b]) :
    0 < Matrix.det !![a 0, b 0, frameNormal a b 0; a 1, b 1, frameNormal a b 1;
      a 2, b 2, frameNormal a b 2] := by
  have hne : crossProduct (fun i => a i) (fun i => b i) ≠ 0 := by
    refine crossProduct_ne_zero_iff_linearIndependent.2 ?_
    have h' := h.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap (LinearEquiv.ker _)
    have e : ⇑(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ ![a, b] =
        ![fun i => a i, fun i => b i] := funext fun k => by fin_cases k <;> rfl
    exact e ▸ h' 
  have e : crossProduct (fun i => a i) (fun i => b i) = fun i => frameNormal a b i := by
    rw [cross_apply]
    funext i
    fin_cases i <;> simp [frameNormal]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  rw [e] at hi
  have hsum : 0 < frameNormal a b 0 ^ 2 + frameNormal a b 1 ^ 2 + frameNormal a b 2 ^ 2 := by
    fin_cases i <;> simp only [Pi.zero_apply] at hi
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _))
        (sq_nonneg _)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity))
        (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
  refine hsum.trans_eq ?_
  rw [Matrix.det_fin_three]
  simp [frameNormal]
  ring

/-- A periodic cut off, one within `1/256` of the integers and zero beyond `1/128`. -/
def blend (u : ℝ) : ℝ :=
  smoothTransition
    ((cos (2 * π * u) - cos (2 * π / 128)) / (cos (2 * π / 256) - cos (2 * π / 128)))

/-- The cut off is smooth. -/
lemma contDiff_blend : ContDiff ℝ ∞ blend :=
  smoothTransition.contDiff.comp
    (((contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const _)

/-- The cut off has period one. -/
lemma blend_add_one (u : ℝ) : blend (u + 1) = blend u := by
  rw [blend, blend, show 2 * π * (u + 1) = 2 * π * u + 2 * π by ring, cos_add_two_pi]

/-- The cut off only depends on the distance to the nearest integer. -/
lemma blend_nearInt (u : ℝ) : blend u = blend |nearInt u| := by
  have h : cos (2 * π * u) = cos (2 * π * |nearInt u|) := by
    rw [show (2 : ℝ) * π * |nearInt u| = |2 * π * nearInt u| by
      rw [abs_mul, abs_of_pos two_pi_pos], cos_abs, nearInt,
      show 2 * π * (u - round u) = 2 * π * u - round u * (2 * π) by ring, cos_sub_int_mul_two_pi]
  rw [blend, blend, h]

/-- The values of the cut off. -/
lemma blend_mem (u : ℝ) : blend u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- Near the integers the cut off is one. -/
lemma blend_eq_one {u : ℝ} (h : |nearInt u| ≤ 1 / 256) : blend u = 1 := by
  rw [blend_nearInt, blend]
  have hp := pi_pos
  have hd : 0 < cos (2 * π / 256) - cos (2 * π / 128) :=
    sub_pos.2 (cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith))
  refine smoothTransition.one_of_one_le ((one_le_div hd).2 (sub_le_sub_right ?_ _))
  exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) (abs_nonneg _)) (by linarith)
    (by nlinarith [abs_nonneg (nearInt u)])

/-- Away from the integers the cut off vanishes. -/
lemma blend_eq_zero {u : ℝ} (h : 1 / 128 ≤ |nearInt u|) : blend u = 0 := by
  rw [blend_nearInt, blend]
  have hp := pi_pos
  have hd : 0 < cos (2 * π / 256) - cos (2 * π / 128) :=
    sub_pos.2 (cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith))
  refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) hd.le)
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [abs_nearInt_le u]) (by nlinarith)

/-- The tube about `γ` that is affine along `v` and blended into `θ` near the integers. -/
def blendTube (γ v : ℝ → EuclideanSpace ℝ (Fin 3))
    (θ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)) (z : ℝ × (Fin 2 → ℝ)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 - blend z.1) • (γ z.1 + z.2 0 • v z.1 + z.2 1 • frameNormal (deriv γ z.1) (v z.1)) +
    blend z.1 • θ (nearInt z.1, z.2)

/-- The hypotheses of blending a local tube into an affine one. -/
structure IsBlendable (γ v : ℝ → EuclideanSpace ℝ (Fin 3))
    (θ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth_curve : ContDiff ℝ ∞ γ
  smooth_field : ContDiff ℝ ∞ v
  smooth_local : ContDiff ℝ ∞ θ
  periodic_curve : Function.Periodic γ 1
  periodic_field : Function.Periodic v 1
  independent : ∀ t, LinearIndependent ℝ ![deriv γ t, v t]
  local_line : ∀ u, |u| < 1 / 64 → ∀ s : ℝ, θ (u, ![s, 0]) = γ u + s • v u
  local_pos : ∀ u, |u| < 1 / 64 → 0 < tubeDet (fderiv ℝ θ (u, (0 : Fin 2 → ℝ)))

namespace IsBlendable

variable {γ v : ℝ → EuclideanSpace ℝ (Fin 3)} {θ : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3)}
  (h : IsBlendable γ v θ)
include h

/-- The blended tube is smooth. -/
lemma contDiff : ContDiff ℝ ∞ (blendTube γ v θ) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have hn : ContDiff ℝ ∞ fun t => frameNormal (deriv γ t) (v t) := by
    have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 h.smooth_curve).2
    have hc : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ f → ∀ i,
        ContDiff ℝ ∞ fun t => f t i := fun hf i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;>
      exact ((hc hd _).mul (hc h.smooth_field _)).sub ((hc hd _).mul (hc h.smooth_field _))
  have haff : ContDiff ℝ ∞ fun z : ℝ × (Fin 2 → ℝ) =>
      γ z.1 + z.2 0 • v z.1 + z.2 1 • frameNormal (deriv γ z.1) (v z.1) :=
    ((h.smooth_curve.comp contDiff_fst).add
      (((contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_snd).smul
        (h.smooth_field.comp contDiff_fst))).add
      (((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_snd).smul (hn.comp contDiff_fst))
  by_cases hz : |nearInt z.1| < 1 / 2
  · refine ContDiffAt.add
      ((contDiff_const.sub (contDiff_blend.comp contDiff_fst)).smul haff).contDiffAt
      ((contDiff_blend.comp contDiff_fst).contDiffAt.smul ?_)
    refine ContDiffAt.congr_of_eventuallyEq
      ((h.smooth_local.comp ((contDiff_fst.sub (contDiff_const (c := (round z.1 : ℝ)))).prodMk
        contDiff_snd)).contDiffAt (x := z)) ?_
    filter_upwards [(continuous_fst.tendsto z).eventually (eventually_nearInt_eq hz)] with w hw
    simp [hw]
  · refine haff.contDiffAt.congr_of_eventuallyEq ?_
    obtain ⟨j, hj⟩ : ∃ j : ℤ, z.1 = j + 1 / 2 := by
      have he := le_antisymm (abs_nearInt_le z.1) (not_lt.1 hz)
      rcases (abs_eq (by norm_num)).1 he with e | e <;> rw [nearInt] at e
      · exact ⟨round z.1, by linarith⟩
      · exact ⟨round z.1 - 1, by push_cast; linarith⟩
    have hev : ∀ᶠ u in 𝓝 z.1, blend u = 0 := by
      filter_upwards [Ioo_mem_nhds (show z.1 - 1 / 4 < z.1 by linarith)
        (show z.1 < z.1 + 1 / 4 by linarith)] with u hu
      refine blend_eq_zero ?_
      rcases le_or_gt (round u) j with hr | hr
      · have : (round u : ℝ) ≤ j := by exact_mod_cast hr
        rw [nearInt]
        exact le_trans (by linarith [hu.1]) (le_abs_self _)
      · have : (j : ℝ) + 1 ≤ round u := by exact_mod_cast hr
        rw [nearInt]
        exact le_trans (by linarith [hu.2]) (neg_le_abs _)
    filter_upwards [(continuous_fst.tendsto z).eventually hev] with w hw
    simp [blendTube, hw]

/-- The blended tube is periodic along the curve. -/
lemma periodic (t : ℝ) (w : Fin 2 → ℝ) : blendTube γ v θ (t + 1, w) = blendTube γ v θ (t, w) := by
  have hd : deriv γ (t + 1) = deriv γ t := by
    rw [← deriv_comp_add_const, show (fun u => γ (u + 1)) = γ from funext h.periodic_curve]
  have hn : nearInt (t + 1) = nearInt t := by simpa using nearInt_add_intCast t 1
  simp only [blendTube, blend_add_one, h.periodic_curve t, h.periodic_field t, hn, hd]

/-- Along the framing the blended tube is affine. -/
lemma line (t s : ℝ) : blendTube γ v θ (t, ![s, 0]) = γ t + s • v t := by
  simp only [blendTube, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_smul, add_zero]
  rcases lt_or_ge |nearInt t| (1 / 128) with ht | ht
  · rw [h.local_line _ (ht.trans (by norm_num)), nearInt,
      show t - (round t : ℤ) = t - (round t : ℤ) * 1 by rw [mul_one],
      h.periodic_curve.sub_int_mul_eq, h.periodic_field.sub_int_mul_eq, ← add_smul]
    simp
  · rw [blend_eq_zero ht]
    simp

/-- The blended tube has its middle on the curve. -/
lemma middle (t : ℝ) : blendTube γ v θ (t, 0) = γ t := by
  have := h.line t 0
  rwa [show (![(0 : ℝ), 0] : Fin 2 → ℝ) = 0 from funext fun i => by fin_cases i <;> rfl, zero_smul,
    add_zero] at this

omit h in
/-- Near the integers the blended tube is the local one. -/
lemma near {t : ℝ} (ht : |t| ≤ 1 / 256) (w : Fin 2 → ℝ) :
    blendTube γ v θ (t, w) = θ (t, w) := by
  have hn : nearInt t = t := by
    rw [nearInt_of_abs_sub_lt (k := 0) (by rw [Int.cast_zero, sub_zero]; linarith), Int.cast_zero,
      sub_zero]
  simp [blendTube, hn, blend_eq_one (show |nearInt t| ≤ 1 / 256 by rwa [hn])]

/-- The blended tube has positive frames along the middle. -/
lemma pos (t : ℝ) : 0 < tubeDet (fderiv ℝ (blendTube γ v θ) (t, 0)) := by
  set D := fderiv ℝ (blendTube γ v θ) (t, 0)
  have hD : HasFDerivAt (blendTube γ v θ) D (t, 0) :=
    (h.contDiff.differentiable (by simp) _).hasFDerivAt
  have c₁ : D (1, 0) = deriv γ t := by
    have := hD.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : Fin 2 → ℝ)))
    exact ((this.congr_of_eventuallyEq
        (Eventually.of_forall fun u => (h.middle u).symm)).deriv).symm
  have hl : ∀ e : Fin 2 → ℝ, HasDerivAt (fun s : ℝ => (t, s • e)) ((0 : ℝ), e) 0 := fun e =>
    (hasDerivAt_const (0 : ℝ) t).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const e)
  have hcomp : ∀ e : Fin 2 → ℝ,
      HasDerivAt (fun s : ℝ => blendTube γ v θ (t, s • e)) (D (0, e)) 0 := fun e =>
    hD.comp_hasDerivAt_of_eq (0 : ℝ) (hl e) (by simp)
  have c₂ : D (0, ![1, 0]) = v t := by
    refine (hcomp ![1, 0]).unique ?_
    have e : (fun s : ℝ => blendTube γ v θ (t, s • ![1, 0])) = fun s => γ t + s • v t :=
      funext fun s => by rw [show s • (![1, 0] : Fin 2 → ℝ) = ![s, 0] by simp, h.line]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v t)).const_add (γ t)
  set n := frameNormal (deriv γ t) (v t)
  set T := fderiv ℝ θ (nearInt t, 0) (0, ![0, 1])
  have c₃ : D (0, ![0, 1]) = (1 - blend t) • n + blend t • T := by
    refine (hcomp ![0, 1]).unique ?_
    have e : (fun s : ℝ => blendTube γ v θ (t, s • ![0, 1])) = fun s =>
        (1 - blend t) • (γ t + s • n) + blend t • θ (nearInt t, s • ![0, 1]) :=
      funext fun s => by simp [blendTube, n]
    rw [e]
    refine ((((hasDerivAt_id (0 : ℝ)).smul_const n).const_add (γ t)).const_smul
      (1 - blend t)).congr_deriv (by simp) |>.add (HasDerivAt.const_smul (blend t) ?_)
    exact (h.smooth_local.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (nearInt t)).prodMk
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (![0, 1] : Fin 2 → ℝ))) (by simp)
  have hfree := det_frameNormal_pos (h.independent t)
  rw [tubeDet, c₁, c₂, c₃]
  obtain ⟨b0, b1⟩ := blend_mem t
  rcases lt_or_ge |nearInt t| (1 / 128) with ht | ht
  · have ht' : |nearInt t| < 1 / 64 := ht.trans (by norm_num)
    have hloc := h.local_pos _ ht'
    have hDθ := (h.smooth_local.differentiable (by simp) (nearInt t, 0)).hasFDerivAt
    have d₁ : fderiv ℝ θ (nearInt t, 0) (1, 0) = deriv γ t := by
      have := hDθ.comp_hasDerivAt (nearInt t)
        ((hasDerivAt_id (nearInt t)).prodMk (hasDerivAt_const _ (0 : Fin 2 → ℝ)))
      have e : (θ ∘ fun u => (id u, (0 : Fin 2 → ℝ))) =ᶠ[𝓝 (nearInt t)] γ := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht'] with u hu
        have := h.local_line u hu 0
        rwa [show (![(0 : ℝ), 0] : Fin 2 → ℝ) = 0 from funext fun i => by fin_cases i <;> rfl,
          zero_smul, add_zero] at this
      rw [← (this.congr_of_eventuallyEq e.symm).deriv, nearInt,
        show t - (round t : ℤ) = t + -((round t : ℤ) : ℝ) by ring, ← deriv_comp_add_const,
        show (fun u => γ (u + -((round t : ℤ) : ℝ))) = γ from funext fun u => by
          rw [← sub_eq_add_neg, show u - (round t : ℤ) = u - (round t : ℤ) * 1 by rw [mul_one],
            h.periodic_curve.sub_int_mul_eq]]
    have d₂ : fderiv ℝ θ (nearInt t, 0) (0, ![1, 0]) = v t := by
      have := hDθ.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (nearInt t)).prodMk
        (show HasDerivAt (fun s : ℝ => s • (![1, 0] : Fin 2 → ℝ)) ![1, 0] 0 by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const (![1, 0] : Fin 2 → ℝ))) (by simp)
      refine this.unique ?_
      have e : (θ ∘ fun s : ℝ => (nearInt t, s • (![1, 0] : Fin 2 → ℝ))) =
          fun s => γ (nearInt t) + s • v t := funext fun s => by
        rw [Function.comp_apply, show s • (![1, 0] : Fin 2 → ℝ) = ![s, 0] by simp,
          h.local_line _ ht', nearInt,
          show t - (round t : ℤ) = t - (round t : ℤ) * 1 by rw [mul_one],
          h.periodic_field.sub_int_mul_eq]
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v t)).const_add (γ (nearInt t))
    rw [tubeDet, d₁, d₂] at hloc
    simp only [Matrix.det_fin_three] at hfree hloc ⊢
    simp at hfree hloc ⊢
    rcases b0.lt_or_eq with hb | hb
    · have p₁ := mul_lt_mul_of_pos_left hloc hb
      have p₂ := mul_le_mul_of_nonneg_left hfree.le (show 0 ≤ 1 - blend t by linarith)
      linarith
    · rw [← hb]; linarith
  · rw [blend_eq_zero ht]
    simpa [n] using hfree

end IsBlendable

/-- The chart near the first crossing, affine along the framing. -/
def crossingChart (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  φ (squareMap (p.1, 0)) + p.2 • chartVertical φ (squareMap (p.1, 0))

/-- The local tube about the curve at the side `x = 1`. -/
def sideLocal (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (z : ℝ × (Fin 2 → ℝ)) : EuclideanSpace ℝ (Fin 3) :=
  crossingChart φ ((z.1, -z.2 1), z.2 0)

/-- The local tube about the finger. -/
def fingerLocal (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (z : ℝ × (Fin 2 → ℝ)) : EuclideanSpace ℝ (Fin 3) :=
  crossingChart φ ((z.2 1, z.1), z.2 0)

namespace SlideData

variable {S : Set (EuclideanSpace ℝ (Fin 3))} (D : SlideData S)

/-- The tube about the second curve, centred at the crossing. -/
def sideTube : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3) :=
  blendTube (fun t => D.b (t + 3 / 16)) (fun t => D.vb (t + 3 / 16)) (sideLocal D.φ)

/-- The tube about the raised finger, centred at the crossing. -/
def fingerTube (η : ℝ) : ℝ × (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3) :=
  blendTube (fun t => D.fingerPath η 1 (t + 1 / 16)) (fun t => D.fingerFraming η 1 (t + 1 / 16))
    (fingerLocal D.φ)

/-- The chart at the crossing is smooth. -/
lemma contDiff_crossingChart : ContDiff ℝ ∞ (crossingChart D.φ) := by
  have hq : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => squareMap (p.1, 0) :=
    contDiff_squareMap.comp (contDiff_fst.prodMk contDiff_const)
  exact (D.smooth_chart.comp hq).add
    (contDiff_snd.smul ((contDiff_chartVertical D.smooth_chart).comp hq))

/-- The chart at the crossing is positive on the band. -/
lemma coordDet_crossingChart_pos {a c : ℝ} (hc : |c| ≤ 1 / 64) :
    0 < coordDet (fderiv ℝ (crossingChart D.φ) ((a, c), 0)) := by
  set p : (ℝ × ℝ) × ℝ := ((a, c), 0)
  set q := squareMap ((a, c), 0)
  set J : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ squareMap p with hJdef
  have hJ : ∀ v, J v = !₂[16 * (1 - 16 * c) * v.1.2, 16 * (v.1.2 - v.1.1), v.2] :=
    fun v => fderiv_squareMap (q := p) hc v
  have hS : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => squareMap (x.1, 0))
      (J.comp ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod 0)) p :=
    HasFDerivAt.comp (g := squareMap) (f := fun x : (ℝ × ℝ) × ℝ => (x.1, (0 : ℝ))) p
      (contDiff_squareMap.differentiable (by simp) p).hasFDerivAt
      (hasFDerivAt_fst.prodMk (hasFDerivAt_const (0 : ℝ) p))
  have hZ := ((contDiff_chartVertical D.smooth_chart).differentiable (by simp) q).hasFDerivAt.comp
    p hS
  have hF : HasFDerivAt (crossingChart D.φ) _ p :=
    ((D.smooth_chart.differentiable (by simp) q).hasFDerivAt.comp p hS).add
      (hasFDerivAt_snd.smul hZ)
  have e : ∀ v : (ℝ × ℝ) × ℝ, fderiv ℝ (crossingChart D.φ) p v = fderiv ℝ D.φ q (J v) := by
    intro v
    rw [hF.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    show fderiv ℝ D.φ q (J (v.1, 0)) + ((0 : ℝ) • _ + v.2 • chartVertical D.φ q) = _
    rw [zero_smul, zero_add, chartVertical, ← map_smul, ← map_add, hJ, hJ]
    congr 1
    ext i
    fin_cases i <;> simp
  have hL : ∀ w i, fderiv ℝ D.φ q w i = ∑ k, fderiv ℝ D.φ q (EuclideanSpace.single k 1) i * w k :=
      by
    intro w i
    have hw : w = ∑ k, w k • EuclideanSpace.single k (1 : ℝ) := by
      refine PiLp.ext fun j => ?_
      simp [Pi.single_apply]
    conv_lhs => rw [hw]
    simp [Fin.sum_univ_three, mul_comm]
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![J ((1, 0), 0) 0, J ((0, 1), 0) 0, J ((0, 0), 1) 0;
      J ((1, 0), 0) 1, J ((0, 1), 0) 1, J ((0, 0), 1) 1;
      J ((1, 0), 0) 2, J ((0, 1), 0) 2, J ((0, 0), 1) 2] with hM
  refine lt_of_lt_of_eq (mul_pos (D.pos_chart q) (det_squareMap_pos (q := p) hc)) ?_
  show Matrix.det (Matrix.of fun i k => fderiv ℝ D.φ q (EuclideanSpace.single k 1) i) *
    Matrix.det M = _
  rw [← Matrix.det_mul, coordDet]
  congr 1
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply, e, hL (J _), hM, Fin.sum_univ_three]

/-- The local tube about the side is smooth. -/
lemma contDiff_sideLocal : ContDiff ℝ ∞ (sideLocal D.φ) :=
  D.contDiff_crossingChart.comp ((contDiff_fst.prodMk
    ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_snd).neg).prodMk
      ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_snd))

/-- The local tube about the finger is smooth. -/
lemma contDiff_fingerLocal : ContDiff ℝ ∞ (fingerLocal D.φ) :=
  D.contDiff_crossingChart.comp ((((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_snd).prodMk
    contDiff_fst).prodMk ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_snd))

/-- Near the crossing the side and its framing are read in the chart. -/
lemma side_near {u : ℝ} (hu : |u| ≤ 1 / 32) : D.b (u + 3 / 16) = D.φ (squareMap ((u, 0), 0)) ∧
    D.vb (u + 3 / 16) = chartVertical D.φ (squareMap ((u, 0), 0)) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hu
  obtain ⟨e₁, e₂⟩ := D.side_b (u + 3 / 16) ⟨by linarith, by linarith⟩
  rw [e₁, e₂, squareMap_fst, show 2 - 16 * (u + 3 / 16) = -1 - 16 * u by ring]
  exact ⟨rfl, rfl⟩

/-- Near the crossing the finger and its framing are read in the chart. -/
lemma finger_near (η : ℝ) {u : ℝ} (hu : |u| ≤ 1 / 32) :
    D.fingerPath η 1 (u + 1 / 16) = D.φ (squareMap ((0, u), 0)) ∧
      D.fingerFraming η 1 (u + 1 / 16) = chartVertical D.φ (squareMap ((0, u), 0)) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hu
  have ht : u + 1 / 16 ∈ Ico (0 : ℝ) (1 / 4) := ⟨by linarith, by linarith⟩
  rw [fingerPath, fingerFraming, periodicPatch_of_mem ht, periodicPatch_of_mem ht,
    squareMap_snd η (by linarith), show 16 * (u + 1 / 16) - 2 = -1 + 16 * u by ring]
  exact ⟨rfl, rfl⟩

/-- The tube about the side is a blended one. -/
lemma isBlendable_side :
    IsBlendable (fun t => D.b (t + 3 / 16)) (fun t => D.vb (t + 3 / 16)) (sideLocal D.φ) where
  smooth_curve := D.smooth_b.comp (contDiff_id.add contDiff_const)
  smooth_field := D.smooth_vb.comp (contDiff_id.add contDiff_const)
  smooth_local := D.contDiff_sideLocal
  periodic_curve t := by simp only; rw [add_right_comm]; exact D.periodic_b _
  periodic_field t := by simp only; rw [add_right_comm]; exact D.periodic_vb _
  independent t := by
    rw [deriv_comp_add_const]
    simpa using D.independent_b 0 (left_mem_Icc.2 D.width_pos.le) (t + 3 / 16)
  local_line u hu s := by
    obtain ⟨e₁, e₂⟩ := D.side_near (u := u) (by linarith)
    simp [sideLocal, crossingChart, e₁, e₂]
  local_pos u hu := by
    have hG := (D.contDiff_crossingChart.differentiable (by simp) ((u, 0), 0)).hasFDerivAt
    have hd : HasFDerivAt (fun z : ℝ × (Fin 2 → ℝ) => ((z.1, -z.2 1), z.2 0))
        (((ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).prod
          (-((ContinuousLinearMap.proj (1 : Fin 2)).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))))).prod
          ((ContinuousLinearMap.proj (0 : Fin 2)).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)))) (u, (0 : Fin 2 → ℝ)) :=
      (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hc : HasFDerivAt (sideLocal D.φ) _ (u, (0 : Fin 2 → ℝ)) :=
      HasFDerivAt.comp (g := crossingChart D.φ) (u, (0 : Fin 2 → ℝ))
        (by simpa using hG) hd
    refine lt_of_lt_of_eq (D.coordDet_crossingChart_pos (a := u) (c := 0) (by norm_num)) ?_
    rw [tubeDet, hc.fderiv, coordDet]
    simp [Matrix.det_fin_three]
    rw [show (((0 : ℝ), (-1 : ℝ)), (0 : ℝ)) = -(((0 : ℝ), (1 : ℝ)), (0 : ℝ)) by simp, map_neg]
    simp
    ring

/-- The tube about the finger is a blended one. -/
lemma isBlendable_finger (η : ℝ) :
    IsBlendable (fun t => D.fingerPath η 1 (t + 1 / 16))
      (fun t => D.fingerFraming η 1 (t + 1 / 16)) (fingerLocal D.φ) where
  smooth_curve := D.contDiff_fingerPath.comp
    ((contDiff_const (c := (η, (1 : ℝ)))).prodMk (contDiff_id.add contDiff_const))
  smooth_field := D.contDiff_fingerFraming.comp
    ((contDiff_const (c := (η, (1 : ℝ)))).prodMk (contDiff_id.add contDiff_const))
  smooth_local := D.contDiff_fingerLocal
  periodic_curve t := by simp only; rw [add_right_comm]; exact D.periodic_fingerPath η 1 _
  periodic_field t := by simp only; rw [add_right_comm]; exact D.periodic_fingerFraming η 1 _
  independent t := by
    rw [deriv_comp_add_const]
    exact D.independent_fingerPath η 1 (t + 1 / 16)
  local_line u hu s := by
    obtain ⟨e₁, e₂⟩ := D.finger_near η (u := u) (by linarith)
    rw [e₁, e₂]
    simp [fingerLocal, crossingChart]
  local_pos u hu := by
    have hG := (D.contDiff_crossingChart.differentiable (by simp) ((0, u), 0)).hasFDerivAt
    have hd : HasFDerivAt (fun z : ℝ × (Fin 2 → ℝ) => ((z.2 1, z.1), z.2 0))
        ((((ContinuousLinearMap.proj (1 : Fin 2)).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))).prod
          (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ))).prod
          ((ContinuousLinearMap.proj (0 : Fin 2)).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)))) (u, (0 : Fin 2 → ℝ)) :=
      (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hc : HasFDerivAt (fingerLocal D.φ) _ (u, (0 : Fin 2 → ℝ)) :=
      HasFDerivAt.comp (g := crossingChart D.φ) (u, (0 : Fin 2 → ℝ))
        (by simpa using hG) hd
    refine lt_of_lt_of_eq (D.coordDet_crossingChart_pos (a := 0) (c := u) hu.le) ?_
    rw [tubeDet, hc.fderiv, coordDet]
    simp [Matrix.det_fin_three]
    ring

/-- The two tubes are plumbed. -/
theorem isPlumbed {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) 2) :
    IsPlumbed D.sideTube (D.fingerTube η) where
  smooth₁ := D.isBlendable_side.contDiff
  smooth₂ := (D.isBlendable_finger η).contDiff
  periodic₁ := D.isBlendable_side.periodic
  periodic₂ := (D.isBlendable_finger η).periodic
  pos₁ := D.isBlendable_side.pos
  pos₂ := (D.isBlendable_finger η).pos
  injective₁ s t e := by
    rw [sideTube, D.isBlendable_side.middle, D.isBlendable_side.middle] at e
    obtain ⟨-, k, hk⟩ := D.injective_annulus 0 (left_mem_Icc.2 D.width_pos.le) 0
      (left_mem_Icc.2 D.width_pos.le) (s + 3 / 16) (t + 3 / 16) (by simpa using e)
    exact ⟨k, by linarith⟩
  injective₂ s t e := by
    rw [fingerTube, (D.isBlendable_finger η).middle, (D.isBlendable_finger η).middle] at e
    obtain ⟨k, hk⟩ := D.fingerPath_injective ⟨hη.1.le, hη.2⟩ ⟨zero_le_one, le_rfl⟩ e
    exact ⟨k, by linarith⟩
  meet s t e := by
    rw [sideTube, fingerTube, D.isBlendable_side.middle, (D.isBlendable_finger η).middle] at e
    obtain ⟨h₁, h₂⟩ := D.fingerPath_eq_b hη e.symm
    rw [Int.fract] at h₁ h₂
    exact ⟨nearInt_eq_zero_of_sub (k := ⌊s + 3 / 16⌋) (by linarith),
      nearInt_eq_zero_of_sub (k := ⌊t + 1 / 16⌋) (by linarith)⟩
  agree := ⟨1 / 256, by norm_num, fun a c b ha hc _ => by
    rw [sideTube, fingerTube, IsBlendable.near ha.le, IsBlendable.near hc.le]
    simp [sideLocal, fingerLocal]⟩

/-- Below its middle the tube about the side runs along the annulus. -/
lemma sideTube_line (t s : ℝ) :
    D.sideTube (t, ![s, 0]) = D.b (t + 3 / 16) + s • D.vb (t + 3 / 16) :=
  D.isBlendable_side.line t s

/-- The tube about the finger is affine along its framing. -/
lemma fingerTube_line (η t s : ℝ) : D.fingerTube η (t, ![s, 0]) =
    D.fingerPath η 1 (t + 1 / 16) + s • D.fingerFraming η 1 (t + 1 / 16) :=
  (D.isBlendable_finger η).line t s

end SlideData

end Canon.Skein.Slide
