import Canon.Skein.MultiCurve.DehnThurston
import Canon.Skein.MultiCurve.DehnThurston.Sanity
import Mathlib.Geometry.Manifold.Instances.Real

noncomputable section

open Complex Set Manifold Topology WithLp ComplexConjugate

namespace QT.Witnesses.Skein.MultiCurve.DehnThurston

/-- The collared pants `F`: the model pants with the three collar annuli attached. -/
def collared : Set ℂ := {x | ‖x - 0‖ ≤ 5 ∧ 1 / 2 ≤ ‖x - -2‖ ∧ 1 / 2 ≤ ‖x - 2‖}

/-- The collared pants as a space. -/
abbrev Surf : Type := ↥collared

theorem zero_mem_collared : (0 : ℂ) ∈ collared := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num

open Classical in
/-- A point of `ℂ` as a point of `F` (a fixed point of `F` off `F`). -/
def toF (z : ℂ) : Surf := if h : z ∈ collared then ⟨z, h⟩ else ⟨0, zero_mem_collared⟩

theorem toF_of_mem {z : ℂ} (h : z ∈ collared) : toF z = ⟨z, h⟩ := dif_pos h

theorem toF_val {z : ℂ} (h : z ∈ collared) : (toF z).1 = z := by rw [toF_of_mem h]

theorem toF_coe (x : Surf) : toF x.1 = x := toF_of_mem x.2

theorem toF_injOn {z w : ℂ} (hz : z ∈ collared) (hw : w ∈ collared) (h : toF z = toF w) :
    z = w := by
  rw [← toF_val hz, ← toF_val hw, h]

theorem continuousOn_toF {X : Type*} [TopologicalSpace X] {f : X → ℂ} {s : Set X}
    (hf : ContinuousOn f s) (hm : MapsTo f s collared) :
    ContinuousOn (fun x ↦ toF (f x)) s := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  exact hf.congr fun x hx ↦ by simp only [Function.comp_apply, toF_val (hm hx)]

/-- Reverse triangle inequality through a second centre. -/
theorem far (x a b : ℂ) : ‖a - b‖ - ‖x - a‖ ≤ ‖x - b‖ := by
  have := norm_sub_le (x - b) (x - a)
  rw [show x - b - (x - a) = a - b by ring] at this
  linarith

theorem near (x a b : ℂ) : ‖x - b‖ ≤ ‖x - a‖ + ‖a - b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem norm_sub_numeral :
    ‖(0 : ℂ) - -2‖ = 2 ∧ ‖(0 : ℂ) - 2‖ = 2 ∧ ‖(-2 : ℂ) - 0‖ = 2 ∧ ‖(-2 : ℂ) - 2‖ = 4 ∧
      ‖(2 : ℂ) - 0‖ = 2 ∧ ‖(2 : ℂ) - -2‖ = 4 := by
  norm_num

/-- The point `(a, b)` of `ℝ²`. -/
def pt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := toLp 2 ![a, b]

@[simp] theorem pt_zero (a b : ℝ) : pt a b 0 = a := rfl

@[simp] theorem pt_one (a b : ℝ) : pt a b 1 = b := rfl

theorem pt_eta (y : EuclideanSpace ℝ (Fin 2)) : pt (y 0) (y 1) = y := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> rfl

theorem continuousOn_pt {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ pt (f x) (g x)) s :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.2 fun i ↦ by fin_cases i <;> simpa)

theorem continuous_coord (i : Fin 2) : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ y i :=
  PiLp.continuous_apply 2 _ i

/-- `u · conj u = 1` on the circle. -/
theorem mul_conj_circle (x : ℂ) (u : Circle) : x * (u : ℂ) * conj (u : ℂ) = x := by
  rw [mul_assoc, mul_conj, Circle.normSq_coe, ofReal_one, mul_one]

theorem conj_mul_circle (x : ℂ) (u : Circle) : x * conj (u : ℂ) * (u : ℂ) = x := by
  rw [mul_assoc, mul_comm (conj _), mul_conj, Circle.normSq_coe, ofReal_one, mul_one]

theorem isInducing_val_half :
    IsInducing (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
  IsInducing.subtypeVal

/-- The unit vector `e = √(1 - b²) + b i`. -/
def unitVec (b : ℝ) : ℂ := (Real.sqrt (1 - b ^ 2) : ℝ) + b * I

theorem norm_unitVec {b : ℝ} (hb : b ^ 2 ≤ 1) : ‖unitVec b‖ = 1 := by
  have h2 : ‖unitVec b‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, unitVec, normSq_add_mul_I, Real.sq_sqrt (by linarith)]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), h2, Real.sqrt_one]

theorem re_unitVec (b : ℝ) : (unitVec b).re = Real.sqrt (1 - b ^ 2) := by simp [unitVec]

theorem im_unitVec (b : ℝ) : (unitVec b).im = b := by simp [unitVec]

/-- The collar coordinates at the circle `|z - c| = ρ` seen from the ray `u`: `σ (|z - c| - ρ)`
(the distance to the circle, on the side `σ`) and the sine of the angle from `u`. -/
def bdFun (c : ℂ) (ρ σ : ℝ) (u : Circle) (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  pt (σ * (‖z - c‖ - ρ)) (((z - c) * conj (u : ℂ)).im / ‖z - c‖)

/-- The inverse of the collar coordinates. -/
def bdInv (c : ℂ) (ρ σ : ℝ) (u : Circle) (y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  c + ((ρ + σ * y 0 : ℝ) * unitVec (y 1)) * u

theorem bdInv_sub (c : ℂ) (ρ σ : ℝ) (u : Circle) (y : EuclideanSpace ℝ (Fin 2)) :
    (bdInv c ρ σ u y - c) * conj (u : ℂ) = (ρ + σ * y 0 : ℝ) * unitVec (y 1) := by
  rw [bdInv, add_sub_cancel_left, mul_conj_circle]

theorem norm_bdInv_sub (c : ℂ) (ρ σ : ℝ) (u : Circle) (y : EuclideanSpace ℝ (Fin 2))
    (hr : 0 ≤ ρ + σ * y 0) (hb : y 1 ^ 2 ≤ 1) : ‖bdInv c ρ σ u y - c‖ = ρ + σ * y 0 := by
  rw [bdInv, add_sub_cancel_left, norm_mul, norm_mul, Circle.norm_coe, norm_unitVec hb,
    norm_real, Real.norm_of_nonneg hr, mul_one, mul_one]

theorem norm_mul_conj (v : ℂ) (u : Circle) : ‖v * conj (u : ℂ)‖ = ‖v‖ := by
  rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]

/-- The collar coordinates invert: `bdInv (bdFun z) = z` off the ray opposite `u`. -/
theorem bdInv_bdFun (c : ℂ) (ρ σ : ℝ) (u : Circle) (hσ : σ * σ = 1) (z : ℂ)
    (hz : 0 < ((z - c) * conj (u : ℂ)).re) : bdInv c ρ σ u (bdFun c ρ σ u z) = z := by
  set w := (z - c) * conj (u : ℂ) with hw
  have hrw : ‖w‖ = ‖z - c‖ := norm_mul_conj _ _
  have hpos : 0 < ‖z - c‖ := by
    rw [← hrw]; exact lt_of_lt_of_le hz (re_le_norm w)
  have hsq : w.re ^ 2 + w.im ^ 2 = ‖z - c‖ ^ 2 := by
    rw [← hrw, Complex.sq_norm, normSq_apply]; ring
  have hr : ρ + σ * (σ * (‖z - c‖ - ρ)) = ‖z - c‖ := by
    rw [← mul_assoc, hσ]; ring
  have hsqrt : Real.sqrt (1 - (w.im / ‖z - c‖) ^ 2) = w.re / ‖z - c‖ := by
    rw [show 1 - (w.im / ‖z - c‖) ^ 2 = (w.re / ‖z - c‖) ^ 2 by
      field_simp; linarith]
    exact Real.sqrt_sq (div_nonneg hz.le hpos.le)
  have hw' : ((‖z - c‖ : ℝ) : ℂ) * unitVec (w.im / ‖z - c‖) = w := by
    rw [unitVec, hsqrt]
    apply Complex.ext <;> simp <;> field_simp
  simp only [bdInv, bdFun, pt_zero, pt_one]
  rw [hr, hw', hw, conj_mul_circle]
  ring

/-- The collar chart at the circle `|z - c| = ρ` (`F` on its side `σ`, width `δ`) from the ray
`u`: the source is the part of the collar of width `δ` in the open half-plane around `u`. -/
def bdChart (c : ℂ) (ρ σ δ : ℝ) (u : Circle) (hσ : σ * σ = 1)
    (hr : ∀ a : ℝ, 0 ≤ a → a < δ → 0 < ρ + σ * a)
    (hT : ∀ z ∈ collared, 0 ≤ σ * (‖z - c‖ - ρ))
    (hT' : ∀ p : ℂ, 0 ≤ σ * (‖p - c‖ - ρ) → σ * (‖p - c‖ - ρ) < δ → p ∈ collared) :
    OpenPartialHomeomorph Surf (EuclideanHalfSpace 2) where
  toFun z := ⟨bdFun c ρ σ u z.1, by simpa [bdFun] using hT z.1 z.2⟩
  invFun y := toF (bdInv c ρ σ u y.1)
  source := {z | σ * (‖z.1 - c‖ - ρ) < δ ∧ 0 < ((z.1 - c) * conj (u : ℂ)).re}
  target := {y | y.1 0 < δ ∧ -1 < y.1 1 ∧ y.1 1 < 1}
  map_source' := by
    rintro z ⟨h1, h2⟩
    set w := (z.1 - c) * conj (u : ℂ)
    have hrw : ‖w‖ = ‖z.1 - c‖ := norm_mul_conj _ _
    have hlt : |w.im| < ‖w‖ := abs_im_lt_norm.2 h2.ne'
    have hpos : 0 < ‖w‖ := lt_of_le_of_lt (abs_nonneg _) hlt
    rw [hrw] at hlt hpos
    refine ⟨by simpa [bdFun] using h1, ?_, ?_⟩
    · show -1 < w.im / ‖z.1 - c‖
      rw [lt_div_iff₀ hpos]; linarith [neg_abs_le w.im]
    · show w.im / ‖z.1 - c‖ < 1
      rw [div_lt_one hpos]; linarith [le_abs_self w.im]
  map_target' := by
    rintro ⟨y, hy0⟩ ⟨h1, h2, h3⟩
    have hy0' : 0 ≤ y 0 := hy0
    have hb : y 1 ^ 2 ≤ 1 := by nlinarith
    have hr' := hr _ hy0' h1
    have hn := norm_bdInv_sub c ρ σ u y hr'.le hb
    have hsig : σ * (‖bdInv c ρ σ u y - c‖ - ρ) = y 0 := by
      rw [hn, add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
    have hm : bdInv c ρ σ u y ∈ collared :=
      hT' _ (by rw [hsig]; exact hy0') (by rw [hsig]; exact h1)
    show σ * (‖(toF _).1 - c‖ - ρ) < δ ∧ 0 < (((toF _).1 - c) * conj (u : ℂ)).re
    rw [toF_val hm, hsig, bdInv_sub]
    refine ⟨h1, ?_⟩
    rw [re_ofReal_mul, re_unitVec]
    exact mul_pos hr' (Real.sqrt_pos.2 (by nlinarith))
  left_inv' := by
    rintro z ⟨-, h2⟩
    show toF (bdInv c ρ σ u (bdFun c ρ σ u z.1)) = z
    rw [bdInv_bdFun c ρ σ u hσ z.1 h2, toF_coe]
  right_inv' := by
    rintro ⟨y, hy0⟩ ⟨h1, h2, h3⟩
    have hy0' : 0 ≤ y 0 := hy0
    have hb : y 1 ^ 2 ≤ 1 := by nlinarith
    have hr' := hr _ hy0' h1
    have hn := norm_bdInv_sub c ρ σ u y hr'.le hb
    have hsig : σ * (‖bdInv c ρ σ u y - c‖ - ρ) = y 0 := by
      rw [hn, add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
    have hm : bdInv c ρ σ u y ∈ collared :=
      hT' _ (by rw [hsig]; exact hy0') (by rw [hsig]; exact h1)
    apply Subtype.ext
    show bdFun c ρ σ u (toF (bdInv c ρ σ u y)).1 = y
    rw [toF_val hm, bdFun, hsig, bdInv_sub, hn, im_ofReal_mul, im_unitVec,
      mul_div_cancel_left₀ _ hr'.ne', pt_eta]
  open_source := by
    have h1 : Continuous fun x : ℂ ↦ σ * (‖x - c‖ - ρ) := by fun_prop
    have h2 : Continuous fun x : ℂ ↦ ((x - c) * conj (u : ℂ)).re :=
      continuous_re.comp (by fun_prop)
    have : IsOpen {x : ℂ | σ * (‖x - c‖ - ρ) < δ ∧ 0 < ((x - c) * conj (u : ℂ)).re} :=
      (isOpen_lt h1 continuous_const).inter (isOpen_lt continuous_const h2)
    exact this.preimage continuous_subtype_val
  open_target := by
    have : IsOpen {v : EuclideanSpace ℝ (Fin 2) | v 0 < δ ∧ -1 < v 1 ∧ v 1 < 1} :=
      (isOpen_lt (continuous_coord 0) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_coord 1)).inter
          (isOpen_lt (continuous_coord 1) continuous_const))
    exact this.preimage continuous_subtype_val
  continuousOn_toFun := by
    rw [isInducing_val_half.continuousOn_iff]
    show ContinuousOn (fun z : Surf ↦ bdFun c ρ σ u z.1) _
    refine ContinuousOn.comp (g := bdFun c ρ σ u) (f := fun z : Surf ↦ z.1)
      (t := {x : ℂ | x ≠ c}) ?_ continuous_subtype_val.continuousOn ?_
    · refine continuousOn_pt (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
      intro x hx
      exact norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
    · rintro z ⟨-, h2⟩ hz
      simp only [hz, sub_self, zero_mul, zero_re, lt_self_iff_false] at h2
  continuousOn_invFun := by
    refine continuousOn_toF ?_ ?_
    · refine Continuous.continuousOn ?_
      have h0 : Continuous fun y : EuclideanHalfSpace 2 ↦ y.1 0 :=
        (continuous_coord 0).comp continuous_subtype_val
      have h1 : Continuous fun y : EuclideanHalfSpace 2 ↦ y.1 1 :=
        (continuous_coord 1).comp continuous_subtype_val
      simp only [bdInv, unitVec]
      fun_prop
    · rintro ⟨y, hy0⟩ ⟨h1, h2, h3⟩
      have hy0' : 0 ≤ y 0 := hy0
      have hb : y 1 ^ 2 ≤ 1 := by nlinarith
      have hr' := hr _ hy0' h1
      have hsig : σ * (‖bdInv c ρ σ u y - c‖ - ρ) = y 0 := by
        rw [norm_bdInv_sub c ρ σ u y hr'.le hb, add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
      exact hT' _ (by rw [hsig]; exact hy0') (by rw [hsig]; exact h1)

/-- The interior of `F`. -/
def interiorF : Set ℂ := {x | ‖x - 0‖ < 5 ∧ 1 / 2 < ‖x - -2‖ ∧ 1 / 2 < ‖x - 2‖}

theorem isOpen_interiorF : IsOpen interiorF := by
  have h0 : Continuous fun x : ℂ ↦ ‖x - 0‖ := by fun_prop
  have h1 : Continuous fun x : ℂ ↦ ‖x - -2‖ := by fun_prop
  have h2 : Continuous fun x : ℂ ↦ ‖x - 2‖ := by fun_prop
  exact (isOpen_lt h0 continuous_const).inter
    ((isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2))

theorem interiorF_subset : interiorF ⊆ collared := fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

/-- The translation chart `z ↦ (Re z + 10, Im z)` (into the open half-plane, as `|z| ≤ 5`). -/
def inFun (z : ℂ) : EuclideanSpace ℝ (Fin 2) := pt (z.re + 10) z.im

/-- Its inverse. -/
def inInv (y : EuclideanSpace ℝ (Fin 2)) : ℂ := ((y 0 - 10 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * I

theorem inInv_inFun (z : ℂ) : inInv (inFun z) = z := by
  apply Complex.ext <;> simp [inInv, inFun]

theorem inFun_inInv (y : EuclideanSpace ℝ (Fin 2)) : inFun (inInv y) = y := by
  have h1 : (inInv y).re = y 0 - 10 := by simp [inInv]
  have h2 : (inInv y).im = y 1 := by simp [inInv]
  rw [inFun, h1, h2, sub_add_cancel, pt_eta]

theorem continuous_inFun : Continuous inFun :=
  continuousOn_univ.1 (continuousOn_pt (by fun_prop) (by fun_prop))

theorem continuous_inInv : Continuous inInv := by
  have h0 := continuous_coord 0
  have h1 := continuous_coord 1
  unfold inInv
  fun_prop

theorem re_add_ten_pos (z : Surf) : 0 < z.1.re + 10 := by
  have h1 := abs_re_le_norm z.1
  have h2 : ‖z.1 - 0‖ ≤ 5 := z.2.1
  rw [sub_zero] at h2
  linarith [neg_abs_le z.1.re]

/-- The chart on the interior of `F`. -/
def interiorChart : OpenPartialHomeomorph Surf (EuclideanHalfSpace 2) where
  toFun z := ⟨inFun z.1, (re_add_ten_pos z).le⟩
  invFun y := toF (inInv y.1)
  source := {z | z.1 ∈ interiorF}
  target := {y | inInv y.1 ∈ interiorF}
  map_source' z hz := by
    show inInv (inFun z.1) ∈ interiorF
    rw [inInv_inFun]; exact hz
  map_target' y hy := by
    show (toF (inInv y.1)).1 ∈ interiorF
    rw [toF_val (interiorF_subset hy)]; exact hy
  left_inv' z _ := by
    show toF (inInv (inFun z.1)) = z
    rw [inInv_inFun, toF_coe]
  right_inv' y hy := by
    apply Subtype.ext
    show inFun (toF (inInv y.1)).1 = y.1
    rw [toF_val (interiorF_subset hy), inFun_inInv]
  open_source := isOpen_interiorF.preimage continuous_subtype_val
  open_target := isOpen_interiorF.preimage (continuous_inInv.comp continuous_subtype_val)
  continuousOn_toFun := by
    rw [isInducing_val_half.continuousOn_iff]
    exact (continuous_inFun.comp continuous_subtype_val).continuousOn
  continuousOn_invFun :=
    continuousOn_toF (continuous_inInv.comp continuous_subtype_val).continuousOn
      fun _ hy ↦ interiorF_subset hy

/-- The collar chart at the outer circle `|z| = 5`. -/
def outerChart (u : Circle) : OpenPartialHomeomorph Surf (EuclideanHalfSpace 2) :=
  bdChart 0 5 (-1) 1 u (by norm_num) (fun a _ ha ↦ by linarith)
    (fun z hz ↦ by have := hz.1; linarith)
    (fun p h1 h2 ↦ by
      have a := near p (-2) 0
      have b := near p 2 0
      obtain ⟨-, -, c3, -, c5, -⟩ := norm_sub_numeral
      rw [c3] at a
      rw [c5] at b
      exact ⟨by linarith, by linarith, by linarith⟩)

/-- The collar chart at the inner circle `|z + 2| = ½`. -/
def leftChart (u : Circle) : OpenPartialHomeomorph Surf (EuclideanHalfSpace 2) :=
  bdChart (-2) (1 / 2) 1 (1 / 2) u (by norm_num) (fun a ha _ ↦ by linarith)
    (fun z hz ↦ by have := hz.2.1; linarith)
    (fun p h1 h2 ↦ by
      have a := near p (-2) 0
      have b := far p (-2) 2
      obtain ⟨-, -, c3, c4, -⟩ := norm_sub_numeral
      rw [c3] at a
      rw [c4] at b
      exact ⟨by linarith, by linarith, by linarith⟩)

/-- The collar chart at the inner circle `|z - 2| = ½`. -/
def rightChart (u : Circle) : OpenPartialHomeomorph Surf (EuclideanHalfSpace 2) :=
  bdChart 2 (1 / 2) 1 (1 / 2) u (by norm_num) (fun a ha _ ↦ by linarith)
    (fun z hz ↦ by have := hz.2.2; linarith)
    (fun p h1 h2 ↦ by
      have a := near p 2 0
      have b := far p 2 (-2)
      obtain ⟨-, -, -, -, c5, c6⟩ := norm_sub_numeral
      rw [c5] at a
      rw [c6] at b
      exact ⟨by linarith, by linarith, by linarith⟩)

theorem re_mul_conj_exp_arg (v : ℂ) :
    (v * conj ((Circle.exp (arg v) : Circle) : ℂ)).re = ‖v‖ := by
  have h := norm_mul_exp_arg_mul_I v
  calc (v * conj ((Circle.exp (arg v) : Circle) : ℂ)).re
      = ((‖v‖ : ℂ) * (((Circle.exp (arg v) : Circle) : ℂ) *
          conj ((Circle.exp (arg v) : Circle) : ℂ))).re := by
        rw [← mul_assoc, Circle.coe_exp, h]
    _ = ‖v‖ := by rw [mul_conj, Circle.normSq_coe]; simp

open Classical in
/-- The chart at `x`: a collar chart on the three boundary circles, the interior chart off them. -/
def chartAtF (x : Surf) : OpenPartialHomeomorph Surf (EuclideanHalfSpace 2) :=
  if ‖x.1 - 0‖ = 5 then outerChart (Circle.exp (arg (x.1 - 0)))
  else if ‖x.1 - -2‖ = 1 / 2 then leftChart (Circle.exp (arg (x.1 - -2)))
  else if ‖x.1 - 2‖ = 1 / 2 then rightChart (Circle.exp (arg (x.1 - 2)))
  else interiorChart

theorem ne_of_norm_eq {x c : ℂ} {r : ℝ} (h : ‖x - c‖ = r) (hr : 0 < r) : 0 < ‖x - c‖ := by
  rw [h]; exact hr

/-- `F` as a charted space over the half-plane. -/
instance : ChartedSpace (EuclideanHalfSpace 2) Surf where
  atlas := range chartAtF
  chartAt := chartAtF
  mem_chart_source x := by
    unfold chartAtF
    split_ifs with h0 h1 h2
    · refine ⟨by rw [h0]; norm_num, ?_⟩
      rw [re_mul_conj_exp_arg]; exact ne_of_norm_eq h0 (by norm_num)
    · refine ⟨by rw [h1]; norm_num, ?_⟩
      rw [re_mul_conj_exp_arg]; exact ne_of_norm_eq h1 (by norm_num)
    · refine ⟨by rw [h2]; norm_num, ?_⟩
      rw [re_mul_conj_exp_arg]; exact ne_of_norm_eq h2 (by norm_num)
    · exact ⟨lt_of_le_of_ne x.2.1 h0, lt_of_le_of_ne x.2.2.1 (Ne.symm h1),
        lt_of_le_of_ne x.2.2.2 (Ne.symm h2)⟩
  chart_mem_atlas x := ⟨x, rfl⟩

/-- The boundary of `F` (as a charted space over `𝓡∂ 2`) is the union of its three circles. -/
theorem mem_boundary_iff (x : Surf) : x ∈ (𝓡∂ 2).boundary Surf ↔
    (‖x.1 - 0‖ = 5 ∨ ‖x.1 - -2‖ = 1 / 2 ∨ ‖x.1 - 2‖ = 1 / 2) := by
  show (𝓡∂ 2).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_coe,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  show 0 = (chartAtF x x).1 0 ↔ _
  unfold chartAtF
  split_ifs with h0 h1 h2
  · refine iff_of_true ?_ (Or.inl h0)
    show 0 = -1 * (‖x.1 - 0‖ - 5)
    rw [h0]; ring
  · refine iff_of_true ?_ (Or.inr (Or.inl h1))
    show 0 = 1 * (‖x.1 - -2‖ - 1 / 2)
    rw [h1]; ring
  · refine iff_of_true ?_ (Or.inr (Or.inr h2))
    show 0 = 1 * (‖x.1 - 2‖ - 1 / 2)
    rw [h2]; ring
  · refine iff_of_false ?_ (by tauto)
    show ¬ (0 = x.1.re + 10)
    exact (re_add_ten_pos x).ne

/-- The collar charts `A = S¹ × [-1, 1] → F`: height `1` goes to `∂_k P`, height `-1` to the
boundary circle of `F`, with the angles oriented as `chart_boundary` prescribes. -/
def collarMap : Fin 3 → Circle × ℝ → ℂ :=
  ![fun p ↦ ((9 - p.2) / 2 : ℝ) * I * (p.1 : ℂ),
    fun p ↦ -2 + ((3 + p.2) / 4 : ℝ) * conj (p.1 : ℂ),
    fun p ↦ 2 - ((3 + p.2) / 4 : ℝ) * conj (p.1 : ℂ)]

theorem pinned_zero (θ : ℝ) :
    _root_.DehnThurston.pantsCircle 0 4 θ = collarMap 0 (Circle.exp θ, 1) := by
  rw [show collarMap 0 (Circle.exp θ, 1) = ((9 - 1) / 2 : ℝ) * I * cexp (θ * I) from rfl]
  simp only [_root_.DehnThurston.pantsCircle, Matrix.cons_val_zero]
  rw [ofReal_add, add_mul, Complex.exp_add, exp_mul_I ((Real.pi / 2 : ℝ) : ℂ), ← ofReal_cos,
    ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  ring

theorem pinned_one (θ : ℝ) :
    _root_.DehnThurston.pantsCircle 1 1 θ = collarMap 1 (Circle.exp (-θ), 1) := by
  rw [show collarMap 1 (Circle.exp (-θ), 1) =
    -2 + ((3 + 1) / 4 : ℝ) * conj (cexp ((-θ : ℝ) * I)) from rfl]
  rw [← Complex.exp_conj]
  simp only [_root_.DehnThurston.pantsCircle, map_mul, conj_ofReal, conj_I]
  simp
  ring_nf

theorem pinned_two (θ : ℝ) :
    _root_.DehnThurston.pantsCircle 2 1 θ = collarMap 2 (Circle.exp (-θ), 1) := by
  rw [show collarMap 2 (Circle.exp (-θ), 1) =
    2 - ((3 + 1) / 4 : ℝ) * conj (cexp ((-θ : ℝ) * I)) from rfl]
  rw [← Complex.exp_conj]
  simp only [_root_.DehnThurston.pantsCircle, map_mul, conj_ofReal, conj_I]
  simp [add_mul, Complex.exp_add, exp_pi_mul_I]
  ring_nf

/-- The pinned-boundary law for the inclusion chart of the pants and the legs `(k, true)`. -/
theorem collarMap_pinned (k : Fin 3) (θ : ℝ) :
    _root_.DehnThurston.pantsCircle k (![4, 1, 1] k) θ =
      collarMap k (Circle.exp (if (k = 0 ↔ true = true) then θ else -θ),
        if true then 1 else -1) := by
  fin_cases k
  · simpa using pinned_zero θ
  · simpa using pinned_one θ
  · simpa using pinned_two θ

theorem norm_collarMap_zero (z : Circle) (h : ℝ) (hh : h ≤ 1) :
    ‖collarMap 0 (z, h) - 0‖ = (9 - h) / 2 := by
  rw [sub_zero, show collarMap 0 (z, h) = ((9 - h) / 2 : ℝ) * I * (z : ℂ) from rfl, norm_mul,
    norm_mul, norm_real, norm_I, Circle.norm_coe, Real.norm_of_nonneg (by linarith)]
  ring

theorem norm_collarMap_one (z : Circle) (h : ℝ) (hh : -1 ≤ h) :
    ‖collarMap 1 (z, h) - -2‖ = (3 + h) / 4 := by
  rw [show collarMap 1 (z, h) - -2 = ((3 + h) / 4 : ℝ) * conj (z : ℂ) by
    rw [show collarMap 1 (z, h) = -2 + ((3 + h) / 4 : ℝ) * conj (z : ℂ) from rfl]
    ring, norm_mul, norm_real, RCLike.norm_conj, Circle.norm_coe,
    Real.norm_of_nonneg (by linarith)]
  ring

theorem norm_collarMap_two (z : Circle) (h : ℝ) (hh : -1 ≤ h) :
    ‖collarMap 2 (z, h) - 2‖ = (3 + h) / 4 := by
  rw [show collarMap 2 (z, h) - 2 = -(((3 + h) / 4 : ℝ) * conj (z : ℂ)) by
    rw [show collarMap 2 (z, h) = 2 - ((3 + h) / 4 : ℝ) * conj (z : ℂ) from rfl]
    ring, norm_neg, norm_mul, norm_real, RCLike.norm_conj, Circle.norm_coe,
    Real.norm_of_nonneg (by linarith)]
  ring

theorem mem_pants_iff (x : ℂ) : x ∈ _root_.DehnThurston.pants ↔
    ‖x - 0‖ ≤ 4 ∧ 1 ≤ ‖x - -2‖ ∧ 1 ≤ ‖x - 2‖ := by
  simp only [_root_.DehnThurston.pants, mem_sdiff, Metric.mem_closedBall, mem_union,
    Metric.mem_ball, dist_eq_norm, not_or, not_lt]

/-- Where the collar points lie: the three norms in terms of the height. -/
theorem collarMap_norms (k : Fin 3) (z : Circle) (h : ℝ) (hh : h ∈ Icc (-1 : ℝ) 1) :
    let x := collarMap k (z, h)
    (k = 0 → ‖x - 0‖ = (9 - h) / 2 ∧ 2 ≤ ‖x - -2‖ ∧ 2 ≤ ‖x - 2‖) ∧
    (k = 1 → ‖x - -2‖ = (3 + h) / 4 ∧ ‖x - 0‖ ≤ 3 ∧ 3 ≤ ‖x - 2‖) ∧
    (k = 2 → ‖x - 2‖ = (3 + h) / 4 ∧ ‖x - 0‖ ≤ 3 ∧ 3 ≤ ‖x - -2‖) := by
  intro x
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := norm_sub_numeral
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩ <;> subst hk
  · have hn := norm_collarMap_zero z h hh.2
    have a := near x (-2) 0
    have b := near x 2 0
    rw [c3] at a; rw [c5] at b
    exact ⟨hn, by linarith [hh.2], by linarith [hh.2]⟩
  · have hn := norm_collarMap_one z h hh.1
    have a := near x (-2) 0
    have b := far x (-2) 2
    rw [c3] at a; rw [c4] at b
    exact ⟨hn, by linarith [hh.2], by linarith [hh.2]⟩
  · have hn := norm_collarMap_two z h hh.1
    have a := near x 2 0
    have b := far x 2 (-2)
    rw [c5] at a; rw [c6] at b
    exact ⟨hn, by linarith [hh.2], by linarith [hh.2]⟩

theorem collarMap_mem (k : Fin 3) (z : Circle) (h : ℝ) (hh : h ∈ Icc (-1 : ℝ) 1) :
    collarMap k (z, h) ∈ collared := by
  obtain ⟨n0, n1, n2⟩ := collarMap_norms k z h hh
  have := hh.1; have := hh.2
  fin_cases k
  · obtain ⟨a, b, c⟩ := n0 rfl
    exact ⟨by simp only [Fin.zero_eta] at a ⊢; linarith, by linarith, by linarith⟩
  · obtain ⟨a, b, c⟩ := n1 rfl
    exact ⟨by linarith, by simp only [Fin.mk_one] at a ⊢; linarith, by linarith⟩
  · obtain ⟨a, b, c⟩ := n2 rfl
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A collar point is a boundary point of `F` exactly at height `-1`. -/
theorem collarMap_mem_boundary_iff (k : Fin 3) (z : Circle) (h : ℝ) (hh : h ∈ Icc (-1 : ℝ) 1) :
    toF (collarMap k (z, h)) ∈ (𝓡∂ 2).boundary Surf ↔ h = -1 := by
  rw [mem_boundary_iff, toF_val (collarMap_mem k z h hh)]
  obtain ⟨n0, n1, n2⟩ := collarMap_norms k z h hh
  have := hh.1; have := hh.2
  fin_cases k
  · obtain ⟨a, b, c⟩ := n0 rfl
    simp only [Fin.zero_eta] at a b c ⊢
    constructor
    · rintro (e | e | e) <;> linarith
    · intro e; left; rw [a, e]; norm_num
  · obtain ⟨a, b, c⟩ := n1 rfl
    simp only [Fin.mk_one] at a b c ⊢
    constructor
    · rintro (e | e | e) <;> linarith
    · intro e; right; left; rw [a, e]; norm_num
  · obtain ⟨a, b, c⟩ := n2 rfl
    constructor
    · rintro (e | e | e) <;> linarith
    · intro e; right; right; rw [a, e]; norm_num

/-- A collar point lies in the model pants exactly at height `1`. -/
theorem collarMap_mem_pants_iff (k : Fin 3) (z : Circle) (h : ℝ) (hh : h ∈ Icc (-1 : ℝ) 1) :
    collarMap k (z, h) ∈ _root_.DehnThurston.pants ↔ h = 1 := by
  rw [mem_pants_iff]
  obtain ⟨n0, n1, n2⟩ := collarMap_norms k z h hh
  have := hh.1; have := hh.2
  fin_cases k
  · obtain ⟨a, b, c⟩ := n0 rfl
    simp only [Fin.zero_eta] at a b c ⊢
    constructor
    · rintro ⟨e, -, -⟩; linarith
    · rintro rfl; exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨a, b, c⟩ := n1 rfl
    simp only [Fin.mk_one] at a b c ⊢
    constructor
    · rintro ⟨-, e, -⟩; linarith
    · rintro rfl; exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨a, b, c⟩ := n2 rfl
    constructor
    · rintro ⟨-, -, e⟩; linarith
    · rintro rfl; exact ⟨by linarith, by linarith, by linarith⟩

theorem continuous_collarMap (k : Fin 3) : Continuous (collarMap k) := by
  have hc : Continuous fun p : Circle × ℝ ↦ (p.1 : ℂ) := continuous_subtype_val.comp continuous_fst
  have hs : Continuous fun p : Circle × ℝ ↦ p.2 := continuous_snd
  fin_cases k
  · show Continuous fun p : Circle × ℝ ↦ ((9 - p.2) / 2 : ℝ) * I * (p.1 : ℂ)
    fun_prop
  · show Continuous fun p : Circle × ℝ ↦ -2 + ((3 + p.2) / 4 : ℝ) * conj (p.1 : ℂ)
    have := Complex.continuous_conj
    fun_prop
  · show Continuous fun p : Circle × ℝ ↦ 2 - ((3 + p.2) / 4 : ℝ) * conj (p.1 : ℂ)
    have := Complex.continuous_conj
    fun_prop

theorem injOn_collarMap (k : Fin 3) :
    InjOn (collarMap k) (univ ×ˢ Icc (-1 : ℝ) 1) := by
  rintro ⟨z, h⟩ ⟨-, hh⟩ ⟨z', h'⟩ ⟨-, hh'⟩ e
  obtain ⟨n0, n1, n2⟩ := collarMap_norms k z h hh
  obtain ⟨n0', n1', n2'⟩ := collarMap_norms k z' h' hh'
  change collarMap k (z, h) = collarMap k (z', h') at e
  fin_cases k
  · have a := (n0 rfl).1; have a' := (n0' rfl).1
    rw [e] at a
    have hh2 : h = h' := by simp only [Fin.zero_eta] at a a'; linarith
    subst hh2
    refine Prod.ext (Circle.ext ?_) rfl
    have e' : ((9 - h) / 2 : ℝ) * I * (z : ℂ) = ((9 - h) / 2 : ℝ) * I * (z' : ℂ) := e
    refine mul_left_cancel₀ (mul_ne_zero ?_ I_ne_zero) e'
    exact ofReal_ne_zero.2 (by linarith [hh.2])
  · have a := (n1 rfl).1; have a' := (n1' rfl).1
    rw [e] at a
    have hh2 : h = h' := by simp only [Fin.mk_one] at a a'; linarith
    subst hh2
    refine Prod.ext (Circle.ext ?_) rfl
    have e' : -2 + ((3 + h) / 4 : ℝ) * conj (z : ℂ) = -2 + ((3 + h) / 4 : ℝ) * conj (z' : ℂ) := e
    have := mul_left_cancel₀ (ofReal_ne_zero.2 (by linarith [hh.1])) (add_left_cancel e')
    exact (starRingEnd ℂ).injective this
  · have a := (n2 rfl).1; have a' := (n2' rfl).1
    rw [e] at a
    have hh2 : h = h' := by linarith
    subst hh2
    refine Prod.ext (Circle.ext ?_) rfl
    have e' : 2 - ((3 + h) / 4 : ℝ) * conj (z : ℂ) = 2 - ((3 + h) / 4 : ℝ) * conj (z' : ℂ) := e
    have := mul_left_cancel₀ (ofReal_ne_zero.2 (by linarith [hh.1])) (sub_right_injective e')
    exact (starRingEnd ℂ).injective this

/-- The point of the circle in the direction of `v ≠ 0`. -/
def dirCircle (v : ℂ) (hv : v ≠ 0) : Circle where
  val := v / (‖v‖ : ℂ)
  property := mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hv)]

theorem coe_dirCircle (v : ℂ) (hv : v ≠ 0) : (dirCircle v hv : ℂ) = v / (‖v‖ : ℂ) := rfl

/-- Every point of `4 ≤ |z| ≤ 5` is on the collar `A_0`. -/
theorem collarMap_zero_surj (x : ℂ) (h1 : 4 ≤ ‖x - 0‖) (h2 : ‖x - 0‖ ≤ 5) :
    ∃ p ∈ univ ×ˢ Icc (-1 : ℝ) 1, collarMap 0 p = x := by
  rw [sub_zero] at h1 h2
  have hx : x ≠ 0 := by
    rintro rfl; rw [norm_zero] at h1; linarith
  have hv : x / I ≠ 0 := div_ne_zero hx I_ne_zero
  refine ⟨(dirCircle (x / I) hv, 9 - 2 * ‖x‖), ⟨trivial, by linarith, by linarith⟩, ?_⟩
  show ((9 - (9 - 2 * ‖x‖)) / 2 : ℝ) * I * (dirCircle (x / I) hv : ℂ) = x
  have hn : (‖x‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  rw [coe_dirCircle, norm_div, norm_I, div_one,
    show ((9 - (9 - 2 * ‖x‖)) / 2 : ℝ) = ‖x‖ by ring]
  field_simp

/-- Every point of `½ ≤ |z + 2| ≤ 1` is on the collar `A_1`. -/
theorem collarMap_one_surj (x : ℂ) (h1 : 1 / 2 ≤ ‖x - -2‖) (h2 : ‖x - -2‖ ≤ 1) :
    ∃ p ∈ univ ×ˢ Icc (-1 : ℝ) 1, collarMap 1 p = x := by
  have hx : x - -2 ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith
  have hv : conj (x - -2) ≠ 0 := (map_ne_zero _).2 hx
  refine ⟨(dirCircle _ hv, 4 * ‖x - -2‖ - 3), ⟨trivial, by linarith, by linarith⟩, ?_⟩
  show -2 + ((3 + (4 * ‖x - -2‖ - 3)) / 4 : ℝ) * conj (dirCircle _ hv : ℂ) = x
  have hn : (‖x - -2‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  rw [coe_dirCircle, map_div₀, conj_conj, RCLike.norm_conj, conj_ofReal,
    show ((3 + (4 * ‖x - -2‖ - 3)) / 4 : ℝ) = ‖x - -2‖ by ring, mul_div_cancel₀ _ hn]
  ring

/-- Every point of `½ ≤ |z - 2| ≤ 1` is on the collar `A_2`. -/
theorem collarMap_two_surj (x : ℂ) (h1 : 1 / 2 ≤ ‖x - 2‖) (h2 : ‖x - 2‖ ≤ 1) :
    ∃ p ∈ univ ×ˢ Icc (-1 : ℝ) 1, collarMap 2 p = x := by
  have hx : 2 - x ≠ 0 := by
    intro h; rw [norm_sub_rev, h, norm_zero] at h1; linarith
  have hv : conj (2 - x) ≠ 0 := (map_ne_zero _).2 hx
  have hr : ‖2 - x‖ = ‖x - 2‖ := norm_sub_rev _ _
  refine ⟨(dirCircle _ hv, 4 * ‖x - 2‖ - 3), ⟨trivial, by linarith, by linarith⟩, ?_⟩
  show 2 - ((3 + (4 * ‖x - 2‖ - 3)) / 4 : ℝ) * conj (dirCircle _ hv : ℂ) = x
  have hn : (‖2 - x‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  rw [coe_dirCircle, map_div₀, conj_conj, RCLike.norm_conj, conj_ofReal,
    show ((3 + (4 * ‖x - 2‖ - 3)) / 4 : ℝ) = ‖2 - x‖ by rw [hr]; ring, mul_div_cancel₀ _ hn]
  ring

theorem isClosed_pants : IsClosed _root_.DehnThurston.pants :=
  Metric.isClosed_closedBall.sdiff (Metric.isOpen_ball.union Metric.isOpen_ball)

theorem isCompact_pants : IsCompact _root_.DehnThurston.pants :=
  (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset isClosed_pants sdiff_subset

theorem pants_subset_collared : _root_.DehnThurston.pants ⊆ collared := by
  intro x hx
  rw [mem_pants_iff] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2]⟩

theorem interior_pants : interior _root_.DehnThurston.pants =
    {x | ‖x - 0‖ < 4 ∧ 1 < ‖x - -2‖ ∧ 1 < ‖x - 2‖} := by
  rw [_root_.DehnThurston.pants, sdiff_eq, compl_union, interior_inter, interior_inter,
    interior_closedBall _ (by norm_num), interior_compl, interior_compl,
    closure_ball _ (by norm_num), closure_ball _ (by norm_num)]
  ext x
  simp only [mem_inter_iff, Metric.mem_ball, mem_compl_iff, Metric.mem_closedBall, dist_eq_norm,
    not_le, mem_ofPred_eq]

/-- The frontier of the model pants is its three boundary circles. -/
theorem mem_frontier_pants (x : ℂ) : x ∈ frontier _root_.DehnThurston.pants ↔
    x ∈ _root_.DehnThurston.pants ∧ (‖x - 0‖ = 4 ∨ ‖x - -2‖ = 1 ∨ ‖x - 2‖ = 1) := by
  rw [isClosed_pants.frontier_eq, mem_sdiff, interior_pants]
  refine and_congr_right fun hx ↦ ?_
  rw [mem_pants_iff] at hx
  obtain ⟨a, b, c⟩ := hx
  show ¬ (‖x - 0‖ < 4 ∧ 1 < ‖x - -2‖ ∧ 1 < ‖x - 2‖) ↔ _
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h ⟨lt_of_le_of_ne a h'.1, lt_of_le_of_ne b (Ne.symm h'.2.1),
      lt_of_le_of_ne c (Ne.symm h'.2.2)⟩
  · rintro (e | e | e) ⟨p, q, r⟩ <;> linarith

theorem isEmbedding_toF {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {f : X → ℂ} (hf : ContinuousOn f s) (hinj : InjOn f s) (hm : MapsTo f s collared) :
    IsEmbedding (s.domRestrict fun x ↦ toF (f x)) := by
  have := isCompact_iff_compactSpace.mp hs
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · exact (continuousOn_toF hf hm).domRestrict
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact Subtype.ext (hinj ha hb (toF_injOn (hm ha) (hm hb) h))

/-- The collars are pairwise disjoint. -/
theorem collarMap_ne (i j : Fin 3) (hij : i ≠ j) (p q : Circle × ℝ)
    (hp : p ∈ univ ×ˢ Icc (-1 : ℝ) 1) (hq : q ∈ univ ×ˢ Icc (-1 : ℝ) 1) :
    collarMap i p ≠ collarMap j q := by
  intro e
  obtain ⟨n0, n1, n2⟩ := collarMap_norms i p.1 p.2 hp.2
  obtain ⟨m0, m1, m2⟩ := collarMap_norms j q.1 q.2 hq.2
  simp only [Prod.mk.eta] at n0 n1 n2 m0 m1 m2
  rw [← e] at m0 m1 m2
  have := hp.2.1; have := hp.2.2; have := hq.2.1; have := hq.2.2
  have key := far (collarMap i p) (-2) 2
  obtain ⟨-, -, -, c4, -⟩ := norm_sub_numeral
  rw [c4] at key
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hij rfl
    | (obtain ⟨a, b, c⟩ := n0 rfl; obtain ⟨a', b', c'⟩ := m1 rfl; linarith)
    | (obtain ⟨a, b, c⟩ := n0 rfl; obtain ⟨a', b', c'⟩ := m2 rfl; linarith)
    | (obtain ⟨a, b, c⟩ := n1 rfl; obtain ⟨a', b', c'⟩ := m0 rfl; linarith)
    | (obtain ⟨a, b, c⟩ := n2 rfl; obtain ⟨a', b', c'⟩ := m0 rfl; linarith)
    | (obtain ⟨a, b, c⟩ := n1 rfl; obtain ⟨a', b', c'⟩ := m2 rfl; linarith)
    | (obtain ⟨a, b, c⟩ := n2 rfl; obtain ⟨a', b', c'⟩ := m1 rfl; linarith)

open Classical in
/-- The marked points: the end `(1, -1)` of the base interval of each collar, one on each
boundary circle of `F` (`5i`, `-3/2`, `3/2`). -/
def marks : Finset Surf := Finset.univ.image fun i : Fin 3 ↦ toF (collarMap i (1, -1))

theorem neg_one_mem_Icc : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩

theorem one_mem_Icc : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩

/-- Each point of `F` with `|z| ≥ 4`, `|z + 2| ≤ 1` or `|z - 2| ≤ 1` lies on a collar; the rest
lies in the model pants. -/
theorem collared_cases (x : ℂ) (hx : x ∈ collared) :
    (∃ i : Fin 3, ∃ p ∈ univ ×ˢ Icc (-1 : ℝ) 1, collarMap i p = x) ∨
      x ∈ _root_.DehnThurston.pants := by
  obtain ⟨a, b, c⟩ := hx
  by_cases h0 : 4 ≤ ‖x - 0‖
  · exact Or.inl ⟨0, collarMap_zero_surj x h0 a⟩
  by_cases h1 : ‖x - -2‖ ≤ 1
  · exact Or.inl ⟨1, collarMap_one_surj x b h1⟩
  by_cases h2 : ‖x - 2‖ ≤ 1
  · exact Or.inl ⟨2, collarMap_two_surj x c h2⟩
  push Not at h0 h1 h2
  exact Or.inr ((mem_pants_iff x).2 ⟨h0.le, h1.le, h2.le⟩)

/-- The pair of pants with three collar annuli: the collared pants `F` (a compact planar surface
with three boundary circles, charted over `𝓡∂ 2`), `d = 3` boundary curves, `s = 0` interior
curves, the collars `A_0 = {4 ≤ |z| ≤ 5}`, `A_1 = {½ ≤ |z + 2| ≤ 1}`, `A_2 = {½ ≤ |z - 2| ≤ 1}`
(height `-1` on `∂F`, height `1` on `∂_k P`), one pair of pants charted by the inclusion of the
model pants `P`, legs `(k, true)`, and one marked point on each boundary circle.
See more: Przytycki–Sikora, Skein algebras of surfaces, §2, pp. 9–11. -/
def collaredPantsDecomposition : ParametrizedPantsDecomposition (𝓡∂ 2) Surf marks where
  d := 3
  s := 0
  isConnectedSurface := ⟨by simp, inferInstance, by
    refine isConnected_iff_connectedSpace.1 ?_
    simpa [collared] using Complex.isConnected_perforatedDisc (R := 5) (r := 1 / 2)
      (by norm_num) (by norm_num)
  ⟩
  annulus i p := toF (collarMap i p)
  isEmbedding_annulus i := isEmbedding_toF (isCompact_univ.prod isCompact_Icc)
    (continuous_collarMap i).continuousOn (injOn_collarMap i)
    fun p hp ↦ collarMap_mem i p.1 p.2 hp.2
  disjoint_annulus i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    exact collarMap_ne i j hij p q hp hq
      (toF_injOn (collarMap_mem i p.1 p.2 hp.2) (collarMap_mem j q.1 q.2 hq.2) e.symm)
  finite_pants := inferInstanceAs (Finite Unit)
  leg_injective q q' h := Prod.ext rfl (congrArg Prod.fst h)
  exists_leg_bottom i := ⟨fun ⟨_, _, h⟩ ↦ absurd (congrArg Prod.snd h) Bool.true_eq_false.mp,
    fun h ↦ absurd h (by have := i.isLt; omega)⟩
  exists_leg_top i := Or.inr ⟨(), i, rfl⟩
  inter_boundary i := by
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hb⟩
      have e := (collarMap_mem_boundary_iff i p.1 p.2 hp.2).1 hb
      exact ⟨p, ⟨trivial, Or.inl ⟨e, by have := i.isLt; omega⟩⟩, rfl⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      have hp' : p.2 = -1 := hp.elim (fun h ↦ h.1) fun h ↦ (h.2.false ()).elim
      refine ⟨⟨p, ⟨trivial, hp' ▸ neg_one_mem_Icc⟩, rfl⟩, ?_⟩
      exact (collarMap_mem_boundary_iff i p.1 p.2 (hp' ▸ neg_one_mem_Icc)).2 hp'
  boundary_subset x hx := by
    rw [mem_boundary_iff] at hx
    obtain ⟨a, b, c⟩ := x.2
    have h : ∃ i : Fin 3, ∃ p ∈ univ ×ˢ Icc (-1 : ℝ) 1, collarMap i p = x.1 := by
      rcases hx with e | e | e
      · exact ⟨0, collarMap_zero_surj x.1 (by linarith) a⟩
      · exact ⟨1, collarMap_one_surj x.1 b (by linarith)⟩
      · exact ⟨2, collarMap_two_surj x.1 c (by linarith)⟩
    obtain ⟨i, p, hp, e⟩ := h
    exact mem_iUnion.2 ⟨i, p, hp, by show toF _ = x; rw [e, toF_coe]⟩
  subset_boundary x hx := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact (collarMap_mem_boundary_iff i 1 (-1) neg_one_mem_Icc).2 rfl
  base_mem i h hh hB := by
    rcases hh with rfl | rfl
    · exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    · obtain ⟨_, ⟨p, ⟨-, hp⟩, rfl⟩, hx⟩ := hB
      obtain ⟨j, -, e⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      have hp' : p.2 = 1 := hp
      have hb := (collarMap_mem_boundary_iff j 1 (-1) neg_one_mem_Icc).2 rfl
      rw [e] at hb
      have := (collarMap_mem_boundary_iff i p.1 p.2 (by rw [hp']; norm_num)).1 hb
      norm_num [hp'] at this
  Pants := Unit
  leg _ k := (k, true)
  chart _ z := toF z
  isEmbedding_chart _ := isEmbedding_toF isCompact_pants continuousOn_id (injOn_id _)
    pants_subset_collared
  chart_boundary _ k θ := congrArg toF (collarMap_pinned k θ)
  inter_annulus _ := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hU⟩
      obtain ⟨i, ⟨w, h⟩, hp, e⟩ := mem_iUnion.1 hU
      have e' : collarMap i (w, h) = x :=
        toF_injOn (collarMap_mem i w h hp.2) (pants_subset_collared hx) e
      have h1 : h = 1 := (collarMap_mem_pants_iff i w h hp.2).1 (e' ▸ hx)
      subst h1
      obtain ⟨n0, n1, n2⟩ := collarMap_norms i w 1 hp.2
      rw [e'] at n0 n1 n2
      refine ⟨x, (mem_frontier_pants x).2 ⟨hx, ?_⟩, rfl⟩
      fin_cases i
      · left; rw [(n0 rfl).1]; norm_num
      · right; left; rw [(n1 rfl).1]; norm_num
      · right; right; rw [(n2 rfl).1]; norm_num
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hP, hx'⟩ := (mem_frontier_pants x).1 hx
      obtain ⟨a, b, c⟩ := (mem_pants_iff x).1 hP
      refine ⟨⟨x, hP, rfl⟩, ?_⟩
      have h : ∃ i : Fin 3, ∃ p ∈ univ ×ˢ Icc (-1 : ℝ) 1, collarMap i p = x := by
        rcases hx' with e | e | e
        · exact ⟨0, collarMap_zero_surj x (by linarith) (by linarith)⟩
        · exact ⟨1, collarMap_one_surj x (by linarith) (by linarith)⟩
        · exact ⟨2, collarMap_two_surj x (by linarith) (by linarith)⟩
      obtain ⟨i, p, hp, e⟩ := h
      exact mem_iUnion.2 ⟨i, p, hp, by show toF _ = toF x; rw [e]⟩
  disjoint_chart p q h := (h (Subsingleton.elim p q)).elim
  cover := by
    refine eq_univ_of_forall fun y ↦ ?_
    rcases collared_cases y.1 y.2 with ⟨i, p, hp, e⟩ | hP
    · exact Or.inl (mem_iUnion.2 ⟨i, p, hp, by show toF _ = y; rw [e, toF_coe]⟩)
    · exact Or.inr (mem_iUnion.2 ⟨(), y.1, hP, toF_coe y⟩)

/-- See more: Przytycki–Sikora, Skein algebras of surfaces, §2, pp. 10–11 (`T(n, t)`). -/
def arcT10 : SimpleCurveSystem ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (-1 : ℝ) 1)
    _root_.DehnThurston.Sanity.starMarks :=
  _root_.DehnThurston.Sanity.annulusArc

end QT.Witnesses.Skein.MultiCurve.DehnThurston
