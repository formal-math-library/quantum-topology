import Canon.Other.Proofs.Lemmas.Skein.Encircling.GraphPath
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.Layers.SmoothingGraph
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Turn

/-!
# Charts at the crossing of a slanted strand with a vertical one

A vertically framed strand with slope `k` that passes over or under a straight strand, both at
constant height, is the model crossing in a chart that is linear in the first two coordinates and
sheared in the third. In that chart one smoothing consists of two graphs over the second axis and
the other misses the level of the crossing.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed)

/-- A squashed height: the identity near zero, with values in `(-1/5, 1/5)`. -/
def crossingHeight (t : ℝ) : ℝ := Torus.squash (15 * t) / 15

lemma crossingHeight_eq_self {t : ℝ} (ht : |t| ≤ 1 / 15) : crossingHeight t = t := by
  rw [crossingHeight, Torus.squash_eq_self (by rw [abs_mul]; norm_num; linarith)]
  ring

lemma abs_crossingHeight_lt (t : ℝ) : |crossingHeight t| < 1 / 5 := by
  rw [crossingHeight, abs_div, div_lt_iff₀ (by norm_num)]
  norm_num
  exact Torus.squash_abs_lt _

lemma crossingHeight_injective : Injective crossingHeight := fun a b h => by
  simp only [crossingHeight] at h
  linarith [Torus.squash_injective (a₁ := 15 * a) (a₂ := 15 * b) (by linarith)]

lemma contDiff_crossingHeight : ContDiff ℝ ∞ crossingHeight :=
  (Torus.contDiff_squash.comp (contDiff_const.mul contDiff_id)).div_const _

lemma hasDerivAt_crossingHeight (t : ℝ) :
    HasDerivAt crossingHeight (deriv Torus.squash (15 * t)) t := by
  have := ((Torus.contDiff_squash.differentiable (by simp) (15 * t)).hasDerivAt.comp t
    ((hasDerivAt_id t).const_mul 15)).div_const 15
  rw [mul_one, mul_div_cancel_right₀ _ (by norm_num : (15 : ℝ) ≠ 0)] at this
  exact this

lemma bend_sq_mem (t : ℝ) : |0 - bend (t ^ 2)| < 1 / 15 := by
  rw [zero_sub, abs_neg, abs_of_nonneg (bend_nonneg _)]
  linarith [bend_le (t ^ 2)]

/-- The height of the slanted strand relative to the straight one. -/
def slantHeight (over : Bool) : ℝ := if over then 1 / 16 else -(1 / 16)

/-- The height of the upper strand of the crossing. -/
def upperHeight (over : Bool) : ℝ := if over then 1 / 16 else 0

/-- The chart at the crossing: the slanted strand is the first axis if it is the upper one and
the second otherwise; `e` is the sign for which the smoothing into two graphs is the A-smoothing
if it is `1`. -/
def crossingChart (over : Bool) (e k δ x₀ y₀ : ℝ) (p : Space) : Space :=
  !₂[x₀ + k * δ * (if over then p 0 else e * p 1), y₀ + δ * (p 0 + e * p 1),
    upperHeight over + crossingHeight (p 2 - bend (p 0 ^ 2))]

/-- The admissible parameters of a crossing chart. -/
structure IsCrossing (over : Bool) (e k δ x₀ y₀ : ℝ) : Prop where
  sign : e = 1 ∨ e = -1
  pos : 0 < δ
  slope : 0 < if over then k * e else -(k * e)
  fst_lt : |x₀| + |k| * δ < 1
  snd_lt : |y₀| + 2 * δ < 1

variable {over : Bool} {e k δ x₀ y₀ : ℝ}

lemma contDiff_crossingChart : ContDiff ℝ ∞ (crossingChart over e k δ x₀ y₀) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · cases over <;> simp [crossingChart] <;> fun_prop
  · simp [crossingChart]; fun_prop
  · have h : ContDiff ℝ ∞ fun p : Space => p 2 - bend (p 0 ^ 2) :=
      ((by fun_prop : ContDiff ℝ ∞ fun p : Space => p 2)).sub
        (contDiff_bend.comp (by fun_prop : ContDiff ℝ ∞ fun p : Space => p 0 ^ 2))
    simpa [crossingChart] using! contDiff_const.add (contDiff_crossingHeight.comp h)

namespace IsCrossing

variable (hX : IsCrossing over e k δ x₀ y₀)
include hX

lemma sign_mul_self : e * e = 1 := by rcases hX.sign with rfl | rfl <;> norm_num

lemma slope_ne_zero : k ≠ 0 := fun h => by
  have := hX.slope
  subst h
  split_ifs at this <;> simp at this

lemma injective : Injective (crossingChart over e k δ x₀ y₀) := by
  intro p q h
  have h0 := congrArg (fun p : Space => p 0) h
  have h1 := congrArg (fun p : Space => p 1) h
  have h2 := congrArg (fun p : Space => p 2) h
  simp [crossingChart, hX.pos.ne'] at h0 h1 h2
  have he : e ≠ 0 := fun h => by simpa [h] using hX.sign_mul_self
  obtain ⟨a, b⟩ : p 0 = q 0 ∧ p 1 = q 1 := by
    cases over <;> simp [he, hX.slope_ne_zero, hX.pos.ne'] at h0
    · exact ⟨by rw [h0] at h1; linarith, h0⟩
    · rw [h0] at h1
      exact ⟨h0, mul_left_cancel₀ he (by linarith)⟩
  have c := crossingHeight_injective h2
  rw [a] at c
  ext i
  fin_cases i
  exacts [a, b, by simpa using c]

lemma image_subset : crossingChart over e k δ x₀ y₀ '' modelBox ⊆ modelBox := by
  rintro _ ⟨p, hp, rfl⟩ i
  have hk : ∀ t : ℝ, |t| < 1 → |x₀ + k * δ * t| < 1 := fun t ht => by
    refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hX.fst_lt)
    rw [abs_mul, abs_mul, abs_of_pos hX.pos]
    have := mul_nonneg (mul_nonneg (abs_nonneg k) hX.pos.le) (sub_nonneg.2 ht.le)
    linarith
  have he : |e * p 1| < 1 := by
    rcases hX.sign with rfl | rfl <;> simpa using hp 1
  fin_cases i
  · show |crossingChart over e k δ x₀ y₀ p 0| < 1
    cases over <;> simp only [crossingChart]
    exacts [hk _ he, hk _ (hp 0)]
  · show |crossingChart over e k δ x₀ y₀ p 1| < 1
    refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hX.snd_lt)
    show |y₀| + |δ * (p 0 + e * p 1)| ≤ _
    rw [abs_mul, abs_of_pos hX.pos, mul_comm 2 δ]
    gcongr
    · exact hX.pos.le
    · exact (abs_add_le _ _).trans (by linarith [hp 0])
  · show |crossingChart over e k δ x₀ y₀ p 2| < 1
    have := abs_lt.1 (abs_crossingHeight_lt (p 2 - bend (p 0 ^ 2)))
    rw [abs_lt]
    cases over <;> simp [crossingChart, upperHeight] <;> constructor <;> linarith

omit hX in
lemma fderiv_apply (p v : Space) : fderiv ℝ (crossingChart over e k δ x₀ y₀) p v =
    !₂[k * δ * (if over then v 0 else e * v 1), δ * (v 0 + e * v 1),
      deriv Torus.squash (15 * (p 2 - bend (p 0 ^ 2))) *
        (v 2 - deriv bend (p 0 ^ 2) * (2 * p 0 * v 0))] := by
  have hd := ((contDiff_crossingChart (over := over) (e := e) (k := k) (δ := δ) (x₀ := x₀)
    (y₀ := y₀)).differentiable (by simp) p).hasFDerivAt
  have hi : ∀ i, HasFDerivAt (fun q => crossingChart over e k δ x₀ y₀ q i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (crossingChart over e k δ x₀ y₀) p)) p :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hd
  have hc : ∀ i, HasFDerivAt (fun q : Space => q i) (EuclideanSpace.proj (𝕜 := ℝ) i) p :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h1 := (((hc 0).add ((hc 1).const_mul e)).const_mul δ).const_add y₀
  have h2 := ((hasDerivAt_crossingHeight _).comp_hasFDerivAt p ((hc 2).sub
    ((((contDiff_bend.differentiable (by simp)) (p 0 ^ 2)).hasDerivAt.comp_hasFDerivAt p
      ((hc 0).pow 2))))).const_add (upperHeight over)
  ext i
  fin_cases i
  · cases over
    · have h0 := (((hc 1).const_mul e).const_mul (k * δ)).const_add x₀
      exact DFunLike.congr_fun ((hi 0).unique (by simpa [crossingChart] using! h0)) v
    · have h0 := ((hc 0).const_mul (k * δ)).const_add x₀
      exact DFunLike.congr_fun ((hi 0).unique (by simpa [crossingChart] using! h0)) v
  · exact (DFunLike.congr_fun ((hi 1).unique (by simpa [crossingChart] using! h1)) v).trans
      (by simp; ring)
  · exact (DFunLike.congr_fun ((hi 2).unique (by simpa [crossingChart] using! h2)) v).trans
      (by simp)

lemma isOrientationPreserving : IsOrientationPreserving (standardOrientation 3)
    (standardOrientation 3) (crossingChart over e k δ x₀ y₀) := fun p => by
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have hs := hX.slope
  have hsq := Torus.deriv_squash_pos (15 * (p 2 - bend (p 0 ^ 2)))
  cases over <;>
    simp [LinearMap.toMatrix_apply, Closure.differential_eq_fderiv, fderiv_apply, b] at hs ⊢
  · nlinarith [mul_pos (mul_pos (mul_pos hX.pos hX.pos) (neg_pos.2 hs)) hsq]
  · nlinarith [mul_pos (mul_pos (mul_pos hX.pos hX.pos) hs) hsq]

lemma isPositiveEmbedding :
    IsPositiveEmbedding (standardOrientation 3) (crossingChart over e k δ x₀ y₀) :=
  isPositiveEmbedding_of_isOrientationPreserving contDiff_crossingChart.contMDiff hX.injective
    hX.isOrientationPreserving

omit hX in
/-- Over the plane of the models the chart carries the vertical vector to itself. -/
lemma fderiv_vertical {p : Space} (hp : |p 2 - bend (p 0 ^ 2)| < 1 / 15) :
    fderiv ℝ (crossingChart over e k δ x₀ y₀) p vertical = vertical := by
  rw [fderiv_apply, Torus.deriv_squash_eq_one (by rw [abs_mul]; norm_num; linarith)]
  ext i
  fin_cases i <;> cases over <;> simp [vertical]

omit hX in
/-- The coordinates of an image point relative to the centre of the crossing. -/
lemma image_coords {p : Space} :
    crossingChart over e k δ x₀ y₀ p 0 - x₀ = k * δ * (if over then p 0 else e * p 1) ∧
      crossingChart over e k δ x₀ y₀ p 1 - y₀ = δ * (p 0 + e * p 1) ∧
      crossingChart over e k δ x₀ y₀ p 2 =
        upperHeight over + crossingHeight (p 2 - bend (p 0 ^ 2)) := by
  simp [crossingChart]

end IsCrossing

end Canon.Skein.Encircling
