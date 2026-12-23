import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StarCube
import Mathlib.Algebra.Order.Round

/-!
# Twists about a row of points

A twist about a row of points turns, for every integer `j`, the disc of squared radius `1/(16 k)`
about the point `j` of the axis by a given number of quarter turns and moves nothing outside the
discs whose squared radius is `1/(5 k)`, for a factor `k ≥ 1`. It is a positive embedding of space when applied to two of the three
coordinates.

## Main definitions

* `Canon.Skein.rowTwist`: the twist of the plane.
* `Canon.Skein.drawingTwist`, `Canon.Skein.sideTwist`: the twists of space in the first two
  coordinates and in the first and the third, the second with a narrower disc.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The cut-off of the discs of a row, as a function of the squared distance to a centre. -/
def discCutoff (q : ℝ) : ℝ := smoothTransition ((1 / 5 - q) / (1 / 5 - 1 / 16))

/-- The turning of the disc about the centre `j` by `ε` quarter turns, cut off outside it. -/
def discTwist (k ε : ℝ) (j : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let a := ε * (π / 2) * discCutoff (k * ((p.1 - j) ^ 2 + p.2 ^ 2))
  (j + (cos a * (p.1 - j) - sin a * p.2), sin a * (p.1 - j) + cos a * p.2)

/-- The twist about the row of integers: near `j` it makes `ε j` quarter turns. -/
def rowTwist (k : ℝ) (ε : ℤ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  discTwist k (ε (round p.1)) (round p.1) p

variable {k : ℝ} {ε : ℤ → ℝ} {p : ℝ × ℝ} {j : ℤ}

/-- The cut-off is one near the centre. -/
lemma discCutoff_of_le {q : ℝ} (h : q ≤ 1 / 16) : discCutoff q = 1 :=
  smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

/-- The cut-off vanishes away from the centre. -/
lemma discCutoff_of_ge {q : ℝ} (h : 1 / 5 ≤ q) : discCutoff q = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

/-- A cut-off twist moves nothing away from its centre. -/
lemma discTwist_of_ge {e : ℝ} (hk : 1 ≤ k) (h : 1 / 5 ≤ (p.1 - j) ^ 2 + p.2 ^ 2) :
    discTwist k e j p = p := by
  simp [discTwist, discCutoff_of_ge (h.trans (le_mul_of_one_le_left (by positivity) hk))]

/-- A twist keeps the distance to its centre. -/
lemma sq_discTwist (k e : ℝ) (j : ℤ) (p : ℝ × ℝ) :
    ((discTwist k e j p).1 - j) ^ 2 + (discTwist k e j p).2 ^ 2 = (p.1 - j) ^ 2 + p.2 ^ 2 := by
  simp only [discTwist]
  linear_combination ((p.1 - j) ^ 2 + p.2 ^ 2) *
    Real.sin_sq_add_cos_sq (e * (π / 2) * discCutoff (k * ((p.1 - j) ^ 2 + p.2 ^ 2)))

/-- A point of a disc has its centre as nearest integer. -/
lemma round_eq_of_sq_lt {x y : ℝ} (h : (x - j) ^ 2 + y ^ 2 < 1 / 5) : round x = j := by
  have h1 : |x - j| < 1 / 2 := by
    rw [← abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), ← sq_lt_sq]
    nlinarith [sq_nonneg y]
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2]

/-- In the disc about `j` the row twist is the twist about `j`. -/
lemma rowTwist_of_round (h : round p.1 = j) : rowTwist k ε p = discTwist k (ε j) j p := by
  rw [rowTwist, h]

/-- Away from all the centres the row twist moves nothing. -/
lemma rowTwist_of_ge (hk : 1 ≤ k) (h : 1 / 5 ≤ (p.1 - round p.1) ^ 2 + p.2 ^ 2) :
    rowTwist k ε p = p :=
  discTwist_of_ge hk h

/-- Near a centre the row twist is the linear turning. -/
lemma rowTwist_of_le (hk : 1 ≤ k) (h : k * ((p.1 - j) ^ 2 + p.2 ^ 2) ≤ 1 / 16) :
    rowTwist k ε p = ((j : ℝ) + (cos (ε j * (π / 2)) * (p.1 - j) - sin (ε j * (π / 2)) * p.2),
      sin (ε j * (π / 2)) * (p.1 - j) + cos (ε j * (π / 2)) * p.2) := by
  rw [rowTwist_of_round (round_eq_of_sq_lt
    (((le_mul_of_one_le_left (by positivity) hk).trans h).trans_lt (by norm_num)))]
  simp [discTwist, discCutoff_of_le h]

/-- The opposite twist is the inverse. -/
lemma rowTwist_neg_rowTwist (hk : 1 ≤ k) (ε : ℤ → ℝ) (p : ℝ × ℝ) :
    rowTwist k (-ε) (rowTwist k ε p) = p := by
  set j := round p.1 with hj
  rcases lt_or_ge ((p.1 - j) ^ 2 + p.2 ^ 2) (1 / 5) with h | h
  · have e := sq_discTwist k (ε j) j p
    rw [rowTwist_of_round (ε := ε) hj.symm, rowTwist_of_round (round_eq_of_sq_lt (e.trans_lt h))]
    simp only [discTwist, add_sub_cancel_left] at e
    simp only [discTwist, Pi.neg_apply, add_sub_cancel_left, e, neg_mul, cos_neg, sin_neg]
    set a := ε j * (π / 2) * discCutoff (k * ((p.1 - j) ^ 2 + p.2 ^ 2))
    refine Prod.ext ?_ ?_
    · simp only
      linear_combination (p.1 - j) * Real.sin_sq_add_cos_sq a
    · simp only
      linear_combination p.2 * Real.sin_sq_add_cos_sq a
  · rw [rowTwist_of_ge (ε := ε) hk h, rowTwist_of_ge hk (hj ▸ h)]

/-- Near a point the row twist is the twist about one centre. -/
lemma eventuallyEq_rowTwist (hk : 1 ≤ k) (ε : ℤ → ℝ) (p : ℝ × ℝ) :
    ∃ j, rowTwist k ε =ᶠ[𝓝 p] discTwist k (ε j) j := by
  refine ⟨round p.1, ?_⟩
  rcases lt_or_ge |p.1 - round p.1| (49 / 100) with h | h
  · filter_upwards [((continuous_fst.sub continuous_const).abs.continuousAt
      (x := p)).eventually_lt continuousAt_const h] with q hq
    refine rowTwist_of_round ?_
    rw [Pi.sub_apply] at hq
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> linarith [(abs_lt.1 hq).1, (abs_lt.1 hq).2]
  · have h' : (47 / 100 : ℝ) < |p.1 - round p.1| := by linarith
    filter_upwards [continuousAt_const.eventually_lt
      (((continuous_fst.sub continuous_const).abs).continuousAt (x := p)) h',
      ((continuous_fst.sub continuous_const).abs.continuousAt (x := p)).eventually_lt
        continuousAt_const (show |p.1 - round p.1| < 51 / 100 by linarith [abs_sub_round p.1])]
      with q hq hq'
    rw [Pi.sub_apply] at hq hq'
    have key : 1 / 5 ≤ (q.1 - round p.1) ^ 2 + q.2 ^ 2 := by
      nlinarith [sq_abs (q.1 - round p.1), abs_nonneg (q.1 - round p.1), sq_nonneg q.2]
    rw [discTwist_of_ge hk key]
    rcases eq_or_ne (round q.1) (round p.1) with e | e
    · exact rowTwist_of_ge hk (e ▸ key)
    · refine rowTwist_of_ge hk ?_
      have h1 : (1 : ℝ) ≤ |((round q.1 - round p.1 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 e)
      have h2 : (49 / 100 : ℝ) ≤ |q.1 - round q.1| := by
        have h3 := abs_sub_le ((round q.1 : ℤ) : ℝ) q.1 (round p.1)
        rw [abs_sub_comm ((round q.1 : ℤ) : ℝ) q.1] at h3
        push_cast at h1
        linarith
      nlinarith [sq_abs (q.1 - round q.1), abs_nonneg (q.1 - round q.1), sq_nonneg q.2]

/-- A twist about one centre is smooth. -/
lemma contDiff_discTwist (k e : ℝ) (j : ℤ) : ContDiff ℝ ∞ (discTwist k e j) := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      e * (π / 2) * discCutoff (k * ((p.1 - j) ^ 2 + p.2 ^ 2)) :=
    contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))
  refine ContDiff.prodMk ?_ ?_
  · exact contDiff_const.add
      ((hc.cos.mul (contDiff_fst.sub contDiff_const)).sub (hc.sin.mul contDiff_snd))
  · exact (hc.sin.mul (contDiff_fst.sub contDiff_const)).add (hc.cos.mul contDiff_snd)

/-- The row twist is smooth. -/
theorem contDiff_rowTwist (hk : 1 ≤ k) (ε : ℤ → ℝ) : ContDiff ℝ ∞ (rowTwist k ε) :=
  contDiff_iff_contDiffAt.2 fun p => by
    obtain ⟨j, hj⟩ := eventuallyEq_rowTwist hk ε p
    exact (contDiff_discTwist _ _ j).contDiffAt.congr_of_eventuallyEq hj

/-- The row twist applied to the first two coordinates. -/
def drawingTwist (ε : ℤ → ℝ) (z : StarCube.Space) : StarCube.Space :=
  !₂[(rowTwist 1 ε (z 0, z 1)).1, (rowTwist 1 ε (z 0, z 1)).2, z 2]

/-- The row twist applied to the first and the third coordinate, with the factor `5/4`. -/
def sideTwist (ε : ℤ → ℝ) (z : StarCube.Space) : StarCube.Space :=
  !₂[(rowTwist (5 / 4) ε (z 0, z 2)).1, z 1, (rowTwist (5 / 4) ε (z 0, z 2)).2]

/-- A smooth self-map of space with a smooth left inverse that fixes a neighbourhood of a point is
a positive embedding. -/
theorem isPositiveEmbedding_of_leftInverse {g h : StarCube.Space → StarCube.Space}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hi : ∀ z, h (g z) = z) {x : StarCube.Space}
    (hx : g =ᶠ[𝓝 x] id) : IsPositiveEmbedding (standardOrientation 3) g := by
  have hinj : ∀ y, Function.Injective (fderiv ℝ g y) := fun y v w hvw => by
    have e := fderiv_comp y (hh.differentiable (by simp) (g y)) (hg.differentiable (by simp) y)
    rw [show h ∘ g = id from funext hi, fderiv_id] at e
    exact (DFunLike.congr_fun e v).trans
      ((congrArg (fderiv ℝ h (g y)) hvw).trans (DFunLike.congr_fun e w).symm)
  refine isPositiveEmbedding_of_isOrientationPreserving hg.contMDiff
    (Function.LeftInverse.injective hi) fun q => ?_
  refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (hg.contMDiff y).of_le (by simp)) (fun y _ => ?_) (mem_univ x) ?_ (mem_univ q)
  · rw [show differential (𝓡 3) (𝓡 3) g y = fderiv ℝ g y from
      Closure.differential_eq_fderiv _ _]
    exact ⟨hinj y, LinearMap.surjective_of_injective (f := (fderiv ℝ g y).toLinearMap) (hinj y)⟩
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [Closure.differential_eq_fderiv, hx.fderiv_eq, fderiv_id]
  simp

/-- The drawing twist is a positive embedding. -/
theorem isPositiveEmbedding_drawingTwist (ε : ℤ → ℝ) :
    IsPositiveEmbedding (standardOrientation 3) (drawingTwist ε) := by
  have hs : ∀ ε, ContDiff ℝ ∞ (drawingTwist ε) := fun ε => by
    have h := (contDiff_rowTwist (le_refl (1 : ℝ)) ε).comp
      ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))).prodMk
        (contDiff_piLp_apply (p := 2) (i := (1 : Fin 3))) : ContDiff ℝ ∞ fun z : StarCube.Space =>
          (z 0, z 1))
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    exacts [contDiff_fst.comp h, contDiff_snd.comp h, contDiff_piLp_apply (p := 2)]
  refine isPositiveEmbedding_of_leftInverse (hs ε) (hs (-ε)) (fun z => ?_)
    (x := !₂[0, 1, 0]) ?_
  · ext i; fin_cases i <;> simp [drawingTwist, rowTwist_neg_rowTwist (le_refl (1 : ℝ))]
  · filter_upwards [continuousAt_const.eventually_lt
      ((contDiff_piLp_apply (𝕜 := ℝ) (n := ∞) (p := 2) (i := (1 : Fin 3))).continuous.continuousAt
        (x := !₂[0, 1, 0])) (show (1 / 2 : ℝ) < (!₂[0, 1, 0] : StarCube.Space) 1 by norm_num)]
      with z hz
    have : rowTwist 1 ε (z 0, z 1) = (z 0, z 1) := rowTwist_of_ge le_rfl (by
      show (1 / 5 : ℝ) ≤ (z 0 - round (z 0)) ^ 2 + z 1 ^ 2
      nlinarith [sq_nonneg (z 0 - round (z 0))])
    ext i; fin_cases i <;> simp [drawingTwist, this]

/-- The side twist is a positive embedding. -/
theorem isPositiveEmbedding_sideTwist (ε : ℤ → ℝ) :
    IsPositiveEmbedding (standardOrientation 3) (sideTwist ε) := by
  have hs : ∀ ε, ContDiff ℝ ∞ (sideTwist ε) := fun ε => by
    have h := (contDiff_rowTwist (show (1 : ℝ) ≤ 5 / 4 by norm_num) ε).comp
      ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))).prodMk
        (contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))) : ContDiff ℝ ∞ fun z : StarCube.Space =>
          (z 0, z 2))
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    exacts [contDiff_fst.comp h, contDiff_piLp_apply (p := 2), contDiff_snd.comp h]
  refine isPositiveEmbedding_of_leftInverse (hs ε) (hs (-ε)) (fun z => ?_)
    (x := !₂[0, 0, 1]) ?_
  · ext i; fin_cases i <;> simp
        [sideTwist, rowTwist_neg_rowTwist (show (1 : ℝ) ≤ 5 / 4 by norm_num)]
  · filter_upwards [continuousAt_const.eventually_lt
      ((contDiff_piLp_apply (𝕜 := ℝ) (n := ∞) (p := 2) (i := (2 : Fin 3))).continuous.continuousAt
        (x := !₂[0, 0, 1])) (show (1 / 2 : ℝ) < (!₂[0, 0, 1] : StarCube.Space) 2 by simp; norm_num)]
      with z hz
    have : rowTwist (5 / 4) ε (z 0, z 2) = (z 0, z 2) := rowTwist_of_ge (by norm_num) (by
      show (1 / 5 : ℝ) ≤ (z 0 - round (z 0)) ^ 2 + z 2 ^ 2
      nlinarith [sq_nonneg (z 0 - round (z 0))])
    ext i; fin_cases i <;> simp [sideTwist, this]

end Canon.Skein

end
