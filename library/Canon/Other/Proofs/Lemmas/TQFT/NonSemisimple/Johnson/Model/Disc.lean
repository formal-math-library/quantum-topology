import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Layout
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Surface

/-!
# Charts round the legs of the model graph

Across each hole, on either side, the plane over the centre cuts the handlebody in a disc. A chart
of all of space is centred on it: a positive embedding that takes the closed cylinder of radius one
half into the handlebody, its wall to the band across the hole, and its axis to the leg.

## Main definitions

* `Canon.JohnsonModel.discChart`: the chart.
* `Canon.JohnsonModel.discBand`: the band across the hole, as the chart sees it.

## Main results

* `Canon.JohnsonModel.turn_incl_discBand`, `Canon.JohnsonModel.spaceLevel_discChart_eq_zero_iff`
* `Canon.JohnsonModel.isOrientationPreserving_discChart`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.JohnsonModel

open HandlebodyProfile
open StandardSurface (Space holeAbscissa holeEdge arcMiddle arcRadius arcStretch arcBand arcPoint
  arcPlane arcAbscissa rim)

variable {g k : ℕ} {s : Bool}

/-- A bound on the slope of the shrinking, large against the genus. -/
def discSlope (g : ℕ) : ℝ := 4 * (g : ℝ) + 8

/-- The shrinking of the plane into a disc a little larger than the unit disc, taking the circle of
radius one half to the unit circle. -/
def discScale (g : ℕ) (u v : ℝ) : ℝ :=
  2 * √(1 + discSlope g ^ 2) / √(1 + 4 * discSlope g ^ 2 * (u ^ 2 + v ^ 2))

/-- The abscissa along the row of holes at the height `w` of a chart. -/
def discAbscissa (k : ℕ) (s : Bool) (w : ℝ) : ℝ :=
  holeAbscissa k - StandardSurface.sign s * (arctan (w / 2) / π)

/-- The point of a chart over a point of the shrunk plane, in the coordinates of drawings. -/
def discPlace (g k : ℕ) (s : Bool) (p : Space) : Space :=
  !₂[-StandardSurface.sign s * (arcMiddle g k (discAbscissa k s (p 2)) +
      arcRadius g k (discAbscissa k s (p 2)) * p 0),
    discAbscissa k s (p 2),
    -(arcRadius g k (discAbscissa k s (p 2)) * p 1 *
      √(arcStretch g k (discAbscissa k s (p 2), arcMiddle g k (discAbscissa k s (p 2)) +
        arcRadius g k (discAbscissa k s (p 2)) * p 0)))]

/-- The shrinking, on space. -/
def discShrink (g : ℕ) (p : Space) : Space :=
  !₂[discScale g (p 0) (p 1) * p 0, discScale g (p 0) (p 1) * p 1, p 2]

/-- The chart round a leg. -/
def discChart (g k : ℕ) (s : Bool) (p : Space) : Space := discPlace g k s (discShrink g p)

/-- The band across a hole, run and crossed as the chart asks. -/
def discBand (g k : ℕ) (s : Bool) (q : ℝ × ℝ) : Surface g :=
  arcBand g k s (-q.1, -StandardSurface.sign s * q.2)

lemma sign_mul_sign (s : Bool) : StandardSurface.sign s * StandardSurface.sign s = 1 := by
  cases s <;> simp [StandardSurface.sign]

lemma discSlope_pos (g : ℕ) : 0 < discSlope g := by unfold discSlope; positivity

lemma discScale_pos (g : ℕ) (u v : ℝ) : 0 < discScale g u v := by unfold discScale; positivity

lemma discScale_sq (g : ℕ) (u v : ℝ) :
    discScale g u v ^ 2 =
      4 * (1 + discSlope g ^ 2) / (1 + 4 * discSlope g ^ 2 * (u ^ 2 + v ^ 2)) := by
  rw [discScale, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  norm_num

/-- The shrunk radius is below that of the image disc. -/
lemma discShrink_sq_lt (g : ℕ) (p : Space) :
    discShrink g p 0 ^ 2 + discShrink g p 1 ^ 2 < 1 + 1 / discSlope g ^ 2 := by
  have hN := discSlope_pos g
  have h : discShrink g p 0 ^ 2 + discShrink g p 1 ^ 2 =
      discScale g (p 0) (p 1) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by
    simp [discShrink]
    ring
  rw [h, discScale_sq, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  field_simp
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

/-- The shrunk radius is one exactly on the wall, and below it inside. -/
lemma discShrink_sq_sub_one (g : ℕ) (p : Space) :
    discShrink g p 0 ^ 2 + discShrink g p 1 ^ 2 - 1 =
      (4 * (p 0 ^ 2 + p 1 ^ 2) - 1) / (1 + 4 * discSlope g ^ 2 * (p 0 ^ 2 + p 1 ^ 2)) := by
  have h : discShrink g p 0 ^ 2 + discShrink g p 1 ^ 2 =
      discScale g (p 0) (p 1) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by
    simp [discShrink]
    ring
  have := discSlope_pos g
  rw [h, discScale_sq, div_mul_eq_mul_div,
    div_sub_one (by positivity : (0 : ℝ) < _).ne']
  congr 1
  ring

lemma discScale_of_wall {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1 / 4) : discScale g u v = 2 := by
  have := discSlope_pos g
  rw [discScale, h, show 1 + 4 * discSlope g ^ 2 * (1 / 4 : ℝ) = 1 + discSlope g ^ 2 by ring,
    mul_div_assoc, div_self (by positivity), mul_one]

lemma abs_discAbscissa (k : ℕ) (s : Bool) (w : ℝ) :
    |discAbscissa k s w - holeAbscissa k| < 1 / 2 := by
  have h : |arctan (w / 2) / π| < 1 / 2 := by
    rw [abs_div, abs_of_pos pi_pos, div_lt_iff₀ pi_pos, abs_lt]
    constructor <;> linarith [neg_pi_div_two_lt_arctan (w / 2), arctan_lt_pi_div_two (w / 2)]
  cases s <;> simpa [discAbscissa, StandardSurface.sign] using h

/-- Where the points over the image disc are. -/
lemma disc_bounds (hk : k < g) {x P : ℝ} (hx : |x - holeAbscissa k| < 1 / 2)
    (hP : P ^ 2 < 1 + 1 / discSlope g ^ 2) :
    0 < arcRadius g k x ∧ 0 < arcMiddle g k x + arcRadius g k x * P ∧
      arcMiddle g k x + arcRadius g k x * P < 3 * (g : ℝ) + 5 / 2 ∧
        0 < arcStretch g k (x, arcMiddle g k x + arcRadius g k x * P) := by
  obtain ⟨ha, hab, hA, hB⟩ := StandardSurface.holeEdge_lt_rim hk hx
  have hx2 : (x - holeAbscissa k) ^ 2 < 1 / 4 :=
    (sq_lt_sq' (abs_lt.1 hx).1 (abs_lt.1 hx).2).trans_eq (by norm_num)
  have he : 1 / 2 < holeEdge k x := (Real.lt_sqrt (by norm_num)).2 (by nlinarith)
  have hrim : rim g x ≤ 3 * (g : ℝ) + 2 :=
    (Real.sqrt_le_iff).2 ⟨by positivity, by linarith [sq_nonneg x]⟩
  have hN := discSlope_pos g
  have hPb : |P| < 1 + 1 / (2 * discSlope g ^ 2) := by
    refine abs_lt_of_sq_lt_sq (hP.trans_le ?_) (by positivity)
    have : (1 + 1 / (2 * discSlope g ^ 2)) ^ 2 =
        1 + 1 / discSlope g ^ 2 + (1 / (2 * discSlope g ^ 2)) ^ 2 := by field_simp; ring
    linarith [sq_nonneg (1 / (2 * discSlope g ^ 2))]
  obtain ⟨h1, h2⟩ := abs_lt.1 hPb
  have hR : 0 < arcRadius g k x := by unfold arcRadius; linarith
  have hR2 : arcRadius g k x / (2 * discSlope g ^ 2) < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    have : arcRadius g k x ≤ (3 * (g : ℝ) + 2) / 2 := by unfold arcRadius; linarith
    nlinarith [sq_nonneg (g : ℝ), (g.cast_nonneg : (0 : ℝ) ≤ g),
      show discSlope g ^ 2 = 16 * (g : ℝ) ^ 2 + 64 * g + 64 by unfold discSlope; ring]
  have hlo : -(1 / 4) < arcMiddle g k x + arcRadius g k x * P - holeEdge k x := by
    have : -(arcRadius g k x) - arcRadius g k x / (2 * discSlope g ^ 2) <
        arcRadius g k x * P := by
      have := mul_lt_mul_of_pos_left h1 hR
      rw [mul_neg, mul_add, mul_one, mul_one_div] at this
      linarith
    unfold arcMiddle arcRadius at *
    linarith
  have hhi : arcMiddle g k x + arcRadius g k x * P < rim g x + 1 / 4 := by
    have := mul_lt_mul_of_pos_left h2 hR
    rw [mul_add, mul_one, mul_one_div] at this
    unfold arcMiddle arcRadius at *
    linarith
  refine ⟨hR, by linarith, by linarith, div_pos (mul_pos (mul_pos ?_ ?_) (mul_pos
    (StandardSurface.collarRatio_spec.2.1 _) (StandardSurface.collarRatio_spec.2.1 _))) edge_pos⟩
  · show 0 < arcMiddle g k x + arcRadius g k x * P + holeEdge k x
    linarith
  · show 0 < rim g x + (arcMiddle g k x + arcRadius g k x * P)
    linarith

lemma disc_bounds_shrink (hk : k < g) (s : Bool) (p : Space) :
    let x := discAbscissa k s (discShrink g p 2)
    let y := arcMiddle g k x + arcRadius g k x * discShrink g p 0
    0 < arcRadius g k x ∧ 0 < y ∧ y < 3 * (g : ℝ) + 5 / 2 ∧ 0 < arcStretch g k (x, y) :=
  disc_bounds hk (abs_discAbscissa k s _)
    (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) (discShrink_sq_lt g p))

/-- The signed squared distance to the wall gives the sign of the level. -/
theorem spaceLevel_discChart (hk : k < g) (s : Bool) (p : Space) :
    ∃ c : ℝ, 0 < c ∧ spaceLevel g (discChart g k s p) = c * (4 * (p 0 ^ 2 + p 1 ^ 2) - 1) := by
  set P := discShrink g p 0
  set Q := discShrink g p 1
  set x := discAbscissa k s (discShrink g p 2) with hxdef
  set R := arcRadius g k x with hRdef
  set y := arcMiddle g k x + R * P with hy
  obtain ⟨hR, -, -, hS⟩ := disc_bounds_shrink hk s p
  have hx : |x - holeAbscissa k| < 1 / 2 := abs_discAbscissa k s _
  refine ⟨R ^ 2 * arcStretch g k (x, y) /
      (1 + 4 * discSlope g ^ 2 * (p 0 ^ 2 + p 1 ^ 2)),
    div_pos (mul_pos (pow_pos hR 2) hS) (by positivity), ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc, ← discShrink_sq_sub_one]
  have he : turn.symm (discChart g k s p) =
      !₂[x, StandardSurface.sign s * y, -(R * Q * √(arcStretch g k (x, y)))] := by
    rw [turn_symm_apply]
    simp only [discChart, discPlace, ← hxdef, ← hRdef]
    ext i
    fin_cases i <;> simp [← hy, P, Q]
  obtain ⟨-, -, hA, hB⟩ := StandardSurface.holeEdge_lt_rim hk hx
  rw [spaceLevel, he, rounded, profile_congr (q' := !₂[x, StandardSurface.sign s * y, 0]) (by simp)
    (by simp), StandardSurface.profile_eq_mul hk hx, mul_pow, sq (StandardSurface.sign s),
    sign_mul_sign, one_mul, ← StandardSurface.collarRatio_spec.2.2,
    ← StandardSurface.collarRatio_spec.2.2]
  have hS' : 0 < arcStretch g k (x, y) := hS
  simp [mul_pow, Real.sq_sqrt hS'.le]
  rw [arcStretch]
  have e1 : (x - holeAbscissa k) ^ 2 + y ^ 2 - 1 = (y - holeEdge k x) * (y + holeEdge k x) := by
    have : holeEdge k x ^ 2 = 1 - (x - holeAbscissa k) ^ 2 := Real.sq_sqrt hA.le
    linear_combination this
  have e2 : (3 * (g : ℝ) + 2) ^ 2 - (x ^ 2 + y ^ 2) = (rim g x - y) * (rim g x + y) := by
    have : rim g x ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - x ^ 2 := Real.sq_sqrt hB.le
    linear_combination -this
  have e5 : (y - holeEdge k x) * (rim g x - y) = R ^ 2 * (1 - P ^ 2) := by
    simp only [hy, hRdef, arcMiddle, arcRadius]
    ring
  rw [e1, e2]
  have := edge_pos.ne'
  generalize StandardSurface.collarRatio ((y - holeEdge k x) * (y + holeEdge k x)) = A
  generalize StandardSurface.collarRatio ((rim g x - y) * (rim g x + y)) = B
  field_simp
  linear_combination -((rim g x + y) * (y + holeEdge k x) * A * B) * e5

theorem spaceLevel_discChart_eq_zero_iff (hk : k < g) (s : Bool) (p : Space) :
    spaceLevel g (discChart g k s p) = 0 ↔ p 0 ^ 2 + p 1 ^ 2 = (1 / 2 : ℝ) ^ 2 := by
  obtain ⟨c, hc, he⟩ := spaceLevel_discChart hk s p
  rw [he, mul_eq_zero, or_iff_right hc.ne']
  constructor <;> intro h <;> linarith

theorem spaceLevel_discChart_nonpos_iff (hk : k < g) (s : Bool) (p : Space) :
    spaceLevel g (discChart g k s p) ≤ 0 ↔ p 0 ^ 2 + p 1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
  obtain ⟨c, hc, he⟩ := spaceLevel_discChart hk s p
  rw [he]
  constructor <;> intro h <;> nlinarith

/-- The band is the wall of the chart. -/
theorem turn_incl_discBand (hk : k < g) (s : Bool) (x t : ℝ) :
    turn (RegularFunction.incl (discBand g k s (x, t))) =
      discChart g k s !₂[1 / 2 * cos (2 * π * x), 1 / 2 * sin (2 * π * x), 2 * t] := by
  have hw : (1 / 2 * cos (2 * π * x)) ^ 2 + (1 / 2 * sin (2 * π * x)) ^ 2 = 1 / 4 := by
    linear_combination 1 / 4 * Real.sin_sq_add_cos_sq (2 * π * x)
  have hshrink : discShrink g !₂[1 / 2 * cos (2 * π * x), 1 / 2 * sin (2 * π * x), 2 * t] =
      !₂[cos (2 * π * x), sin (2 * π * x), 2 * t] := by
    ext i
    fin_cases i <;> simp [discShrink, discScale_of_wall (g := g) (by simpa using hw)]
  have hX : discAbscissa k s (2 * t) = arcAbscissa k (-StandardSurface.sign s * t) := by
    rw [discAbscissa, arcAbscissa, show (2 : ℝ) * t / 2 = t by ring]
    cases s <;> simp [StandardSurface.sign, arctan_neg] <;> ring
  rw [discBand, StandardSurface.incl_arcBand hk, discChart, hshrink, turn_apply]
  ext i
  fin_cases i <;> simp [arcPoint, arcPlane, discPlace, hX]

lemma contDiff_discShrink (g : ℕ) : ContDiff ℝ ∞ (discShrink g) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : Space => p i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  have hk : ContDiff ℝ ∞ fun p : Space => discScale g (p 0) (p 1) :=
    contDiff_const.div ((contDiff_const.add (contDiff_const.mul
      (((hc 0).pow 2).add ((hc 1).pow 2)))).sqrt fun p => by positivity) fun p => by positivity
  exact contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [discShrink]
    · exact hk.mul (hc 0)
    · exact hk.mul (hc 1)
    · exact hc 2

lemma contDiff_discAbscissa (k : ℕ) (s : Bool) : ContDiff ℝ ∞ (discAbscissa k s) :=
  contDiff_const.sub (contDiff_const.mul
    ((Real.contDiff_arctan.comp (contDiff_id.div_const _)).div_const _))

/-- Over a point with positive stretch the placing is smooth. -/
lemma contDiffAt_discPlace (hk : k < g) {q : Space}
    (hq : q 0 ^ 2 < 1 + 1 / discSlope g ^ 2) : ContDiffAt ℝ ∞ (discPlace g k s) q := by
  obtain ⟨-, -, -, hS⟩ := disc_bounds hk (abs_discAbscissa k s (q 2)) hq
  obtain ⟨-, -, hA, hB⟩ := StandardSurface.holeEdge_lt_rim hk (abs_discAbscissa k s (q 2))
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun p : Space => p i) q := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt
  have hx : ContDiffAt ℝ ∞ (fun p : Space => discAbscissa k s (p 2)) q :=
    (contDiff_discAbscissa k s).contDiffAt.comp q (hc 2)
  have ha : ContDiffAt ℝ ∞ (fun p : Space => holeEdge k (discAbscissa k s (p 2))) q :=
    (contDiffAt_const.sub ((hx.sub contDiffAt_const).pow 2)).sqrt hA.ne'
  have hb : ContDiffAt ℝ ∞ (fun p : Space => rim g (discAbscissa k s (p 2))) q :=
    (contDiffAt_const.sub (hx.pow 2)).sqrt hB.ne'
  have hy : ContDiffAt ℝ ∞ (fun p : Space => arcMiddle g k (discAbscissa k s (p 2)) +
      arcRadius g k (discAbscissa k s (p 2)) * p 0) q :=
    ((ha.add hb).div_const 2).add (((hb.sub ha).div_const 2).mul (hc 0))
  have hK := StandardSurface.collarRatio_spec.1
  have hs : ContDiffAt ℝ ∞ (fun p : Space => arcStretch g k (discAbscissa k s (p 2),
      arcMiddle g k (discAbscissa k s (p 2)) + arcRadius g k (discAbscissa k s (p 2)) * p 0)) q :=
    (((hy.add ha).mul (hb.add hy)).mul
      ((hK.contDiffAt.comp q (((hx.sub contDiffAt_const).pow 2).add (hy.pow 2) |>.sub
        contDiffAt_const)).mul (hK.contDiffAt.comp q (contDiffAt_const.sub
          ((hx.pow 2).add (hy.pow 2)))))).div_const _
  refine contDiffAt_piLp' (p := 2) (f := discPlace g k s) fun i => ?_
  fin_cases i <;> simp [discPlace]
  · exact (contDiffAt_const.mul hy).neg
  · exact hx
  · exact ((((hb.sub ha).div_const 2).mul (hc 1)).mul (hs.sqrt hS.ne')).neg

theorem contDiff_discChart (hk : k < g) (s : Bool) : ContDiff ℝ ∞ (discChart g k s) :=
  contDiff_iff_contDiffAt.2 fun p => (contDiffAt_discPlace hk
    (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) (discShrink_sq_lt g p))).comp p
      (contDiff_discShrink g).contDiffAt

/-- An entry of the matrix of a derivative is a derivative along a line. -/
lemma toMatrix_fderiv_apply {f : Space → Space} {q : Space} (hf : DifferentiableAt ℝ f q)
    (i j : Fin 3) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ f q).toLinearMap i j =
      deriv (fun t : ℝ => f (q + t • EuclideanSpace.single j 1) i) 0 := by
  have hline : HasDerivAt (fun t : ℝ => q + t • (EuclideanSpace.single j 1 : Space))
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1 : Space)).const_add q
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((show HasFDerivAt f (fderiv ℝ f q) (q + (0 : ℝ) • EuclideanSpace.single j 1) by
      simpa using hf.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline)
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  exact h.deriv.symm

/-- The shrinking keeps orientation. -/
lemma det_discShrink_pos (g : ℕ) (p : Space) :
    0 < LinearMap.det (fderiv ℝ (discShrink g) p).toLinearMap := by
  have hN := discSlope_pos g
  set D := 1 + 4 * discSlope g ^ 2 * (p 0 ^ 2 + p 1 ^ 2)
  have hD : 0 < D := by positivity
  set κ := discScale g (p 0) (p 1)
  have hκ : 0 < κ := discScale_pos g _ _
  set N2 := 4 * discSlope g ^ 2
  have hscale : ∀ j : Fin 3, HasDerivAt
      (fun t : ℝ => discScale g ((p + t • EuclideanSpace.single j 1 : Space) 0)
        ((p + t • EuclideanSpace.single j 1 : Space) 1))
      (-κ * N2 * ((if j = 0 then p 0 else 0) + if j = 1 then p 1 else 0) / D) 0 := fun j => by
    have hl : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => (p + t • EuclideanSpace.single j 1 : Space) i)
        (if i = j then 1 else 0) 0 := fun i => by
      simpa [PiLp.single_apply] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add (p i)
    have h1 := (((((hl 0).pow 2).add ((hl 1).pow 2)).const_mul N2).const_add 1).sqrt
      (by simp [N2]; positivity)
    refine ((hasDerivAt_const (0 : ℝ) (2 * √(1 + discSlope g ^ 2))).div h1
      (by simp [N2]; positivity)).congr_deriv ?_
    simp only [zero_smul, add_zero, κ, discScale, N2, D, zero_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one]
    fin_cases j <;> simp <;> field_simp <;> rw [Real.sq_sqrt (by positivity)]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [toMatrix_fderiv_apply ((contDiff_discShrink g).differentiable (by simp) p)]
  have hl : ∀ i j : Fin 3, HasDerivAt (fun t : ℝ => (p + t • EuclideanSpace.single j 1 : Space) i)
      (if i = j then 1 else 0) 0 := fun i j => by
    simpa [PiLp.single_apply] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add (p i)
  have e0 : ∀ j, deriv (fun t : ℝ => discShrink g (p + t • EuclideanSpace.single j 1 : Space) 0) 0 =
      -κ * N2 * ((if j = 0 then p 0 else 0) + if j = 1 then p 1 else 0) / D * p 0 +
        κ * if (0 : Fin 3) = j then 1 else 0 := fun j => by
    have h := ((hscale j).mul (hl 0 j))
    simp only [zero_smul, add_zero] at h
    exact h.deriv
  have e1 : ∀ j, deriv (fun t : ℝ => discShrink g (p + t • EuclideanSpace.single j 1 : Space) 1) 0 =
      -κ * N2 * ((if j = 0 then p 0 else 0) + if j = 1 then p 1 else 0) / D * p 1 +
        κ * if (1 : Fin 3) = j then 1 else 0 := fun j => by
    have h := ((hscale j).mul (hl 1 j))
    simp only [zero_smul, add_zero] at h
    exact h.deriv
  have e2 : ∀ j, deriv (fun t : ℝ => discShrink g (p + t • EuclideanSpace.single j 1 : Space) 2) 0 =
      if (2 : Fin 3) = j then 1 else 0 := fun j => (hl 2 j).deriv
  simp only [e0, e1, e2]
  simp
  have key : 0 < κ ^ 2 / D := by positivity
  refine sub_pos.1 (lt_of_lt_of_eq key ?_)
  field_simp
  simp only [D, N2]
  ring

/-- The placing keeps orientation. -/
lemma det_discPlace_pos (hk : k < g) (s : Bool) {q : Space}
    (hq : q 0 ^ 2 < 1 + 1 / discSlope g ^ 2) :
    0 < LinearMap.det (fderiv ℝ (discPlace g k s) q).toLinearMap := by
  obtain ⟨hR, -, -, hS⟩ := disc_bounds hk (abs_discAbscissa k s (q 2)) hq
  have hd : DifferentiableAt ℝ (discPlace g k s) q :=
    (contDiffAt_discPlace hk hq).differentiableAt (by simp)
  set x := discAbscissa k s (q 2)
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [toMatrix_fderiv_apply hd]
  have h10 : deriv (fun t : ℝ => discPlace g k s (q + t • EuclideanSpace.single 0 1) 1) 0 = 0 := by
    simp [discPlace]
  have h11 : deriv (fun t : ℝ => discPlace g k s (q + t • EuclideanSpace.single 1 1) 1) 0 = 0 := by
    simp [discPlace]
  have h01 : deriv (fun t : ℝ => discPlace g k s (q + t • EuclideanSpace.single 1 1) 0) 0 = 0 := by
    simp [discPlace]
  have h12 : deriv (fun t : ℝ => discPlace g k s (q + t • EuclideanSpace.single 2 1) 1) 0 =
      -(StandardSurface.sign s * (1 / (1 + (q 2 / 2) ^ 2) * (1 / 2) / π)) := by
    refine HasDerivAt.deriv ?_
    simp [discPlace, discAbscissa]
    have h := (((hasDerivAt_arctan _).comp (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).const_add (q 2)).div_const 2)).div_const π).const_mul
        (StandardSurface.sign s) |>.const_sub (holeAbscissa k)
    simpa using h
  have h00 : deriv (fun t : ℝ => discPlace g k s (q + t • EuclideanSpace.single 0 1) 0) 0 =
      -(StandardSurface.sign s * arcRadius g k x) := by
    refine HasDerivAt.deriv ?_
    simp [discPlace]
    have h := ((((hasDerivAt_id (0 : ℝ)).const_add (q 0)).const_mul (arcRadius g k x)).const_add
      (arcMiddle g k x)).const_mul (StandardSurface.sign s) |>.fun_neg
    simpa [x] using h
  have h21 : deriv (fun t : ℝ => discPlace g k s (q + t • EuclideanSpace.single 1 1) 2) 0 =
      -(arcRadius g k x *
        √(arcStretch g k (x, arcMiddle g k x + arcRadius g k x * q 0))) := by
    refine HasDerivAt.deriv ?_
    simp [discPlace]
    have h := ((((hasDerivAt_id (0 : ℝ)).const_add (q 1)).const_mul (arcRadius g k x)).mul_const
      (√(arcStretch g k (x, arcMiddle g k x + arcRadius g k x * q 0)))).fun_neg
    simpa [x] using h
  rw [h10, h11, h01, h12, h00, h21]
  have hpos : 0 < 1 / (1 + (q 2 / 2) ^ 2) * (1 / 2) / π * (arcRadius g k x * arcRadius g k x *
      √(arcStretch g k (x, arcMiddle g k x + arcRadius g k x * q 0))) := by
    have := Real.sqrt_pos.2 hS
    positivity
  refine lt_of_lt_of_eq hpos ?_
  linear_combination -(1 / (1 + (q 2 / 2) ^ 2) * (1 / 2) / π * (arcRadius g k x *
    arcRadius g k x * √(arcStretch g k (x, arcMiddle g k x + arcRadius g k x * q 0)))) *
      sign_mul_sign s

theorem det_fderiv_discChart_pos (hk : k < g) (s : Bool) (p : Space) :
    0 < LinearMap.det (fderiv ℝ (discChart g k s) p).toLinearMap := by
  have hq : discShrink g p 0 ^ 2 < 1 + 1 / discSlope g ^ 2 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) (discShrink_sq_lt g p)
  show 0 < LinearMap.det (fderiv ℝ (discPlace g k s ∘ discShrink g) p).toLinearMap
  rw [fderiv_comp p ((contDiffAt_discPlace hk hq).differentiableAt (by simp))
    ((contDiff_discShrink g).differentiable (by simp) p), ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp]
  exact mul_pos (det_discPlace_pos hk s hq) (det_discShrink_pos g p)

theorem isOrientationPreserving_discChart (hk : k < g) (s : Bool) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (discChart g k s) := by
  intro p
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos]
  simpa [differential, mfderiv_eq_fderiv] using det_fderiv_discChart_pos hk s p

theorem isLocalDiffeomorphAt_discChart (hk : k < g) (s : Bool) (p : Space) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (discChart g k s) p :=
  isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
    (contDiff_discChart hk s).contMDiff.contMDiffOn (mem_univ p) (by
      rw [mfderiv_eq_fderiv]
      exact (LinearMap.equivOfDetNeZero _ (det_fderiv_discChart_pos hk s p).ne').bijective)

theorem discChart_injective (hk : k < g) (s : Bool) : Injective (discChart g k s) := by
  intro p p' h
  have h0 := congrArg (fun q => q 0) h
  have h1 := congrArg (fun q => q 1) h
  have h2 := congrArg (fun q => q 2) h
  obtain ⟨hR, -, -, hS⟩ := disc_bounds_shrink hk s p
  simp only [discChart, discPlace, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  have hw : discShrink g p 2 = discShrink g p' 2 := by
    simp only [discAbscissa, sub_right_inj] at h1
    have hs : StandardSurface.sign s ≠ 0 := by cases s <;> simp [StandardSurface.sign]
    have := arctan_injective ((div_left_inj' pi_ne_zero).1 (mul_left_cancel₀ hs h1))
    linarith
  rw [← hw] at h0 h2
  have hP : discShrink g p 0 = discShrink g p' 0 := by
    have hs : -StandardSurface.sign s ≠ 0 := by cases s <;> simp [StandardSurface.sign]
    exact mul_left_cancel₀ hR.ne' (add_left_cancel (mul_left_cancel₀ hs h0))
  rw [← hP] at h2
  have hQ : discShrink g p 1 = discShrink g p' 1 :=
    mul_left_cancel₀ hR.ne' (mul_right_cancel₀ (Real.sqrt_pos.2 hS).ne' (neg_inj.1 h2))
  have hN := discSlope_pos g
  have hr : p 0 ^ 2 + p 1 ^ 2 = p' 0 ^ 2 + p' 1 ^ 2 := by
    have e := (discShrink_sq_sub_one g p).symm.trans ((congrArg₂ (fun a b =>
      a ^ 2 + b ^ 2 - 1) hP hQ).trans (discShrink_sq_sub_one g p'))
    rw [div_eq_div_iff (by positivity) (by positivity)] at e
    have : (4 + 4 * discSlope g ^ 2) * (p 0 ^ 2 + p 1 ^ 2 - (p' 0 ^ 2 + p' 1 ^ 2)) = 0 := by
      linear_combination e
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  have hκ : discScale g (p 0) (p 1) = discScale g (p' 0) (p' 1) := by
    simp only [discScale, hr]
  simp [discShrink, ← hκ, (discScale_pos g (p 0) (p 1)).ne'] at hP hQ hw
  ext i
  fin_cases i <;> assumption

end Canon.JohnsonModel

end
