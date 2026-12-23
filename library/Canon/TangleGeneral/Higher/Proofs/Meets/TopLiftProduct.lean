import Canon.TangleGeneral.Higher.Proofs.Birth.FoldTangent
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMark

/-!
# Products grown along the axis

An inner product plus a large multiple of the square of a coordinate pairs two vectors positively
when both have this coordinate positive, and makes them close: what is left of the two when the
coordinate is taken away is short against every vector with a coordinate.  Being close passes to
convex combinations of products and towards one of the vectors.  At the top axis of a meet with
unchanged coordinates the last dual vectors of marks of the top index have a positive coordinate
along the axis.

## Main definitions

* `TangleGeneral.Higher.liftFactor G v u a`: the multiple.
* `TangleGeneral.Higher.liftProduct v u a G`: **the grown product.**
* `TangleGeneral.Higher.IsAxisClose G v u a`: two vectors are close along a coordinate.

## Main results

* `TangleGeneral.Higher.weightedDot_liftProduct_pos`: **the pairings are positive.**
* `TangleGeneral.Higher.isAxisClose_liftProduct`: **the vectors are close.**
* `TangleGeneral.Higher.IsAxisClose.combination`, `IsAxisClose.convex`: it passes on.
* `TangleGeneral.Higher.contDiffAt_liftFactor`: smoothness of the multiple.
* `TangleGeneral.Higher.axisCoord_dual_pos`: the last dual vectors rise along the axis.
-/

open Matrix CobordismGeneral
open CobordismGeneral.Generation (Coord)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

section Lift

variable {m : ℕ}

/-- The multiple of the square of a coordinate which makes a product pair two vectors positively
and makes them close, where the first has this coordinate one and the second a positive one. -/
def liftFactor (G : Matrix (Fin m) (Fin m) ℝ) (v u : Fin m → ℝ) (a : Fin m) : ℝ :=
  (1 + (v ⬝ᵥ G *ᵥ u) ^ 2) / |u a| +
    (1 + (((u a)⁻¹ • u - v) ⬝ᵥ G *ᵥ ((u a)⁻¹ • u - v)) ^ 2)

/-- It is not negative. -/
theorem liftFactor_nonneg (G : Matrix (Fin m) (Fin m) ℝ) (v u : Fin m → ℝ) (a : Fin m) :
    0 ≤ liftFactor G v u a :=
  add_nonneg (div_nonneg (by positivity) (abs_nonneg _)) (by positivity)

/-- **The product grown along a coordinate.** -/
def liftProduct (v u : Fin m → ℝ) (a : Fin m) (G : InnerProduct m) : InnerProduct m :=
  ⟨G.1 + diagonal (Pi.single a (liftFactor G.1 v u a)),
    G.2.add_posSemidef (PosSemidef.diagonal (Pi.single_nonneg.2 (liftFactor_nonneg _ _ _ _)))⟩

/-- Its values. -/
theorem weightedDot_liftProduct (v u : Fin m → ℝ) (a : Fin m) (G : InnerProduct m)
    (x y : Fin m → ℝ) : weightedDot (liftProduct v u a G) x y =
      weightedDot G x y + x a * (liftFactor G.1 v u a * y a) := by
  simp only [weightedDot, liftProduct, add_mulVec, dotProduct_add]
  refine congrArg (_ + ·) ?_
  rw [dotProduct, Finset.sum_eq_single a (fun b _ hb ↦ by simp [mulVec_diagonal, hb]) (by simp)]
  simp [mulVec_diagonal]

/-- **The grown product pairs the vectors positively**, and every vector with positive coordinate
which the product paired positively with the first. -/
theorem weightedDot_liftProduct_pos {v u : Fin m → ℝ} {a : Fin m} (G : InnerProduct m)
    (hv : v a = 1) (hu : 0 < u a) :
    0 < weightedDot (liftProduct v u a G) v u ∧
      ∀ y, 0 ≤ y a → 0 < weightedDot G v y → 0 < weightedDot (liftProduct v u a G) v y := by
  refine ⟨?_, fun y hy h ↦ ?_⟩ <;> rw [weightedDot_liftProduct, hv, one_mul]
  · rw [liftFactor, add_mul, abs_of_pos hu, div_mul_cancel₀ _ hu.ne']
    show 0 < v ⬝ᵥ G.1 *ᵥ u + ((1 + (v ⬝ᵥ G.1 *ᵥ u) ^ 2) + _)
    nlinarith [sq_nonneg (v ⬝ᵥ G.1 *ᵥ u + 1), mul_pos (add_pos_of_pos_of_nonneg one_pos
      (sq_nonneg (((u a)⁻¹ • u - v) ⬝ᵥ G.1 *ᵥ ((u a)⁻¹ • u - v)))) hu]
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg (liftFactor_nonneg _ _ _ _) hy)

/-- **Two vectors are close along a coordinate** in a product: their part without it is short
against every vector with it. -/
def IsAxisClose (G : Matrix (Fin m) (Fin m) ℝ) (v u : Fin m → ℝ) (a : Fin m) : Prop :=
  ∀ x, x a ≠ 0 → (v a • u - u a • v) ⬝ᵥ G *ᵥ (v a • u - u a • v) * x a ^ 2 <
    (v a * u a) ^ 2 * (x ⬝ᵥ G *ᵥ x)

/-- A vector with the coordinate is close to its multiples by nonzero numbers. -/
theorem isAxisClose_smul {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {v : Fin m → ℝ}
    {a : Fin m} (hv : v a ≠ 0) {r : ℝ} (hr : r ≠ 0) : IsAxisClose G v (r • v) a := fun x hx ↦ by
  have hd : v a • r • v - (r • v) a • v = 0 := by
    rw [Pi.smul_apply, smul_eq_mul, smul_smul, mul_comm, sub_self]
  rw [hd, zero_dotProduct, zero_mul]
  refine mul_pos (pow_two_pos_of_ne_zero (mul_ne_zero hv ?_)) ?_
  · rw [Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hr hv
  · simpa using hG.dotProduct_mulVec_pos fun e ↦ hx (by rw [e, Pi.zero_apply])

namespace IsAxisClose

variable {G G' : Matrix (Fin m) (Fin m) ℝ} {v u : Fin m → ℝ} {a : Fin m} (h : IsAxisClose G v u a)
include h

/-- Being close is symmetric. -/
theorem symm : IsAxisClose G u v a := fun x hx ↦ by
  have e := h x hx
  rw [show u a • v - v a • u = -(v a • u - u a • v) from (neg_sub _ _).symm, mulVec_neg,
    neg_dotProduct_neg, mul_comm (u a)]
  exact e

/-- **It passes to convex combinations of the products.** -/
theorem convex (h' : IsAxisClose G' v u a) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    IsAxisClose (s • G + t • G') v u a := fun x hx ↦ by
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_mul,
    mul_add]
  have e₁ := sub_pos.2 (h x hx)
  have e₂ := sub_pos.2 (h' x hx)
  have := (convex_Ioi (0 : ℝ)) e₁ e₂ hs ht hst
  simp only [Set.mem_Ioi, smul_eq_mul] at this
  linarith

/-- **It passes towards the other vector**: the combinations of the first with the second. -/
theorem combination (hG : G.PosDef) (hv : 0 < v a) (hu : 0 < u a) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : 0 < s + t) : IsAxisClose G (s • v + t • u) u a := fun x hx ↦ by
  have hd : (s • v + t • u) a • u - u a • (s • v + t • u) = s • (v a • u - u a • v) := by
    funext r
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hxx : 0 < x ⬝ᵥ G *ᵥ x := by
    simpa using hG.dotProduct_mulVec_pos fun e ↦ hx (by rw [e, Pi.zero_apply])
  rw [hd, mulVec_smul, smul_dotProduct, dotProduct_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply]
  simp only [smul_eq_mul]
  rcases hs.eq_or_lt with rfl | hs
  · have ht' : 0 < t := by linarith
    simp only [zero_mul, zero_add]
    positivity
  · have e := mul_lt_mul_of_pos_left (h x hx) (mul_pos hs hs)
    have hle : (s * v a * u a) ^ 2 ≤ ((s * v a + t * u a) * u a) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg ht hu.le)) hu.le) 2
    nlinarith [mul_le_mul_of_nonneg_right hle hxx.le]

end IsAxisClose

/-- **The grown product makes the vectors close.** -/
theorem isAxisClose_liftProduct {v u : Fin m → ℝ} {a : Fin m} (G : InnerProduct m) (hv : v a = 1)
    (hu : 0 < u a) : IsAxisClose (liftProduct v u a G).1 v u a := fun x hx ↦ by
  set d := (u a)⁻¹ • u - v with hd
  have hd' : v a • u - u a • v = u a • d := by
    rw [hd, hv, one_smul, smul_sub, smul_smul, mul_inv_cancel₀ hu.ne', one_smul]
  have hda : d a = 0 := by simp [hd, hv, inv_mul_cancel₀ hu.ne']
  have e₁ : ∀ y, y ⬝ᵥ (liftProduct v u a G).1 *ᵥ y =
      y ⬝ᵥ G.1 *ᵥ y + y a * (liftFactor G.1 v u a * y a) := fun y ↦
    weightedDot_liftProduct v u a G y y
  rw [hd', hv, one_mul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    e₁, e₁, hda, zero_mul, add_zero]
  have hxx : 0 ≤ x ⬝ᵥ G.1 *ᵥ x := by simpa using G.2.posSemidef.dotProduct_mulVec_nonneg x
  have hlt : d ⬝ᵥ G.1 *ᵥ d < liftFactor G.1 v u a := by
    rw [liftFactor, ← hd]
    have : (0 : ℝ) ≤ (1 + (v ⬝ᵥ G.1 *ᵥ u) ^ 2) / |u a| := by positivity
    nlinarith [sq_nonneg (d ⬝ᵥ G.1 *ᵥ d - 1)]
  have hx2 : 0 < x a ^ 2 := pow_two_pos_of_ne_zero hx
  nlinarith [mul_lt_mul_of_pos_right hlt (mul_pos (pow_pos hu 2) hx2),
    mul_nonneg (sq_nonneg (u a)) hxx]

/-- **The factor is smooth** where the coordinate does not vanish. -/
theorem contDiffAt_liftFactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q₀ : E}
    {G : E → Matrix (Fin m) (Fin m) ℝ} {v u : E → Fin m → ℝ} {a : Fin m}
    (hG : ∀ i j, ContDiffAt ℝ ∞ (fun q ↦ G q i j) q₀) (hv : ContDiffAt ℝ ∞ v q₀)
    (hu : ContDiffAt ℝ ∞ u q₀) (ha : u q₀ a ≠ 0) :
    ContDiffAt ℝ ∞ (fun q ↦ liftFactor (G q) (v q) (u q) a) q₀ := by
  have hrow : ∀ i, ContDiffAt ℝ ∞ (fun q ↦ (G q *ᵥ u q) i) q₀ := fun i ↦
    show ContDiffAt ℝ ∞ (fun q ↦ ∑ j, G q i j * u q j) q₀ from
      ContDiffAt.sum fun j _ ↦ (hG i j).mul (contDiffAt_pi.1 hu j)
  have hpair : ContDiffAt ℝ ∞ (fun q ↦ v q ⬝ᵥ G q *ᵥ u q) q₀ :=
    ContDiffAt.sum fun i _ ↦ (contDiffAt_pi.1 hv i).mul (hrow i)
  have hinv := (contDiffAt_pi.1 hu a).inv ha
  have hd : ∀ j, ContDiffAt ℝ ∞ (fun q ↦ ((u q a)⁻¹ • u q - v q) j) q₀ := fun j ↦
    (hinv.mul (contDiffAt_pi.1 hu j)).sub (contDiffAt_pi.1 hv j)
  have hdd : ContDiffAt ℝ ∞
      (fun q ↦ ((u q a)⁻¹ • u q - v q) ⬝ᵥ G q *ᵥ ((u q a)⁻¹ • u q - v q)) q₀ :=
    ContDiffAt.sum fun i _ ↦ (hd i).mul (show ContDiffAt ℝ ∞
      (fun q ↦ ∑ j, G q i j * ((u q a)⁻¹ • u q - v q) j) q₀ from
        ContDiffAt.sum fun j _ ↦ (hG i j).mul (hd j))
  exact ((contDiffAt_const.add (hpair.pow 2)).div ((contDiffAt_pi.1 hu a).abs ha)
    (abs_ne_zero.2 ha)).add (contDiffAt_const.add (hdd.pow 2))

/-- **The factor is continuous** where the coordinate does not vanish. -/
theorem continuous_liftFactor {Y : Type*} [TopologicalSpace Y] {G : Y → Matrix (Fin m) (Fin m) ℝ}
    {v u : Y → Fin m → ℝ} {a : Fin m} (hG : Continuous G) (hv : Continuous v) (hu : Continuous u)
    (ha : ∀ y, u y a ≠ 0) : Continuous fun y ↦ liftFactor (G y) (v y) (u y) a := by
  have hua := (continuous_apply a).comp hu
  have hd : Continuous fun y ↦ (u y a)⁻¹ • u y - v y := ((hua.inv₀ ha).smul hu).sub hv
  exact ((continuous_const.add ((hv.dotProduct (hG.matrix_mulVec hu)).pow 2)).div hua.abs
    fun y ↦ abs_ne_zero.2 (ha y)).add
      (continuous_const.add ((hd.dotProduct (hG.matrix_mulVec hd)).pow 2))

end Lift

/-- **The last dual vector has a positive coordinate along the axis**, when the coordinates are
unchanged in one of the slopes. -/
theorem axisCoord_dual_pos {ι : Type*}
    {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} (hone : ∃ i, g i = 1)
    {V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)} {w : Mark k (n + 1)}
    (h : IsTopMark g w V) :
    0 < V ((covectorValues w V)⁻¹ *ᵥ Pi.single (Fin.last (n + 1)) 1) (axisDir k (n + 1)) := by
  set x : Coord (n + 2) := Pi.single (Fin.last (n + 1)) 1
  set u := (covectorValues w V)⁻¹ *ᵥ x with hu
  have hx : covectorValues w V *ᵥ u = x := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv _ h.det_ne_zero.isUnit, one_mulVec]
  obtain ⟨j, hj⟩ := hone
  have hne : u ≠ 0 := fun e ↦ by
    rw [e, mulVec_zero] at hx
    simpa [x] using congrFun hx (Fin.last (n + 1))
  have hpos := h.pairing_pos j u hne (by
    rw [hx]
    exact Pi.single_eq_of_ne (by simp [Fin.ext_iff]) _)
  rw [Finset.sum_eq_single (Fin.last n) (fun b _ hb ↦ by
    rw [hx, show x b.succ = 0 from Pi.single_eq_of_ne (by simpa [Fin.ext_iff] using hb) _,
      mul_zero]) (by simp),
    hx, Fin.succ_last, show x (Fin.last (n + 1)) = 1 from Pi.single_eq_same _ _, mul_one, hj,
    one_mulVec] at hpos
  have hdir : (Fin.natAdd k (Fin.last n) : Fin (k + (n + 1))).castSucc = axisDir k (n + 1) :=
    Fin.ext (by simp [axisDir])
  refine pos_of_mul_pos_right ?_ (Real.exp_pos (w.2.2 (axisDir k (n + 1)) / 2)).le
  simpa [markFrame, horizontal, weightScale, ← hdir] using hpos

end TangleGeneral.Higher

end
