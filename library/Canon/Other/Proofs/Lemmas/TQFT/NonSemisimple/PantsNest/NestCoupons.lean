import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.NestArcs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Slabs

/-!
# The coupons of a nesting in the drawing

In the drawing of a moved nesting the two coupons are flat squares inside the cube.

## Main results

* `Canon.RoundPants.coupons_viewedPicture`, `Canon.RoundPants.coupons_box`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open Skein (flatCoupon closedBox RibbonPicture)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (σ : Bool) (k l p : ℤ) (r : ℕ) [r.AtLeastTwo]

/-- A point of the middle plane that no compression and no shift moves is seen affinely. -/
theorem viewedMove_planePoint {x z : ℝ} (hx : |x| ≤ 5 / 2) (hz : 1 / 2 ≤ z ∧ z ≤ 14 / 5)
    (h : nestShift σ x = 0 ∨ 11 / 10 ≤ z) :
    viewedMove σ (planePoint x z) = !₂[-(20 / 79) * x, viewY z, 0] := by
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have hn : ‖planePoint x z‖ ≤ 97 / 25 :=
    norm_planePoint_le (by norm_num) (by nlinarith [hz.1, hz.2])
  have hc : ∀ i, 7 / 25 ≤ ‖planePoint x z - planePoint (holeAbscissas σ i) 0‖ := fun i ↦ by
    have := PiLp.norm_apply_le (planePoint x z - planePoint (holeAbscissas σ i) 0) (2 : Fin 3)
    simp [Real.norm_eq_abs] at this
    linarith [le_abs_self z]
  rw [viewedMove, comp_apply, nestMove_of_between σ hn hc]
  show nestView σ (planePoint x z) = _
  rw [nestView_planePoint, viewX_affine σ hz h]

/-- In the drawing the coupon of the outer pants is the flat square. -/
theorem viewedMove_couponPoint (q : Icc (0 : ℝ × ℝ) 1) :
    viewedMove σ (couponPoint q) = flatCoupon outerCorner (10 / 79) (25 / 69) q := by
  obtain ⟨⟨h1, h3⟩, h2, h4⟩ := q.2
  simp at h1 h2 h3 h4
  rw [couponPoint_eq q.2, viewedMove_planePoint σ (abs_le.2 ⟨by linarith, by linarith⟩)
    ⟨by linarith, by linarith⟩ (.inr (by linarith))]
  ext i
  fin_cases i <;> simp [flatCoupon, outerCorner, viewY] <;> ring

/-- In the drawing the coupons are the two flat squares. -/
theorem coupons_viewedPicture :
    (viewedPicture σ k l p r).coupons = {outerSquare σ k l p r, innerSquare σ k l p r} := by
  have hc : ∀ (f : Icc (0 : ℝ × ℝ) 1 → E3) (g : Icc (0 : ℝ × ℝ) 1 → E3) lab,
      (∀ q, viewedMove σ (f q) = g q) →
      ((viewedMove σ ∘ f, lab) : (Icc (0 : ℝ × ℝ) 1 → E3) × CouponLabel (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r))) = (g, lab) := fun f g lab h ↦ by
    rw [show viewedMove σ ∘ f = g from funext h]
  show (fun c ↦ (viewedMove σ ∘ c.1, c.2)) '' (nestPicture σ k l p r).coupons = _
  rw [coupons_nestPicture, image_pair, pair_comm]
  refine congrArg₂ (fun a b ↦ ({a, b} : Set _)) (hc _ _ _ fun q ↦ ?_) (hc _ _ _ fun q ↦ ?_)
  · exact viewedMove_couponPoint σ q
  · obtain ⟨⟨h1, h3⟩, h2, h4⟩ := q.2
    simp at h1 h2 h3 h4
    have hh : |holeCentre σ| = 2 := by cases σ <;> simp [holeCentre]
    have he : |((1 / 4 - (q : ℝ × ℝ).1 / 2) / 4 : ℝ)| ≤ 1 / 16 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    dsimp only
    rw [couponPoint_eq q.2, inner_shrink_eq, viewedMove_planePoint σ
      ((abs_add_le _ _).trans (by linarith)) ⟨by linarith, by linarith⟩
      (.inl (nestShift_near_hole (by rwa [add_sub_cancel_left])))]
    ext i
    fin_cases i <;> simp [flatCoupon, innerCorner, viewY] <;> ring

/-- The coupons lie inside the cube of the drawing. -/
theorem coupons_subset_box {c} (hc : c ∈ (viewedPicture σ k l p r).coupons)
    (q : Icc (0 : ℝ × ℝ) 1) : c.1 q ∈ closedBox := by
  obtain ⟨⟨h1, h3⟩, h2, h4⟩ := q.2
  simp at h1 h2 h3 h4
  have hh : |holeCentre σ| = 2 := by cases σ <;> simp [holeCentre]
  obtain ⟨hh1, hh2⟩ := abs_le.1 hh.le
  rw [coupons_viewedPicture] at hc
  rcases hc with rfl | rfl <;> intro i <;>
    obtain rfl | rfl | rfl := fin_three i <;>
    simp [flatCoupon, outerCorner, innerCorner, viewY] <;> rw [abs_le] <;>
    constructor <;> linarith

/-- In the cube the coupons are the two flat squares. -/
theorem coupons_box :
    ((viewedPicture σ k l p r).restrict closedBox).coupons =
      {outerSquare σ k l p r, innerSquare σ k l p r} := by
  rw [← coupons_viewedPicture]
  exact Set.ext fun c ↦ ⟨And.left,
    fun hc ↦ ⟨hc, ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, coupons_subset_box σ k l p r hc _⟩⟩⟩

end Canon.RoundPants
