/-
Tests for open hollow balls.
-/
import Canon.Lemmas.Kirby.DottedConnected
import Canon.Published2.DottedLink.HollowBall

/-!
# Tests for `openHollowBall`

* The open hollow ball consists of the points of the open unit ball whose distances from the discs
  are greater than `ε`; without discs it is the open unit ball.
* It is the product of an open disc and the open disc with one hole for each scooped disc. For one
  disc this is the interior of the product of a circle and the 3-ball, a 1-handlebody.
-/

namespace Published2.DottedLink.HollowBallTests

open Metric Set Topology

/-- The second complex coordinate is an open map. -/
theorem isOpenMap_secondCoord : IsOpenMap Kirby.secondCoord := by
  let x (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj i
  let L := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((x 2).prod (x 3))
  have hL : ⇑L = Kirby.secondCoord := funext fun p => by
    apply Complex.ext <;> simp [L, x, Kirby.secondCoord]
  rw [← hL]
  refine L.isOpenMap fun w => ⟨!₂[0, 0, w.re, w.im], ?_⟩
  rw [hL]
  rfl

/-- **The points of the open hollow ball.** -/
theorem mem_openHollowBall_iff {S : Set ℂ} {ε : ℝ} (hS : S.Finite) (hε : 0 < ε)
    {p : EuclideanSpace ℝ (Fin 4)} :
    p ∈ openHollowBall S ε ↔ ‖p‖ < 1 ∧ ∀ a ∈ S, ε < ‖Kirby.secondCoord p - a‖ := by
  have h : Kirby.hollowBall S ε =
      closedBall 0 1 ∩ ⋂ a ∈ S, Kirby.secondCoord ⁻¹' (ball a ε)ᶜ := by
    ext p
    simp [Kirby.hollowBall, dist_eq_norm]
  rw [openHollowBall, h, interior_inter, interior_closedBall _ one_ne_zero, hS.interior_biInter]
  simp [← isOpenMap_secondCoord.preimage_closure_eq_closure_preimage Kirby.continuous_secondCoord,
    closure_ball _ hε.ne', dist_eq_norm]

/-- Without discs it is the open unit ball. -/
theorem openHollowBall_empty (ε : ℝ) : openHollowBall ∅ ε = ball 0 1 := by
  rw [openHollowBall, ← interior_closedBall _ one_ne_zero]
  congr 1
  ext p
  simp [Kirby.hollowBall]

/-- **The open hollow ball is a handlebody**: the product of an open disc and an open disc with one
hole for each scooped disc. -/
theorem nonempty_homeomorph {S : Set ℂ} {ε : ℝ} (hS : S.Finite) (hε : 0 < ε) :
    Nonempty (openHollowBall S ε ≃ₜ
      ball (0 : ℂ) 1 × {w : ℂ // ‖w‖ < 1 ∧ ∀ a ∈ S, ε < ‖w - a‖}) := by
  let r : ℂ → ℝ := fun w => √(1 - ‖w‖ ^ 2)
  have hr : Continuous r := by fun_prop
  have hr0 : ∀ w, ‖w‖ < 1 → 0 < r w ∧ r w ^ 2 = 1 - ‖w‖ ^ 2 := fun w hw => by
    have h : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    exact ⟨Real.sqrt_pos.2 h, Real.sq_sqrt h.le⟩
  have hp : ∀ p : openHollowBall S ε, ‖p.1‖ < 1 ∧ ∀ a ∈ S, ε < ‖Kirby.secondCoord p - a‖ :=
    fun p => (mem_openHollowBall_iff hS hε).1 p.2
  have hw : ∀ p : openHollowBall S ε, ‖Kirby.secondCoord p‖ < 1 := fun p =>
    (Kirby.norm_secondCoord_le p).trans_lt (hp p).1
  refine ⟨
    { toFun := fun p => (⟨⟨p.1 0 / r (Kirby.secondCoord p), p.1 1 / r (Kirby.secondCoord p)⟩, ?_⟩,
        ⟨Kirby.secondCoord p, hw p, (hp p).2⟩)
      invFun := fun q => ⟨Kirby.overDisc (q.1, q.2), ?_⟩
      left_inv := fun p => Subtype.ext ?_
      right_inv := fun q => ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
  · have h := Kirby.DottedCircle.norm_sq_eq p
    have h1 := (hp p).1
    obtain ⟨h2, h3⟩ := hr0 _ (hw p)
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk,
      ← sq, ← sq, div_pow, div_pow, ← add_div, div_lt_one (by positivity), h3]
    nlinarith [norm_nonneg p.1]
  · have h := Kirby.DottedCircle.norm_sq_eq (Kirby.overDisc (q.1, q.2))
    obtain ⟨h2, h3⟩ := hr0 _ q.2.2.1
    have h1 := mem_ball_zero_iff.1 q.1.2
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply] at h1
    refine (mem_openHollowBall_iff hS hε).2 ⟨?_, q.2.2.2⟩
    rw [← sq_lt_one_iff₀ (norm_nonneg _), h]
    change (r q.2 * q.1.1.re) ^ 2 + (r q.2 * q.1.1.im) ^ 2 + ‖(q.2 : ℂ)‖ ^ 2 < 1
    nlinarith [mul_lt_mul_of_pos_left h1 (pow_pos h2 2)]
  · have h2 := (hr0 _ (hw p)).1.ne'
    ext i
    fin_cases i
    · exact mul_div_cancel₀ _ h2
    · exact mul_div_cancel₀ _ h2
    · rfl
    · rfl
  · have h2 := (hr0 _ q.2.2.1).1.ne'
    exact Prod.ext (Subtype.ext (Complex.ext (mul_div_cancel_left₀ _ h2)
      (mul_div_cancel_left₀ _ h2))) rfl
  · have h2 : ∀ p : openHollowBall S ε, r (Kirby.secondCoord p) ≠ 0 := fun p => (hr0 _ (hw p)).1.ne'
    have h3 : Continuous fun p : openHollowBall S ε => Kirby.secondCoord p :=
      Kirby.continuous_secondCoord.comp continuous_subtype_val
    have h4 : ∀ i : Fin 4, Continuous fun p : openHollowBall S ε => p.1 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
    refine (Continuous.subtype_mk ?_ _).prodMk (h3.subtype_mk _)
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((h4 0).div (hr.comp h3) h2).prodMk ((h4 1).div (hr.comp h3) h2))
  · exact (Kirby.continuous_overDisc.comp (by fun_prop)).subtype_mk _

end Published2.DottedLink.HollowBallTests
