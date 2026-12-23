import Canon.TangleGeneral.Higher.Proofs.Classes.FrameGenerators
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatCorner
import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatMarks

/-!
# The bending caps among the marked tangles

Over the faces of the corner the only critical point of the bending cap with its value in the box
is the minimum of its profile, so with a mark which reads the rows the caps lie in every step
above the axis.

## Main results

* `TangleGeneral.Higher.deriv_deriv_alignedSlideHeight_pos`: the minimum.
* `TangleGeneral.Higher.cornerCap_mem_markedPart`: **the caps in the steps.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord
open CobordismLow.Local (pairIndex pairCorner)
open TangleGeneral.Generation (GraphInBox)
open TangleGeneral.Values (labelledFace prefixFace prefixFace_mem_cubeFaces planeIndex cornerSlide
  cornerSlide_cut cornerStations_time alignedSlideHeight capHeight slideWeight)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

/-- **A critical point of the bending cap below an eighth is a strict minimum.** -/
theorem deriv_deriv_alignedSlideHeight_pos (σ : Fin 2 → ℝ) {X : ℝ}
    (hd : deriv (fun t ↦ alignedSlideHeight (t, σ)) X = 0)
    (h : alignedSlideHeight (X, σ) < 1 / 8) :
    0 < deriv (deriv fun t ↦ alignedSlideHeight (t, σ)) X := by
  have e : (deriv fun t ↦ alignedSlideHeight (t, σ)) = fun t ↦
      ((1 - 2 * slideWeight σ) * (3 * (t - (1 - 2 * slideWeight σ)) ^ 2) +
        6 * (t - (1 - 2 * slideWeight σ))) / 2 :=
    funext fun t ↦ deriv_alignedSlideHeight σ t
  have h₀ := (hasDerivAt_id X).sub_const (1 - 2 * slideWeight σ)
  have h₁ := ((((h₀.pow 2).const_mul 3).const_mul (1 - 2 * slideWeight σ)).add
    (h₀.const_mul 6)).div_const 2
  have hw₀ := Real.smoothTransition.nonneg (3 * σ 1 - 1)
  have hw₁ := Real.smoothTransition.le_one (3 * σ 1 - 1)
  rw [deriv_alignedSlideHeight, div_eq_zero_iff, or_iff_left two_ne_zero] at hd
  simp only [alignedSlideHeight, capHeight] at h
  have h₂ : deriv (deriv fun t ↦ alignedSlideHeight (t, σ)) X =
      ((1 - 2 * slideWeight σ) * (3 * (2 * (X - (1 - 2 * slideWeight σ)))) + 6) / 2 := by
    rw [e]
    exact (h₁.congr_deriv (by simp)).deriv
  rw [h₂]
  change 0 ≤ slideWeight σ at hw₀
  change slideWeight σ ≤ 1 at hw₁
  generalize slideWeight σ = w at *
  generalize hx : X - (1 - 2 * w) = x at *
  rcases eq_or_ne x 0 with rfl | hx₀
  · norm_num
  · have h' : (1 - 2 * w) * x = -2 := by
      have : x * (3 * ((1 - 2 * w) * x + 2)) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hx₀
      linarith
    have h4 : 4 ≤ x ^ 2 := by
      have : ((1 - 2 * w) * x) ^ 2 = 4 := by rw [h']; norm_num
      nlinarith [mul_nonneg (mul_nonneg hw₀ (sub_nonneg.2 hw₁)) (sq_nonneg x)]
    nlinarith [mul_comm (x ^ 2) ((1 - 2 * w) * x)]

variable {k n : ℕ} {p : Fin (n + 2)} {S : SSet.{0}} (E : MemberFamily k (n + 1) S)

/-- **The bending caps lie in every step above the axis.** -/
theorem cornerCap_mem_markedPart {v : Mark k (n + 1)} (hp : (p : ℕ) ≤ n) (hv : ReadsRows p v)
    {i : ℕ} (hi : (p : ℕ) + 1 ≤ i) (a : S _⦋0⦌)
    (ha : (E.member a).IsFlatBirth p (pairAxisProfile true fun _ ↦ 0))
    {J : (Fin 2 → SimplexCategory)ᵒᵖ} (g : op pairIndex ⟶ J)
    (h : labelledFace g ∈ pairCorner) :
    (markedPart k (n + 1) i).Mem (cornerCap E v a ha g h) := by
  refine Member.IsFlatBirth.tangle_constMark_mem_filtration (k := k) (n := n)
    (d := (planeIndex (k + n)).op.obj J) (L := op ⦋1⦌)
    (Member.isFlatBirth_bendingCap ha) Values.contDiff_alignedSlideHeight
    (isPairPlaced_cornerSlide _ (prefixFace_mem_cubeFaces (k + n) h)) hp hv _
    fun s X hd hX ↦ Or.inr (Or.inl ⟨deriv_deriv_alignedSlideHeight_pos s.1 hd ?_, hi⟩)
  obtain ⟨u, hu, hu'⟩ := cornerSlide_cut (prefixFace (k + n) g).unop (Fin.last (k + n + 1)) 1 rfl
    (Fin.last _)
  have e := hX.2.2.2.trans_le (hu' s).2.le
  simp only [fun c ↦ (cornerStations_time c u).2] at e
  rcases (by decide : ∀ c : Fin 3, c ≠ 2 → c = 0 ∨ c = 1) u
    (Values.lastTime_ne_top (prefixFace_mem_cubeFaces (k + n) h) hu) with rfl | rfl <;>
    norm_num at e <;> linarith

end TangleGeneral.Higher
