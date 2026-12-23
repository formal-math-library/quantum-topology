import Canon.VolumeConjecture.HyperbolicKnots.Proofs.LatticeSaddle.SaddleAbove

/-!
# Saddles above a convex set

If the second derivatives of the exponent have a negative real part above the whole of a convex
set `D` of real points, from the height `0` up to the height of a critical point, then the critical
point dominates as soon as the exponent is smaller at the real points outside `D`.

## Main results

* `KashaevVolumeConjecture.LatticeSaddle.isSaddleAbove_of_convex`
-/

open Set Filter Topology Complex
open VolumeConjecture.Expansion

namespace KashaevVolumeConjecture.LatticeSaddle

variable {n : ℕ} {ψ : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} {B D : Set (Fin n → ℝ)}
  {x₀ y : Fin n → ℝ} {c : ℝ}

/-- The second derivative in an imaginary direction. -/
theorem iteratedDeriv_two_I_smul (ψ : (Fin n → ℂ) → ℂ) (p v : Fin n → ℂ) :
    iteratedDeriv 2 (fun t : ℂ => ψ (p + t • I • v)) 0 =
      -iteratedDeriv 2 (fun t : ℂ => ψ (p + t • v)) 0 := by
  have h : ∀ f : ℂ → ℂ, deriv (fun t => f (I * t)) = fun t => I * deriv f (I * t) := fun f =>
    funext fun t => deriv_comp_mul_left I f t
  have e : (fun t : ℂ => ψ (p + t • I • v)) = fun t => (fun s : ℂ => ψ (p + s • v)) (I * t) :=
    funext fun t => by rw [smul_smul, mul_comm]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [e, h fun s => ψ (p + s • v), deriv_const_mul_field, h (deriv fun s => ψ (p + s • v)),
    ← mul_assoc, I_mul_I, mul_zero, neg_one_mul]

/-- A function whose real part is concave in the real directions is convex in the imaginary ones:
on a vertical segment the largest value is at an end. -/
theorem re_lt_of_vertical (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U) {x : Fin n → ℝ} {V : ℝ}
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, complexPoint x (s • y) ∈ U)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1,
      (iteratedDeriv 2 (fun t : ℂ => ψ (complexPoint x (s • y) + t • realVec y)) 0).re ≤ 0)
    (h0 : (ψ (complexPoint x 0)).re < V) (h1 : (ψ (complexPoint x y)).re < V) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (ψ (complexPoint x (s • y))).re < V := by
  have e : ∀ s : ℝ, complexPoint x 0 + (s : ℂ) • I • realVec y = complexPoint x (s • y) :=
    fun s => funext fun i => by
      simp [complexPoint_apply, realVec]
      ring
  have hd := fun s hs => hasDerivAt_re_line hU hψ (complexPoint x 0) (I • realVec y) (s := s)
    (by rw [e]; exact hmem s hs)
  simp only [e, iteratedDeriv_two_I_smul] at hd
  have hi : ∀ s ∈ interior (Icc (0 : ℝ) 1), s ∈ Icc (0 : ℝ) 1 := fun s => (interior_subset ·)
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) fun s => (ψ (complexPoint x (s • y))).re :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun s hs => (hd s hs).1.continuousAt.continuousWithinAt)
      (fun s hs => (hd s (hi s hs)).1.hasDerivWithinAt)
      (fun s hs => (hd s (hi s hs)).2.hasDerivWithinAt) fun s hs => by
        simpa using hH s (hi s hs)
  have h := hconv.le_max_of_mem_Icc (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hs
  refine h.trans_lt (max_lt ?_ ?_)
  · simpa using h0
  · simpa using h1

/-- **A saddle above a convex set** on which the second derivatives have a negative real part. -/
theorem isSaddleAbove_of_convex (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U) (hB : IsCompact B)
    (hD : IsCompact D) (hconv : Convex ℝ D) (hDB : D ⊆ B) (hBU : ∀ x ∈ B, complexPoint x 0 ∈ U)
    (hDU : ∀ x ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, complexPoint x (s • y) ∈ U) (hx₀ : x₀ ∈ interior D)
    (hcrit : fderiv ℂ ψ (complexPoint x₀ y) = 0) (hc : 0 < c)
    (hH : ∀ x ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u : Fin n → ℝ,
      (iteratedDeriv 2 (fun t : ℂ => ψ (complexPoint x (s • y) + t • realVec u)) 0).re ≤
        -(c * ‖u‖ ^ 2))
    (hout : ∀ x ∈ B, x ∉ interior D →
      (ψ (complexPoint x 0)).re < (ψ (complexPoint x₀ y)).re) :
    IsSaddleAbove ψ U B D 0 y x₀ (c / 2) := by
  have h1 : ∀ x ∈ D, (ψ (complexPoint x y)).re ≤
      (ψ (complexPoint x₀ y)).re - c / 2 * ‖x - x₀‖ ^ 2 :=
    re_le_sub_of_convex hU hψ hconv (interior_subset hx₀) hcrit
      (fun x hx => by simpa using hDU x hx 1 (by simp))
      fun x hx => by simpa using hH x hx 1 (by simp)
  exact
    { isOpen := hU
      differentiableOn := hψ
      isCompact_base := hB
      isCompact := hD
      subset := hDB
      base_mem := hBU
      mem := by simpa using hDU
      re_mem := hx₀
      fderiv_eq_zero := hcrit
      pos := half_pos hc
      re_le := h1
      re_lt_of_notMem := hout
      re_lt_of_mem_frontier := fun x hx s hs => by
        have hxD := hD.isClosed.frontier_subset hx
        have hne : x ≠ x₀ := fun e => hx.2 (e ▸ hx₀)
        have h2 : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        simpa using re_lt_of_vertical hU hψ (hDU x hxD)
          (fun s hs => (hH x hxD s hs y).trans (neg_nonpos.2 (by positivity)))
          (hout x (hDB hxD) hx.2) ((h1 x hxD).trans_lt (sub_lt_self _ (by positivity))) hs }

end KashaevVolumeConjecture.LatticeSaddle
