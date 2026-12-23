import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Cell
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.SaddleGaussian
import Mathlib.Analysis.Convex.Deriv

/-!
# Convexity criteria for the hypotheses of the lattice expansion

Where the real part of the complex Hessian of `f` is negative definite, `Re f` is strictly concave
along real lines, so at a critical point on a convex set it has its maximum of quadratic order.

## Main results

* `VolumeConjecture.Expansion.re_le_sub_of_convex`: the maximum at a critical point.
* `VolumeConjecture.Expansion.re_iteratedDeriv_two_le`: the hypothesis from a Hessian matrix.
-/

noncomputable section

open Filter Topology Complex Set

namespace VolumeConjecture.Expansion

/-- A function with a critical point at the left end and second derivative at most `-k` falls by
at least `k / 2` over the unit interval. -/
theorem le_sub_of_second_deriv_le {φ φ' φ'' : ℝ → ℝ} {k : ℝ}
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s)
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' s) s) (h0 : φ' 0 = 0)
    (hk : ∀ s ∈ Icc (0 : ℝ) 1, φ'' s ≤ -k) : φ 1 ≤ φ 0 - k / 2 := by
  have hi : ∀ s ∈ interior (Icc (0 : ℝ) 1), s ∈ Icc (0 : ℝ) 1 := fun s => (interior_subset ·)
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => φ' x + k * x) (φ'' s + k) s := fun s hs =>
    ((h2 s hs).add ((hasDerivAt_id' s).const_mul k)).congr_deriv (by ring)
  have ha : AntitoneOn (fun x => φ' x + k * x) (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (hi s hs)).hasDerivWithinAt) fun s hs => by linarith [hk s (hi s hs)]
  have hd' : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun x => φ x + k / 2 * x ^ 2) (φ' s + k * s) s := fun s hs =>
    ((h1 s hs).add ((hasDerivAt_pow 2 s).const_mul (k / 2))).congr_deriv (by ring)
  have hb : AntitoneOn (fun x => φ x + k / 2 * x ^ 2) (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s hs => (hd' s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd' s (hi s hs)).hasDerivWithinAt) fun s hs => by
        have := ha (left_mem_Icc.2 zero_le_one) (hi s hs) (hi s hs).1
        simpa [h0] using this
  have := hb (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp at this
  linarith

variable {ι : Type*} [Fintype ι] {f : (ι → ℂ) → ℂ} {U : Set (ι → ℂ)}

/-- The two derivatives of the real part of `f` along a complex line. -/
theorem hasDerivAt_re_line (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (p V : ι → ℂ) {s : ℝ}
    (hs : p + (s : ℂ) • V ∈ U) :
    HasDerivAt (fun x : ℝ => (f (p + (x : ℂ) • V)).re)
        (deriv (fun t : ℂ => f (p + t • V)) s).re s ∧
      HasDerivAt (fun x : ℝ => (deriv (fun t : ℂ => f (p + t • V)) x).re)
        (iteratedDeriv 2 (fun t : ℂ => f (p + (s : ℂ) • V + t • V)) 0).re s := by
  have hV : IsOpen {t : ℂ | p + t • V ∈ U} := hU.preimage (by fun_prop)
  have hg : DifferentiableOn ℂ (fun t : ℂ => f (p + t • V)) {t : ℂ | p + t • V ∈ U} :=
    hf.comp (f := fun t : ℂ => p + t • V) (by fun_prop) fun t ht => ht
  refine ⟨(hg.differentiableAt (hV.mem_nhds hs)).hasDerivAt.real_of_complex, ?_⟩
  refine ((hg.deriv hV).differentiableAt (hV.mem_nhds hs)).hasDerivAt.real_of_complex.congr_deriv ?_
  have h := congrFun (iteratedDeriv_comp_const_add 2 (fun u : ℂ => f (p + u • V)) (s : ℂ)) 0
  simp only [add_smul, add_zero, iteratedDeriv_succ, iteratedDeriv_zero, ← add_assoc] at h
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [h]

variable {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} {K : Set (Fin n → ℝ)}
  {x₀ v : Fin n → ℝ} {Y c σ : ℝ}

theorem complexPoint_add_real (x y w : Fin n → ℝ) (s : ℝ) :
    complexPoint x y + (s : ℂ) • realVec w = complexPoint (x + s • w) y := by
  ext i
  simp [realVec]
  ring

/-- On a convex set a critical point of `f` on the shifted real space is a maximum of quadratic
order. -/
theorem re_le_sub_of_convex (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hK : Convex ℝ K)
    (hx₀ : x₀ ∈ K) (hcrit : fderiv ℂ f (complexPoint x₀ v) = 0)
    (hmem : ∀ x ∈ K, complexPoint x v ∈ U)
    (hH : ∀ x ∈ K, ∀ u : Fin n → ℝ,
      (iteratedDeriv 2 (fun t : ℂ => f (complexPoint x v + t • realVec u)) 0).re ≤ -(c * ‖u‖ ^ 2)) :
    ∀ x ∈ K, (f (complexPoint x v)).re ≤ (f (complexPoint x₀ v)).re - c / 2 * ‖x - x₀‖ ^ 2 := by
  intro x hx
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, x₀ + s • (x - x₀) ∈ K := fun s hs =>
    hK.add_smul_sub_mem hx₀ hx hs
  have hd := fun s hs => hasDerivAt_re_line hU hf (complexPoint x₀ v) (realVec (x - x₀)) (s := s)
    (by rw [complexPoint_add_real]; exact hmem _ (hseg s hs))
  simp only [complexPoint_add_real] at hd
  have h := le_sub_of_second_deriv_le (fun s hs => (hd s hs).1) (fun s hs => (hd s hs).2)
    (by rw [Complex.ofReal_zero, deriv_line_eq_zero hU (hmem x₀ hx₀) hf hcrit]; rfl)
    fun s hs => hH _ (hseg s hs) _
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h
  linarith

/-- A bound on the real part of the Hessian matrix bounds the second derivative along real
lines. -/
theorem re_iteratedDeriv_two_le {g : (Fin n → ℂ) → Fin n → ℂ} {H : Matrix (Fin n) (Fin n) ℂ}
    {z : Fin n → ℂ}
    (hfg : ∀ᶠ w in 𝓝 z, ∀ u, HasDerivAt (fun t : ℂ => f (w + t • u)) (∑ i, g w i * u i) 0)
    (hgH : ∀ u i, HasDerivAt (fun t : ℂ => g (z + t • u) i) (∑ j, H i j * u j) 0)
    (hM : ∀ u : Fin n → ℝ, ∑ i, ∑ j, (H i j).re * u i * u j ≤ -(c * ∑ i, u i ^ 2)) (hc : 0 ≤ c)
    (u : Fin n → ℝ) :
    (iteratedDeriv 2 (fun t : ℂ => f (z + t • realVec u)) 0).re ≤ -(c * ‖u‖ ^ 2) := by
  have h := saddleForm_eq_quadratic hfg hgH (realVec u)
  rw [saddleForm, div_left_inj' two_ne_zero] at h
  rw [h]
  simp only [re_sum, realVec, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  refine (hM u).trans (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hc))
  obtain hn | hn := isEmpty_or_nonempty (Fin n)
  · simp [Subsingleton.elim u 0]
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖u i‖) Finset.univ_nonempty
  calc ‖u‖ ^ 2 ≤ ‖u i‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg u)
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (Finset.mem_univ j)) 2
    _ = u i ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ j, u j ^ 2 :=
        Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

end VolumeConjecture.Expansion

end
