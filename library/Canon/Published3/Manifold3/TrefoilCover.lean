/-
The double covering of the three-sphere branched along the trefoil.
-/
import Canon.Manifold3.LensSpace

/-!
# The lens space `L(3, 1)` over the three-sphere

## Main definition

* `Published3.lensTrefoilMap`: the double covering `L(3, 1) → S³` branched along the trefoil.
-/

namespace Published3

open Manifold3 Metric
open scoped ComplexConjugate

/-- The numbers `z w̄` and `z³ + w̄³` of the point `(z, w)` of the unit sphere of `ℂ²`. -/
noncomputable def trefoilInvariants (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : ℂ × ℂ :=
  (x.1 0 * conj (x.1 1), x.1 0 ^ 3 + conj (x.1 1) ^ 3)

theorem trefoilInvariants_eq {x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : lensSetoid 3 1 x y) : trefoilInvariants x = trefoilInvariants y := by
  obtain ⟨k, h₀, h₁⟩ := h
  have h3 : (Circle.exp (2 * Real.pi / (3 : ℕ)) ^ k) ^ 3 = 1 := by
    rw [← Circle.exp_intCast_mul, ← Circle.exp_natCast_mul, ← Circle.exp_int_mul_two_pi k]
    congr 1
    push_cast
    ring
  have h4 (u : Circle) (hu : u ^ 3 = 1) (z w : ℂ) : (z * conj w, z ^ 3 + conj w ^ 3) =
      (u * z * conj (u * w), (u * z) ^ 3 + conj (u * w) ^ 3) := by
    have h5 : (u : ℂ) ^ 3 = 1 := congrArg Subtype.val hu
    have h6 : conj (u : ℂ) ^ 3 = 1 := by rw [← map_pow, h5, map_one]
    have h7 : (u : ℂ) * conj (u : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    rw [map_mul]
    refine Prod.ext ?_ ?_
    · linear_combination (-z * conj w) * h7
    · linear_combination (-z ^ 3) * h5 - conj w ^ 3 * h6
  refine (h4 _ h3 (x.1 0) (x.1 1)).trans ?_
  rw [trefoilInvariants, h₀, h₁, one_mul]

theorem trefoilInvariants_ne_zero (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    trefoilInvariants x ≠ 0 := by
  intro h
  have h₀ : x.1 0 * conj (x.1 1) = 0 := congrArg Prod.fst h
  have h₁ : x.1 0 ^ 3 + conj (x.1 1) ^ 3 = 0 := congrArg Prod.snd h
  refine ne_zero_of_mem_unit_sphere x (PiLp.ext fun i => ?_)
  obtain h | h := mul_eq_zero.1 h₀
  · fin_cases i
    · exact h
    · simpa [h] using h₁
  · fin_cases i
    · simpa [h] using h₁
    · simpa using h

/-- The point `(2 √|P| P, Q̄) / √(4 |P|³ + |Q|²)` of the unit sphere of `ℂ²`, seen in `ℝ⁴`. -/
noncomputable def trefoilPoint (s : ℂ × ℂ) (hs : s ≠ 0) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨(√(4 * ‖s.1‖ ^ 3 + ‖s.2‖ ^ 2))⁻¹ •
    !₂[2 * √‖s.1‖ * s.1.re, 2 * √‖s.1‖ * s.1.im, s.2.re, -s.2.im], by
    have h : 0 < 4 * ‖s.1‖ ^ 3 + ‖s.2‖ ^ 2 := by
      obtain h | h := not_and_or.1 (mt Prod.ext_iff.2 hs)
      · have := norm_pos_iff.2 h
        positivity
      · have := norm_pos_iff.2 h
        positivity
    have h1 : ‖!₂[2 * √‖s.1‖ * s.1.re, 2 * √‖s.1‖ * s.1.im, s.2.re, -s.2.im]‖ =
        √(4 * ‖s.1‖ ^ 3 + ‖s.2‖ ^ 2) := by
      have h2 (w : ℂ) : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      have h3 := Real.sq_sqrt (norm_nonneg s.1)
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
      congr 1
      change (2 * √‖s.1‖ * s.1.re) ^ 2 + (2 * √‖s.1‖ * s.1.im) ^ 2 + s.2.re ^ 2 + (-s.2.im) ^ 2 = _
      linear_combination 4 * (s.1.re ^ 2 + s.1.im ^ 2) * h3 - 4 * ‖s.1‖ * h2 s.1 - h2 s.2
    rw [mem_sphere_zero_iff_norm, norm_smul, h1, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_mul_cancel₀ (Real.sqrt_pos.2 h).ne']⟩

/-- The **double covering of the three-sphere by the lens space `L(3, 1)`, branched along the
trefoil**. The class of a point `(z, w)` of the unit sphere of `ℂ²` goes to
`(2 √|P| P, Q̄) / √(4 |P|³ + |Q|²)` with `P = z w̄` and `Q = z³ + w̄³`.  Two classes have the same
image when they are equal or exchanged by the involution `(z, w) ↦ (w̄, z̄)`, whose fixed points go
to the trefoil `{(e ^ (2it), e ^ (-3it)) / √2}`.

See more: standard notion (D. Rolfsen, Knots and Links)
Convention: the covering, determined by the trefoil up to homeomorphism, is given by one formula; the trefoil is the torus knot of type `(2, -3)`. -/
noncomputable def lensTrefoilMap : LensSpace 3 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Quotient.lift (fun x => trefoilPoint (trefoilInvariants x) (trefoilInvariants_ne_zero x))
    fun x y h => by congr 1; exact trefoilInvariants_eq h

end Published3
