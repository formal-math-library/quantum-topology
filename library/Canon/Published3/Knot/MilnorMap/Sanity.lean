/-
Tests for Milnor's map and for the polynomial of a torus knot.
-/
import Canon.Published3.Knot.MilnorMap
import Canon.Knot.Torus
import Canon.Knot.Torus.Witnesses.Carrier
import Canon.Lemmas.Links3.Knot.EquivariantCircleMap
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Tests for `Published3.milnorMap` and `Published3.torusKnotPolynomial`

The map of the coordinate function on the unit circle is the identity; the maps multiply with the
polynomials, and a constant factor turns the map by its argument.  For `z₁ᵖ - z₂ᵠ` with `p`, `q`
positive the map is a locally trivial fibre bundle over the circle on every sphere, as Milnor's
theorem says.  The zeros of this polynomial on the sphere of radius `√2` are the points of the torus
knot `T(p, q)`, enlarged by `√2`, and for `p, q ≥ 2` the origin is its only critical point.
-/

namespace Published3.MilnorMapSanity

open MvPolynomial

variable {n : ℕ}

/-- Value. On the unit circle of `ℂ` Milnor's map of the coordinate function is the identity. -/
theorem milnorMap_X
    (z : {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 // eval z.1 (X 0) ≠ 0}) :
    (milnorMap (X 0) 1 z : ℂ) = z.1.1 0 := by
  have h : ‖z.1.1 0‖ = 1 := by
    have h1 := mem_sphere_zero_iff_norm.1 z.1.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at h1
    exact h1
  change eval z.1.1 (X 0) / ‖eval z.1.1 (X 0)‖ = z.1.1 0
  rw [eval_X, h, Complex.ofReal_one, div_one]

/-- Property. The value of the polynomial is a positive multiple of the value of Milnor's map. -/
theorem norm_mul_milnorMap (f : MvPolynomial (Fin n) ℂ) (ε : ℝ)
    (z : {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) ε // eval z.1 f ≠ 0}) :
    (‖eval z.1.1 f‖ : ℂ) * milnorMap f ε z = eval z.1.1 f :=
  mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2))

/-- Property. Milnor's map of a product is the product of the maps. -/
theorem milnorMap_mul (f g : MvPolynomial (Fin n) ℂ) (ε : ℝ)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) ε) (hf : eval z.1 f ≠ 0)
    (hg : eval z.1 g ≠ 0) (hfg : eval z.1 (f * g) ≠ 0) :
    milnorMap (f * g) ε ⟨z, hfg⟩ = milnorMap f ε ⟨z, hf⟩ * milnorMap g ε ⟨z, hg⟩ := by
  ext
  change eval z.1 (f * g) / ‖eval z.1 (f * g)‖ =
    eval z.1 f / ‖eval z.1 f‖ * (eval z.1 g / ‖eval z.1 g‖)
  rw [eval_mul, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

/-- Value. Milnor's map of the polynomial `i` is constant with value `i`. -/
theorem milnorMap_C_I (ε : ℝ)
    (z : {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) ε // eval z.1 (C Complex.I) ≠ 0}) :
    (milnorMap (C Complex.I) ε z : ℂ) = Complex.I := by
  change eval z.1.1 (C Complex.I) / ‖eval z.1.1 (C Complex.I)‖ = Complex.I
  rw [eval_C, Complex.norm_I, Complex.ofReal_one, div_one]

/-- Value. The polynomial `z₁ᵖ - z₂ᵠ` at a point. -/
theorem eval_torusKnotPolynomial (p q : ℕ) (z : Fin 2 → ℂ) :
    eval z (torusKnotPolynomial p q) = z 0 ^ p - z 1 ^ q := by
  simp [torusKnotPolynomial]

/-- Value. The polynomial of the trefoil vanishes at `(t³, t²)`, and not at `(t², t³)` for
`t = 2`. -/
theorem eval_torusKnotPolynomial_two_three (t : ℂ) :
    eval ![t ^ 3, t ^ 2] (torusKnotPolynomial 2 3) = 0 ∧
      eval ![2 ^ 2, 2 ^ 3] (torusKnotPolynomial 2 3) ≠ 0 := by
  rw [eval_torusKnotPolynomial, eval_torusKnotPolynomial]
  constructor
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · norm_num

/-- Property of the source. For `p, q ≥ 2` the origin is the only critical point of
`z₁ᵖ - z₂ᵠ`. -/
theorem isCritical_iff (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (z : Fin 2 → ℂ) :
    (∀ i, eval z (pderiv i (torusKnotPolynomial p q)) = 0) ↔ z = 0 := by
  have hp' : p - 1 ≠ 0 := by omega
  have hq' : q - 1 ≠ 0 := by omega
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Fin.forall_fin_two, funext_iff, Fin.forall_fin_two]
  simp [torusKnotPolynomial, pderiv_X, hp', hq', hp0, hq0]

/-- The circle acts on the complement of the zeros of `z₁ᵖ - z₂ᵠ` in a sphere by
`c • (z₁, z₂) = (c ^ q z₁, c ^ p z₂)`. -/
noncomputable def act (p q : ℕ) (ε : ℝ) (c : Circle)
    (z : {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) ε //
      eval z.1 (torusKnotPolynomial p q) ≠ 0}) :
    {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) ε //
      eval z.1 (torusKnotPolynomial p q) ≠ 0} :=
  ⟨⟨!₂[(c : ℂ) ^ q * z.1.1 0, (c : ℂ) ^ p * z.1.1 1], by
    have h := mem_sphere_zero_iff_norm.1 z.1.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simpa [norm_mul, norm_pow, Circle.norm_coe] using h⟩, by
    have h := z.2
    rw [eval_torusKnotPolynomial] at h ⊢
    have e : ((c : ℂ) ^ q * z.1.1 0) ^ p - ((c : ℂ) ^ p * z.1.1 1) ^ q =
        (c : ℂ) ^ (p * q) * (z.1.1 0 ^ p - z.1.1 1 ^ q) := by ring
    change ((c : ℂ) ^ q * z.1.1 0) ^ p - ((c : ℂ) ^ p * z.1.1 1) ^ q ≠ 0
    rw [e]
    exact mul_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero c)) h⟩

/-- Example, Milnor's fibration theorem for this polynomial. For positive `p` and `q` Milnor's map
of `z₁ᵖ - z₂ᵠ` is a locally trivial fibre bundle over the circle, on a sphere of any radius. -/
theorem exists_trivialization (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (ε : ℝ) (w : Circle) :
    ∃ e : Bundle.Trivialization (milnorMap (torusKnotPolynomial p q) ε ⁻¹' {w})
      (milnorMap (torusKnotPolynomial p q) ε), w ∈ e.baseSet := by
  refine exists_trivialization_of_act (act p q ε) ?_ ?_ ?_ (mul_pos hp hq).ne' _ ?_ w
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h0 : ∀ i, Continuous fun x : Circle × {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) ε //
        eval z.1 (torusKnotPolynomial p q) ≠ 0} => x.2.1.1 i := fun i =>
      (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    have hc : Continuous fun x : Circle × {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) ε //
        eval z.1 (torusKnotPolynomial p q) ≠ 0} => (x.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    fin_cases i
    · exact (hc.pow q).mul (h0 0)
    · exact (hc.pow p).mul (h0 1)
  · intro z
    refine Subtype.ext (Subtype.ext ?_)
    ext i
    fin_cases i <;> simp [act]
  · intro a b z
    refine Subtype.ext (Subtype.ext ?_)
    ext i
    fin_cases i <;> simp [act] <;> ring
  · intro c z
    ext
    change eval (act p q ε c z).1.1 (torusKnotPolynomial p q) /
        ‖eval (act p q ε c z).1.1 (torusKnotPolynomial p q)‖ =
      (c : ℂ) ^ (p * q) * (eval z.1.1 (torusKnotPolynomial p q) /
        ‖eval z.1.1 (torusKnotPolynomial p q)‖)
    have e : eval (act p q ε c z).1.1 (torusKnotPolynomial p q) =
        (c : ℂ) ^ (p * q) * eval z.1.1 (torusKnotPolynomial p q) := by
      rw [eval_torusKnotPolynomial, eval_torusKnotPolynomial]
      simp only [act, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [e, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul, mul_div_assoc]

/-- Property of the source. The zeros of `z₁ᵖ - z₂ᵠ` on a sphere about the origin, here the one of
radius `√2`, are the points of the torus knot `T(p, q)`. -/
theorem eval_eq_zero_iff_mem_torusKnot (p q : ℕ) (hp : 0 < p) (h : Int.gcd p q = 1)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    eval ![(⟨√2 * x.1 0, √2 * x.1 1⟩ : ℂ), ⟨√2 * x.1 2, √2 * x.1 3⟩] (torusKnotPolynomial p q) = 0 ↔
      x ∈ (Knot.torusKnot p q h).carrier := by
  rw [Knot.mem_carrier_torusKnot_iff, eval_torusKnotPolynomial, sub_eq_zero, zpow_natCast,
    zpow_natCast]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun he => ?_, fun he => he.2.2⟩
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  have hx := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at hx
  simp only [Real.norm_eq_abs, sq_abs] at hx
  have hnorm : ∀ a b : ℝ, ‖(⟨√2 * a, √2 * b⟩ : ℂ)‖ ^ 2 = 2 * (a ^ 2 + b ^ 2) := fun a b => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    linear_combination (a ^ 2 + b ^ 2) * h2
  have hpow := congrArg norm he
  rw [norm_pow, norm_pow] at hpow
  have h0 := hnorm (x.1 0) (x.1 1)
  have h1 := hnorm (x.1 2) (x.1 3)
  set a := ‖(⟨√2 * x.1 0, √2 * x.1 1⟩ : ℂ)‖
  set b := ‖(⟨√2 * x.1 2, √2 * x.1 3⟩ : ℂ)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have key : a = 1 := by
    rcases lt_trichotomy a 1 with hlt | heq | hgt
    · have hb1 : b < 1 := by
        by_contra hge
        exact absurd (hpow ▸ pow_lt_one₀ ha hlt hp.ne' : b ^ q < 1)
          (not_lt.2 (one_le_pow₀ (not_lt.1 hge)))
      nlinarith
    · exact heq
    · have hb1 : 1 < b := by
        by_contra hge
        exact absurd (hpow ▸ one_lt_pow₀ hgt hp.ne' : 1 < b ^ q)
          (not_lt.2 (pow_le_one₀ hb (not_lt.1 hge)))
      nlinarith
  rw [key] at h0
  refine ⟨by linarith, by linarith, he⟩

end Published3.MilnorMapSanity
