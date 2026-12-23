/-
Walker's `Γ` of the torus knots.
-/
import Canon.Lemmas.Alexander.TorusKnot
import Canon.Lemmas.FurtherProofs.IntegralGamma.GammaAssociated

/-!
# `Γ` of the torus knots

`Γ` adds under products of Laurent polynomials whose values at one do not vanish, and it is
`(n² - 1) / 12` for `1 + t + ⋯ + t^(n-1)`.  So it is `(p² - 1) (q² - 1) / 12` for the Alexander
polynomial of the torus knot `T(p, q)`, which vanishes only for `|p| = 1` or `|q| = 1`.

Route: expand the moments `∑ c_a a^d`, `d ≤ 2`, of a product.

## Main results

* `Casson.IsWalkerInvariant.gamma_mul`
* `Knot.gamma_torusKnot`, `Knot.gamma_torusKnot_ne_zero`
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold

namespace Casson.IsWalkerInvariant

/-- The moment `∑ c_a a^d` of a Laurent polynomial `∑ c_a t^a`. -/
def moment (d : ℕ) : ℤ[T;T⁻¹] →+ ℚ where
  toFun Δ := Δ.coeff.sum fun a c => (c : ℚ) * (a : ℚ) ^ d
  map_zero' := by simp
  map_add' x y := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by simp) fun a c c' => by push_cast; ring

/-- The moment of a monomial. -/
theorem moment_single (d : ℕ) (a c : ℤ) :
    moment d (AddMonoidAlgebra.single a c) = c * (a : ℚ) ^ d := by
  change (AddMonoidAlgebra.single a c).coeff.sum (fun a c => (c : ℚ) * (a : ℚ) ^ d) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp

/-- The moment of a power of the variable. -/
theorem moment_T (d : ℕ) (a : ℤ) : moment d (T a) = (a : ℚ) ^ d := by
  rw [LaurentPolynomial.T, moment_single]
  simp

/-- The three lowest moments of a product. -/
theorem moment_mul (f g : ℤ[T;T⁻¹]) :
    moment 0 (f * g) = moment 0 f * moment 0 g ∧
      moment 1 (f * g) = moment 1 f * moment 0 g + moment 0 f * moment 1 g ∧
      moment 2 (f * g) =
        moment 2 f * moment 0 g + 2 * (moment 1 f * moment 1 g) + moment 0 f * moment 2 g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [add_mul, map_add, hx.1, hy.1, hx.2.1, hy.2.1, hx.2.2, hy.2.2]
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | ring
  | single a x =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv =>
      simp only [mul_add, map_add, hu.1, hv.1, hu.2.1, hv.2.1, hu.2.2, hv.2.2]
      refine ⟨?_, ?_, ?_⟩ <;> first | trivial | ring
    | single b y =>
      simp only [AddMonoidAlgebra.single_mul_single, moment_single]
      push_cast
      refine ⟨?_, ?_, ?_⟩ <;> first | trivial | ring

/-- `Γ` read from the moments. -/
theorem gamma_eq_moment (f : ℤ[T;T⁻¹]) :
    gamma f = moment 2 f / moment 0 f - (moment 1 f / moment 0 f) ^ 2 := by
  change _ = (f.coeff.sum fun a c => (c : ℚ) * (a : ℚ) ^ 2) /
      (f.coeff.sum fun a c => (c : ℚ) * (a : ℚ) ^ 0) -
    ((f.coeff.sum fun a c => (c : ℚ) * (a : ℚ) ^ 1) /
      (f.coeff.sum fun a c => (c : ℚ) * (a : ℚ) ^ 0)) ^ 2
  simp [gamma]

/-- `Γ` adds under products. -/
theorem gamma_mul {f g : ℤ[T;T⁻¹]} (hf : moment 0 f ≠ 0) (hg : moment 0 g ≠ 0) :
    gamma (f * g) = gamma f + gamma g := by
  obtain ⟨h0, h1, h2⟩ := moment_mul f g
  rw [gamma_eq_moment, gamma_eq_moment f, gamma_eq_moment g, h0, h1, h2]
  field_simp
  ring

/-- The moments of `1 + t + ⋯ + t^(n-1)`. -/
theorem moment_geom (n : ℕ) :
    moment 0 (∑ i ∈ Finset.range n, T (i : ℤ)) = n ∧
      moment 1 (∑ i ∈ Finset.range n, T (i : ℤ)) = n * ((n : ℚ) - 1) / 2 ∧
      moment 2 (∑ i ∈ Finset.range n, T (i : ℤ)) =
        n * ((n : ℚ) - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, map_add, ih.1, ih.2.1, ih.2.2, moment_T]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | ring

/-- `Γ` of `1 + t + ⋯ + t^(n-1)`, `n ≥ 1`. -/
theorem gamma_geom {n : ℕ} (hn : n ≠ 0) :
    gamma (∑ i ∈ Finset.range n, (T (i : ℤ) : ℤ[T;T⁻¹])) = ((n : ℚ) ^ 2 - 1) / 12 := by
  obtain ⟨h0, h1, h2⟩ := moment_geom n
  have : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [gamma_eq_moment, h0, h1, h2]
  field_simp
  ring

end Casson.IsWalkerInvariant

namespace Knot

open Casson.IsWalkerInvariant

/-- `(1 + t + ⋯ + t^(n-1)) (t - 1) = t^n - 1`. -/
private theorem geom_mul (n : ℕ) :
    (∑ i ∈ Finset.range n, (T (i : ℤ) : ℤ[T;T⁻¹])) * (T 1 - 1) = T (n : ℤ) - 1 := by
  simpa [T_pow] using geom_sum_mul (T 1 : ℤ[T;T⁻¹]) n

/-- `t^n - 1` and `t^|n| - 1` agree up to a unit. -/
private theorem associated_natAbs (n : ℤ) :
    Associated (T n - 1 : ℤ[T;T⁻¹]) (T (n.natAbs : ℤ) - 1) := by
  rcases Int.natAbs_eq n with h | h
  · rw [← h]
  · rw [congrArg (fun m : ℤ => (T m - 1 : ℤ[T;T⁻¹])) h]
    exact Alexander.associated_T_neg_sub_one _

/-- `Γ` of the torus knot `T(p, q)` is `(p² - 1) (q² - 1) / 12`. -/
theorem gamma_torusKnot {p q : ℤ} (h : Int.gcd p q = 1) (hp : p ≠ 0) (hq : q ≠ 0)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsAlexanderPolynomial ↥(torusKnot p q h).complement Δ) :
    gamma Δ = ((p : ℚ) ^ 2 - 1) * ((q : ℚ) ^ 2 - 1) / 12 := by
  set G : ℕ → ℤ[T;T⁻¹] := fun n => ∑ i ∈ Finset.range n, T (i : ℤ) with hG
  have h1 := (Alexander.isAlexanderPolynomial_torusKnot_complement_iff p q h hp hq Δ).1 hΔ
  have h2 : Associated (Δ * ((G p.natAbs * G q.natAbs) * ((T 1 - 1) * (T 1 - 1))))
      (G (p.natAbs * q.natAbs) * ((T 1 - 1) * (T 1 - 1))) := by
    have e1 : (G p.natAbs * G q.natAbs) * ((T 1 - 1) * (T 1 - 1)) =
        (T (p.natAbs : ℤ) - 1) * (T (q.natAbs : ℤ) - 1) := by
      rw [← geom_mul, ← geom_mul]
      ring
    rw [e1, ← mul_assoc (G _) (T 1 - 1), hG]
    simp only
    rw [geom_mul, ← Int.natAbs_mul]
    exact ((((associated_natAbs p).symm.mul_mul (associated_natAbs q).symm).mul_left Δ).trans
      h1).trans ((associated_natAbs (p * q)).mul_right _)
  have hT : ((T 1 - 1) * (T 1 - 1) : ℤ[T;T⁻¹]) ≠ 0 :=
    mul_ne_zero (Alexander.T_sub_one_ne_zero one_ne_zero) (Alexander.T_sub_one_ne_zero one_ne_zero)
  have h3 : Associated (Δ * (G p.natAbs * G q.natAbs)) (G (p.natAbs * q.natAbs)) := by
    rw [← mul_assoc] at h2
    exact h2.of_mul_right (Associated.refl _) hT
  have hne : ∀ {n : ℕ}, n ≠ 0 → moment 0 (G n) ≠ 0 := fun hn => by
    simp only [hG]
    rw [(moment_geom _).1]
    exact Nat.cast_ne_zero.2 hn
  have hp' : p.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hp
  have hq' : q.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hq
  have hΔ0 : moment 0 Δ ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := h3
    refine hne (mul_ne_zero hp' hq') ?_
    rw [← hu, (moment_mul _ _).1, (moment_mul _ _).1, h0]
    ring
  have h4 := gamma_congr h3
  have hGG : moment 0 (G p.natAbs * G q.natAbs) ≠ 0 := by
    rw [(moment_mul _ _).1]
    exact mul_ne_zero (hne hp') (hne hq')
  rw [gamma_mul hΔ0 hGG, gamma_mul (hne hp') (hne hq')] at h4
  simp only [hG] at h4
  rw [gamma_geom (mul_ne_zero hp' hq'), gamma_geom hp', gamma_geom hq'] at h4
  have hap : ((p.natAbs : ℚ)) ^ 2 = (p : ℚ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have haq : ((q.natAbs : ℚ)) ^ 2 = (q : ℚ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  push_cast at h4
  rw [mul_pow, hap, haq] at h4
  linear_combination -h4

/-- `Γ` of a non-trivial torus knot is not zero. -/
theorem gamma_torusKnot_ne_zero {p q : ℤ} (h : Int.gcd p q = 1) (hp : 2 ≤ |p|) (hq : 2 ≤ |q|)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsAlexanderPolynomial ↥(torusKnot p q h).complement Δ) :
    gamma Δ ≠ 0 := by
  have key : ∀ {n : ℤ}, 2 ≤ |n| → (0 : ℚ) < (n : ℚ) ^ 2 - 1 := fun {n} hn => by
    have h2 : (2 : ℚ) ≤ |(n : ℚ)| := by exact_mod_cast hn
    nlinarith [sq_abs (n : ℚ)]
  rw [gamma_torusKnot h (fun e => by simp [e] at hp) (fun e => by simp [e] at hq) hΔ]
  exact (div_pos (mul_pos (key hp) (key hq)) (by norm_num)).ne'

end Knot
