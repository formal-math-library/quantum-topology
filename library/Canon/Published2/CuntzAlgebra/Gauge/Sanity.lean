/-
Tests for the gauge actions on the Cuntz algebras.
-/
import Canon.Lemmas.Links2.CuntzAlgebra.Monomials
import Canon.Published2.CuntzAlgebra.Gauge
import Canon.Published2.CuntzAlgebra.Sanity

/-!
# Tests for the gauge actions on the Cuntz algebras

* The gauge action is a continuous one-parameter group of automorphisms.
* Link: the spectral subspace of degree `k` is the closure of the span of the monomials of degree
  `k`.
* Examples and non-examples: the generator `s i` has the degree `w i` and no other, and the products
  `s i * star (s j)` have degree zero when the two weights agree.
* Degrees add up in products, both in the spectral subspaces and for the monomials in a Cuntz
  family.
-/

namespace Published2.CuntzGaugeSanity

open CuntzAlgebra

universe u

variable {ι : Type u} [Fintype ι]

/-- Value. The automorphism at the time `t` multiplies the generator `s i` by `exp (i t w i)`. -/
theorem gaugeAction_gen_eq (w : ι → ℝ) (t : ℝ) (i : ι) :
    gaugeAction w t (gen i) = Complex.exp (t * w i * Complex.I) • (gen i : CuntzAlgebra ι) := by
  rw [gaugeAction_gen, Circle.coe_exp, Complex.ofReal_mul]

/-- Property. The gauge action is a one-parameter group. -/
theorem gaugeAction_group (w : ι → ℝ) : gaugeAction w 0 = StarAlgHom.id ℂ (CuntzAlgebra ι) ∧
    ∀ s t, gaugeAction w (s + t) = (gaugeAction w s).comp (gaugeAction w t) :=
  ⟨gaugeAction_zero w, gaugeAction_add w⟩

/-- Property. The gauge action is continuous in the time. -/
theorem continuous_apply (w : ι → ℝ) (x : CuntzAlgebra ι) :
    Continuous fun t => gaugeAction w t x :=
  continuous_gaugeAction_apply w x

/-- Link. The spectral subspace of degree `k` is the closure of the span of the monomials of degree
`k`. -/
theorem closure_eq (w : ι → ℝ) (k : ℝ) :
    (monomialSpan ℂ gen w k).topologicalClosure = spectralSubspace w k :=
  SetLike.coe_injective (closure_monomialSpan w k)

/-- Example and non-example. The generator `s i` has the degree `w i` and no other degree. -/
theorem gen_mem_iff (w : ι → ℝ) (k : ℝ) (i : ι) :
    (gen i : CuntzAlgebra ι) ∈ spectralSubspace w k ↔ k = w i := by
  refine ⟨fun h => by_contra fun hk => ?_, fun h => h ▸ gen_mem_spectralSubspace w i⟩
  have h1 := average_apply_of_mem k (Real.pi / (w i - k)) (gen_mem_spectralSubspace w i)
  rw [average_apply_self _ h, div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm hk))] at h1
  have h2 := congrArg norm h1
  rw [CuntzAlgebraSanity.norm_gen] at h2
  simp at h2

/-- Example. The product `s i * star (s j)` has the degree `w i - w j`. -/
theorem gen_mul_star_gen_mem (w : ι → ℤ) (i j : ι) :
    gen i * star (gen j) ∈ monomialSpan ℂ (gen : ι → CuntzAlgebra ι) w (w i - w j) := by
  simpa using monomial_mem (R := ℂ) (v := (gen : ι → CuntzAlgebra ι)) (w := w) [i] [j]

/-- Example. The adjoint of a member `v i` has the degree `-w i`. -/
theorem star_mem {R ι A G : Type*} [Semiring R] [Semiring A] [Module R A] [StarRing A]
    [AddCommGroup G] (v : ι → A) (w : ι → G) (i : ι) : star (v i) ∈ monomialSpan R v w (-w i) := by
  simpa using monomial_mem (R := R) (v := v) (w := w) [] [i]

/-- Property. The products of homogeneous elements are homogeneous, and the degrees add up. -/
theorem mul_mem {w : ι → ℝ} {k l : ℝ} {x y : CuntzAlgebra ι} (hx : x ∈ spectralSubspace w k)
    (hy : y ∈ spectralSubspace w l) : x * y ∈ spectralSubspace w (k + l) :=
  mul_mem_spectralSubspace hx hy

/-- Property. The degrees of the monomials in a Cuntz family add up. -/
theorem monomial_mul_mem {R A G : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [StarRing A]
    [AddCommGroup G] {v : ι → A} (hv : IsCuntzFamily v) {w : ι → G} {k l : G} {x y : A}
    (hx : x ∈ monomialSpan R v w k) (hy : y ∈ monomialSpan R v w l) :
    x * y ∈ monomialSpan R v w (k + l) :=
  mul_mem_monomialSpan_add hv hx hy

end Published2.CuntzGaugeSanity
