/-
Twisted Alexander polynomials of the products of the circle with spheres.
-/
import Canon.TwistedAlexander.Basic
import Canon.TwistedAlexander.Basic.Witnesses.Group
import Canon.Lemmas.TwistedAlexander.CircleProduct
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Lemmas.RingTheory.ModuleOrderTransport
import Canon.Lemmas.TwistedAlexander.InvertClass

/-!
# Twisted Alexander polynomials of `S¹ × S^m`

Let `m ≥ 2`.  The space `S¹ × S^m` has infinite cyclic fundamental group and universal cover
`ℝ × S^m`.  Let `z` generate the fundamental group and let `φ` be a homomorphism to the integers
with `d = φ(z) ≠ 0`.  For the trivial representation on `R`:

* the twisted Alexander module of degree `m` is `R[t^{±1}] / (t^d - 1)`, so `t^d - 1` is a
  twisted Alexander polynomial of degree `m`
  (`TwistedAlexanderB.isModuleOrder_circle_prod_sphere`), and over a domain the
  twisted Alexander polynomials of degree `m` are its unit multiples;
* in the degrees other than `0` and `m` the twisted Alexander polynomials are the units
  (`TwistedAlexanderB.isModuleOrder_circle_prod_sphere_iff_isUnit`).

For `m = 2` this is the closed 3-manifold `S¹ × S²`, which fibres over the circle with fibre
`S²`: its twisted Alexander polynomial of degree one is `1` and that of degree two is `t^d - 1`.
The polynomial of degree one has breadth `0`, which is why `S¹ × S²` is excluded from the
degree formula for fibred classes.

The fundamental group of `S¹ × S^m` is the infinite cyclic group, whose homology vanishes in
the degrees at least two; the orders of the homology of the group in degree `m` are the units
(`TwistedAlexanderB.isGroupPolynomial_circle_prod_sphere_iff_isUnit`), and `t^d - 1` is not one
of them.  In degree `m` the twisted Alexander polynomial of the space is not that of its
fundamental group.
-/

namespace TwistedAlexanderB

open scoped LaurentPolynomial TensorProduct

open LaurentPolynomial

variable {R : Type} [CommRing R] {m : ℕ}
  {x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
  (φ : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀ →*
    Multiplicative ℤ)
  {z : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀}

/-- **The twisted Alexander module of `S¹ × S^m` in degree `m`.**  For `m ≥ 2`, a generator `z`
of the fundamental group, a homomorphism `φ` with `d = φ(z) ≠ 0` and the trivial representation
on `R`, the homology of degree `m` with coefficients in `R[t^{±1}]`, on which `g` acts as
`t^{φ(g)}`, is `R[t^{±1}] / (t^d - 1)`. -/
theorem nonempty_module_circle_prod_sphere_linearEquiv (hm : 2 ≤ m)
    (hz : ∀ g, g ∈ Subgroup.zpowers z) (hd : φ z ≠ 1) :
    Nonempty (TwistedAlexanderB.module φ (Representation.trivial R _ R) m ≃ₗ[R[T;T⁻¹]]
      R[T;T⁻¹] ⧸ Ideal.span {(T (φ z).toAdd - 1 : R[T;T⁻¹])}) :=
  AlgebraicTopology.nonempty_twistedHomology_circle_prod_sphere_linearEquiv
    (Rep.of (coefficientRep φ (Representation.trivial R _ R))) φ
    (fun g a => coefficientRep_trivial_apply φ g a)
    (TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]) hz hd hm

/-- **The twisted Alexander polynomial of `S¹ × S^m` in degree `m`.**  For `m ≥ 2`, a generator
`z` of the fundamental group, a homomorphism `φ` with `d = φ(z) ≠ 0` and the trivial
representation on `R`, the polynomial `t^d - 1` is a twisted Alexander polynomial of degree `m`.
For `m = 2` this is the second twisted Alexander polynomial of the closed 3-manifold
`S¹ × S²`. -/
theorem isModuleOrder_circle_prod_sphere (hm : 2 ≤ m)
    (hz : ∀ g, g ∈ Subgroup.zpowers z) (hd : φ z ≠ 1) :
    IsModuleOrder φ (Representation.trivial R _ R) m (T (φ z).toAdd - 1) := by
  obtain ⟨e⟩ := nonempty_module_circle_prod_sphere_linearEquiv (R := R) φ hm hz hd
  exact Module.IsOrderB.map_linearEquiv e.symm (Module.isOrder_quotient_span_singleton _)

/-- Over a domain, the twisted Alexander polynomials of degree `m` of `S¹ × S^m`, `m ≥ 2`, for
the trivial representation are the unit multiples of `t^d - 1`, where `d ≠ 0` is the value of
`φ` on a generator of the fundamental group. -/
theorem isModuleOrder_circle_prod_sphere_iff [IsDomain R] (hm : 2 ≤ m)
    (hz : ∀ g, g ∈ Subgroup.zpowers z) (hd : φ z ≠ 1) (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ (Representation.trivial R _ R) m Δ ↔
      Associated Δ (T (φ z).toAdd - 1) :=
  ⟨fun h => Module.IsOrderB.associated h
      (isModuleOrder_circle_prod_sphere φ hm hz hd),
    fun h => Module.IsOrderB.of_associated
      (isModuleOrder_circle_prod_sphere φ hm hz hd) h.symm⟩

/-- **The other degrees.**  For `m ≥ 2`, a generator `z` of the fundamental group, a
homomorphism `φ` with `φ(z) ≠ 0` and the trivial representation on `R`, the twisted Alexander
polynomials of `S¹ × S^m` in the degrees other than `0` and `m` are the units.  For `m = 2`:
the first and the third twisted Alexander polynomial of `S¹ × S²` are `1`. -/
theorem isModuleOrder_circle_prod_sphere_iff_isUnit (hm : 2 ≤ m)
    (hz : ∀ g, g ∈ Subgroup.zpowers z) (hd : φ z ≠ 1) {j : ℕ} (hj : j ≠ 0) (hjm : j ≠ m)
    (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ (Representation.trivial R _ R) j Δ ↔ IsUnit Δ := by
  have : Subsingleton (TwistedAlexanderB.module φ (Representation.trivial R _ R) j) :=
    AlgebraicTopology.subsingleton_twistedHomology_circle_prod_sphere
      (Rep.of (coefficientRep φ (Representation.trivial R _ R))) φ
      (fun g a => coefficientRep_trivial_apply φ g a)
      (TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]) hz hd hm hj hjm
  exact Module.isOrder_iff_isUnit_of_subsingleton

/-- **The group of `S¹ × S^m`.**  The fundamental group of `S¹ × S^m`, `m ≥ 2`, is infinite
cyclic, so its homology with coefficients in `V[t^{±1}]` vanishes in the degrees at least two:
the orders of the homology of the group in a degree `i ≥ 2` are the units, for every `φ` and
every representation. -/
theorem isGroupPolynomial_circle_prod_sphere_iff_isUnit {V : Type} [AddCommGroup V] [Module R V]
    (hm : 2 ≤ m)
    (ρ : Representation R
      (FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀) V)
    (i : ℕ) (hi : 2 ≤ i) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ ↔ IsUnit Δ := by
  have := EuclideanSpace.simplyConnectedSpace_sphere hm
  obtain ⟨f⟩ := AlgebraicTopology.nonempty_fundamentalGroup_circle_prod_mulEquiv
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀
  have hφ : (φ.comp f.symm.toMonoidHom).comp f.toMonoidHom = φ :=
    MonoidHom.ext fun g => congrArg φ (f.symm_apply_apply g)
  have h := isGroupPolynomial_congr ρ f (LinearEquiv.refl R V)
    (φ.comp f.symm.toMonoidHom) (ρ.comp f.symm.toMonoidHom)
    (fun g v => by
      change ρ g v = ρ (f.symm (f g)) v
      rw [f.symm_apply_apply]) i Δ
  rw [hφ] at h
  exact h.trans (isGroupPolynomial_int_iff_isUnit_of_two_le _ _ i hi Δ)

/-- **Space and group differ in degree two.**  For the closed 3-manifold `S¹ × S²`, a generator
`z` of its fundamental group, a homomorphism `φ` with `d = φ(z) ≠ 0` and the trivial
representation on `ℤ`, the polynomial `t^d - 1` is a twisted Alexander polynomial of degree two
of the space, and it is not an order of the second homology of the fundamental group, with the
coefficients `ℤ[t^{±1}]` on which `g` acts as `t^{φ(g)}`. -/
theorem isModuleOrder_and_not_isGroupPolynomial_circle_prod_sphere_two
    {x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (φ : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀ →*
      Multiplicative ℤ)
    {z : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀}
    (hz : ∀ g, g ∈ Subgroup.zpowers z) (hd : φ z ≠ 1) :
    IsModuleOrder φ (Representation.trivial ℤ _ ℤ) 2 (T (φ z).toAdd - 1) ∧
      ¬ TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 2
        (T (φ z).toAdd - 1) := by
  refine ⟨isModuleOrder_circle_prod_sphere φ le_rfl hz hd, fun h => ?_⟩
  have hu : IsUnit (T (φ z).toAdd - 1 : ℤ[T;T⁻¹]) :=
    (isGroupPolynomial_circle_prod_sphere_iff_isUnit φ le_rfl _ 2 le_rfl _).1 h
  have h0 : IsUnit (evalOne (T (φ z).toAdd - 1)) := hu.map evalOne
  rw [map_sub, evalOne_T, map_one, sub_self] at h0
  exact not_isUnit_zero h0

/-- The constant `1` is not a twisted Alexander polynomial of degree two of `S¹ × S²` for the
trivial representation on `ℤ` and a non-zero class `φ`. -/
theorem not_isModuleOrder_circle_prod_sphere_two_one
    {x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (φ : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀ →*
      Multiplicative ℤ)
    {z : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀}
    (hz : ∀ g, g ∈ Subgroup.zpowers z) (hd : φ z ≠ 1) :
    ¬ IsModuleOrder φ (Representation.trivial ℤ _ ℤ) 2 1 := by
  rw [isModuleOrder_circle_prod_sphere_iff φ le_rfl hz hd]
  intro h
  have hu : IsUnit (T (φ z).toAdd - 1 : ℤ[T;T⁻¹]) := h.isUnit_iff.1 isUnit_one
  have h0 : IsUnit (evalOne (T (φ z).toAdd - 1)) := hu.map evalOne
  rw [map_sub, evalOne_T, map_one, sub_self] at h0
  exact not_isUnit_zero h0

/-- **A fibred class of `S¹ × S²`.**  The closed 3-manifold `S¹ × S²` has a surjective
homomorphism `φ` of its fundamental group to the integers for which, with the trivial
representation on `ℤ`, `t - 1` is a twisted Alexander polynomial of degree two and `1` is one
of degree one and one of degree three. -/
theorem exists_isModuleOrder_circle_prod_sphere_two
    (x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ φ : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀ →*
        Multiplicative ℤ,
      Function.Surjective φ ∧
      IsModuleOrder φ (Representation.trivial ℤ _ ℤ) 2 (T 1 - 1) ∧
      IsModuleOrder φ (Representation.trivial ℤ _ ℤ) 1 1 ∧
      IsModuleOrder φ (Representation.trivial ℤ _ ℤ) 3 1 := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  obtain ⟨z, φ, hz, hφ⟩ :=
    AlgebraicTopology.exists_generator_and_hom_fundamentalGroup_circle_prod
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀
  have hd : φ z ≠ 1 := by
    rw [hφ]
    intro h
    have h1 := congrArg Multiplicative.toAdd h
    simp at h1
  have h2 := isModuleOrder_circle_prod_sphere (R := ℤ) φ le_rfl hz hd
  rw [hφ, toAdd_ofAdd] at h2
  refine ⟨φ, fun n => ⟨z ^ Multiplicative.toAdd n, ?_⟩, h2,
    (isModuleOrder_circle_prod_sphere_iff_isUnit φ le_rfl hz hd one_ne_zero
      (by decide) 1).2 isUnit_one,
    (isModuleOrder_circle_prod_sphere_iff_isUnit φ le_rfl hz hd (by decide)
      (by decide) 1).2 isUnit_one⟩
  rw [map_zpow, hφ, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rfl

end TwistedAlexanderB
