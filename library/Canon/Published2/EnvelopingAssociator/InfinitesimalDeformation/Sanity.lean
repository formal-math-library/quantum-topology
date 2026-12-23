import Canon.DrinfeldCategory.Associator.Sanity
import Canon.Lemmas.DrinfeldCategory.Constraint
import Canon.Lemmas.Links2.EnvelopingAssociator.InfinitesimalDeformation
import Canon.Lemmas.Links2.EnvelopingAssociator.ThirdPower
import Canon.Published2.EnvelopingAssociator.InfinitesimalDeformation

/-!
# Tests for `Published2.EnvelopingAssociator.IsInfinitesimalDeformation`

* Laws: the second hexagon relation, the reversal of the factors, the counits in all factors, and
  linear combinations.
* Links: the first difference of two associators with the same R-matrix is an infinitesimal
  deformation; over a commutative `ℚ`-algebra the infinitesimal deformations are the coefficients
  of `ℏ` of the associators with R-matrix `1`, and the coboundaries of the symmetric invariant
  elements of `U(g)^{⊗ 2}`.
* Example: `x² ⊗ x ⊗ x - x ⊗ x ⊗ x²` for the one-dimensional Lie algebra.
* Non-examples, each for one of the equations, and the commutator `[t₁₂, t₂₃]` of the Casimir
  tensor of `𝔤𝔩₂`.
-/

namespace Published2.EnvelopingAssociator.InfinitesimalDeformationSanity

open scoped TensorProduct

open UniversalEnvelopingAlgebra LieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

section Laws

variable {k : Type} [CommRing k] {g : Type} [LieRing g] [LieAlgebra k g]
  {ψ ψ' : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g}

/-- The linearised second hexagon relation `ψ²³¹ - ψ²¹³ + ψ = 0`. -/
theorem hexagon_right (h : IsInfinitesimalDeformation k g ψ) :
    legs k g (finRotate 3).toEmbedding ψ -
      legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding ψ + ψ = 0 :=
  (hexagon_iff_hexagon_right ψ).1 h.hexagon

/-- Reversing the order of the factors changes the sign: `ψ³²¹ = -ψ`. -/
theorem reverse (h : IsInfinitesimalDeformation k g ψ) :
    legs k g (Equiv.swap (0 : Fin 3) 2).toEmbedding ψ = -ψ :=
  reverse_of_hexagon h.hexagon

/-- The counit applied in any factor gives `0`; the definition asks this of the middle factor. -/
theorem counit_apply (h : IsInfinitesimalDeformation k g ψ) (i : Fin 3) :
    counitAt k g i ψ = 0 :=
  h.counitAt_eq_zero i

/-- Linear combinations of infinitesimal deformations are infinitesimal deformations. -/
theorem smul_add_of (c : k) (h : IsInfinitesimalDeformation k g ψ)
    (h' : IsInfinitesimalDeformation k g ψ') : IsInfinitesimalDeformation k g (c • ψ + ψ') where
  invariant := Subalgebra.add_mem _ (Subalgebra.smul_mem _ h.invariant c) h'.invariant
  counit := by rw [map_add, map_smul, h.counit, h'.counit, smul_zero, add_zero]
  pentagon := by
    simp only [map_add, map_smul]
    linear_combination (norm := module) c • h.pentagon + h'.pentagon
  hexagon := by
    simp only [map_add, map_smul]
    linear_combination (norm := module) c • h.hexagon + h'.hexagon

end Laws

section Links

variable {k : Type} [CommRing k] {g : Type} [LieRing g] [LieAlgebra k g]

/-- When two associators with the same R-matrix agree below degree `n`, the difference of their
coefficients of `ℏⁿ` is an infinitesimal deformation. -/
theorem coeff_sub {R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    {Φ Φ' : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ}
    (h : IsQuasitriangularPair k g R Φ) (h' : IsQuasitriangularPair k g R Φ') {n : ℕ}
    (hn : ∀ m < n, PowerSeries.coeff m
        (Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.coeff m
        (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))) :
    IsInfinitesimalDeformation k g
      (PowerSeries.coeff n
          (Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) -
        PowerSeries.coeff n
          (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))) :=
  h.isInfinitesimalDeformation_coeff_sub h' hn

/-- Over a commutative `ℚ`-algebra the infinitesimal deformations are the coboundaries
`1 ⊗ f - (Δ ⊗ id)(f) + (id ⊗ Δ)(f) - f ⊗ 1` of the symmetric invariant elements `f` of
`U(g)^{⊗ 2}` that both counits send to `0`. -/
theorem iff_exists_coboundary [Algebra ℚ k] (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    IsInfinitesimalDeformation k g ψ ↔
      ∃ f ∈ invariants k g 2, legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding f = f ∧
        (∀ i : Fin 2, counitAt k g i f = 0) ∧
        legs k g (Fin.succEmb 2) f - comulAt k g (0 : Fin 2) f + comulAt k g (1 : Fin 2) f -
          legs k g Fin.castSuccEmb f = ψ :=
  isInfinitesimalDeformation_iff_exists_coboundary ψ

/-- Over a commutative `ℚ`-algebra the infinitesimal deformations are the coefficients `ψ` of the
associators `1 + ℏ ψ + ⋯` with the R-matrix `1`. -/
theorem iff_exists_isQuasitriangularPair_one [Algebra ℚ k]
    (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    IsInfinitesimalDeformation k g ψ ↔
      ∃ Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ,
        IsQuasitriangularPair k g 1 Φ ∧
          PowerSeries.coeff 1
            (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = ψ := by
  constructor
  · intro h
    obtain ⟨f, hf, hs, hε, rfl⟩ := (isInfinitesimalDeformation_iff_exists_coboundary ψ).1 h
    exact exists_isQuasitriangularPair_one hf hs hε
  · rintro ⟨Φ, h, rfl⟩
    have h1 := (isQuasitriangularPair_one_one k g).isInfinitesimalDeformation_coeff_sub h
      (n := 1) fun m hm => by
        rw [Nat.lt_one_iff.1 hm, h.coeff_zero, (isQuasitriangularPair_one_one k g).coeff_zero]
    rwa [Units.val_one, PowerSeries.coeff_one, if_neg one_ne_zero, sub_zero] at h1

end Links

section Examples

/-- The one-dimensional Lie algebra `ℚ` is abelian. -/
private theorem isLieAbelian_rat : IsLieAbelian ℚ :=
  isMulCommutative_iff_isLieAbelian.1 inferInstance

/-- The elements of the tensor powers of the enveloping algebra of `ℚ` commute. -/
private theorem mul_comm_rat {n : ℕ} (a b : ⨂[ℚ] (_ : Fin n), UniversalEnvelopingAlgebra ℚ ℚ) :
    a * b = b * a :=
  have := isLieAbelian_rat
  (commute_of_isLieAbelian a b).eq

/-- The tensor powers of the enveloping algebra of `ℚ` have characters with given values on the
generators of the factors. -/
private theorem exists_character_rat {n : ℕ} (v : Fin n → ℚ) :
    ∃ χ : (⨂[ℚ] (_ : Fin n), UniversalEnvelopingAlgebra ℚ ℚ) →ₐ[ℚ] ℚ,
      ∀ i, χ (legι ℚ ℚ n i 1) = v i :=
  ⟨tensorChar n (fun i => v i • LinearMap.id) fun i x y => by
      simp [LieRing.of_associative_ring_bracket, mul_comm],
    fun i => by simp [tensorChar_legι]⟩

/-- For the one-dimensional Lie algebra `ℚ`, with generator `x`, the element
`x² ⊗ x ⊗ x - x ⊗ x ⊗ x²` is an infinitesimal deformation, and it is not `0`. -/
theorem rat_sq_tmul_sub :
    IsInfinitesimalDeformation ℚ ℚ
        (legι ℚ ℚ 3 0 1 ^ 2 * legι ℚ ℚ 3 1 1 * legι ℚ ℚ 3 2 1 -
          legι ℚ ℚ 3 0 1 * legι ℚ ℚ 3 1 1 * legι ℚ ℚ 3 2 1 ^ 2) ∧
      legι ℚ ℚ 3 0 1 ^ 2 * legι ℚ ℚ 3 1 1 * legι ℚ ℚ 3 2 1 -
        legι ℚ ℚ 3 0 1 * legι ℚ ℚ 3 1 1 * legι ℚ ℚ 3 2 1 ^ 2 ≠ 0 := by
  have h := sq_tmul_sub_relations ℚ ℚ 1 rfl
  refine ⟨⟨?_, h.1, h.2.1, h.2.2⟩, fun h => ?_⟩
  · rw [invariants, Subalgebra.mem_centralizer_iff]
    exact fun a _ => mul_comm_rat a _
  · obtain ⟨χ, hχ⟩ := exists_character_rat (n := 3) ![2, 1, 1]
    have h1 := congrArg χ h
    simp only [map_sub, map_mul, map_pow, hχ, map_zero, Matrix.cons_val] at h1
    norm_num at h1

end Examples

section NonExamples

/-- For the one-dimensional Lie algebra `ℚ`, with generator `x`, the element
`x ⊗ 1 ⊗ 1 - 1 ⊗ 1 ⊗ x` is not an infinitesimal deformation: the counit in the middle factor
sends it to `x ⊗ 1 - 1 ⊗ x`. -/
theorem not_rat_tmul_one_sub :
    ¬ IsInfinitesimalDeformation ℚ ℚ (legι ℚ ℚ 3 0 1 - legι ℚ ℚ 3 2 1) := fun h => by
  obtain ⟨χ, hχ⟩ := exists_character_rat (n := 2) ![2, 1]
  have h1 := congrArg χ h.counit
  simp only [map_sub, counitAt_one_legι_zero, counitAt_one_legι_two, hχ, map_zero] at h1
  norm_num at h1

/-- The element `x³ ⊗ x ⊗ x - x ⊗ x ⊗ x³` is not an infinitesimal deformation: it does not satisfy
the linearised pentagon relation. -/
theorem not_rat_cube_tmul_sub :
    ¬ IsInfinitesimalDeformation ℚ ℚ
      (legι ℚ ℚ 3 0 1 ^ 3 * legι ℚ ℚ 3 1 1 * legι ℚ ℚ 3 2 1 -
        legι ℚ ℚ 3 0 1 * legι ℚ ℚ 3 1 1 * legι ℚ ℚ 3 2 1 ^ 3) := fun h => by
  obtain ⟨χ, hχ⟩ := exists_character_rat (n := 4) ![1, 1, 1, 2]
  have h1 := congrArg χ h.pentagon
  simp only [map_sub, map_add, map_mul, map_pow, pentagon_terms_legι ℚ ℚ, hχ, map_zero,
    Matrix.cons_val] at h1
  norm_num at h1

/-- The element `x ⊗ x ⊗ x` is not an infinitesimal deformation: it does not satisfy the linearised
hexagon relation. -/
theorem not_rat_tmul_tmul :
    ¬ IsInfinitesimalDeformation ℚ ℚ (legι ℚ ℚ 3 0 1 * legι ℚ ℚ 3 1 1 * legι ℚ ℚ 3 2 1) :=
  fun h => by
  obtain ⟨χ, hχ⟩ := exists_character_rat (fun _ : Fin 3 => 1)
  have h1 := congrArg χ h.hexagon
  simp only [map_sub, map_add, map_mul, hexagon_terms_legι ℚ ℚ, hχ, map_zero] at h1
  norm_num at h1

/-- For `𝔤𝔩₂` over `ℚ` and the diagonal matrix `x = diag(1, -1)` the element
`x² ⊗ x ⊗ x - x ⊗ x ⊗ x²`, which satisfies the other equations, is not an infinitesimal deformation:
it is not invariant. -/
theorem not_gl_two_sq_tmul_sub :
    ¬ IsInfinitesimalDeformation ℚ (Matrix (Fin 2) (Fin 2) ℚ)
      (legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 (Matrix.diagonal ![1, -1]) ^ 2 *
          legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 1 (Matrix.diagonal ![1, -1]) *
          legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 2 (Matrix.diagonal ![1, -1]) -
        legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 (Matrix.diagonal ![1, -1]) *
          legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 1 (Matrix.diagonal ![1, -1]) *
          legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 2 (Matrix.diagonal ![1, -1]) ^ 2) := fun h => by
  have h1 := h.invariant
  rw [invariants, Subalgebra.mem_centralizer_iff] at h1
  have h2 := congrArg (tensorRep₃ (lift ℚ
      (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ)))
    (h1 _ ⟨Matrix.single 0 1 1, rfl⟩)
  have e : ∀ x : Matrix (Fin 2) (Fin 2) ℚ, lift ℚ
      (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ) (ι ℚ x) = x :=
    fun x => by rw [lift_ι_apply]; rfl
  simp only [diag, legSum_apply, Fin.sum_univ_three, map_add, map_sub, map_mul, pow_two,
    tensorRep₃_legι_zero, tensorRep₃_legι_one, tensorRep₃_legι_two, e, add_mul, mul_add, mul_sub,
    sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h2
  have h3 := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 0 1)
    (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 0 0)
      (Matrix.entryLinearMap ℚ ℚ 0 0))) h2
  simp at h3

/-- The commutator `[t₁₂, t₂₃]` of a symmetric invariant tensor `t` over a commutative `ℚ`-algebra
is an infinitesimal deformation only if it vanishes: the R-matrix of an associator determines the
multiple of `[t₁₂, t₂₃]` in it. -/
theorem commutator_eq_zero {k : Type} [CommRing k] [Algebra ℚ k] {g : Type} [LieRing g]
    [LieAlgebra k g] {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
    (h : IsInfinitesimalDeformation k g
      (legPair k g 3 0 1 t * legPair k g 3 1 2 t - legPair k g 3 1 2 t * legPair k g 3 0 1 t)) :
    legPair k g 3 0 1 t * legPair k g 3 1 2 t - legPair k g 3 1 2 t * legPair k g 3 0 1 t = 0 := by
  have r1 : Commute (legPair k g 3 1 2 t) (legPair k g 3 0 1 t + legPair k g 3 0 2 t) := by
    have h := KZSeries.commute_legPair_add k g ht.2 (i := (1 : Fin 3)) (j := 2) (l := 0)
      (by decide) (by decide) (by decide) t
    rwa [KZSeries.legPair_symm k g ht.1 1 0, KZSeries.legPair_symm k g ht.1 2 0] at h
  have r2 : Commute (legPair k g 3 0 1 t) (legPair k g 3 0 2 t + legPair k g 3 1 2 t) :=
    KZSeries.commute_legPair_add k g ht.2 (by decide) (by decide) (by decide) t
  have h1 := h.hexagon
  simp only [map_sub, map_mul, legs_apply_legPair] at h1
  change legPair k g 3 2 0 t * legPair k g 3 0 1 t - legPair k g 3 0 1 t * legPair k g 3 2 0 t -
    (legPair k g 3 0 2 t * legPair k g 3 2 1 t - legPair k g 3 2 1 t * legPair k g 3 0 2 t) + _ =
      0 at h1
  rw [KZSeries.legPair_symm k g ht.1 2 0, KZSeries.legPair_symm k g ht.1 2 1] at h1
  have e1 := r1.eq
  have e2 := r2.eq
  rw [mul_add, add_mul] at e1 e2
  have h3 : (3 : ℚ) • (legPair k g 3 0 1 t * legPair k g 3 1 2 t -
      legPair k g 3 1 2 t * legPair k g 3 0 1 t) = 0 := by
    linear_combination (norm := module) h1 - e1 + e2
  exact (smul_eq_zero.1 h3).resolve_left (by norm_num)

/-- For the Casimir tensor `t = ∑ E_{ij} ⊗ E_{ji}` of `𝔤𝔩₂` over `ℚ` the commutator `[t₁₂, t₂₃]` is
not an infinitesimal deformation. -/
theorem not_gl_two_commutator :
    ¬ IsInfinitesimalDeformation ℚ (Matrix (Fin 2) (Fin 2) ℚ)
      (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 1
            (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)) *
          legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 1 2
            (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)) -
        legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 1 2
            (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)) *
          legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 1
            (∑ i : Fin 2, ∑ j : Fin 2,
              Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))) := fun h =>
  legPair_mul_legPair_sub_ne_zero_gl_two
    (commutator_eq_zero (isSymmInvariantTensor_sum_single_tmul_single (Fin 2) ℚ) h)

end NonExamples

end Published2.EnvelopingAssociator.InfinitesimalDeformationSanity
