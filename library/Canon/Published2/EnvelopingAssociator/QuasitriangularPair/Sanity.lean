import Canon.DrinfeldCategory.Associator.Sanity
import Canon.Lemmas.Links2.EnvelopingAssociator.QuasitriangularPair
import Canon.Lie.HexagonRelations.Sanity
import Canon.Published2.EnvelopingAssociator.QuasitriangularPair

/-!
# Tests for `Published2.EnvelopingAssociator.IsQuasitriangularPair`

* The laws of a quasitriangular quasi-Hopf algebra that invariance stands for, and the counits of
  `R` and `Φ`.
* Links: for `R = exp(ℏ t / 2)` with the relations `LieAlgebra.HexagonRelations` and with the
  Drinfeld associators of `(g, t)`.
* Examples: every symmetric invariant tensor has a pair `(exp(ℏ t / 2), Φ)`; every tensor of an
  abelian Lie algebra has the pair `(exp(ℏ t / 2), 1)`; a pair `(1, Φ)` with `Φ` different from
  `1`; the twist of a pair.
* Non-examples: `R = 0`; `Φ = 1` for the Casimir tensor of `𝔤𝔩₂`; and a series `R` that satisfies
  the hexagon relations with `Φ = 1` but is not invariant.
-/

namespace Published2.EnvelopingAssociator.QuasitriangularPairSanity

open scoped TensorProduct

open UniversalEnvelopingAlgebra LieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

section Laws

variable {k : Type} [CommRing k] {g : Type} [LieRing g] [LieAlgebra k g]
  {R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
  {Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ}

/-- A series with invariant coefficients commutes with the iterated coproduct of every element of
`U(g)`. -/
private theorem commute_C_of_invariant {n : ℕ}
    {P : PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)}
    (hP : ∀ m, PowerSeries.coeff m P ∈ invariants k g n) (a : UniversalEnvelopingAlgebra k g) :
    Commute (PowerSeries.C (lift k (diag k g n) a)) P := by
  refine PowerSeries.commute_C_iff_forall_coeff.mpr fun m => ?_
  have h := hP m
  rw [invariants, Subalgebra.mem_centralizer_iff] at h
  have h1 := lift_mem_of_forall_mem (diag k g n)
    (Subalgebra.centralizer k {PowerSeries.coeff m P}) (fun x => by
      rw [Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact (h _ ⟨x, rfl⟩).symm) a
  rw [Subalgebra.mem_centralizer_iff] at h1
  exact (h1 _ rfl).symm

/-- The coproduct of an element of `g` in `U(g)`. -/
private theorem comul_ι (x : g) : comul k g (ι k x) = legι k g 2 0 x + legι k g 2 1 x := by
  rw [comul, lift_ι_apply, legSum_apply, Fin.sum_univ_two]

/-- The coproduct of an element of `U(g)` is symmetric. -/
private theorem legs_swap_comul (a : UniversalEnvelopingAlgebra k g) :
    legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding (comul k g a) = comul k g a := by
  have h : (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).comp (comul k g) = comul k g := by
    refine hom_ext k (LieHom.ext fun x => ?_)
    change legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding (comul k g (ι k x)) = comul k g (ι k x)
    rw [comul_ι, map_add, legs_apply_legι, legs_apply_legι]
    exact add_comm _ _
  exact congrArg (fun φ => φ a) h

/-- The R-matrix intertwines the coproduct and its opposite: `R Δ(a) = Δᵒᵖ(a) R`. -/
theorem mul_comul (h : IsQuasitriangularPair k g R Φ) (a : UniversalEnvelopingAlgebra k g) :
    R * PowerSeries.C (comul k g a) =
      PowerSeries.C (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding (comul k g a)) * R := by
  rw [legs_swap_comul]
  exact (commute_C_of_invariant h.invariant_rMatrix a).eq.symm

/-- The coproduct is coassociative up to the associator:
`(id ⊗ Δ)(Δ(a)) Φ = Φ (Δ ⊗ id)(Δ(a))`. -/
theorem comul_comul_mul (h : IsQuasitriangularPair k g R Φ) (a : UniversalEnvelopingAlgebra k g) :
    PowerSeries.C (comulAt k g (1 : Fin 2) (comul k g a)) * Φ =
      Φ * PowerSeries.C (comulAt k g (0 : Fin 2) (comul k g a)) := by
  have h1 : (comulAt k g (1 : Fin 2)).comp (comul k g) = lift k (diag k g 3) := by
    refine hom_ext k (LieHom.ext fun x => ?_)
    change comulAt k g (1 : Fin 2) (comul k g (ι k x)) = lift k (diag k g 3) (ι k x)
    rw [comul_ι, map_add, comulAt_one_legι_zero, comulAt_one_legι_one, lift_ι_apply, diag,
      legSum_apply, Fin.sum_univ_three, add_assoc]
  have h0 : (comulAt k g (0 : Fin 2)).comp (comul k g) = lift k (diag k g 3) := by
    refine hom_ext k (LieHom.ext fun x => ?_)
    change comulAt k g (0 : Fin 2) (comul k g (ι k x)) = lift k (diag k g 3) (ι k x)
    rw [comul_ι, map_add, comulAt_zero_legι_zero, comulAt_zero_legι_one, lift_ι_apply, diag,
      legSum_apply, Fin.sum_univ_three]
  rw [← AlgHom.comp_apply, h1, ← AlgHom.comp_apply, h0]
  exact (commute_C_of_invariant h.invariant a).eq

/-- The counit applied in any factor sends `Φ` to `1`; the definition asks this of the middle
factor. -/
theorem counit_associator (h : IsQuasitriangularPair k g R Φ) (i : Fin 3) :
    PowerSeries.map (counitAt k g i).toRingHom
      (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 1 :=
  h.map_counitAt_eq_one i

/-- The counit applied in either factor sends `R` to `1`. -/
theorem counit_rMatrix (h : IsQuasitriangularPair k g R Φ) (i : Fin 2) :
    PowerSeries.map (counitAt k g i).toRingHom R = 1 :=
  h.map_counitAt_rMatrix i

end Laws

section Links

variable {k : Type} [CommRing k] [Algebra ℚ k] {g : Type} [LieRing g] [LieAlgebra k g]

/-- For `R = exp(ℏ t / 2)` the hexagon relations of a pair are `LieAlgebra.HexagonRelations`. -/
theorem hexagonRelations_of_isQuasitriangularPair {t : g ⊗[k] g}
    {Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ}
    (h : IsQuasitriangularPair k g (expHalf k g t) Φ) : HexagonRelations k g t Φ :=
  ⟨h.hexagon_left, h.hexagon_right⟩

/-- The sources' case: over a field of characteristic zero, a series is a Drinfeld associator of
`(g, t)`, for a symmetric invariant tensor `t`, exactly when it forms a pair with
`R = exp(ℏ t / 2)` and starts with `1 + (ℏ² / 24) [t₁₂, t₂₃]`. -/
theorem isDrinfeldAssociator_iff {K : Type} [Field K] [CharZero K] {g : Type} [LieRing g]
    [LieAlgebra K g] {t : g ⊗[K] g} (ht : IsSymmInvariantTensor K t)
    (Φ : (PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K g))ˣ) :
    IsDrinfeldAssociator K g t Φ ↔
      IsQuasitriangularPair K g (expHalf K g t) Φ ∧
        PowerSeries.coeff 1
          (Φ : PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K g)) = 0 ∧
        PowerSeries.coeff 2
            (Φ : PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K g)) =
          algebraMap ℚ K (1 / 24) • (legPair K g 3 0 1 t * legPair K g 3 1 2 t -
            legPair K g 3 1 2 t * legPair K g 3 0 1 t) := by
  rw [isQuasitriangularPair_expHalf_iff ht]
  exact ⟨fun h => ⟨h.isAlgAssociator ht, h.coeff_one, h.coeff_two⟩,
    fun h => h.1.isDrinfeldAssociator ht h.2.1 h.2.2⟩

end Links

section Examples

variable {k : Type} [CommRing k] {g : Type} [LieRing g] [LieAlgebra k g]

/-- The undeformed structure: `R = 1` and `Φ = 1`. -/
theorem one_one : IsQuasitriangularPair k g 1 1 :=
  isQuasitriangularPair_one_one k g

/-- Over a commutative `ℚ`-algebra, every symmetric invariant tensor `t` has an associator `Φ`
that forms a pair with `exp(ℏ t / 2)` and starts with `1 + (ℏ² / 24) [t₁₂, t₂₃]`. -/
theorem exists_of_isSymmInvariantTensor [Algebra ℚ k] {t : g ⊗[k] g}
    (ht : IsSymmInvariantTensor k t) :
    ∃ Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ,
      IsQuasitriangularPair k g (expHalf k g t) Φ ∧
        PowerSeries.coeff 2
            (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) =
          algebraMap ℚ k (1 / 24) • (legPair k g 3 0 1 t * legPair k g 3 1 2 t -
            legPair k g 3 1 2 t * legPair k g 3 0 1 t) := by
  have h := isAlgAssociator_ratAssociator k g ht
  have hu : IsUnit (ratAssociator k g t) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      h.coeff_zero]
    exact isUnit_one
  exact ⟨hu.unit, (isQuasitriangularPair_expHalf_iff ht hu.unit).2 h,
    coeff_two_ratAssociator k g t⟩

/-- For an abelian Lie algebra and any tensor `t`, symmetric or not, `exp(ℏ t / 2)` forms a pair
with the trivial associator `1`. -/
theorem expHalf_one_of_isLieAbelian [Algebra ℚ k] [IsLieAbelian g] (t : g ⊗[k] g) :
    IsQuasitriangularPair k g (expHalf k g t) 1 := by
  have h := hexagonRelations_one_of_isLieAbelian t
  have h1 := isQuasitriangularPair_one_one k g
  exact
    { coeff_zero_rMatrix := coeff_zero_expHalf k g t
      invariant_rMatrix := fun n => by
        rw [invariants, Subalgebra.mem_centralizer_iff]
        exact fun a _ => (commute_of_isLieAbelian a _).eq
      coeff_zero := h1.coeff_zero
      invariant := h1.invariant
      counit := h1.counit
      pentagon := h1.pentagon
      hexagon_left := h.comul_left
      hexagon_right := h.comul_right }

/-- The one-dimensional Lie algebra `ℚ` with `R = exp(ℏ x ⊗ x / 2)` and `Φ = 1`. -/
theorem rat_expHalf_one :
    IsQuasitriangularPair ℚ ℚ (expHalf ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) 1 :=
  have : IsLieAbelian ℚ := isMulCommutative_iff_isLieAbelian.1 inferInstance
  expHalf_one_of_isLieAbelian _

/-- The counit applied in a factor kills an element of `g` placed in this factor. -/
private theorem counitAt_legι {n : ℕ} (i : Fin (n + 1)) (x : g) :
    counitAt k g i (legι k g (n + 1) i x) = 0 := by
  rw [counitAt, tensorPowerMap_apply_legι]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.mem_filter, Option.some_inj] at ha
  exact absurd ha.2 (Fin.succAbove_ne i a)

/-- For the one-dimensional Lie algebra `ℚ` and `R = 1` there is an associator different from `1`:
it starts with `1 + 2 ℏ (t₁₂ t₁₃ - t₁₃ t₂₃)`, for `t = x ⊗ x`. -/
theorem exists_rat_one :
    ∃ Φ : (PowerSeries (⨂[ℚ] (_ : Fin 3), UniversalEnvelopingAlgebra ℚ ℚ))ˣ,
      IsQuasitriangularPair ℚ ℚ 1 Φ ∧
        PowerSeries.coeff 1 (Φ : PowerSeries (⨂[ℚ] (_ : Fin 3), UniversalEnvelopingAlgebra ℚ ℚ)) =
          2 * (legPair ℚ ℚ 3 0 1 ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) *
              legPair ℚ ℚ 3 0 2 ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) -
            legPair ℚ ℚ 3 0 2 ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) *
              legPair ℚ ℚ 3 1 2 ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) := by
  have : IsLieAbelian ℚ := isMulCommutative_iff_isLieAbelian.1 inferInstance
  obtain ⟨Φ, h, h1⟩ := exists_isQuasitriangularPair_one (k := ℚ) (g := ℚ)
    (f := legPair ℚ ℚ 2 0 1 ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ^ 2)
    (by
      rw [invariants, Subalgebra.mem_centralizer_iff]
      exact fun a _ => (commute_of_isLieAbelian a _).eq)
    (by
      rw [map_pow, legPair_tmul, map_mul, legs_apply_legι, legs_apply_legι]
      exact congrArg (· ^ 2) (commute_of_isLieAbelian _ _).eq)
    (Fin.forall_fin_two.2 ⟨by
      rw [map_pow, legPair_tmul, map_mul, counitAt_legι, zero_mul, zero_pow two_ne_zero], by
      rw [map_pow, legPair_tmul, map_mul, counitAt_legι (1 : Fin 2), mul_zero,
        zero_pow two_ne_zero]⟩)
  refine ⟨Φ, h, h1.trans ?_⟩
  rw [map_pow, map_pow, map_pow, map_pow, comulAt_zero_apply_legPair, comulAt_one_apply_legPair,
    legs_apply_legPair, legs_apply_legPair]
  change legPair ℚ ℚ 3 1 2 _ ^ 2 - _ + _ - legPair ℚ ℚ 3 0 1 _ ^ 2 = _
  have c1 := (commute_of_isLieAbelian (legPair ℚ ℚ 3 1 2 ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)))
    (legPair ℚ ℚ 3 0 2 ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)))).eq
  have c2 := (commute_of_isLieAbelian (legPair ℚ ℚ 3 0 2 ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)))
    (legPair ℚ ℚ 3 0 1 ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)))).eq
  simp only [pow_two, add_mul, mul_add, c1, c2, two_mul]
  abel

end Examples

section Twist

variable {k : Type} [CommRing k] {g : Type} [LieRing g] [LieAlgebra k g]

/-- Twisting by an invertible invariant series `G` with constant term `1` that the counits send to
`1` gives a pair with the R-matrix `G₂₁ · R · G⁻¹` and the associator
`G₂₃ · (id ⊗ Δ)(G) · Φ · (Δ ⊗ id)(G)⁻¹ · G₁₂⁻¹`. -/
theorem twist {R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    {Φ Φ' : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ}
    (h : IsQuasitriangularPair k g R Φ)
    (G : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hG : ∀ n, PowerSeries.coeff n
      (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    (hG0 : PowerSeries.coeff 0
      (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hGε : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hΦ' : (Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) =
      twistedAssociator k g G⁻¹ Φ) :
    IsQuasitriangularPair k g
      (PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * R *
        ((G⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) Φ' := by
  have hp : legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding =
      tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) :=
    legs_eq_pull k g _ _ (by decide)
  rw [hp]
  exact h.twist G hG hG0 hGε Φ' hΦ'

end Twist

section NonExamples

/-- The series `R = 0`, which is not invertible, is no R-matrix: the constant term of an R-matrix
is `1`. -/
theorem not_zero_one : ¬ IsQuasitriangularPair ℚ ℚ 0 1 := fun h => by
  have h0 := congrArg (tensorChar 2 (fun _ => (0 : ℚ →ₗ[ℚ] ℚ)) (fun _ _ _ => rfl))
    h.coeff_zero_rMatrix
  rw [map_zero, map_zero, map_one] at h0
  exact zero_ne_one h0

/-- For `𝔤𝔩₂` over `ℚ` with its Casimir tensor `∑ E_{ij} ⊗ E_{ji}` and `R = exp(ℏ t / 2)` the
trivial series `Φ = 1` is not an associator. -/
theorem not_gl_two_one :
    ¬ IsQuasitriangularPair ℚ (Matrix (Fin 2) (Fin 2) ℚ)
      (expHalf ℚ (Matrix (Fin 2) (Fin 2) ℚ)
        (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)))
      1 := fun h =>
  HexagonRelationsSanity.not_gl_two_one (hexagonRelations_of_isQuasitriangularPair h)

/-- For `𝔤𝔩₂` over `ℚ` and `t = E₀₀ ⊗ E₀₀`, which is not invariant, `R = exp(ℏ t / 2)` satisfies
the hexagon relations with `Φ = 1`, but it is no R-matrix: it does not intertwine the coproduct
and its opposite. -/
theorem not_single_tmul_single_one :
    HexagonRelations ℚ (Matrix (Fin 2) (Fin 2) ℚ)
        (Matrix.single 0 0 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single 0 0 (1 : ℚ)) 1 ∧
      ¬ IsQuasitriangularPair ℚ (Matrix (Fin 2) (Fin 2) ℚ)
        (expHalf ℚ (Matrix (Fin 2) (Fin 2) ℚ)
          (Matrix.single 0 0 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single 0 0 (1 : ℚ))) 1 := by
  constructor
  · have hl : ∀ i j : Fin 3, Commute
        (legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 i (Matrix.single 0 0 1))
        (legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 j (Matrix.single 0 0 1)) := fun i j => by
      rcases eq_or_ne i j with rfl | hij
      · exact Commute.refl _
      · exact legι_commute _ _ 3 hij _ _
    have hc : ∀ i j i' j' : Fin 3, Commute
        (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 i j
          (Matrix.single 0 0 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single 0 0 (1 : ℚ)))
        (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 i' j'
          (Matrix.single 0 0 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single 0 0 (1 : ℚ))) := fun i j i' j' => by
      rw [legPair_tmul, legPair_tmul]
      exact Commute.mul_left ((hl _ _).mul_right (hl _ _)) ((hl _ _).mul_right (hl _ _))
    rw [hexagonRelations_one_iff]
    constructor
    · rw [map_comulAt_zero_expHalf _ _ (hc _ _ _ _), map_legs_expHalf, map_legs_expHalf]
      rfl
    · rw [map_comulAt_one_expHalf _ _ (hc _ _ _ _), map_legs_expHalf, map_legs_expHalf]
      rfl
  · intro h
    have h1 := Subalgebra.smul_mem _ (h.invariant_rMatrix 1) (2 : ℚ)
    rw [expHalf, PowerSeries.coeff_mk, smul_smul] at h1
    norm_num at h1
    rw [legPair_tmul, invariants, Subalgebra.mem_centralizer_iff] at h1
    have e0 : ∀ x : Matrix (Fin 2) (Fin 2) ℚ, tensorRep₃ (lift ℚ
          (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ))
        (legs ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Fin.castSuccEmb (n := 2))
          (legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 x)) = x ⊗ₜ[ℚ] (1 ⊗ₜ[ℚ] 1) := fun x => by
      rw [legs_apply_legι]
      exact (tensorRep₃_legι_zero _ x).trans (by rw [lift_ι_apply]; rfl)
    have e1 : ∀ x : Matrix (Fin 2) (Fin 2) ℚ, tensorRep₃ (lift ℚ
          (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ))
        (legs ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Fin.castSuccEmb (n := 2))
          (legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 1 x)) = 1 ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] 1) := fun x => by
      rw [legs_apply_legι]
      exact (tensorRep₃_legι_one _ x).trans (by rw [lift_ι_apply]; rfl)
    have h2 := congrArg (fun z => tensorRep₃ (lift ℚ
        (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ))
      (legs ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Fin.castSuccEmb (n := 2)) z))
      (h1 _ ⟨Matrix.single 0 1 1, rfl⟩)
    simp only [diag, legSum_apply, Fin.sum_univ_two, map_add, map_mul, e0, e1, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h2
    have h3 := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 0 1)
      (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 0 0)
        (Matrix.entryLinearMap ℚ ℚ 0 0))) h2
    simp at h3

end NonExamples

end Published2.EnvelopingAssociator.QuasitriangularPairSanity
