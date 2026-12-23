import Canon.Lemmas.BraidRep.AbelianAnyon
import Canon.Lemmas.BraidRep.Anyon
import Canon.Lemmas.FusionMat.Fibonacci
import Canon.Lemmas.Links3.Anyon.Braiding
import Canon.Lemmas.Links3.Anyon.NonAbelian
import Canon.Lemmas.Links3.Anyon.Simulation
import Canon.Lemmas.Links3.Anyon.StateSpace
import Canon.Published3.Anyon.BraidingComputation

/-!
# Tests for quantum computation by braiding anyons

* An anyon is non-abelian exactly when two neighbouring exchanges act differently on some space of
  states.  In a semisimple category this happens exactly when the two exchanges of three copies of
  the anyon differ, and the notion agrees with `MonoidalCategory.IsNonAbelianAnyon`.  The Fibonacci
  anyon is non-abelian, for every braiding of its category.  An object whose braiding with itself is
  a scalar is not: the unit object and the semion are abelian.
* In a unitary braided fusion category the states of `n` anyons with a simple total charge `t` form
  a unitary representation of dimension `dim Hom(X^{⊗n}, t)`; it is unique up to unitary
  equivalence, and the braids preserve the form of the dagger.
* All unitary operators on `m` qubits simulate `m` qubits.  Every representation on a non-zero space
  simulates no qubit, which uses the phases.  Commuting operators do not simulate a qubit.  A space
  that simulates `m` qubits has dimension at least `2^m`, and a representation with dense image, up
  to phases, on a space of that dimension simulates `m` qubits.
* A computationally universal anyon is non-abelian, so the unit object is not universal, and it has
  spaces of states of arbitrarily large dimension.  An anyon whose braids are dense, up to phases,
  on spaces of states of arbitrarily large dimension is universal.
-/

namespace Published3.Anyon

open CategoryTheory hiding DaggerCategory tensorPow
open MonoidalCategory hiding tensorPow
open BraidRep TensorCat TensorCat.DaggerCategory Quantum

universe v u

section NonAbelian

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- An anyon is non-abelian exactly when two neighbouring exchanges act differently on the states of
some number of anyons with some simple total charge. -/
theorem isNonAbelian_iff (X : C) :
    IsNonAbelian X ↔ ∃ (n : ℕ) (t : C) (i j : Fin (n - 1)), Simple t ∧ (i : ℕ) + 1 = j ∧
      homTensorPowRep ℂ X t n (Braid.BraidGroup.σ i) ≠
        homTensorPowRep ℂ X t n (Braid.BraidGroup.σ j) := by
  constructor
  · rintro ⟨n, t, b, b', ht, h⟩
    by_contra h1
    push Not at h1
    exact h (commute_homTensorPowRep_of_forall_eq (fun i j hij => h1 n t i j ht hij) b b')
  · rintro ⟨n, t, i, j, ht, hij, h⟩
    exact ⟨n, t, _, _, ht, fun h1 => h (homTensorPowRep_σ_eq_of_commute hij h1)⟩

/-- In a semisimple category `X` is non-abelian exactly when the two exchanges of neighbours on
`X ⊗ X ⊗ X` differ. -/
theorem isNonAbelian_iff_exchange [IsSemisimple C] (X : C) :
    IsNonAbelian X ↔
      (β_ X X).hom ▷ X ≠ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv :=
  exists_not_commute_iff X

/-- In a semisimple category the notion is that of `MonoidalCategory.IsNonAbelianAnyon`, by the
action of the braids on the spaces `Hom(t, X^{⊗n})`. -/
theorem isNonAbelian_iff_isNonAbelianAnyon [IsSemisimple C] (X : C) [Simple X] :
    IsNonAbelian X ↔ IsNonAbelianAnyon X :=
  (exists_not_commute_iff X).trans (isNonAbelianAnyon_iff X).symm

open FSymbol.Fibonacci in
/-- The Fibonacci anyon `τ` is non-abelian, for every braiding of its fusion category. -/
theorem isNonAbelian_fibonacci (d : Datum ℂ) [BraidedCategory (Fib d)] :
    IsNonAbelian (Fib.obj d 1) :=
  ⟨3, Fib.obj d 1, _, _, (Fib.realization d).simple (Fib.realization_generates d) 1,
    not_commute_homTensorPowRep
    (Fib.realization d) d.a_mul_self_add d.b_mul_self (Fib.realization_fSymbol d)⟩

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- An object whose braiding with itself is a scalar is not non-abelian. -/
theorem not_isNonAbelian_of_braiding_eq_smul {X : C} {q : ℂ} (h : (β_ X X).hom = q • 𝟙 (X ⊗ X)) :
    ¬ IsNonAbelian X :=
  fun ⟨n, t, b, b', _, h1⟩ => h1 (commute_homTensorPowRep_of_braiding_eq_smul h t n b b')

/-- The vacuum is not non-abelian. -/
theorem not_isNonAbelian_tensorUnit : ¬ IsNonAbelian (𝟙_ C) :=
  not_isNonAbelian_of_braiding_eq_smul (q := 1) (by rw [one_smul, braiding_tensorUnit_self])

/-- The semion, a graded line whose braiding with itself is the scalar `i`, is not non-abelian. -/
theorem not_isNonAbelian_semion : ¬ IsNonAbelian (GradedLines.Lines.of
    (GradedLines.intBichar (Units.mk0 Complex.I Complex.I_ne_zero)) 1) :=
  not_isNonAbelian_of_braiding_eq_smul (GradedLines.Lines.braiding_self_hom _)

end NonAbelian

section StateSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [DaggerCategory C]

/-- In a unitary braided fusion category the states of `n` anyons `X` with a simple total charge `t`
form a unitary representation of dimension `dim Hom(X^{⊗n}, t)`. -/
theorem exists_isStateSpace [IsFusion ℂ C] [IsUnitaryBraidedFusion C] (X t : C) [Simple t] (n : ℕ) :
    ∃ ρ : Braid.BraidGroup n →*
        (EuclideanSpace ℂ (Fin (Module.finrank ℂ (tensorPow X n ⟶ t))) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ (Fin (Module.finrank ℂ (tensorPow X n ⟶ t)))),
      IsStateSpace X t n ρ :=
  exists_stateSpace X t n

variable {X t : C} {n : ℕ} {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {ρ : Braid.BraidGroup n →* (H ≃ₗᵢ[ℂ] H)}
  {ρ' : Braid.BraidGroup n →* (H' ≃ₗᵢ[ℂ] H')}

/-- The unitary representation on the states of anyons is unique up to unitary equivalence. -/
theorem exists_unitary_of_isStateSpace (h : IsStateSpace X t n ρ) (h' : IsStateSpace X t n ρ') :
    ∃ U : H ≃ₗᵢ[ℂ] H', ∀ b x, U (ρ b x) = ρ' b (U x) := by
  obtain ⟨c, L, -, hL, hρ⟩ := h
  obtain ⟨c', L', hc', hL', hρ'⟩ := h'
  exact exists_unitary_equiv hc' hL hL' hρ hρ'

/-- The braids preserve the form of the dagger on the morphisms `X^{⊗n} ⟶ t`. -/
theorem dagger_comp_of_isStateSpace (h : IsStateSpace X t n ρ) (b : Braid.BraidGroup n)
    (f g : tensorPow X n ⟶ t) :
    dagger (homTensorPowRep ℂ X t n b f) ≫ homTensorPowRep ℂ X t n b g = dagger f ≫ g := by
  obtain ⟨c, L, -, hL, hρ⟩ := h
  obtain ⟨x, rfl⟩ := L.surjective f
  obtain ⟨y, rfl⟩ := L.surjective g
  rw [← hρ, ← hρ, hL, hL, LinearIsometryEquiv.inner_map_map]

/-- The dimension of the space of states is that of `Hom(X^{⊗n}, t)`. -/
theorem finrank_of_isStateSpace (h : IsStateSpace X t n ρ) :
    Module.finrank ℂ H = Module.finrank ℂ (tensorPow X n ⟶ t) :=
  h.elim fun _ h => h.elim fun L _ => L.finrank_eq

end StateSpace

section Simulates

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The group of all unitary operators on `m` qubits simulates `m` qubits. -/
theorem simulates_id (m : ℕ) :
    Simulates (MonoidHom.id (QubitSpace (Fin m) ≃ₗᵢ[ℂ] QubitSpace (Fin m))) m :=
  ⟨LinearIsometry.id, fun U ε hε => ⟨U, 1, norm_one, fun x => by
    change ‖U x - (1 : ℂ) • U x‖ ≤ _
    rw [one_smul, sub_self, norm_zero]
    positivity⟩⟩

/-- Every representation on a non-zero space simulates no qubit at all: a unitary operator of the
line of no qubits is a phase. -/
theorem simulates_zero [Nontrivial H] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) : Simulates ρ 0 :=
  exists_approx_zero ρ

/-- A space that simulates `m` qubits has dimension at least `2^m`. -/
theorem two_pow_le_finrank_of_simulates [FiniteDimensional ℂ H] {ρ : G →* (H ≃ₗᵢ[ℂ] H)} {m : ℕ}
    (h : Simulates ρ m) : 2 ^ m ≤ Module.finrank ℂ H := by
  obtain ⟨V, -⟩ := h
  have h1 := LinearMap.finrank_le_finrank_of_injective (f := V.toLinearMap) V.injective
  rwa [finrank_euclideanSpace, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1

/-- A representation on a space of dimension at least `2^m` whose operators are dense in the unitary
group, up to phases, simulates `m` qubits. -/
theorem simulates_of_dense [FiniteDimensional ℂ H] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) {m : ℕ}
    (hm : 2 ^ m ≤ Module.finrank ℂ H)
    (h : ∀ W : H ≃ₗᵢ[ℂ] H, ∀ ε > (0 : ℝ), ∃ (g : G) (z : ℂ), ‖z‖ = 1 ∧
      ∀ x, ‖ρ g x - z • W x‖ ≤ ε * ‖x‖) : Simulates ρ m := by
  obtain ⟨V⟩ := exists_linearIsometry (E := QubitSpace (Fin m)) (H := H)
    (by rwa [finrank_euclideanSpace, Fintype.card_fun, ZMod.card, Fintype.card_fin])
  refine ⟨V, fun U ε hε => ?_⟩
  obtain ⟨W, hW⟩ := exists_extend V U
  obtain ⟨g, z, hz, hg⟩ := h W ε hε
  exact ⟨g, z, hz, fun x => by rw [← hW, ← V.norm_map x]; exact hg (V x)⟩

/-- Commuting operators do not simulate a qubit. -/
theorem not_simulates_of_commute (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (hρ : ∀ g g', Commute (ρ g) (ρ g')) {m : ℕ}
    (hm : m ≠ 0) : ¬ Simulates ρ m :=
  fun ⟨V, hV⟩ => not_forall_approx_of_commute ρ hρ hm V hV

end Simulates

section Universal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [DaggerCategory C]

/-- A computationally universal anyon is non-abelian. -/
theorem isNonAbelian_of_isComputationallyUniversal {X : C} (h : IsComputationallyUniversal X) :
    IsNonAbelian X := by
  obtain ⟨n, t, d, ρ, ht, ⟨c, L, -, -, hρ⟩, hs⟩ := h 1
  by_contra h1
  refine not_simulates_of_commute ρ (fun b b' => ?_) one_ne_zero hs
  have h2 : Commute (homTensorPowRep ℂ X t n b) (homTensorPowRep ℂ X t n b') := by
    by_contra h2
    exact h1 ⟨n, t, b, b', ht, h2⟩
  refine LinearIsometryEquiv.ext fun x => L.injective ?_
  change L (ρ b (ρ b' x)) = L (ρ b' (ρ b x))
  rw [hρ, hρ, hρ, hρ]
  exact LinearMap.congr_fun h2.eq (L x)

/-- The spaces of states of a computationally universal anyon, with simple total charges, have
unbounded dimensions. -/
theorem exists_two_pow_le_finrank {X : C} (h : IsComputationallyUniversal X) (m : ℕ) :
    ∃ (n : ℕ) (t : C), Simple t ∧ 2 ^ m ≤ Module.finrank ℂ (tensorPow X n ⟶ t) := by
  obtain ⟨n, t, d, ρ, ht, hρ, hs⟩ := h m
  exact ⟨n, t, ht, finrank_of_isStateSpace hρ ▸ two_pow_le_finrank_of_simulates hs⟩

/-- The vacuum is not computationally universal. -/
theorem not_isComputationallyUniversal_tensorUnit [MonoidalPreadditive C] [MonoidalLinear ℂ C] :
    ¬ IsComputationallyUniversal (𝟙_ C) :=
  fun h => not_isNonAbelian_tensorUnit (isNonAbelian_of_isComputationallyUniversal h)

/-- An anyon is computationally universal when its braids are dense in the unitary group, up to
phases, on spaces of states of arbitrarily large dimension with a simple total charge. -/
theorem isComputationallyUniversal_of_dense {X : C}
    (h : ∀ m : ℕ, ∃ (n : ℕ) (t : C) (d : ℕ)
      (ρ : Braid.BraidGroup n →* (EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d))),
      Simple t ∧ IsStateSpace X t n ρ ∧ m ≤ d ∧
      ∀ W : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d), ∀ ε > (0 : ℝ),
        ∃ (b : Braid.BraidGroup n) (z : ℂ), ‖z‖ = 1 ∧ ∀ x, ‖ρ b x - z • W x‖ ≤ ε * ‖x‖) :
    IsComputationallyUniversal X := by
  intro m
  obtain ⟨n, t, d, ρ, ht, hρ, hd, h1⟩ := h (2 ^ m)
  exact ⟨n, t, d, ρ, ht, hρ, simulates_of_dense ρ (by rwa [finrank_euclideanSpace_fin]) h1⟩

end Universal

end Published3.Anyon
