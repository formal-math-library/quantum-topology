import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Algebra.Sanity
import Canon.Lemmas.Checks.CoendAlgebra.FieldGoal
import Canon.Lemmas.CoendAlgebra.Crossing
import Canon.Lemmas.Links2.CrossedPairs
import Canon.Published2.PatternExchange

/-!
# Tests of the exchange relations of a gluing pattern

* The copies of the coend algebra in the algebra `a_P` satisfy the exchange relations of `P`, and so
  do their images under every map of algebras out of `a_P`.
* In a symmetric category all maps to a commutative algebra satisfy them.
* Maps from the coend algebra of crossed sets to a group, given by values: one pair of maps that
  satisfies the exchange relations of two annuli only in one order, and one map that does not
  satisfy the reflection equation.
-/

namespace Published2.PatternExchangeSanity

open CategoryTheory MonoidalCategory MonObj PatternExchange GluingPatternSanity

variable {C : Type*} [Category C] [MonoidalCategory C]

section Braided

variable [BraidedCategory C] (A : BraidedCategory.CoendAlgebra C)
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {n : ℕ} (P : GluingPattern n)

/-- The reflection equation holds in the coend algebra itself. -/
theorem nestedCrossing_mul : A.nestedCrossing.hom ≫ A.mul = A.mul := by
  refine A.tensor_ext fun W V _ _ => ?_
  rw [← Category.assoc, A.ι_nestedCrossing_hom V W, Category.assoc,
    Checks.CoendCommutative.tensorHom_mul A V W]
  rfl

/-- Example: the copies of the coend algebra in the algebra of the gluing pattern, one for each
handle, satisfy the exchange relations. -/
theorem exchangeRelations_incl :
    ExchangeRelations (B := (P.algebra A).X) P A (tensorPowIncl A.one n) where
  cross i j h := GluingPatternAlgebraSanity.algebra_incl_cross A P i j h
  reflection i :=
    have h := (GluingPatternAlgebraSanity.algebra_incl_same A P i).1
    h.trans ((congrArg (· ≫ tensorPowIncl A.one n i) (nestedCrossing_mul A).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (A.nestedCrossing.hom ≫ ·) h.symm)))

/-- The exchange relations are preserved by maps of algebras. -/
theorem exchangeRelations_comp {B B' : C} [MonObj B] [MonObj B'] (g : B ⟶ B') [IsMonHom g]
    {f : Fin n → (A.X ⟶ B)} (h : ExchangeRelations P A f) :
    ExchangeRelations P A fun i => f i ≫ g where
  cross i j hij := by
    have h' := congrArg (· ≫ g) (h.cross i j hij)
    simpa only [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc] using h'
  reflection i := by
    have h' := congrArg (· ≫ g) (h.reflection i)
    simpa only [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc] using h'

end Braided

/-- In a symmetric category any two handles cross by the braiding. -/
theorem crossing_eq_braiding [SymmetricCategory C] (A : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] {n : ℕ} (P : GluingPattern n) {i j : Fin n}
    (h : i < j) : PatternCrossing.crossing P A h = (β_ A.X A.X).hom := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := crossing_table P (β_ A.X A.X) (β_ A.X A.X) i j
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding] at h₂ h₄ h₆
  have hi : P.foot (.inl i) ≠ P.foot (.inl j) := by simpa using h.ne
  have hj : P.foot (.inr i) ≠ P.foot (.inr j) := by simpa using h.ne
  have hij : P.foot (.inr i) ≠ P.foot (.inl j) := by simp
  have hji : P.foot (.inr j) ≠ P.foot (.inl i) := by simp
  rw [PatternCrossing.crossing, A.linkedCrossing_eq_braiding, A.nestedCrossing_eq_braiding]
  rcases lt_or_gt_of_ne hi with hi | hi <;> rcases lt_or_gt_of_ne hj with hj | hj <;>
    rcases lt_or_gt_of_ne hij with hij | hij <;> rcases lt_or_gt_of_ne hji with hji | hji <;>
      first
        | exact h₁ ⟨hi, hij, hj⟩ | exact h₂ ⟨hi, hji, hj⟩ | exact h₃ ⟨hi, hj⟩ | exact h₄ ⟨hi, hj⟩
        | exact h₅ hij | exact h₆ hji

/-- Example: in a symmetric category all maps to a commutative algebra satisfy the exchange
relations of every gluing pattern. -/
theorem exchangeRelations_of_symmetric [SymmetricCategory C] (A : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] {n : ℕ} (P : GluingPattern n) {B : C} [MonObj B]
    [IsCommMonObj B] (f : Fin n → (A.X ⟶ B)) : ExchangeRelations P A f := by
  have key (i j) : (f j ⊗ₘ f i) ≫ μ[B] = (β_ A.X A.X).hom ≫ (f i ⊗ₘ f j) ≫ μ[B] := by
    rw [← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · rw [crossing_eq_braiding, key]
  · rw [A.nestedCrossing_eq_braiding, ← key]

section Crossed

open CrossedRel MomentMapModels

/-- Example: for the crossed sets of `S₄` the maps `p ↦ (|p|, 1)` and `p ↦ (|p|, |p|)` to the
algebra of pairs satisfy the exchange relations of two annuli. -/
theorem exchangeRelations_degree :
    ExchangeRelations (GluingPattern.annulus.sum GluingPattern.annulus)
      (crossedCoend (Equiv.Perm (Fin 4)))
      ![ofValue (fun _ => 1) conj_one, ofValue _ CoendPt.twist_smul] where
  cross i j h := by
    have hij : ∀ i j : Fin (1 + 1), i < j → i = 0 ∧ j = 1 := by decide
    obtain ⟨rfl, rfl⟩ := hij i j h
    exact (ofValue_mul_eq_iff CoendPt.twist_smul conj_one conj_one CoendPt.twist_smul
      rel_braiding_coend).2 fun p q => (_root_.mul_one _).trans (_root_.one_mul _).symm
  reflection i := by
    have hN := rel_of_isNestedCrossing (crossedCoend (Equiv.Perm (Fin 4))).ι_nestedCrossing_hom
    have hi : ∀ i : Fin (1 + 1), i = 0 ∨ i = 1 := by decide
    obtain rfl | rfl := hi i
    · exact (ofValue_mul_eq_iff conj_one conj_one conj_one conj_one hN).2 fun _ _ => rfl
    · exact (ofValue_mul_eq_iff CoendPt.twist_smul CoendPt.twist_smul CoendPt.twist_smul
        CoendPt.twist_smul hN).2 fun p q => deg_eq _ ((hN p q _).2 rfl)

/-- Rejected: in the other order these maps do not satisfy the cross relation, since there are
degrees that do not commute. -/
theorem not_exchangeRelations_degree :
    ¬ ExchangeRelations (GluingPattern.annulus.sum GluingPattern.annulus)
      (crossedCoend (Equiv.Perm (Fin 4)))
      ![ofValue _ CoendPt.twist_smul, ofValue (fun _ => 1) conj_one] := by
  intro h
  have h₁ := (ofValue_mul_eq_iff conj_one CoendPt.twist_smul CoendPt.twist_smul conj_one
    rel_braiding_coend).1 (h.cross 0 1 Fin.zero_lt_one) ⟨Equiv.swap 0 1, Equiv.swap 1 2⟩
      ⟨Equiv.swap 1 2, Equiv.swap 2 3⟩
  exact absurd h₁ (by decide +kernel)

/-- Rejected: the map `(s, c) ↦ (|(s, c)|, c)` does not satisfy the reflection equation, which is
the only exchange relation of the annulus. -/
theorem not_exchangeRelations_move :
    ¬ ExchangeRelations GluingPattern.annulus (crossedCoend (Equiv.Perm (Fin 4)))
      fun _ => ofValue CoendPt.move CoendPt.smul_move := by
  intro h
  have h₁ := (ofValue_mul_eq_iff _ _ _ _ (rel_of_isNestedCrossing
    (crossedCoend (Equiv.Perm (Fin 4))).ι_nestedCrossing_hom)).1 (h.reflection 0)
    ⟨1, Equiv.swap 0 1⟩ ⟨1, Equiv.swap 1 2⟩
  exact absurd h₁ (by decide)

end Crossed

end Published2.PatternExchangeSanity
