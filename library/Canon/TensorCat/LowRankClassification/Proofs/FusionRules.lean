/-
The fusion rules of the twelve categories of the classification of the prime modular categories
of rank at most five.
-/
import Canon.TensorCat.LowRankClassification.Proofs.Entries
import Canon.Lemmas.TensorCat.LowRank.StandardRule
import Canon.Lemmas.Tilting.LowRank.Pointed
import Canon.Lemmas.Tilting.LowRank.SelfDual
import Canon.Lemmas.Tilting.LowRank.IntegerWeightDual

/-!
# The fusion rules of the entries of the classification in low rank

Each of the twelve categories `SU(N)_k`, `SO(8)_1` and `PSU(N)_k` of the classification of the
prime modular categories of rank at most `5` is a prime modular category of its rank, so its
fusion rule is one of the twelve standard rules (`TensorCat.IsPrimeModular.isStandardRule`); the
rule is then found from the rank and from the invertible and the self-dual simple objects.  For
each entry the theorem `fusionRuleEquiv_*` below states that the category is a
fusion category and names its rule.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory TensorCat ModularData CartanDatum

/-- **The fusion rule of `PSU(2)_3`.** The objects with integer weights of the category of the
quantum group of type `A₁` at the level `3` form a fusion category over `ℂ`, and its fusion rule is
that of the integer spins of `SU(2)` at level `3`. -/
theorem quantumGroupCategory.integerWeight.fusionRuleEquiv_typeA_one_levelRMatrixRoot_three :
    IsFusion ℂ (quantumGroupCategory.integerWeight (typeA 1)
        ((typeA 1).levelRMatrixRoot 3 ^ (typeA 1).index)).FullSubcategory ∧
      FusionRuleEquiv
        (fun x y z : SimpleClass (quantumGroupCategory.integerWeight (typeA 1)
            ((typeA 1).levelRMatrixRoot 3 ^ (typeA 1).index)).FullSubcategory =>
          fusionCoeff ℂ x.out y.out z.out)
        (psu2Rule 1) := by
  obtain ⟨_, _, θ, -, hθ, hr⟩ :=
    quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_one 3 (by decide) (by norm_num)
  have hN := hθ.isStandardRule (by omega) (by omega)
  exact ⟨hθ.1.1.1, hθ.1.fusionRuleEquiv_psu2Rule_one hN hr
    (quantumGroupCategory.integerWeight.not_isPointed_typeA_one_levelRMatrixRoot le_rfl)⟩

/-- **The fusion rule of `SU(2)_1`.** The category of the quantum group of type `A₁` at the level
`1` is a fusion category over `ℂ`, and its fusion rule is that of the group of order `2`. -/
theorem quantumGroupCategory.fusionRuleEquiv_typeA_one_levelRMatrixRoot_one :
    IsFusion ℂ (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot 1 ^ (typeA 1).index)) ∧
      FusionRuleEquiv
        (fun x y z : SimpleClass
            (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot 1 ^ (typeA 1).index)) =>
          fusionCoeff ℂ x.out y.out z.out)
        (groupRule (ZMod 2)) := by
  obtain ⟨_, _, θ, -, hθ, hr⟩ :=
    quantumGroupCategory.exists_isPrimeModular_typeA_one_levelRMatrixRoot (k := 1) Nat.prime_two
  have hN := hθ.isStandardRule (by omega) (by omega)
  exact ⟨hθ.1.1.1, hθ.1.fusionRuleEquiv_groupRule_zmod_two hN hr
    (quantumGroupCategory.isPointed_typeA_levelRMatrixRoot_one le_rfl (by norm_num))⟩

/-- **The fusion rule of `SU(3)_1`.** The category of the quantum group of type `A₂` at the level
`1` is a fusion category over `ℂ`, and its fusion rule is that of the group of order `3`. -/
theorem quantumGroupCategory.fusionRuleEquiv_typeA_two_levelRMatrixRoot_one :
    IsFusion ℂ (quantumGroupCategory (typeA 2) ((typeA 2).levelRMatrixRoot 1 ^ (typeA 2).index)) ∧
      FusionRuleEquiv
        (fun x y z : SimpleClass
            (quantumGroupCategory (typeA 2) ((typeA 2).levelRMatrixRoot 1 ^ (typeA 2).index)) =>
          fusionCoeff ℂ x.out y.out z.out)
        (groupRule (ZMod 3)) := by
  obtain ⟨_, _, θ, -, hθ, hr⟩ :=
    quantumGroupCategory.exists_isPrimeModular_typeA_levelRMatrixRoot_one (n := 2) (by norm_num)
      Nat.prime_three
  have hN := hθ.isStandardRule (by omega) (by omega)
  exact ⟨hθ.1.1.1, hθ.1.fusionRuleEquiv_groupRule_zmod_three hN hr
    (quantumGroupCategory.isPointed_typeA_levelRMatrixRoot_one (by norm_num) (by norm_num))⟩

/-- **The fusion rule of `SU(2)_2`.** The category of the quantum group of type `A₁` at the level
`2` is a fusion category over `ℂ`, and its fusion rule is that of `SU(2)` at level `2`. -/
theorem quantumGroupCategory.fusionRuleEquiv_typeA_one_levelRMatrixRoot_two :
    IsFusion ℂ (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot 2 ^ (typeA 1).index)) ∧
      FusionRuleEquiv
        (fun x y z : SimpleClass
            (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot 2 ^ (typeA 1).index)) =>
          fusionCoeff ℂ x.out y.out z.out)
        (su2Rule 2) := by
  obtain ⟨_, _, θ, -, hθ, hr⟩ :=
    quantumGroupCategory.exists_isPrimeModular_typeA_one_levelRMatrixRoot (k := 2) Nat.prime_three
  have hN := hθ.isStandardRule (by omega) (by omega)
  exact ⟨hθ.1.1.1, hθ.1.fusionRuleEquiv_su2Rule_two hN hr
    (quantumGroupCategory.exists_simple_isInvertible_isEmpty_iso_unit_typeA_one (by norm_num))
    (quantumGroupCategory.not_isPointed_typeA_one_levelRMatrixRoot le_rfl)⟩

/-- **The fusion rule of `PSU(2)_5`.** The objects with integer weights of the category of the
quantum group of type `A₁` at the level `5` form a fusion category over `ℂ`, and its fusion rule is
that of the integer spins of `SU(2)` at level `5`. -/
theorem quantumGroupCategory.integerWeight.fusionRuleEquiv_typeA_one_levelRMatrixRoot_five :
    IsFusion ℂ (quantumGroupCategory.integerWeight (typeA 1)
        ((typeA 1).levelRMatrixRoot 5 ^ (typeA 1).index)).FullSubcategory ∧
      FusionRuleEquiv
        (fun x y z : SimpleClass (quantumGroupCategory.integerWeight (typeA 1)
            ((typeA 1).levelRMatrixRoot 5 ^ (typeA 1).index)).FullSubcategory =>
          fusionCoeff ℂ x.out y.out z.out)
        (psu2Rule 2) := by
  obtain ⟨_, _, θ, -, hθ, hr⟩ :=
    quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_one 5 (by decide) (by norm_num)
  have hN := hθ.isStandardRule (by omega) (by omega)
  exact ⟨hθ.1.1.1, hθ.1.fusionRuleEquiv_psu2Rule_two hN hr
    (quantumGroupCategory.integerWeight.nonempty_iso_unit_of_isInvertible_typeA_one (by decide))⟩

/-- **The fusion rule of `SU(4)_1`.** The category of the quantum group of type `A₃` at the level
`1` is a fusion category over `ℂ`, and its fusion rule is that of the cyclic group of order `4`. -/
theorem quantumGroupCategory.fusionRuleEquiv_typeA_three_levelRMatrixRoot_one :
    IsFusion ℂ (quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index)) ∧
      FusionRuleEquiv
        (fun x y z : SimpleClass
            (quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index)) =>
          fusionCoeff ℂ x.out y.out z.out)
        (groupRule (ZMod 4)) := by
  obtain ⟨_, _, θ, -, hθ, hr⟩ :=
    quantumGroupCategory.exists_isPrimeModular_typeA_three_levelRMatrixRoot_one
  have hN := hθ.isStandardRule (by omega) (by omega)
  exact ⟨hθ.1.1.1, hθ.1.fusionRuleEquiv_groupRule_zmod_four hN hr
    (quantumGroupCategory.isPointed_typeA_levelRMatrixRoot_one (by norm_num) (by norm_num))
    quantumGroupCategory.exists_simple_isEmpty_iso_rightDual_typeA_three_levelRMatrixRoot_one⟩

/-- **The fusion rule of `SO(8)_1`.** The category of the quantum group of type `D₄` at the level
`1` is a fusion category over `ℂ`, and its fusion rule is that of the Klein four-group. -/
theorem quantumGroupCategory.fusionRuleEquiv_typeD4_levelRMatrixRoot_one :
    IsFusion ℂ (quantumGroupCategory typeD4 (typeD4.levelRMatrixRoot 1 ^ typeD4.index)) ∧
      FusionRuleEquiv
        (fun x y z : SimpleClass
            (quantumGroupCategory typeD4 (typeD4.levelRMatrixRoot 1 ^ typeD4.index)) =>
          fusionCoeff ℂ x.out y.out z.out)
        (groupRule (ZMod 2 × ZMod 2)) := by
  obtain ⟨_, _, θ, -, hθ, hr⟩ :=
    quantumGroupCategory.exists_isPrimeModular_typeD4_levelRMatrixRoot_one
  have hN := hθ.isStandardRule (by omega) (by omega)
  exact ⟨hθ.1.1.1, hθ.1.fusionRuleEquiv_groupRule_zmod_two_prod hN hr
    quantumGroupCategory.isPointed_typeD4_levelRMatrixRoot_one
    quantumGroupCategory.nonempty_iso_rightDual_typeD4_levelRMatrixRoot_one⟩

/-- **The fusion rule of `PSU(2)_7`.** The objects with integer weights of the category of the
quantum group of type `A₁` at the level `7` form a fusion category over `ℂ`, and its fusion rule is
that of the integer spins of `SU(2)` at level `7`. -/
theorem quantumGroupCategory.integerWeight.fusionRuleEquiv_typeA_one_levelRMatrixRoot_seven :
    IsFusion ℂ (quantumGroupCategory.integerWeight (typeA 1)
        ((typeA 1).levelRMatrixRoot 7 ^ (typeA 1).index)).FullSubcategory ∧
      FusionRuleEquiv
        (fun x y z : SimpleClass (quantumGroupCategory.integerWeight (typeA 1)
            ((typeA 1).levelRMatrixRoot 7 ^ (typeA 1).index)).FullSubcategory =>
          fusionCoeff ℂ x.out y.out z.out)
        (psu2Rule 3) := by
  obtain ⟨_, _, θ, -, hθ, hr⟩ :=
    quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_one_seven
  have hN := hθ.isStandardRule (by omega) (by omega)
  exact ⟨hθ.1.1.1, hθ.1.fusionRuleEquiv_psu2Rule_three hN hr
    (quantumGroupCategory.integerWeight.not_isPointed_typeA_one_levelRMatrixRoot (by norm_num))⟩

/-- **The fusion rule of `SU(5)_1`.** The category of the quantum group of type `A₄` at the level
`1` is a fusion category over `ℂ`, and its fusion rule is that of the group of order `5`. -/
theorem quantumGroupCategory.fusionRuleEquiv_typeA_four_levelRMatrixRoot_one :
    IsFusion ℂ (quantumGroupCategory (typeA 4) ((typeA 4).levelRMatrixRoot 1 ^ (typeA 4).index)) ∧
      FusionRuleEquiv
        (fun x y z : SimpleClass
            (quantumGroupCategory (typeA 4) ((typeA 4).levelRMatrixRoot 1 ^ (typeA 4).index)) =>
          fusionCoeff ℂ x.out y.out z.out)
        (groupRule (ZMod 5)) := by
  obtain ⟨_, _, θ, -, hθ, hr⟩ :=
    quantumGroupCategory.exists_isPrimeModular_typeA_levelRMatrixRoot_one (n := 4) (by norm_num)
      Nat.prime_five
  have hN := hθ.isStandardRule (by omega) (by omega)
  exact ⟨hθ.1.1.1, hθ.1.fusionRuleEquiv_groupRule_zmod_five hN hr
    (quantumGroupCategory.isPointed_typeA_levelRMatrixRoot_one (by norm_num) le_rfl)⟩

/-- **The fusion rule of `SU(2)_4`.** The category of the quantum group of type `A₁` at the level
`4` is a fusion category over `ℂ`, and its fusion rule is that of `SU(2)` at level `4`. -/
theorem quantumGroupCategory.fusionRuleEquiv_typeA_one_levelRMatrixRoot_four :
    IsFusion ℂ (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot 4 ^ (typeA 1).index)) ∧
      FusionRuleEquiv
        (fun x y z : SimpleClass
            (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot 4 ^ (typeA 1).index)) =>
          fusionCoeff ℂ x.out y.out z.out)
        (su2Rule 4) := by
  obtain ⟨_, _, θ, -, hθ, hr⟩ :=
    quantumGroupCategory.exists_isPrimeModular_typeA_one_levelRMatrixRoot (k := 4) Nat.prime_five
  have hN := hθ.isStandardRule (by omega) (by omega)
  exact ⟨hθ.1.1.1, hθ.1.fusionRuleEquiv_su2Rule_four hN hr
    (quantumGroupCategory.exists_simple_isInvertible_isEmpty_iso_unit_typeA_one (by norm_num))
    (quantumGroupCategory.not_isPointed_typeA_one_levelRMatrixRoot (by norm_num))⟩

/-- **The fusion rule of `PSU(2)_9`.** The objects with integer weights of the category of the
quantum group of type `A₁` at the level `9` form a fusion category over `ℂ`, and its fusion rule is
that of the integer spins of `SU(2)` at level `9`. -/
theorem quantumGroupCategory.integerWeight.fusionRuleEquiv_typeA_one_levelRMatrixRoot_nine :
    IsFusion ℂ (quantumGroupCategory.integerWeight (typeA 1)
        ((typeA 1).levelRMatrixRoot 9 ^ (typeA 1).index)).FullSubcategory ∧
      FusionRuleEquiv
        (fun x y z : SimpleClass (quantumGroupCategory.integerWeight (typeA 1)
            ((typeA 1).levelRMatrixRoot 9 ^ (typeA 1).index)).FullSubcategory =>
          fusionCoeff ℂ x.out y.out z.out)
        (psu2Rule 4) := by
  obtain ⟨_, _, θ, -, hθ, hr⟩ :=
    quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_one 9 (by decide) (by norm_num)
  have hN := hθ.isStandardRule (by omega) (by omega)
  exact ⟨hθ.1.1.1, hθ.1.fusionRuleEquiv_psu2Rule_four hN hr
    (quantumGroupCategory.integerWeight.nonempty_iso_unit_of_isInvertible_typeA_one (by decide))
    (quantumGroupCategory.integerWeight.nonempty_iso_rightDual_typeA_one_levelRMatrixRoot 9)⟩

/-- **The fusion rule of `PSU(3)_4`.** The objects with integer weights of the category of the
quantum group of type `A₂` at the level `4` form a fusion category over `ℂ`, and its fusion rule is
that of the objects of `SU(3)` at level `4` with weights in the root lattice. -/
theorem quantumGroupCategory.integerWeight.fusionRuleEquiv_typeA_two_levelRMatrixRoot_four :
    IsFusion ℂ (quantumGroupCategory.integerWeight (typeA 2)
        ((typeA 2).levelRMatrixRoot 4 ^ (typeA 2).index)).FullSubcategory ∧
      FusionRuleEquiv
        (fun x y z : SimpleClass (quantumGroupCategory.integerWeight (typeA 2)
            ((typeA 2).levelRMatrixRoot 4 ^ (typeA 2).index)).FullSubcategory =>
          fusionCoeff ℂ x.out y.out z.out)
        (psu3FourRule) := by
  obtain ⟨_, _, θ, -, hθ, hr⟩ :=
    quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_two_four
  have hN := hθ.isStandardRule (by omega) (by omega)
  exact ⟨hθ.1.1.1, hθ.1.fusionRuleEquiv_psu3FourRule hN hr
    quantumGroupCategory.integerWeight.not_isPointed_typeA_two_levelRMatrixRoot_four
    quantumGroupCategory.integerWeight.exists_simple_isEmpty_iso_rightDual_typeA_two_four⟩

end Tilting
