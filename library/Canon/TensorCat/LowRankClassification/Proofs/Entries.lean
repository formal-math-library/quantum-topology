/-
The categories of the quantum groups at a level are modular, and prime when their rank is prime.
-/
import Canon.TensorCat.LowRankClassification.Proofs.QuantumGroupModular
import Canon.TensorCat.LowRankClassification.Proofs.IntegerWeightModular
import Canon.Lemmas.TensorCat.LowRank.PrimeRank
import Canon.Lemmas.Tilting.LowRank.Prime
import Canon.Lemmas.Tilting.LowRank.Rank

/-!
# The entries of the classification in low rank: modular structures at a level

The category of the quantum group of a simple Cartan datum at a level `k`, taken at the parameter
`QuantumGroup.CartanDatum.levelRMatrixRoot`, is modular for a braiding, duals and a twist that are
those of the R-matrix.  When its rank is a prime number it is a prime modular category, since the
rank of a modular subcategory divides the rank.

* `Tilting.quantumGroupCategory.exists_isRMatrixRibbon_isModular_levelRMatrixRoot`: modularity at
  a level.
* `Tilting.quantumGroupCategory.exists_isPrimeModular_levelRMatrixRoot_of_prime_rank`: primality
  when the rank is prime.
* `Tilting.quantumGroupCategory.exists_isPrimeModular_typeA_one_levelRMatrixRoot`: `SU(2)_k` is a
  prime modular category of rank `k + 1` when `k + 1` is prime.
* `Tilting.quantumGroupCategory.exists_isPrimeModular_typeA_levelRMatrixRoot_one`: `SU(n + 1)_1`
  is a prime modular category of rank `n + 1` when `n + 1` is prime.
* `Tilting.quantumGroupCategory.exists_isPrimeModular_typeA_three_levelRMatrixRoot_one`,
  `Tilting.quantumGroupCategory.exists_isPrimeModular_typeD4_levelRMatrixRoot_one`,
  `Tilting.quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_one_seven`: `SU(4)_1`,
  `SO(8)_1` and `PSU(2)_7` are prime modular categories of rank `4`.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory TensorCat CartanDatum

section General

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **The category of a quantum group at a level is modular.**  Let `C` be the Cartan datum of a
simple Lie algebra and `k` a level.  The category of the quantum group of `C` at the parameter of
the level `k` has a braiding, right duals and an automorphism `θ` of its identity functor that
are the ribbon structure of the R-matrix, and with them it is a modular category. -/
theorem quantumGroupCategory.exists_isRMatrixRibbon_isModular_levelRMatrixRoot (hC : C.IsSimple)
    (k : ℕ) :
    ∃ (_ : BraidedCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)))
      (_ : RightRigidCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)))
      (θ : 𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) ≅
        𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))),
      quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot k) θ ∧ IsModular ℂ θ :=
  quantumGroupCategory.exists_isRMatrixRibbon_isModular C hC (k + C.dualCoxeterNumber)
    (Nat.le_add_left _ _) (C.levelRMatrixRoot k) (by
      rw [levelRMatrixRoot_val]
      push_cast
      rfl)

/-- **A category of a quantum group at a level whose rank is prime is a prime modular
category.**  Let `C` be the Cartan datum of a simple Lie algebra and `k` a level such that the
rank `r` of the category of the quantum group at the level `k` is a prime number.  Then this
category, with a braiding, right duals and a twist that are those of the R-matrix, is a prime
modular category. -/
theorem quantumGroupCategory.exists_isPrimeModular_levelRMatrixRoot_of_prime_rank
    (hC : C.IsSimple) (k : ℕ) {r : ℕ}
    (hr : rank (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) = r) (hp : r.Prime) :
    ∃ (_ : BraidedCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)))
      (_ : RightRigidCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)))
      (θ : 𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) ≅
        𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))),
      quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot k) θ ∧ IsPrimeModular ℂ θ ∧
        rank (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) = r := by
  obtain ⟨b, d, θ, hR, hmod⟩ :=
    quantumGroupCategory.exists_isRMatrixRibbon_isModular_levelRMatrixRoot C hC k
  have hF : IsFusion ℂ (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) := hmod.1.1
  exact ⟨b, d, θ, hR, hmod.isPrimeModular_of_prime_rank ℂ
    (fun X _ => IsLocallyFinite.bijective_algebraMap_end ℂ X) (hr ▸ hp), hr⟩

end General

/-- **`SU(2)_k` is a prime modular category when `k + 1` is prime.**  The category of the
quantum group of type `A₁` at a level `k` with `k + 1` prime, with the ribbon structure of the
R-matrix, is a prime modular category of rank `k + 1`. -/
theorem quantumGroupCategory.exists_isPrimeModular_typeA_one_levelRMatrixRoot {k : ℕ}
    (hk : (k + 1).Prime) :
    ∃ (_ : BraidedCategory
        (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)))
      (_ : RightRigidCategory
        (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)))
      (θ : 𝟭 (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)) ≅
        𝟭 (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index))),
      quantumGroupCategory.IsRMatrixRibbon (typeA 1) ((typeA 1).levelRMatrixRoot k) θ ∧
        IsPrimeModular ℂ θ ∧
        rank (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)) =
          k + 1 :=
  quantumGroupCategory.exists_isPrimeModular_levelRMatrixRoot_of_prime_rank (typeA 1)
    (isSimple_typeA le_rfl) k (quantumGroupCategory.rank_typeA_one_levelRMatrixRoot k) hk

/-- **`SU(n + 1)_1` is a prime modular category when `n + 1` is prime.**  The category of the
quantum group of type `A_n`, `n ≥ 1`, at the level `1`, with the ribbon structure of the
R-matrix, is a prime modular category of rank `n + 1` when `n + 1` is a prime number. -/
theorem quantumGroupCategory.exists_isPrimeModular_typeA_levelRMatrixRoot_one {n : ℕ}
    (hn : 1 ≤ n) (hp : (n + 1).Prime) :
    ∃ (_ : BraidedCategory
        (quantumGroupCategory (typeA n) ((typeA n).levelRMatrixRoot 1 ^ (typeA n).index)))
      (_ : RightRigidCategory
        (quantumGroupCategory (typeA n) ((typeA n).levelRMatrixRoot 1 ^ (typeA n).index)))
      (θ : 𝟭 (quantumGroupCategory (typeA n) ((typeA n).levelRMatrixRoot 1 ^ (typeA n).index)) ≅
        𝟭 (quantumGroupCategory (typeA n) ((typeA n).levelRMatrixRoot 1 ^ (typeA n).index))),
      quantumGroupCategory.IsRMatrixRibbon (typeA n) ((typeA n).levelRMatrixRoot 1) θ ∧
        IsPrimeModular ℂ θ ∧
        rank (quantumGroupCategory (typeA n) ((typeA n).levelRMatrixRoot 1 ^ (typeA n).index)) =
          n + 1 :=
  quantumGroupCategory.exists_isPrimeModular_levelRMatrixRoot_of_prime_rank (typeA n)
    (isSimple_typeA hn) 1 (quantumGroupCategory.rank_typeA_levelRMatrixRoot_one hn) hp

/-- **`SU(4)_1` is a prime modular category of rank `4`.**  The category of the quantum group
of type `A₃` at the level `1`, with the ribbon structure of the R-matrix, is a prime modular
category of rank `4`. -/
theorem quantumGroupCategory.exists_isPrimeModular_typeA_three_levelRMatrixRoot_one :
    ∃ (_ : BraidedCategory
        (quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index)))
      (_ : RightRigidCategory
        (quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index)))
      (θ : 𝟭 (quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index)) ≅
        𝟭 (quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index))),
      quantumGroupCategory.IsRMatrixRibbon (typeA 3) ((typeA 3).levelRMatrixRoot 1) θ ∧
        IsPrimeModular ℂ θ ∧
        rank (quantumGroupCategory (typeA 3) ((typeA 3).levelRMatrixRoot 1 ^ (typeA 3).index)) =
          4 := by
  obtain ⟨b, d, θ, hR, hmod⟩ :=
    quantumGroupCategory.exists_isRMatrixRibbon_isModular_levelRMatrixRoot (typeA 3)
      (isSimple_typeA (by norm_num)) 1
  exact ⟨b, d, θ, hR, quantumGroupCategory.isPrimeModular_typeA_three_levelRMatrixRoot_one hR hmod,
    quantumGroupCategory.rank_typeA_levelRMatrixRoot_one (by norm_num)⟩

/-- **`SO(8)_1` is a prime modular category of rank `4`.**  The category of the quantum group
of type `D₄` at the level `1`, with the ribbon structure of the R-matrix, is a prime modular
category of rank `4`. -/
theorem quantumGroupCategory.exists_isPrimeModular_typeD4_levelRMatrixRoot_one :
    ∃ (_ : BraidedCategory (quantumGroupCategory typeD4 (typeD4.levelRMatrixRoot 1 ^ typeD4.index)))
      (_ : RightRigidCategory
        (quantumGroupCategory typeD4 (typeD4.levelRMatrixRoot 1 ^ typeD4.index)))
      (θ : 𝟭 (quantumGroupCategory typeD4 (typeD4.levelRMatrixRoot 1 ^ typeD4.index)) ≅
        𝟭 (quantumGroupCategory typeD4 (typeD4.levelRMatrixRoot 1 ^ typeD4.index))),
      quantumGroupCategory.IsRMatrixRibbon typeD4 (typeD4.levelRMatrixRoot 1) θ ∧
        IsPrimeModular ℂ θ ∧
        rank (quantumGroupCategory typeD4 (typeD4.levelRMatrixRoot 1 ^ typeD4.index)) = 4 := by
  obtain ⟨b, d, θ, hR, hmod⟩ :=
    quantumGroupCategory.exists_isRMatrixRibbon_isModular_levelRMatrixRoot typeD4
      isSimple_typeD4 1
  exact ⟨b, d, θ, hR, quantumGroupCategory.isPrimeModular_typeD4_levelRMatrixRoot_one hR hmod,
    quantumGroupCategory.rank_typeD4_levelRMatrixRoot_one⟩

/-- **`PSU(2)_7` is a prime modular category of rank `4`.**  The objects with integer weights of
the category of the quantum group of type `A₁` at the level `7`, with the braiding and the twist
restricted from the ribbon structure of the R-matrix, form a prime modular category of rank
`4`. -/
theorem quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_one_seven :
    ∃ (_ : BraidedCategory
        (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot 7 ^ (typeA 1).index)))
      (_ : RightRigidCategory (quantumGroupCategory.integerWeight (typeA 1)
        ((typeA 1).levelRMatrixRoot 7 ^ (typeA 1).index)).FullSubcategory)
      (θ : 𝟭 (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot 7 ^ (typeA 1).index)) ≅
        𝟭 (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot 7 ^ (typeA 1).index))),
      quantumGroupCategory.IsRMatrixRibbon (typeA 1) ((typeA 1).levelRMatrixRoot 7) θ ∧
        IsPrimeModular ℂ (restrictTwist (quantumGroupCategory.integerWeight (typeA 1)
          ((typeA 1).levelRMatrixRoot 7 ^ (typeA 1).index)) θ) ∧
        rank (quantumGroupCategory.integerWeight (typeA 1)
          ((typeA 1).levelRMatrixRoot 7 ^ (typeA 1).index)).FullSubcategory = 4 := by
  obtain ⟨b, d, θ, hR, hmod, hr⟩ :=
    quantumGroupCategory.exists_isModular_integerWeight_typeA_one 7 (by decide)
  exact ⟨b, d, θ, hR,
    quantumGroupCategory.integerWeight.isPrimeModular_typeA_one_levelRMatrixRoot_seven hR hmod, hr⟩

end Tilting
