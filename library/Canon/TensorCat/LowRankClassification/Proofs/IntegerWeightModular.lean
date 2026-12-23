/-
The objects with integer weights of the category of a quantum group at the root of unity
`exp(πi/(dκ))` form a modular subcategory when `dκ` is prime to the index of the root lattice.
-/
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Lemmas.TensorCat.LowRank.PrimeRank
import Canon.Lemmas.Tilting.LowRank.IntegerWeightRank
import Canon.TensorCat.LowRankClassification.Proofs.QuantumGroupModular

/-!
# Modularity of the subcategory of integer weights

Let `C` be the Cartan datum of a simple Lie algebra with all symmetrizers `1`, with lacing number
`d` and index `D`, let `κ` be at least the dual Coxeter number with `dκ` prime to `D`, and
`s = exp(πi/(dκD))`.  For a braiding, right duals and a twist `θ` on
`Tilting.quantumGroupCategory C (s ^ D)` that are those of the R-matrix and make it a
pre-modular category, the objects with integer weights form a modular subcategory: a fusion
subcategory (`Tilting.quantumGroupCategory.isThickMonoidal_integerWeight`) whose transparent
simple objects are isomorphic to the unit object
(`Tilting.quantumGroupCategory.nonempty_iso_unit_of_centralizer_integerWeight`), so that
`TensorCat.IsRibbon.isModular_of_forall_simple` applies to it.  These are the categories
`PSU(N)_k` of the classification of the prime modular categories of low rank, for `k + N` prime
to `N`.

* `Tilting.quantumGroupCategory.isModularSubcategory_integerWeight`: the statement for given
  structures on the category of the quantum group.
* `Tilting.quantumGroupCategory.exists_isRMatrixRibbon_isModular_restrictTwist_integerWeight`:
  at a level `k` with `d (k + h^∨)` prime to `D`, the category of the quantum group has a
  braiding and a twist that are those of the R-matrix, and the subcategory of integer weights
  has right duals, for which the subcategory with the restricted twist is a modular category.
* `Tilting.quantumGroupCategory.exists_isRMatrixRibbon_isPrimeModular_restrictTwist_integerWeight`:
  it is a prime modular category when its rank is a prime number.
* `Tilting.quantumGroupCategory.exists_isModular_integerWeight_typeA_one`,
  `Tilting.quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_one`: `PSU(2)_k`, `k`
  odd, is a modular category of rank `(k + 2) / 2`, prime when this rank is a prime number.
* `Tilting.quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_two_four`: `PSU(3)_4`
  is a prime modular category of rank `5`.
-/

universe v

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory TensorCat

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **The objects with integer weights form a modular subcategory.**  Let `C` be the Cartan
datum of a simple Lie algebra with all symmetrizers `1`, with lacing number `d` and index `D`,
let `κ` be at least the dual Coxeter number with `dκ` prime to `D`, and `s = exp(πi/(dκD))`.
If `Tilting.quantumGroupCategory C (s ^ D)` is a pre-modular category for a braiding and an
automorphism `θ` of its identity functor that are the ribbon structure of the R-matrix, then
its objects with integer weights form a modular subcategory. -/
theorem quantumGroupCategory.isModularSubcategory_integerWeight (hC : C.IsSimple)
    (hd : ∀ i, C.d i = 1) {κ : ℕ} (hκ : C.dualCoxeterNumber ≤ κ)
    (hco : (C.lacingNumber * κ).Coprime C.index.natAbs) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    [RightRigidCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hR : quantumGroupCategory.IsRMatrixRibbon C s θ) (hθ : IsPremodular ℂ θ) :
    IsModularSubcategory ℂ θ (quantumGroupCategory.integerWeight C (s ^ C.index)) := by
  have hord := (orderOf_of_eq_exp C hC hκ hs).2
  have hthick : IsThickMonoidal (quantumGroupCategory.integerWeight C (s ^ C.index)) :=
    quantumGroupCategory.isThickMonoidal_integerWeight C (s ^ C.index) hC
      (fun hn => absurd (hord ▸ Dvd.intro κ rfl) hn)
      (fun _ => by rw [hord, Nat.mul_div_cancel_left κ hC.lacingNumber_pos]; exact hκ)
  have hF : IsFusion ℂ (quantumGroupCategory C (s ^ C.index)) := hθ.1
  have hdual : ∀ X : quantumGroupCategory C (s ^ C.index),
      quantumGroupCategory.integerWeight C (s ^ C.index) X →
        quantumGroupCategory.integerWeight C (s ^ C.index) Xᘁ :=
    fun X hX => IsThickMonoidal.prop_rightDual ℂ _ hX
  refine (isModularSubcategory_iff_isThickMonoidal ℂ θ _).2 ⟨hthick, hdual, ?_⟩
  let _ := (quantumGroupCategory.integerWeight C (s ^ C.index)).rightRigidFullSubcategory hdual
  have hpre := isPremodular_restrictTwist ℂ θ
    (quantumGroupCategory.integerWeight C (s ^ C.index)) hdual hθ
  have hF' : IsFusion ℂ (quantumGroupCategory.integerWeight C (s ^ C.index)).FullSubcategory :=
    hpre.1
  refine IsRibbon.isModular_of_forall_simple ℂ hpre.2 fun X hX hmu => ?_
  have hXs : Simple X.obj := (SemisimpleAbelian.simple_fullSubcategory_iff ℂ _ X).1 hX
  obtain ⟨e⟩ := quantumGroupCategory.nonempty_iso_unit_of_centralizer_integerWeight C hC hd hκ hco
    hs hR hXs X.property fun Y hY => by
      have h := centralize_iff.1 (hmu ⟨Y, hY⟩ trivial)
      exact congrArg (fun f => f.hom) h
  exact ⟨(quantumGroupCategory.integerWeight C (s ^ C.index)).isoMk e⟩

/-- **The subcategory of integer weights at a level is modular.**  Let `C` be the Cartan datum
of a simple Lie algebra with all symmetrizers `1`, with lacing number `d`, dual Coxeter number
`h^∨` and index `D`, and let `k` be a level with `d (k + h^∨)` prime to `D`.  Then the category
of the quantum group of `C` at the level `k` has a braiding and an automorphism `θ` of its
identity functor that are the ribbon structure of the R-matrix, and its full subcategory on the
objects with integer weights has right duals, such that the subcategory, with the restriction
of `θ`, is a modular category. -/
theorem quantumGroupCategory.exists_isRMatrixRibbon_isModular_restrictTwist_integerWeight
    (hC : C.IsSimple) (hd : ∀ i, C.d i = 1) (k : ℕ)
    (hco : (C.lacingNumber * (k + C.dualCoxeterNumber)).Coprime C.index.natAbs) :
    ∃ (_ : BraidedCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)))
      (_ : RightRigidCategory
        (quantumGroupCategory.integerWeight C (C.levelRMatrixRoot k ^ C.index)).FullSubcategory)
      (θ : 𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) ≅
        𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))),
      quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot k) θ ∧
        IsModular ℂ (restrictTwist
          (quantumGroupCategory.integerWeight C (C.levelRMatrixRoot k ^ C.index)) θ) := by
  have hs : ((C.levelRMatrixRoot k : ℂˣ) : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber : ℕ) * C.index)) := by
    rw [CartanDatum.levelRMatrixRoot_val]
    push_cast
    rfl
  obtain ⟨b, r, θ, hR, hmod⟩ := quantumGroupCategory.exists_isRMatrixRibbon_isModular C hC
    (k + C.dualCoxeterNumber) (Nat.le_add_left _ _) (C.levelRMatrixRoot k) hs
  obtain ⟨_, _, _, h, hm⟩ := quantumGroupCategory.isModularSubcategory_integerWeight C hC hd
    (Nat.le_add_left _ _) hco hs hR hmod.1
  exact ⟨b, _, θ, hR, hm⟩

/-- **The subcategory of integer weights at a level is prime when its rank is prime.**  Under
the hypotheses of
`Tilting.quantumGroupCategory.exists_isRMatrixRibbon_isModular_restrictTwist_integerWeight`, if
the number `r` of classes of simple objects of the subcategory of integer weights is a prime
number, then the subcategory, with the braiding and the twist restricted from the category of
the quantum group, is a prime modular category of rank `r`. -/
theorem quantumGroupCategory.exists_isRMatrixRibbon_isPrimeModular_restrictTwist_integerWeight
    (hC : C.IsSimple) (hd : ∀ i, C.d i = 1) (k : ℕ)
    (hco : (C.lacingNumber * (k + C.dualCoxeterNumber)).Coprime C.index.natAbs) {r : ℕ}
    (hr : rank (quantumGroupCategory.integerWeight C
      (C.levelRMatrixRoot k ^ C.index)).FullSubcategory = r) (hp : r.Prime) :
    ∃ (_ : BraidedCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)))
      (_ : RightRigidCategory
        (quantumGroupCategory.integerWeight C (C.levelRMatrixRoot k ^ C.index)).FullSubcategory)
      (θ : 𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) ≅
        𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))),
      quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot k) θ ∧
        IsPrimeModular ℂ (restrictTwist
          (quantumGroupCategory.integerWeight C (C.levelRMatrixRoot k ^ C.index)) θ) ∧
        rank (quantumGroupCategory.integerWeight C
          (C.levelRMatrixRoot k ^ C.index)).FullSubcategory = r := by
  obtain ⟨b, r', θ, hR, hm⟩ :=
    quantumGroupCategory.exists_isRMatrixRibbon_isModular_restrictTwist_integerWeight C hC hd k
      hco
  have hF : IsFusion ℂ (quantumGroupCategory.integerWeight C
      (C.levelRMatrixRoot k ^ C.index)).FullSubcategory := hm.1.1
  exact ⟨b, r', θ, hR, hm.isPrimeModular_of_prime_rank ℂ
    (fun X _ => IsLocallyFinite.bijective_algebraMap_end ℂ X) (hr ▸ hp), hr⟩

/-- **`PSU(2)_k` is modular for odd `k`.**  For an odd level `k`, the category of the quantum
group of type `A₁` at the level `k` has a braiding and a twist that are those of the R-matrix,
and its subcategory of integer weights has right duals, such that the subcategory with the
restricted twist is a modular category; its rank is `(k + 2) / 2`. -/
theorem quantumGroupCategory.exists_isModular_integerWeight_typeA_one (k : ℕ) (hk : Odd k) :
    ∃ (_ : BraidedCategory (quantumGroupCategory (CartanDatum.typeA 1)
        ((CartanDatum.typeA 1).levelRMatrixRoot k ^ (CartanDatum.typeA 1).index)))
      (_ : RightRigidCategory (quantumGroupCategory.integerWeight (CartanDatum.typeA 1)
        ((CartanDatum.typeA 1).levelRMatrixRoot k ^ (CartanDatum.typeA 1).index)).FullSubcategory)
      (θ : 𝟭 (quantumGroupCategory (CartanDatum.typeA 1)
          ((CartanDatum.typeA 1).levelRMatrixRoot k ^ (CartanDatum.typeA 1).index)) ≅
        𝟭 (quantumGroupCategory (CartanDatum.typeA 1)
          ((CartanDatum.typeA 1).levelRMatrixRoot k ^ (CartanDatum.typeA 1).index))),
      quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1)
          ((CartanDatum.typeA 1).levelRMatrixRoot k) θ ∧
        IsModular ℂ (restrictTwist (quantumGroupCategory.integerWeight (CartanDatum.typeA 1)
          ((CartanDatum.typeA 1).levelRMatrixRoot k ^ (CartanDatum.typeA 1).index)) θ) ∧
        rank (quantumGroupCategory.integerWeight (CartanDatum.typeA 1)
          ((CartanDatum.typeA 1).levelRMatrixRoot k ^
            (CartanDatum.typeA 1).index)).FullSubcategory = (k + 2) / 2 := by
  have hco : ((CartanDatum.typeA 1).lacingNumber *
      (k + (CartanDatum.typeA 1).dualCoxeterNumber)).Coprime
        (CartanDatum.typeA 1).index.natAbs := by
    rw [CartanDatum.typeA_lacingNumber le_rfl, CartanDatum.typeA_dualCoxeterNumber,
      CartanDatum.typeA1_index, one_mul]
    exact Nat.coprime_two_right.2 (hk.add_even even_two)
  obtain ⟨b, r, θ, hR, hm⟩ :=
    quantumGroupCategory.exists_isRMatrixRibbon_isModular_restrictTwist_integerWeight
      (CartanDatum.typeA 1) (CartanDatum.isSimple_typeA le_rfl) (fun _ => rfl) k hco
  exact ⟨b, r, θ, hR, hm, quantumGroupCategory.rank_integerWeight_typeA_one_levelRMatrixRoot k⟩

/-- **`PSU(2)_k` is prime when its rank is prime.**  For an odd level `k` such that
`(k + 2) / 2` is a prime number, the subcategory of integer weights of the category of the
quantum group of type `A₁` at the level `k`, with the braiding and the twist restricted from the
R-matrix structure of that category, is a prime modular category of rank `(k + 2) / 2`: the
levels `3`, `5` and `9` give the ranks `2`, `3` and `5`. -/
theorem quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_one (k : ℕ) (hk : Odd k)
    (hp : ((k + 2) / 2).Prime) :
    ∃ (_ : BraidedCategory (quantumGroupCategory (CartanDatum.typeA 1)
        ((CartanDatum.typeA 1).levelRMatrixRoot k ^ (CartanDatum.typeA 1).index)))
      (_ : RightRigidCategory (quantumGroupCategory.integerWeight (CartanDatum.typeA 1)
        ((CartanDatum.typeA 1).levelRMatrixRoot k ^ (CartanDatum.typeA 1).index)).FullSubcategory)
      (θ : 𝟭 (quantumGroupCategory (CartanDatum.typeA 1)
          ((CartanDatum.typeA 1).levelRMatrixRoot k ^ (CartanDatum.typeA 1).index)) ≅
        𝟭 (quantumGroupCategory (CartanDatum.typeA 1)
          ((CartanDatum.typeA 1).levelRMatrixRoot k ^ (CartanDatum.typeA 1).index))),
      quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1)
          ((CartanDatum.typeA 1).levelRMatrixRoot k) θ ∧
        IsPrimeModular ℂ (restrictTwist (quantumGroupCategory.integerWeight (CartanDatum.typeA 1)
          ((CartanDatum.typeA 1).levelRMatrixRoot k ^ (CartanDatum.typeA 1).index)) θ) ∧
        rank (quantumGroupCategory.integerWeight (CartanDatum.typeA 1)
          ((CartanDatum.typeA 1).levelRMatrixRoot k ^
            (CartanDatum.typeA 1).index)).FullSubcategory = (k + 2) / 2 := by
  obtain ⟨b, r, θ, hR, hm, hr⟩ := quantumGroupCategory.exists_isModular_integerWeight_typeA_one k hk
  have hF : IsFusion ℂ (quantumGroupCategory.integerWeight (CartanDatum.typeA 1)
      ((CartanDatum.typeA 1).levelRMatrixRoot k ^ (CartanDatum.typeA 1).index)).FullSubcategory :=
    hm.1.1
  exact ⟨b, r, θ, hR, hm.isPrimeModular_of_prime_rank ℂ
    (fun X _ => IsLocallyFinite.bijective_algebraMap_end ℂ X) (hr ▸ hp), hr⟩

/-- **`PSU(3)_4` is a prime modular category of rank `5`.**  The category of the quantum group
of type `A₂` at the level `4` has a braiding and a twist that are those of the R-matrix, and
its subcategory of integer weights has right duals, such that the subcategory with the
restricted twist is a prime modular category; its rank is `5`. -/
theorem quantumGroupCategory.exists_isPrimeModular_integerWeight_typeA_two_four :
    ∃ (_ : BraidedCategory (quantumGroupCategory (CartanDatum.typeA 2)
        ((CartanDatum.typeA 2).levelRMatrixRoot 4 ^ (CartanDatum.typeA 2).index)))
      (_ : RightRigidCategory (quantumGroupCategory.integerWeight (CartanDatum.typeA 2)
        ((CartanDatum.typeA 2).levelRMatrixRoot 4 ^ (CartanDatum.typeA 2).index)).FullSubcategory)
      (θ : 𝟭 (quantumGroupCategory (CartanDatum.typeA 2)
          ((CartanDatum.typeA 2).levelRMatrixRoot 4 ^ (CartanDatum.typeA 2).index)) ≅
        𝟭 (quantumGroupCategory (CartanDatum.typeA 2)
          ((CartanDatum.typeA 2).levelRMatrixRoot 4 ^ (CartanDatum.typeA 2).index))),
      quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 2)
          ((CartanDatum.typeA 2).levelRMatrixRoot 4) θ ∧
        IsPrimeModular ℂ (restrictTwist (quantumGroupCategory.integerWeight (CartanDatum.typeA 2)
          ((CartanDatum.typeA 2).levelRMatrixRoot 4 ^ (CartanDatum.typeA 2).index)) θ) ∧
        rank (quantumGroupCategory.integerWeight (CartanDatum.typeA 2)
          ((CartanDatum.typeA 2).levelRMatrixRoot 4 ^
            (CartanDatum.typeA 2).index)).FullSubcategory = 5 := by
  have hco : ((CartanDatum.typeA 2).lacingNumber *
      (4 + (CartanDatum.typeA 2).dualCoxeterNumber)).Coprime
        (CartanDatum.typeA 2).index.natAbs := by
    rw [CartanDatum.typeA_lacingNumber one_le_two, CartanDatum.typeA_dualCoxeterNumber,
      CartanDatum.typeA2_index]
    decide
  exact quantumGroupCategory.exists_isRMatrixRibbon_isPrimeModular_restrictTwist_integerWeight
    (CartanDatum.typeA 2) (CartanDatum.isSimple_typeA one_le_two) (fun _ => rfl) 4 hco
    quantumGroupCategory.rank_integerWeight_typeA_two_levelRMatrixRoot_four (by norm_num)

end Tilting
