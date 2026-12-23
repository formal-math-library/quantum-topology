import Canon.Other.Proofs.Lemmas.Category.Fusion.FusionTableSplitting
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.FusionRules
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Integer
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The fusion tables of `SU(2)_k` and `PSU(2)_k`

`SU(2)_1`, `SU(2)_2` and `SU(2)_4` have the tables of `ℤ/2`, of Ising and of `SU(2)` at level four,
and `PSU(2)_k` at `k = 3, 5, 7, 9` has the table of the even spins.

## Main results

* `Canon.Sl2Level.finrank_hom_tensor`, `Canon.Sl2Level.finrank_hom_integerObj_tensor`.
* `Canon.Sl2Level.hasFusionTable_of_eq`, `Canon.Sl2Level.hasFusionTable_integer_of_eq`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.Sl2Level

variable {k : ℕ}

/-- The dimensions of the spaces of morphisms into products of simple objects. -/
theorem finrank_hom_tensor (a b c : Fin (k + 1)) :
    (Module.finrank ℂ (simpleObj k c ⟶ simpleObj k a ⊗ simpleObj k b) : ℤ) =
      fusionVector k a b c := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Sl2Level k)
  have := (isSplittingFamily k).simple c
  rw [← multiplicity_simpleObj_tensor, multiplicity_eq_finrank_hom,
    HomFinrank.finrank_hom_congr (SimpleClass.rep_mk (simpleObj k c)).some (Iso.refl _)]

/-- The dimensions of the spaces of morphisms into products of simple objects of `PSU(2)_k`. -/
theorem finrank_hom_integerObj_tensor (a b c : Fin (k / 2 + 1)) :
    (Module.finrank ℂ (integerObj c ⟶ integerObj a ⊗ integerObj b) : ℤ) =
      fusionVector k (2 * a) (2 * b) (2 * c) :=
  (congrArg Nat.cast (InducedCategory.homLinearEquiv (R := ℂ)).finrank_eq).trans
    (finrank_hom_tensor (k := k) ⟨2 * a, by omega⟩ ⟨2 * b, by omega⟩ ⟨2 * c, by omega⟩)

/-- `SU(2)_k` has the tables equal to its fusion coefficients in some order of the weights. -/
theorem hasFusionTable_of_eq {T : Fin (k + 1) → Fin (k + 1) → Fin (k + 1) → ℕ}
    (σ : Equiv.Perm (Fin (k + 1)))
    (hT : ∀ a b c : Fin (k + 1), fusionVector k (σ a) (σ b) (σ c) = T a b c) :
    HasFusionTable
      (fun a b c : SimpleClass (Sl2Level k) => multiplicity ℂ (a.rep ⊗ b.rep) c) T := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Sl2Level k)
  obtain ⟨e, he⟩ := (isSplittingFamily k).hasFusionTable
    (T := fun i j l => Module.finrank ℂ (simpleObj k l ⟶ simpleObj k i ⊗ simpleObj k j))
    fun _ _ _ => rfl
  refine ⟨σ.trans e, fun i j l => ?_⟩
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, he]
  exact_mod_cast (finrank_hom_tensor (σ i) (σ j) (σ l)).trans (hT i j l)

/-- `PSU(2)_k` has a table equal to its fusion coefficients. -/
theorem hasFusionTable_integer_of_eq
    {T : Fin (k / 2 + 1) → Fin (k / 2 + 1) → Fin (k / 2 + 1) → ℕ}
    (hT : ∀ a b c : Fin (k / 2 + 1), fusionVector k (2 * a) (2 * b) (2 * c) = T a b c) :
    HasFusionTable (fun a b c : SimpleClass (integer k).prop.FullSubcategory =>
      multiplicity ℂ (a.rep ⊗ b.rep) c) T := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := (integer k).prop.FullSubcategory)
  exact isSplittingFamily_integerObj.hasFusionTable fun i j l => by
    exact_mod_cast (finrank_hom_integerObj_tensor i j l).trans (hT i j l)

/-- `SU(2)_1` has the table of `ℤ/2`. -/
theorem hasFusionTable_one : HasFusionTable
    (fun a b c : SimpleClass (Sl2Level 1) => multiplicity ℂ (a.rep ⊗ b.rep) c)
    (primeFusionTable 1).2 :=
  hasFusionTable_of_eq (T := cyclicFusion 2) (Equiv.refl _) (by decide)

/-- `SU(2)_2` has the table of Ising. -/
theorem hasFusionTable_two : HasFusionTable
    (fun a b c : SimpleClass (Sl2Level 2) => multiplicity ℂ (a.rep ⊗ b.rep) c)
    (primeFusionTable 3).2 :=
  hasFusionTable_of_eq (T := isingFusion) (Equiv.swap 1 2) (by decide)

/-- `SU(2)_4` has its table among the twelve. -/
theorem hasFusionTable_four : HasFusionTable
    (fun a b c : SimpleClass (Sl2Level 4) => multiplicity ℂ (a.rep ⊗ b.rep) c)
    (primeFusionTable 9).2 :=
  hasFusionTable_of_eq (T := suTwoLevelFourFusion)
    ⟨![0, 4, 2, 1, 3], ![0, 3, 2, 4, 1], by decide, by decide⟩ (by decide +kernel)

/-- `PSU(2)_3` has the table of the even spins. -/
theorem hasFusionTable_integer_three : HasFusionTable
    (fun a b c : SimpleClass (integer 3).prop.FullSubcategory => multiplicity ℂ (a.rep ⊗ b.rep) c)
    (primeFusionTable 0).2 :=
  hasFusionTable_integer_of_eq (k := 3) (T := evenSpinFusion 3) (by decide)

/-- `PSU(2)_5` has the table of the even spins. -/
theorem hasFusionTable_integer_five : HasFusionTable
    (fun a b c : SimpleClass (integer 5).prop.FullSubcategory => multiplicity ℂ (a.rep ⊗ b.rep) c)
    (primeFusionTable 4).2 :=
  hasFusionTable_integer_of_eq (k := 5) (T := evenSpinFusion 5) (by decide +kernel)

/-- `PSU(2)_7` has the table of the even spins. -/
theorem hasFusionTable_integer_seven : HasFusionTable
    (fun a b c : SimpleClass (integer 7).prop.FullSubcategory => multiplicity ℂ (a.rep ⊗ b.rep) c)
    (primeFusionTable 7).2 :=
  hasFusionTable_integer_of_eq (k := 7) (T := evenSpinFusion 7) (by decide +kernel)

/-- `PSU(2)_9` has the table of the even spins. -/
theorem hasFusionTable_integer_nine : HasFusionTable
    (fun a b c : SimpleClass (integer 9).prop.FullSubcategory => multiplicity ℂ (a.rep ⊗ b.rep) c)
    (primeFusionTable 10).2 :=
  hasFusionTable_integer_of_eq (k := 9) (T := evenSpinFusion 9) (by decide +kernel)

end Canon.Sl2Level

end
