import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.FullSubcategory
import Canon.Other.Proofs.Lemmas.Category.Splitting.FamilyCongr
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.LevelCategory
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Parity
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightsIn

/-!
# The integer-spin subcategory of `SU(2)_k`

The images of the tilting modules with weights in the root lattice form the fusion subcategory
`PSU(2)_k` of `SU(2)_k`, split by the simple objects of even weight.

## Main definitions and results

* `Canon.Sl2Level.integer`, `Canon.Sl2Level.integerObj`.
* `Canon.Sl2Level.isSplittingFamily_integerObj`, `Canon.Sl2Level.integer_isLevelCategory`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.Sl2Level

open LusztigSpecialisation
open CartanDatum (typeA)

variable (k : ℕ)

/-- The tilting modules with weights in the root lattice. -/
abbrev integerTilting : ObjectProperty (Tilting k) :=
  weightsIn (typeA 1) (param k) ((typeA 1).rootWeights : Set (Fin 1 → ℤ))

instance : (integerTilting k).IsMonoidal :=
  weightsIn_isMonoidal (D := typeA 1) (ζ := param k) (typeA 1).rootWeights

instance : HasFiniteBiproducts (Tilting k) :=
  tiltingModules_hasFiniteBiproducts (D := typeA 1) (ζ := param k)

/-- The splitting family, as images of the Weyl modules. -/
theorem isSplittingFamily_proj :
    IsSplittingFamily ℂ fun a : Fin (k + 1) =>
      (proj k).obj (weyl k a (Nat.lt_succ_of_lt a.2)) :=
  isSplittingFamily k

/-- A Weyl module with a weight outside the root lattice maps to no module with weights in it. -/
theorem hom_eq_zero_of_not_integerTilting (a : Fin (k + 1)) (X : Tilting k)
    (hX : integerTilting k X) (ha : ¬ integerTilting k (weyl k a (Nat.lt_succ_of_lt a.2)))
    (f : weyl k a (Nat.lt_succ_of_lt a.2) ⟶ X) : f = 0 :=
  hom_eq_zero_of_weightsIn
    (fun _ => weightSpace_weyl_eq_bot
      (Nat.not_even_iff_odd.1 fun h => ha (weightsIn_weyl_of_even h))) hX f

/-- `PSU(2)_k`: the images of the tilting modules with weights in the root lattice. -/
def integer : TensorSubcategory (Sl2Level k) :=
  NegligibleQuotient.imageSubcategory (integerTilting k) (isSplittingFamily_proj k)
    (fun _ _ f h => weightsIn_biproduct _ f h) (hom_eq_zero_of_not_integerTilting k)
    fun _ h => weightsIn_rightDual _ h

instance : IsFusionCategory ℂ (integer k).prop.FullSubcategory :=
  (integer k).isFusionCategory ℂ

/-- `PSU(2)_k` is the category of `sl₂` at the level `k + 2` with the weights of the root
lattice. -/
theorem integer_isLevelCategory :
    IsLevelCategory (typeA 1) (k + 2) (typeA 1).rootWeights
      (integer k).prop.FullSubcategory :=
  ⟨CartanDatum.isSimple_fin_one _, ⟨0, rfl⟩, zero_mem_fundamentalAlcove k,
    fun _ hμ _ hν => add_mem hμ hν,
    inferInstance, inferInstance, inferInstance, inferInstance, (tilting_isLevelStructure k).1,
    (tilting_isLevelStructure k).2,
    NegligibleQuotient.isQuotientSubcategory_imageSubcategory _ (isSplittingFamily_proj k)
      (fun _ _ f h => weightsIn_biproduct _ f h) (hom_eq_zero_of_not_integerTilting k)
      fun _ h => weightsIn_rightDual _ h⟩

variable {k}

/-- The simple object of weight `2 b` in `PSU(2)_k`. -/
def integerObj (b : Fin (k / 2 + 1)) : (integer k).prop.FullSubcategory :=
  ⟨simpleObj k ⟨2 * b, by omega⟩, weyl k (2 * b) (by omega),
    weightsIn_weyl_of_even (even_two_mul _), ⟨Iso.refl _⟩⟩

/-- The simple objects of even weight split `PSU(2)_k`. -/
theorem isSplittingFamily_integerObj :
    IsSplittingFamily ℂ (integerObj : Fin (k / 2 + 1) → (integer k).prop.FullSubcategory) := by
  have h := NegligibleQuotient.isSplittingFamily_imageSubcategory (integerTilting k)
    (isSplittingFamily_proj k) (fun _ _ f h => weightsIn_biproduct _ f h)
    (hom_eq_zero_of_not_integerTilting k) fun _ h => weightsIn_rightDual _ h
  let e : Fin (k / 2 + 1) ≃
      {a : Fin (k + 1) // integerTilting k (weyl k a (Nat.lt_succ_of_lt a.2))} :=
    { toFun := fun b => ⟨⟨2 * b, by omega⟩, weightsIn_weyl_of_even (even_two_mul _)⟩
      invFun := fun a => ⟨(a.1 : ℕ) / 2, by omega⟩
      left_inv := fun b => Fin.ext (by simp)
      right_inv := fun a => Subtype.ext (Fin.ext
        (Nat.two_mul_div_two_of_even (weightsIn_weyl_iff.1 a.2))) }
  exact h.of_equiv_iso e fun _ => Iso.refl _

end Canon.Sl2Level

end
