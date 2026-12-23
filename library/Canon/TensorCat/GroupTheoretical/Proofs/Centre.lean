/-
The centre of a group-theoretical fusion category has a Lagrangian subcategory.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.DualVecG
import Canon.Lemmas.TensorCat.MoritaCentre.Bridge
import Canon.Lemmas.TensorCat.PointedVecG
import Canon.TensorCat.GroupTheoretical.Statements

/-!
# The centre of a group-theoretical fusion category has a Lagrangian subcategory

The centre of a pointed fusion category has a Lagrangian subcategory (Proposition 9.13.5 of
Etingof, Gelaki, Nikshych and Ostrik), transported along Morita invariance of the centre.

* `FurtherNotions.exists_isLagrangianSubcategory_of_isPointed`: pointed fusion categories.
* `FurtherNotions.exists_isLagrangianSubcategory_of_isGroupTheoretical`: group-theoretical ones.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

namespace FurtherNotions

open TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- The centre of a pointed fusion category has a Lagrangian subcategory: the category is tensor
equivalent to some `Vec_G^ω`, and the central objects of degree one of `Vec_G^ω` form one. -/
theorem exists_isLagrangianSubcategory_of_isPointed {D : Type u₁} [Category.{v₁} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D] (hD : TensorCat.IsPointed D)
    [Preadditive (DrinfeldCenter D)] [Linear k (DrinfeldCenter D)]
    (h : DrinfeldCenter.IsInherited k D) :
    ∃ E : ObjectProperty (DrinfeldCenter D), IsLagrangianSubcategory k E := by
  obtain ⟨D₀, _, _, _, _, _, e₀⟩ := exists_small_isFusion_isTensorEquivalent.{w, v₁, 0} k D
  obtain ⟨G, _, _, ω, e⟩ := exists_isTensorEquivalent_vecG_of_isPointed (k := k)
    (TensorCat.IsPointed.of_isTensorEquivalent e₀ hD)
  exact exists_isLagrangianSubcategory_of_isBraidedEquivalent
    (DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent h
      (DrinfeldCenter.isInherited k (VecG k ω)) (e.trans e₀).symm)
    ⟨_, VecG.isLagrangianSubcategory_centerDegreeOne⟩

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The centre of a group-theoretical fusion category has a Lagrangian subcategory: it is braided
equivalent to the centre of a pointed fusion category. -/
theorem exists_isLagrangianSubcategory_of_isGroupTheoretical
    (hC : TensorCat.IsGroupTheoretical k C) :
    ∃ E : ObjectProperty (DrinfeldCenter C), IsLagrangianSubcategory k E := by
  obtain ⟨_, D, _, _, _, _, _, hD, hCD⟩ := hC
  obtain ⟨M, _, _, _, _, _, _, _, hM, e⟩ :=
    MoritaCentre.exists_indecomposable_of_isMoritaEquivalent hCD
  obtain ⟨m, hm⟩ := not_forall.1 hM.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have := DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k C M
  have := DoubleCentralizer.monoidalLinear_moduleEnd_mop k C M
  exact exists_isLagrangianSubcategory_of_isBraidedEquivalent
    ((DoubleCentralizer.isBraidedEquivalent_center_moduleEnd_mop k C M m hm).trans
      (DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent (DrinfeldCenter.isInherited k D)
        (DrinfeldCenter.isInherited k (ModuleEnd k C M)ᴹᵒᵖ) e).symm)
    (exists_isLagrangianSubcategory_of_isPointed hD (DrinfeldCenter.isInherited k D))

end FurtherNotions

namespace TensorCat

/-- The Drinfeld centre of a group-theoretical fusion category has a Lagrangian subcategory, for
the linear structure that the centre inherits from the category. A fusion category `C` is
group-theoretical if, for some finite group `G`, it is tensor equivalent to the dual of `Vec_G^ω`
with respect to an indecomposable finite semisimple module category, with composition as tensor
product.

Route: for Proposition 9.13.8 the book refers to Drinfeld, Gelaki, Nikshych and Ostrik
(Theorem 4.8), but the direction claimed here holds without the integrality assumed there and is
proved as in Corollary 9.13.6 and Proposition 9.13.5. The centre of a
group-theoretical category is the centre of a pointed one by Morita invariance (Theorem 8.12.3, of
which only this direction is needed), which is the double centralizer theorem
`TensorCat.DoubleCentralizer.isBraidedEquivalent_center_moduleEnd_mop` for the module category of
the Morita equivalence (`TensorCat.MoritaCentre.exists_indecomposable_of_isMoritaEquivalent`). A
pointed fusion category is some `Vec_G^ω` (`TensorCat.exists_isTensorEquivalent_vecG_of_isPointed`),
whose centre contains the copy of `Rep(G)` of Proposition 8.23.11, the central objects of degree one
(`TensorCat.VecG.isLagrangianSubcategory_centerDegreeOne`). Departure: that this copy is its own
centralizer is computed from the double braiding with the regular representation, not from
Frobenius–Perron dimensions, so Corollary 8.21.7 is not used. In the last part the
hypothesis makes `C` tensor equivalent to a dual of `Vec_G^ω` with composition as tensor product
(`FurtherNotions.isTensorEquivalent_dualTensorCat_of_mop`). That it is group-theoretical is read off its
centre (`FurtherNotions.isGroupTheoretical_of_dual_vecG`): this is the centre of `Vec_G^ω` with the
reversed braiding, and a Lagrangian subcategory makes a fusion category group-theoretical
(`TensorCat.GroupTheoretical.exists_vecG_dual`), the other half of Corollary 9.13.6. -/
theorem exists_isLagrangianSubcategory_drinfeldCenter_proved {k : Type w} [Field k]
    [IsAlgClosed k] [CharZero k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      (IsGroupTheoretical k C →
        ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
          DrinfeldCenter.IsInherited k C →
            ∃ E : ObjectProperty (DrinfeldCenter C), IsLagrangianSubcategory k E) ∧
      ∀ (G : Type) [Group G] [Finite G] (ω : mulCocycles₃ G kˣ),
        IsFusionMoritaEquivalent k (VecG k ω) Cᴹᵒᵖ → IsGroupTheoretical k C := by
  refine ⟨⟨inferInstance, inferInstance, DrinfeldCenter.isInherited k C⟩, fun hC _ _ hZ => ?_,
    fun G _ _ ω h => ?_⟩
  · obtain rfl := hZ.preadditive_eq
    obtain rfl := DrinfeldCenter.IsInherited.linear_eq hZ
    exact FurtherNotions.exists_isLagrangianSubcategory_of_isGroupTheoretical C hC
  · obtain ⟨-, -, M, _, _, _, _, _, _, _, hM, e⟩ := h
    exact FurtherNotions.isGroupTheoretical_of_dual_vecG C ω M hM.1
      (FurtherNotions.isTensorEquivalent_dualTensorCat_of_mop e)

end TensorCat
