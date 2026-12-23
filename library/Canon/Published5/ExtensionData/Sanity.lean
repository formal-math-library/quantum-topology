/-
Tests of extension data.
-/
import Canon.Lemmas.Published5.ExtensionDataOf
import Canon.Lemmas.TensorCat.GradedExtension.SignTwistExample
import Canon.Lemmas.TensorCat.Picard.InvertibleSemisimple
import Canon.Lemmas.TensorCat.Picard.ScalarAutomorphisms
import Canon.Published5.GluedExtension

/-!
# Tests of extension data

Every graded extension has extension data, whose bimodule categories are its components. In all
extension data the bimodule categories are invertible, so none of them is zero, and the left and the
right unit isomorphism agree on the unit object.
-/

noncomputable section

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]

/-- Every graded extension has extension data, given by its components. -/
theorem exists_component_eq (E : GradedExtension C G) :
    ∃ D : ExtensionData C G, D.component = E.component :=
  ⟨.ofExtension E, rfl⟩

namespace ExtensionData

variable (D : ExtensionData C G)

/-- The bimodule categories are invertible, the inverse being that of the inverse degree. -/
theorem isInvertible_component (g : G) : (D.component g).IsInvertible := by
  obtain ⟨J, ⟨η₁⟩, ⟨η₂⟩⟩ :=
    FinBimodCat.exists_inverse_of_isEquivalence D.unit D.unit_isEquivalence
  have hJ : J.toFunctor.IsEquivalence := Functor.IsEquivalence.mk' D.unit.toFunctor
    (FinBimodCat.toFunctorIso η₂).symm (FinBimodCat.toFunctorIso η₁)
  exact ⟨D.component g⁻¹, ⟨(D.product (mul_inv_cancel g)).postcomp J hJ⟩,
    ⟨(D.product (inv_mul_cancel g)).postcomp J hJ⟩⟩

/-- Over a fusion category the bimodule categories are semisimple, as in the source. -/
theorem isSemisimple_component (hC : IsFusion k C.carrier) (g : G) :
    IsSemisimple (D.component g).carrier :=
  (D.isInvertible_component g).isSemisimple hC

/-- None of the bimodule categories is zero. -/
theorem exists_not_isZero [Simple (𝟙_ C.carrier)] (g : G) :
    ∃ x : (D.component g).carrier, ¬ IsZero x :=
  (D.isInvertible_component g).exists_not_isZero

/-- The left and the right unit isomorphism agree on the unit object `e` of `C`: the isomorphisms
`e ≅ 𝟙 ⊙ e ≅ e ⊠ e` and `e ≅ e ⊙ 𝟙 ≅ e ⊠ e` are equal. -/
theorem leftUnit_unit :
    (λₗ (D.unit.toFunctor.obj (𝟙_ C.carrier))).inv ≫
        (D.leftUnit (𝟙_ C.carrier) (D.unit.toFunctor.obj (𝟙_ C.carrier))).hom =
      (ρᵣ (D.unit.toFunctor.obj (𝟙_ C.carrier))).inv ≫
        (D.rightUnit (D.unit.toFunctor.obj (𝟙_ C.carrier)) (𝟙_ C.carrier)).hom := by
  let e := D.unit.toFunctor.obj (𝟙_ C.carrier)
  let l : ((D.mul (one_mul 1)).obj e).obj e ≅ e := (D.leftUnit (𝟙_ C.carrier) e).symm ≪≫ λₗ e
  let r : ((D.mul (one_mul 1)).obj e).obj e ≅ e := (D.rightUnit e (𝟙_ C.carrier)).symm ≪≫ ρᵣ e
  let T : IdempotentUnit (D.component 1).carrier := { D.familyUnit.one with unitIso := r }
  let a := (D.assoc (one_mul 1) (one_mul 1) (one_mul 1) (one_mul 1)).iso e e e
  have h : a.inv ≫ ((D.mul (one_mul 1)).map r.hom).app e =
      ((D.mul (one_mul 1)).obj e).map l.hom := by
    have h₁ : ((D.mul (one_mul 1)).map (D.rightUnit e (𝟙_ C.carrier)).hom).app e ≫ a.hom =
        ((D.product (one_mul 1)).functor.balancing e (𝟙_ C.carrier) e).hom ≫
          ((D.mul (one_mul 1)).obj e).map (D.leftUnit (𝟙_ C.carrier) e).hom :=
      D.triangle (one_mul 1) e (𝟙_ C.carrier) e
    rw [Iso.inv_comp_eq, ← cancel_epi
        (((D.mul (one_mul 1)).map (D.rightUnit e (𝟙_ C.carrier)).hom).app e), reassoc_of% h₁,
      ← Functor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp]
    have h₂ : (D.rightUnit e (𝟙_ C.carrier)).hom ≫ r.hom = (ρᵣ e).hom := Iso.hom_inv_id_assoc _ _
    have h₃ : (D.leftUnit (𝟙_ C.carrier) e).hom ≫ l.hom = (λₗ e).hom := Iso.hom_inv_id_assoc _ _
    rw [h₂, h₃]
    exact ((D.product (one_mul 1)).functor.triangle e e).symm
  have h' : (T.leftUnitor e).hom = l.hom :=
    T.fullyFaithfulLeft.map_injective ((T.map_leftUnitor e).trans h)
  have h'' : r.hom = l.hom := T.leftUnitor_unit.symm.trans h'
  exact congrArg Iso.inv (Iso.ext h''.symm)

end ExtensionData

end Published5

end
