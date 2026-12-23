import Canon.Lemmas.TensorCat.Suspension.Duals
import Canon.Lemmas.TensorCat.Suspension.ModFiniteSemisimple
import Canon.Lemmas.HigherFusion.Suspension.InclusionEquivalence
import Canon.Lemmas.HigherFusion.Suspension.Presemisimple
import Canon.Lemmas.HigherFusion.Suspension.RelativeDeligne
import Canon.Lemmas.TensorCat.Suspension.UnitSimple
import Canon.TensorCat.Suspension.Statements

/-!
# The suspension of a braided fusion category: proof

* `TensorCat.exists_isFusionTwoCategory_suspension_proved`: the finite semisimple module
  categories of a braided fusion category `B` form the suspension of `B`, a fusion 2-category.

A module category is a right one over `Bᴹᵒᵖ`, the inverse braiding gives the crossed pairings, and
a choice of universal ones (`TensorCat.Suspension.nonempty_products`) gives the monoidal bicategory
`TensorCat.Suspension.Products.monoidalBicategory`. The completion of the delooping compares with
the module categories by separable algebras, and the inclusion of the delooping is a monoidal
homomorphism into this structure (`HigherFusion.Suspension.extension`). The 2-category is finite
semisimple by separable algebras and the finiteness of their isomorphism classes, duals are
categories of module functors into `B`, and the identity of `B` is simple as the unit of `B` is.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TensorCat

open Suspension

variable (k : Type w) [Field k] (B : Type (max u v)) [Category.{v} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]

-- `inferInstanceAs` would abstract a second copy of the auxiliary proof in the statement.
set_option linter.auxLemma false in
/-- **The suspension of a braided fusion category is a fusion 2-category**
(`TensorCat.exists_isFusionTwoCategory_suspension`).

Route: Douglas–Reutter, Construction 2.1.19. Their Proposition 1.3.13 (the idempotent completion of
the delooping is the 2-category of module categories) is
`HigherFusion.Suspension.completion_isEquivalence`, with the factorisation of the inclusion through
it `HigherFusion.Suspension.completionEquiv`; the correspondence of module categories and separable
algebras is `CategoryTheory.Bicategory.SeparableMonad.exists_leftModObj_equivalence`. Their Theorem
1.4.8 (this 2-category is finite semisimple) is
`CategoryTheory.SemisimpleModuleCat.isFiniteSemisimpleTwoCategory`, their Proposition 1.4.5
(presemisimplicity) is `HigherFusion.Suspension.presemisimple`, and that the monoidal product is the
relative Deligne product (Brochier–Jordan–Snyder) is
`HigherFusion.Suspension.nonempty_relativeDeligneTensor`. Departures: Example 1.2.11, on the
delooping before its completion, is not needed, as the module categories themselves are shown to
form a finite semisimple 2-category; the monoidal structure is not induced from the delooping by a
universal property of the completion but built from relative Deligne products
(`TensorCat.Suspension.Products.monoidalBicategory`) and then shown to extend that of the delooping
(`HigherFusion.Suspension.extension`); the duals, which the source leaves implicit, are categories
of module functors into the unit (`TensorCat.Suspension.Products.exists_rightDual`,
`TensorCat.Suspension.Products.exists_leftDual`), and simplicity of the unit is
`TensorCat.Suspension.simple_id_regular_mop`. -/
theorem exists_isFusionTwoCategory_suspension_proved [IsAlgClosed k] [CharZero k]
    [BraidedCategory B] [TensorCat.IsFusion k B] :
    haveI hB := TensorCat.IsLocallyFinite.isIdempotentComplete k B
    haveI : ∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b) := fun x y =>
      exists_isFusionTwoCategory_suspension._proof_1 B hB x y
    letI : Preadditive Bᴹᵒᵖ := mopPreadditive
    letI : Linear k Bᴹᵒᵖ := mopLinear
    haveI : MonoidalPreadditive Bᴹᵒᵖ := mopMonoidalPreadditive
    haveI : MonoidalLinear k Bᴹᵒᵖ := mopMonoidalLinear
    ∃ (_ : LocallyLinear k (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ))
      (M : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ))
      (completion : SeparableMonad (MonoidalSingleObj B) ⥤ᵖ
        SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)
      (d : HigherFusion.DeloopingExtension M),
      completion.IsEquivalence ∧
        (∀ {P Q : SeparableMonad (MonoidalSingleObj B)} {F G : P ⟶ Q} (η θ ζ : F ⟶ G) (c : k),
          (ζ.hom : (F.X : B) ⟶ G.X) = (η.hom : (F.X : B) ⟶ G.X) + c • θ.hom →
            completion.map₂ ζ = completion.map₂ η + c • completion.map₂ θ) ∧
        Nonempty (Bicategory.Equivalence d.extension.toPseudofunctor
          ((HigherFusion.Suspension.completionInclusion B).comp completion)) ∧
        Nonempty (RelativeDeligneTensor M) ∧ IsFusionTwoCategory k M ∧
        Bicategory.Presemisimple k (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ) := by
  let _ : Preadditive Bᴹᵒᵖ := mopPreadditive
  let _ : Linear k Bᴹᵒᵖ := mopLinear
  have : MonoidalPreadditive Bᴹᵒᵖ := mopMonoidalPreadditive
  have : MonoidalLinear k Bᴹᵒᵖ := mopMonoidalLinear
  have : (unmopFunctor B).Additive := ⟨rfl⟩
  have : (unmopFunctor B).Linear k := ⟨fun _ _ => rfl⟩
  have : TensorCat.IsMultifusion k Bᴹᵒᵖ := TensorCat.IsMultifusion.mop k
  let _ := reverseBraiding B
  obtain ⟨P⟩ := nonempty_products.{w, v, u} k B
  have hl : LocallyLinear k (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ) :=
    SemisimpleModuleCat.locallyLinear
  have hf := SemisimpleModuleCat.isFiniteSemisimpleTwoCategory.{w, v, u} (k := k) (A := Bᴹᵒᵖ)
  have := TensorCat.IsLocallyFinite.isIdempotentComplete k B
  have : ∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b) := fun _ _ =>
    inferInstanceAs (IsIdempotentComplete B)
  have := TensorCat.IsLocallyFinite.isIdempotentComplete k Bᴹᵒᵖ
  have : ∀ a b : MonoidalSingleObj Bᴹᵒᵖᴹᵒᵖ, IsIdempotentComplete (a ⟶ b) := fun a b =>
    inferInstanceAs (IsIdempotentComplete
      ((show Bicategory.MonoidalDelooping Bᴹᵒᵖ from a) ⟶ b))
  have := TensorCat.IsMultitensor.hasCoequalizers k Bᴹᵒᵖ
  have := TensorCat.IsMultitensor.preservesColimits_tensorLeft k (C := Bᴹᵒᵖ)
  have := TensorCat.IsMultitensor.preservesColimits_tensorRight k (C := Bᴹᵒᵖ)
  exact ⟨hl, P.monoidalBicategory, HigherFusion.Suspension.completion.{w, v, u} k B,
    HigherFusion.Suspension.deloopingExtension.{w, v, u} k B P,
    HigherFusion.Suspension.completion_isEquivalence.{w, v, u} k B,
    fun η θ ζ c h => HigherFusion.Suspension.completion_map₂_add_smul.{w, v, u} k B η θ ζ c h,
    ⟨HigherFusion.Suspension.completionEquiv.{w, v, u} k B⟩,
    HigherFusion.Suspension.nonempty_relativeDeligneTensor.{w, v, u} k B P,
    { isLinear := HigherFusion.Suspension.isLinear_monoidalBicategory P
      isFiniteSemisimpleTwoCategory := hf
      exists_rightDual := fun X => P.exists_rightDual.{w, v, u} hf X
      exists_leftDual := fun X => P.exists_leftDual.{w, v, u} hf X
      simple_unit := simple_id_regular_mop k B },
    HigherFusion.Suspension.presemisimple hf⟩

end TensorCat
