/-
Equivalences of pseudofunctors to the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.Bicategory.StrongTransEquivalence
import Canon.Lemmas.StatementNotions.Dicategory.CompanionSquares

/-!
# Equivalences of pseudofunctors from isomorphisms of 0-cells

An isomorphism of 0-cells of a dicategory object gives an equivalence in the homotopy 2-category. So
a pseudonatural transformation with such components is an equivalence of pseudofunctors.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.equivalenceOfIso`: the equivalence of pseudofunctors with a
  given transformation, whose components are given by isomorphisms of 0-cells.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory HoCat
open scoped Pseudofunctor.StrongTrans

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b : HomotopyTwoCategory C}

/-- The 1-morphisms of inverse isomorphisms of 0-cells are inverse up to isomorphism. -/
theorem nonempty_iso_companionHom (φ : a.cell ≅ b.cell) :
    Nonempty (𝟙 a ≅ companionHom φ.hom ≫ companionHom φ.inv) :=
  oneClass_eq_iff.1 (((oneClass_companionOne_id a.cell).symm.trans
    (congrArg (fun ψ => oneClass (companionOne ψ)) φ.hom_inv_id.symm)).trans
      (oneClass_companionOne_comp φ.hom φ.inv))

variable {B : Type*} [Bicategory B] {F G : B ⥤ᵖ HomotopyTwoCategory C}

/-- A transformation whose components are given by isomorphisms has an inverse. -/
theorem exists_inverse (θ : F ⟶ G) (φ : ∀ X, (F.obj X).cell ≅ (G.obj X).cell)
    (h : ∀ X, θ.app X = companionHom (φ X).hom) :
    ∃ θ' : G ⟶ F, Nonempty (𝟙 F ≅ θ ≫ θ') ∧ Nonempty (θ' ≫ θ ≅ 𝟙 G) := by
  obtain ⟨app, naturality, h₁, h₂, h₃⟩ := θ
  obtain rfl : app = fun X => companionHom (φ X).hom := funext h
  let e := Pseudofunctor.equivalenceOfApp (F := F) (G := G) (fun X => .mkOfAdjointifyCounit
    (nonempty_iso_companionHom (φ X)).some (nonempty_iso_companionHom (φ X).symm).some.symm)
      naturality h₁ h₂ h₃
  exact ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

/-- The equivalence of pseudofunctors with the transformation `θ`, whose components are given by
isomorphisms `φ` of 0-cells. -/
def equivalenceOfIso (θ : F ⟶ G) (φ : ∀ X, (F.obj X).cell ≅ (G.obj X).cell)
    (h : ∀ X, θ.app X = companionHom (φ X).hom) : F ≌ G :=
  .mkOfAdjointifyCounit (exists_inverse θ φ h).choose_spec.1.some
    (exists_inverse θ φ h).choose_spec.2.some

end StatementNotions.HomotopyTwoCategory
