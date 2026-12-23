/-
Composites of derived tensor functors of p-DG bimodules.
-/
import Canon.Lemmas.Published5.PDGTensorAssoc
import Canon.Lemmas.Published5.PDGTensorFlat
import Canon.Published5.PDGDerivedTensorMap

/-!
# Composites of derived tensor functors

The composite of the derived tensor functors of two p-DG bimodules `Y` and `X` is the derived tensor
functor of the bimodule `pX ⊗_B Y`, where `pX` is the bar resolution of the bimodule `X`.

## Main definitions

* `Published5.PDG.derivedTensorTensorIso`: the composite of two derived tensor functors.
-/

noncomputable section

open CategoryTheory

namespace Published5.PDG

open _root_.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B C : Alg k p δ}

/-- On homotopy categories the tensor functor of `X ⊗_B Y` is that of `Y` followed by that of
`X`. -/
def homotopyTensorTensorIso (X : Bimodule A B) (Y : Bimodule B C) :
    homotopyTensor (tensorBimodule X Y) ≅ homotopyTensor Y ⋙ homotopyTensor X :=
  CategoryTheory.Quotient.natIsoLift _
    (Functor.isoWhiskerRight (tensorTensorIso X Y) (toHomotopy A))

/-- The natural map from the composite of two derived tensor functors to the tensor functor. -/
def derivedTensorCompCounit (P : Bimodule A B) (Y : Bimodule B C) :
    derivedQ C ⋙ derivedTensor Y ⋙ derivedTensor P ⟶
      homotopyTensor (tensorBimodule P Y) ⋙ derivedQ A :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (derivedTensorCounit Y) (derivedTensor P) ≫
    (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (homotopyTensor Y) (derivedTensorCounit P) ≫
        (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (homotopyTensorTensorIso P Y).inv (derivedQ A)

section Flat

variable {P : Bimodule A B} (hP : quasiIso B ≤ (quasiIso A).inverseImage (homotopyTensor P))

include hP

/-- If `P ⊗_B -` preserves quasi-isomorphisms, the composite is a left derived functor. -/
theorem isLeftDerivedFunctor_derivedTensor_comp (Y : Bimodule B C) :
    (derivedTensor Y ⋙ derivedTensor P).IsLeftDerivedFunctor (derivedTensorCompCounit P Y)
      (quasiIso C) := by
  obtain ⟨R, ε, hε, hR⟩ := Checks.PDGResolution.exists_homotopy_resolution C
  have h₁ := isIso_derivedTensorCounit hP
  refine Functor.isLeftDerivedFunctor_of_isIso_app (derivedQ C) (quasiIso C) ε hε _ _ fun N => ?_
  have h₂ := isIso_derivedTensorCounit_app Y (hR N)
  dsimp [derivedTensorCompCounit]
  infer_instance

/-- If `P ⊗_B -` preserves quasi-isomorphisms, the derived tensor functor of `P ⊗_B Y` is that of
`Y` followed by that of `P`. -/
def flatTensorTensorIso (Y : Bimodule B C) :
    derivedTensor (tensorBimodule P Y) ≅ derivedTensor Y ⋙ derivedTensor P :=
  haveI := isLeftDerivedFunctor_derivedTensor_comp hP Y
  Functor.leftDerivedUnique _ _ (derivedTensorCounit (tensorBimodule P Y))
    (derivedTensorCompCounit P Y) (quasiIso C)

end Flat

/-- The bar resolution of a module, as a module. -/
def barModule (M : Mod B) : Mod B :=
  ((barResolution B).obj (toDerived M)).as

/-- The map from the bar resolution to the module, which is unique up to homotopy. -/
def barModuleHom (M : Mod B) : barModule M ⟶ M :=
  (toHomotopy B).preimage ((barResolutionAdjunction B).counit.app ((toHomotopy B).obj M))

/-- It is the natural map of the bar resolution. -/
theorem toHomotopy_map_barModuleHom (M : Mod B) : (toHomotopy B).map (barModuleHom M) =
    (barResolutionAdjunction B).counit.app ((toHomotopy B).obj M) :=
  (toHomotopy B).map_preimage _

/-- It is a quasi-isomorphism. -/
theorem isQuasiIso_barModuleHom (M : Mod B) : IsQuasiIso (barModuleHom M) := by
  have h := (barResolutionAdjunction B).isIso_map_counit (quasiIso B) ((toHomotopy B).obj M)
  rw [← toHomotopy_map_barModuleHom] at h
  exact (Checks.PDGDerived.isIso_toDerivedMap_iff _).1 h

/-- Tensoring with the bar resolution of a bimodule preserves quasi-isomorphisms. -/
theorem quasiIso_le_homotopyTensor_barModule (X : Bimodule A B) :
    quasiIso B ≤ (quasiIso A).inverseImage (homotopyTensor (barModule X)) := by
  rintro M N _ ⟨f, hf, rfl⟩
  exact ⟨tensorHom (𝟙 (barModule X)) f, isQuasiIso_tensorHom_of_leftOrthogonal
    ((barResolutionAdjunction _).leftOrthogonal_obj_of_isLocalization (quasiIso _) _) hf, rfl⟩

/-- The natural isomorphism from the derived tensor functor of `pX ⊗_B Y`, where `pX` is the bar
resolution of the bimodule `X`, to the composite of the derived tensor functors of `Y` and `X`.

See more: qi-hopfological-algebra p.40
Convention: in the setting of p-DG algebras, which are the `H`-module algebras for the Hopf algebra `H = k[∂]/(∂^p)`. -/
def derivedTensorTensorIso (X : Bimodule A B) (Y : Bimodule B C) :
    derivedTensor (tensorBimodule (barModule X) Y) ≅ derivedTensor Y ⋙ derivedTensor X :=
  flatTensorTensorIso (quasiIso_le_homotopyTensor_barModule X) Y ≪≫
    Functor.isoWhiskerLeft (derivedTensor Y)
      (derivedTensorMapIso (barModuleHom X) (isQuasiIso_barModuleHom X)).1

end Published5.PDG
