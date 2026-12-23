/-
Maps of derived tensor functors of p-DG bimodules.
-/
import Canon.Lemmas.Checks.PDG.DerivedTensor
import Canon.Lemmas.Checks.PDG.InductionClass
import Canon.Lemmas.Published5.PDGDerivedTensorValue
import Canon.Lemmas.Published5.PDGTensorQuasiIso
import Canon.Lemmas.Published5.PDGTensorRegular

/-!
# Maps of bimodules and derived tensor functors

A map `μ` of p-DG bimodules gives a natural map `μ^L` of their derived tensor functors.  It is an
isomorphism exactly if `μ` is a quasi-isomorphism.

## Main definitions

* `Published5.PDG.derivedTensorMap μ`: the natural map `μ^L`.
* `Published5.PDG.derivedTensorMapIso μ`: the isomorphism given by a quasi-isomorphism `μ`.
-/

noncomputable section

open CategoryTheory

namespace Published5.PDG

open _root_.PDG

universe u

section Homotopy

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- The natural map of tensor functors on homotopy categories that a map of bimodules gives. -/
def homotopyTensorMap {X Y : Bimodule A B} (μ : X ⟶ Y) : homotopyTensor X ⟶ homotopyTensor Y :=
  CategoryTheory.Quotient.natTransLift _ (Functor.whiskerRight (tensorFunctor.map μ) (toHomotopy A))

end Homotopy

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  {X Y : Bimodule A B} (μ : X ⟶ Y)

/-- The natural map `μ^L` of derived tensor functors that a map `μ : X → Y` of bimodules gives: it
is `μ ⊗_B -` on the bar resolutions.

See more: khovanov-qi-approach-categorification-some p.21 -/
def derivedTensorMap : derivedTensor X ⟶ derivedTensor Y :=
  Functor.whiskerLeft (barResolution B) (Functor.whiskerRight (homotopyTensorMap μ) (derivedQ A))

/-- The map `μ^L` is compatible with the map `μ ⊗_B -` of tensor functors. -/
theorem derivedTensorMap_app (N : HomotopyCategory B) :
    (derivedTensorMap μ).app ((derivedQ B).obj N) ≫ (derivedTensorCounit Y).app N =
      (derivedTensorCounit X).app N ≫ (derivedQ A).map ((homotopyTensorMap μ).app N) :=
  ((Functor.whiskerRight (homotopyTensorMap μ) (derivedQ A)).naturality
    ((barResolutionAdjunction B).counit.app N)).symm

/-- The map `μ^L` is invertible if and only if `μ` is a quasi-isomorphism. -/
theorem isIso_derivedTensorMap_iff : IsIso (derivedTensorMap μ) ↔ IsQuasiIso μ := by
  refine ⟨fun h => ?_, fun hμ => (NatTrans.isIso_iff_isIso_app _).2 fun M =>
    Localization.inverts (derivedQ A) (quasiIso A) _ ⟨tensorHom μ (𝟙 _), isQuasiIso_tensorHom hμ
      ((barResolutionAdjunction B).leftOrthogonal_obj_of_isLocalization (quasiIso B) M), rfl⟩⟩
  have hB : (quasiIso B).LeftOrthogonal ((toHomotopy B).obj (Mod.regular B)) :=
    Checks.PDGDerivedTensor.leftOrthogonal_of_retract
      (Checks.PDGResolution.leftOrthogonal_regular B 0)
        ((toHomotopy B).mapIso (Mod.shiftZeroIso (Mod.regular B))).inv_hom_id
  have h₁ := isIso_derivedTensorCounit_app X hB
  have h₂ := isIso_derivedTensorCounit_app Y hB
  let t := toDerivedMap (tensorHom μ (𝟙 (Mod.regular B)))
  have h₃ : IsIso ((derivedTensorCounit X).app ((toHomotopy B).obj (Mod.regular B)) ≫ t) :=
    derivedTensorMap_app μ ((toHomotopy B).obj (Mod.regular B)) ▸ IsIso.comp_isIso' inferInstance h₂
  have h₄ : IsIso t :=
    IsIso.of_isIso_comp_left ((derivedTensorCounit X).app ((toHomotopy B).obj (Mod.regular B))) t
  let r (Z : Bimodule A B) := (toHomotopy A ⋙ derivedQ A).mapIso (tensorRegularIso Z)
  have h₅ : t ≫ (r Y).hom = (r X).hom ≫ toDerivedMap (leftMap μ) :=
    ((toHomotopy A ⋙ derivedQ A).map_comp _ _).symm.trans
      (((toHomotopy A ⋙ derivedQ A).congr_map (tensorRegularIso_naturality μ)).trans
        ((toHomotopy A ⋙ derivedQ A).map_comp _ _))
  have h₆ : IsIso ((r X).hom ≫ toDerivedMap (leftMap μ)) :=
    h₅ ▸ IsIso.comp_isIso' h₄ (r Y).isIso_hom
  exact (Checks.PDGDerived.isIso_toDerivedMap_iff (leftMap μ)).1
    (IsIso.of_isIso_comp_left (r X).hom (toDerivedMap (leftMap μ)))

/-- A map `μ : X → Y` of bimodules gives an invertible map `μ^L` of derived tensor functors if and
only if it is a quasi-isomorphism.

See more: qi-hopfological-algebra p.39
See more: khovanov-qi-approach-categorification-some p.21 -/
def derivedTensorMapIso :
    IsQuasiIso μ ≃ {e : derivedTensor X ≅ derivedTensor Y // e.hom = derivedTensorMap μ} where
  toFun hμ :=
    haveI := (isIso_derivedTensorMap_iff μ).2 hμ
    ⟨asIso (derivedTensorMap μ), rfl⟩
  invFun e := (isIso_derivedTensorMap_iff μ).1 (e.2 ▸ inferInstance)
  left_inv _ := rfl
  right_inv e := Subtype.ext (Iso.ext e.2.symm)

end Published5.PDG
