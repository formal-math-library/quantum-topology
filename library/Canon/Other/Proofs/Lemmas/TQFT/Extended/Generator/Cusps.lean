import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Elbows
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.SweepStructure
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Zigzag
import Canon.Other.Proofs.TQFT.Extended.ElbowCells
import Canon.Other.Proofs.TQFT.Extended.SymmetricMonoidal

/-!
# Cusps

A zigzag of the elbows is made of arcs, so a sweep takes it to the identity. These sweeps are the
cusps; a swallowtail built from them is a sweep onto arcs, hence the identity.

## Main definitions

* `Bord2.cuspIso`: the cusp of a bordism of arcs from a point to itself.
* `Bord2.turnedCoevaluation`: the coevaluation followed by the braiding.

## Main results

* `Bord2.isArcs_zigzag`, `Bord2.swallowtail_eq_id`.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Canon.Bord2

open SymmetricMonoidalBicategoryData

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X : BordismPoints ε}

/-- A diffeomorphism of a bordism of arcs from a point to itself onto the identity which keeps
positions far out. -/
def cuspDiffeo (hX : X.toSubmanifold.carrier.Subsingleton) {M : X ⟶ X}
    (hM : MooreBordism.IsArcs M) : MooreBordism.Diffeo M (MooreBordism.id X) :=
  (MooreBordism.exists_diffeo_id_of_isArcs hX hM).choose

/-- The cusp: the invertible 2-morphism swept out from a bordism of arcs from a point to itself to
the identity. -/
def cuspIso (hX : X.toSubmanifold.carrier.Subsingleton) {M : X ⟶ X} (hM : MooreBordism.IsArcs M) :
    M ≅ 𝟙 X :=
  (TwoCell.exists_inv_of_isSweep _
    (h := TwoCell.isSweep_ofDiffeo (K := M) (K' := 𝟙 X) (cuspDiffeo hX hM)
      (MooreBordism.exists_diffeo_id_of_isArcs hX hM).choose_spec)).choose

/-- A cusp is a sweep. -/
instance isSweep_cuspIso (hX : X.toSubmanifold.carrier.Subsingleton) {M : X ⟶ X}
    (hM : MooreBordism.IsArcs M) : TwoCell.IsSweep (cuspIso hX hM).hom :=
  have h := TwoCell.isSweep_ofDiffeo (K := M) (K' := 𝟙 X) (cuspDiffeo hX hM)
    (MooreBordism.exists_diffeo_id_of_isArcs hX hM).choose_spec
  (congrArg (fun η : M ⟶ 𝟙 X ↦ TwoCell.IsSweep η)
    (TwoCell.exists_inv_of_isSweep _ (h := h)).choose_spec.1).mpr h

variable (a : ε)

/-- The coevaluation followed by the braiding. -/
abbrev turnedCoevaluation : (BordismPoints.empty : BordismPoints ε) ⟶
    (BordismPoints.point (-a)).disjUnion (BordismPoints.point a) :=
  (coevaluation a : BordismPoints.empty ⟶
      (BordismPoints.point a).disjUnion (BordismPoints.point (-a))) ≫
    BordismPoints.braidingArcs (BordismPoints.point a) (BordismPoints.point (-a))

theorem isArcs_turnedCoevaluation : MooreBordism.IsArcs (turnedCoevaluation a) :=
  (isArcs_coevaluation a).comp_arcs _

/-- The two zigzags of the elbows are made of arcs. -/
theorem isArcs_zigzag :
    MooreBordism.IsArcs (zigzagFst (a := BordismPoints.point a) (b := BordismPoints.point (-a))
        (evaluation a) (turnedCoevaluation a)) ∧
      MooreBordism.IsArcs (zigzagSnd (a := BordismPoints.point a) (b := BordismPoints.point (-a))
        (evaluation a) (turnedCoevaluation a)) :=
  ⟨MooreBordism.isArcs_zigzagFst _ _ (isArcs_evaluation a) (isArcs_turnedCoevaluation a)
      subsingleton_singleton,
    MooreBordism.isArcs_zigzagSnd _ _ (isArcs_evaluation a) (isArcs_turnedCoevaluation a)
      subsingleton_singleton⟩

variable {A B : BordismPoints ε} {e : tensorObj A B ⟶ SymmetricMonoidalBicategoryData.unit}
  {c : SymmetricMonoidalBicategoryData.unit ⟶ tensorObj A B}
  {e' : tensorObj B A ⟶ SymmetricMonoidalBicategoryData.unit}
  {c' : SymmetricMonoidalBicategoryData.unit ⟶ tensorObj B A} (d : ElbowCells A B e c e' c')

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4000 in
set_option maxHeartbeats 4000000 in
-- The swallowtails are long pastings, each of whose parts has to be seen to be a sweep.
/-- Swallowtails of cells whose cusps are sweeps are the identity of elbows made of arcs. -/
theorem swallowtail_eq_id (hc : MooreBordism.IsArcs c') (he : MooreBordism.IsArcs e)
    [TwoCell.IsSweep d.cuspFst.hom] [TwoCell.IsSweep d.cuspFst.inv]
    [TwoCell.IsSweep d.cuspSnd.hom] [TwoCell.IsSweep d.cuspSnd.inv] :
    d.swallowtail = 𝟙 c' ∧ d.swallowtailRev = 𝟙 c' ∧ d.swallowtailEv = 𝟙 e ∧
      d.swallowtailEvRev = 𝟙 e :=
  ⟨TwoCell.eq_of_isSweep hc _ _, TwoCell.eq_of_isSweep hc _ _, TwoCell.eq_of_isSweep he _ _,
    TwoCell.eq_of_isSweep he _ _⟩

end Canon.Bord2
