/-
The class of a closed 2-cell of a signature bordism bicategory, from the oriented data of a circle.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.CircleModel.Classes
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Closed 2-cells over the manifold of a paragraph

The closed 2-cells of a componentwise-signature bordism bicategory have classes of bordisms between
surfaces without points.  Between the cylinders of the empty manifold such a class is one of the
same closed 3-manifold, and there the oriented data of a circle have their values.

## Main results

* `PlanarBook.exists_bordismClass_eq`: when a closed 2-cell is over the class of a paragraph.
-/

open CategoryTheory Bicategory
open BordismB Bordism BordismPresentation BordismPresentation.Signature BordismPresentation.Model
open TwoBordism (Class)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PlanarBook

section Conjugate

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a : M.carrier}

/-- A 2-cell on an identity has, between the cylinders, the class of the same manifold. -/
theorem exists_mk_eq_conj {X : ClosedOrientedManifold m} (hx : obj a = X) {η : 𝟙 a ⟶ 𝟙 a}
    {W : TwoBordism (hom (𝟙 a)) (hom (𝟙 a))} (hW : Class.mk W = hom₂ η) :
    ∃ W' : TwoBordism (BordismB.cylinder X) (BordismB.cylinder X),
      W.orientation.Diffeomorphic W'.orientation ∧
        (let Y : (BordismBicat m).carrier := X
        (show 𝟙 Y ⟶ 𝟙 Y from Class.mk W') =
          (K.idIso (X := Y) hx).inv ≫ K.forget hx hx η ≫ (K.idIso (X := Y) hx).hom) := by
  subst hx
  let p := K.idDiffeo a
  refine ⟨(W.relabelTarget p.toDiffeomorph p.preserves p.inCollar p.outCollar).relabelSource
    p.symm.toDiffeomorph p.symm.preserves p.symm.inCollar p.symm.outCollar,
    ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _⟩, ?_⟩
  refine (Class.mk_relabelSource _ p.symm).trans (congrArg (Class.vcomp (Class.ofDiffeo p.symm)) ?_)
  exact (Class.mk_relabelTarget W p).trans (congrArg (Class.vcomp · (Class.ofDiffeo p)) hW)

end Conjugate

variable {B : ComponentwiseSignatureBordismBicategory} {D : ModularObjectData B.toSymMonBicat}
  {I : BuildInput} {hx : (B.obj D.obj).manifold = circleObj}
  {em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul}
  {ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul}
  {eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit}
  {ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit}

/-- **A closed 2-cell over the manifold of a paragraph**: its manifold is that of a 2-morphism
between the cylinders of the empty manifold, and a paragraph with the value of that 2-morphism in
the oriented data is over the same class. -/
theorem exists_bordismClass_eq (h : ForwardsData B.cells D I hx em ec eu ee)
    {η : 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit ⟶ 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit}
    {x : CSig.TwoHom (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))
      (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))} (hη : CSig.TwoClass.mk x = B.hom₂ η) :
    ∃ W : TwoBordism (BordismB.cylinder (ClosedOrientedManifold.empty 1))
        (BordismB.cylinder (ClosedOrientedManifold.empty 1)),
      x.bordism.orientation.Diffeomorphic W.orientation ∧
        ∀ p : Paragraph RibbonGen₂.{0} (RibbonGen₁.one .unit) (RibbonGen₁.one .unit),
          dataValue I.data p = Class.mk W →
            (B.hom₂ η).bordismClass = (B.hom₂ (dataValue D p)).bordismClass := by
  obtain ⟨W, hW, he⟩ := exists_mk_eq_conj B.cells B.cells.obj_unit_eq
    (η := η) (W := x.bordism) (congrArg CSig.TwoClass.bordismClass hη)
  refine ⟨W, hW, fun p hp => ?_⟩
  refine (B.cells.forget_eq_iff (hx := B.cells.obj_unit_eq) (hy := B.cells.obj_unit_eq)).1 ?_
  have h1 := (h.forget_dataValue p).trans (congrArg
    (fun t => (B.cells.idIso B.cells.obj_unit_eq).hom ≫ t) (hp.trans he))
  exact (cancel_mono (B.cells.idIso B.cells.obj_unit_eq).hom).1
    ((Iso.hom_inv_id_assoc _ _).symm.trans h1.symm)

end FurtherProofs.PlanarBook

end
