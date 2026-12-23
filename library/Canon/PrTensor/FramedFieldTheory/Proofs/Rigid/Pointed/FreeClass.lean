/-
The free class out of the point of an object.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.EvaluationRestrict
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.UnitProducts
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Points
import Canon.BraidedDualizability.CentralAdjunction.Proofs.BimoduleTransport
import Canon.Lemmas.BraidedDualizability.UnitProduct
import Canon.Lemmas.BraidedDualizability.VectCenterUnique
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Basic

/-!
# The free class out of the point of an object

The point of `Y` is the product algebra of the vector spaces and `Y.bop`, so it has a centered
bimodule category, free of rank one on the right, into every central algebra out of the vector
spaces. In a presented space every labelled 1-morphism out of the unit thus receives a class with
a right generator from the point of its target.

* `BraidedDualizability.RigidField.exists_productAlg_iso_point`: the point as a product algebra.
* `BraidedDualizability.RigidField.exists_free_point`: the centered bimodule category.
* `BraidedDualizability.RigidField.exists_hasRightGenerator_pointLabel`: the class.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells
open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k]

attribute [local instance] brBraided PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  Objects.hasCoproducts Objects.monoidalPreadditive Objects.monoidalLinear
  Objects.preservesColimits_tensorRight

/-- A monoidal section of a functor followed by a monoidal functor gives that functor. -/
theorem exists_iso_of_section {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
    {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D] {E : Type (u + 1)} [Category.{u} E]
    [MonoidalCategory E] (S : C ⥤ D) [S.Monoidal] (T : D ⥤ C) [T.Monoidal] (F : C ⥤ E)
    [F.Monoidal] (e : S ⋙ T ≅ 𝟭 C) [NatTrans.IsMonoidal e.hom] :
    ∃ r : S ⋙ T ⋙ F ≅ F, NatTrans.IsMonoidal r.hom :=
  ⟨(Functor.associator S T F).symm ≪≫ Functor.isoWhiskerRight e F ≪≫ F.leftUnitor, by
    dsimp; infer_instance⟩

/-- The product algebra of the vector spaces and `Y.bop` in a unit product is the point of `Y`. -/
theorem exists_productAlg_iso_point (Y : BrTensCat k) :
    ∃ π : BrTensCat.Product (BrTensCat.vect k) Y.bop Y.bop,
      Nonempty (CentralStructureIso (alg (TwoCells.productAlg π)).central
        (Objects.point Y).central) := by
  obtain ⟨π, hπ⟩ := exists_brLeftUnitProduct Y.bop
  obtain ⟨e, he⟩ := Objects.exists_inSnd_iso hπ
  obtain ⟨l, hl⟩ := @exists_monoidal_natIso_center k _ Y.toTensCat
    (TwoCells.productAlg π).left (Objects.point Y).central.left
    (leftBraided (TwoCells.productAlg π)).toMonoidal
    (Objects.point Y).central.leftBraided.toMonoidal
    (left_cocontinuous (TwoCells.productAlg π))
    ⟨(Objects.point Y).central.left_additive, (Objects.point Y).central.left_linear,
      (Objects.point Y).central.left_preservesColimits⟩
  let e' : Prod.sectR (𝟙_ (BrTensCat.vect k).carrier) Y.bop.carrier ⋙ π.functor ≅
      𝟭 Y.bop.carrier := e
  have : NatTrans.IsMonoidal e'.hom := he
  obtain ⟨r, hr⟩ := exists_iso_of_section
    (Prod.sectR (𝟙_ (BrTensCat.vect k).carrier) Y.bop.carrier) π.functor
    (Center.ofBraided Y.bop.carrier) e'
  exact ⟨π, ⟨{
    leftIso := l
    leftIso_isMonoidal := hl
    rightIso := r
    rightIso_isMonoidal := hr }⟩⟩

/-- Every central algebra out of the vector spaces receives from the point of its target a
centered bimodule category free of rank one on the right. -/
theorem exists_free_point {Y : BrTensCat k} (D : CentralAlg (BrTensCat.vect k) Y) :
    ∃ (M : CenteredBimod (algBack (Objects.point Y)) D) (m : M.carrier),
      ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m).IsEquivalence := by
  obtain ⟨π, ⟨i⟩⟩ := exists_productAlg_iso_point Y
  obtain ⟨e⟩ := TwoCells.nonempty_pairExtension_productAlg π D
  let j := i.trans (algBackIso (Objects.point Y)).symm
  exact ⟨centeredBack (j.source (centered (TwoCells.restrictLeft e (CenteredBimod.regular D)))),
    𝟙_ D.carrier, (isFreeOfType_regular D.toTensCat).generator⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B}

/-- Every labelled 1-morphism out of the unit receives a class with a right generator from the
point of its target. -/
theorem exists_hasRightGenerator_pointLabel {j : (oneLabels P).Bicat C₀}
    (D : vectObj P C₀ ⟶ j) : ∃ φ : pointLabel P C₀ j ⟶ D, HasRightGenerator P φ := by
  obtain ⟨M, m, hm⟩ := exists_free_point ((oneLabels P).label C₀ D).1
  exact ⟨_, ⟨M, trivial⟩, rfl, m, hm⟩

end BraidedDualizability.RigidField

end
