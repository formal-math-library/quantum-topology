import Canon.PrTensor.Presentation.Proofs.Model.CollageInverse
import Canon.PrTensor.Presentation.Proofs.Model.CollagePointHom

/-!
# Invertible morphisms of collages up to icons

Composition of morphisms of collages respects isomorphism, hence inverting twice gives back the
morphism up to isomorphism. On one point every morphism of collages comes from a cocontinuous
linear monoidal equivalence.

## Main results

* `BraidedDualizability.TensModel.Collage.exists_eq_pointMap`: morphisms on one point come from
  monoidal functors.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k]

namespace CollageHom

variable {P : Type} [Preorder P] {B B' B'' : Collage k P}

/-- Composites of isomorphic morphisms are isomorphic. -/
def compIsoOfIso {F F' : CollageHom B B'} {G G' : CollageHom B' B''} (e : F ≅ F') (e' : G ≅ G') :
    F.comp G ≅ F'.comp G' :=
  isoMk (hcomp e.hom e'.hom) (fun i j h ↦ (hcomp e.inv e'.inv).app i j h)
    (fun i j h ↦ (NatTrans.exchange _ _ _ _).symm.trans
      ((congrArg₂ (fun a b ↦ a ◫ b)
        (congrArg (fun t : F ⟶ F ↦ t.app i j h) e.hom_inv_id)
        (congrArg (fun t : G ⟶ G ↦ t.app i j h) e'.hom_inv_id)).trans
          (NatTrans.ext (funext fun x ↦
            show 𝟙 _ ≫ (G.app i j h).map (𝟙 _) = 𝟙 _ by
              rw [CategoryTheory.Functor.map_id, Category.comp_id]))))
    fun i j h ↦ (NatTrans.exchange _ _ _ _).symm.trans
      ((congrArg₂ (fun a b ↦ a ◫ b)
        (congrArg (fun t : F' ⟶ F' ↦ t.app i j h) e.inv_hom_id)
        (congrArg (fun t : G' ⟶ G' ↦ t.app i j h) e'.inv_hom_id)).trans
          (NatTrans.ext (funext fun x ↦
            show 𝟙 _ ≫ (G'.app i j h).map (𝟙 _) = 𝟙 _ by
              rw [CategoryTheory.Functor.map_id, Category.comp_id])))

variable (F : CollageHom B B') [∀ i j h, (F.app i j h).IsEquivalence]

instance (i j : P) (h : i ≤ j) : (F.inverse.app i j h).IsEquivalence :=
  inferInstanceAs (F.app i j h).inv.IsEquivalence

/-- The inverse of the inverse is isomorphic to the morphism. -/
def inverseInverse : F.inverse.inverse ≅ F :=
  eqToIso (id_comp F.inverse.inverse).symm ≪≫
    compIsoOfIso F.compInverse.symm (Iso.refl F.inverse.inverse) ≪≫
      eqToIso (comp_assoc F F.inverse F.inverse.inverse) ≪≫
        compIsoOfIso (Iso.refl F) F.inverse.compInverse ≪≫ eqToIso (comp_id F)

end CollageHom

namespace Collage

variable {A B : PrCode k} [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]

/-- A morphism between the collages of two coded tensor categories is that of a monoidal
equivalence. -/
theorem exists_eq_pointMap (H : CollageHom (point A) (point B)) :
    ∃ (F : A.Obj ⥤ B.Obj) (_ : F.Monoidal) (_ : F.IsEquivalence) (hF : IsCocontinuousLinear k F),
      H = pointMap F hF := by
  let F : A.Obj ⥤ B.Obj := H.app 0 0 le_rfl
  let c : F.CoreMonoidal :=
    { εIso := H.ε 0
      μIso := fun X Y ↦ H.μ (i := 0) (j := 0) (l := 0) le_rfl le_rfl X Y
      μIso_hom_natural_left := fun f Y ↦
        H.μ_naturality_left (i := 0) (j := 0) (l := 0) le_rfl le_rfl f Y
      μIso_hom_natural_right := fun X g ↦
        H.μ_naturality_right (i := 0) (j := 0) (l := 0) le_rfl le_rfl X g
      associativity := fun X Y Z ↦
        H.μ_assoc (i := 0) (j := 0) (l := 0) (p := 0) le_rfl le_rfl le_rfl X Y Z
      left_unitality := fun X ↦ (H.μ_lu (i := 0) (j := 0) le_rfl X).symm
      right_unitality := fun X ↦ (H.μ_ru (i := 0) (j := 0) le_rfl X).symm }
  let := c.toMonoidal
  have : F.IsEquivalence := H.isEquivalence 0
  refine ⟨F, inferInstance, inferInstance, H.cocontinuous 0 0 le_rfl, ?_⟩
  refine CollageHom.ext_of_comparisons ?_ (fun {i j l} h h' X Y ↦ ?_) fun i ↦ ?_
  · funext i j h
    fin_cases i
    fin_cases j
    rfl
  · fin_cases i
    fin_cases j
    fin_cases l
    exact heq_of_eq (Iso.ext rfl)
  · fin_cases i
    exact heq_of_eq (Iso.ext rfl)

end Collage

end BraidedDualizability.TensModel

end
