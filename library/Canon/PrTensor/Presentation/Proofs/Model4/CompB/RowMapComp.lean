import Canon.PrTensor.Presentation.Proofs.Model4.CompB.RowMap

/-!
# Identities and composites of morphisms of rows

The morphism of rows of an identity morphism of centred collages is the identity and that of a
composite is the composite, strictly.

## Main results

* `BraidedDualizability.BrTensModel.CentredCollage.Hom.rowHom_id`: identities.
* `BraidedDualizability.BrTensModel.CentredCollage.Hom.rowHom_comp`: composites.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace CentredCollage.Hom

variable {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N R : CentredCollage k Q A.Obj A'.Obj}

/-- The morphism of rows of an identity is the identity. -/
theorem rowHom_id (p q : Q) (g : p ≤ q) :
    (id M).rowHom p q g = CollageHom.id (M.row p q g) := by
  refine CollageHom.ext_of_comparisons ?_ (fun {i j l} h h' X Y ↦ ?_) fun i ↦ ?_
  · funext i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;> refine heq_of_eq (Iso.ext ?_)
    · rfl
    · change M.collage.mulHom le_rfl g (𝟙 _) (𝟙 _) ≫ 𝟙 _ = 𝟙 _
      rw [Collage.mulHom_id, Category.comp_id]
    · change M.collage.mulHom g le_rfl (𝟙 _) (𝟙 _) ≫ 𝟙 _ = 𝟙 _
      rw [Collage.mulHom_id, Category.comp_id]
    · rfl
  · fin_cases i <;> exact HEq.rfl

/-- The morphism of rows of a composite is the composite of the morphisms of rows. -/
theorem rowHom_comp (F : Hom M N) (G : Hom N R) (p q : Q) (g : p ≤ q) :
    (F.comp G).rowHom p q g = (F.rowHom p q g).comp (G.rowHom p q g) := by
  refine CollageHom.ext_of_comparisons ?_ (fun {i j l} h h' X Y ↦ ?_) fun i ↦ ?_
  · funext i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;> refine heq_of_eq (Iso.ext ?_)
    · exact (Category.id_comp _).symm
    · change R.collage.mulHom le_rfl g
            ((G.left.iso p X).hom ≫ (G.hom.app p p le_rfl).map (F.left.iso p X).hom) (𝟙 _) ≫
          (G.hom.μ le_rfl g _ _).hom ≫ (G.hom.app p q g).map (F.hom.μ le_rfl g _ Y).hom =
        (R.collage.mulHom le_rfl g (G.left.iso p X).hom (𝟙 _) ≫ (G.hom.μ le_rfl g _ _).hom) ≫
          (G.hom.app p q g).map
            (N.collage.mulHom le_rfl g (F.left.iso p X).hom (𝟙 _) ≫ (F.hom.μ le_rfl g _ Y).hom)
      rw [Functor.map_comp, Category.assoc, ← G.hom.μ_naturality_assoc,
        R.collage.mulHom_comp_assoc, CategoryTheory.Functor.map_id, Category.comp_id]
    · change R.collage.mulHom g le_rfl (𝟙 _)
            ((G.right.iso q Y).hom ≫ (G.hom.app q q le_rfl).map (F.right.iso q Y).hom) ≫
          (G.hom.μ g le_rfl _ _).hom ≫ (G.hom.app p q g).map (F.hom.μ g le_rfl X _).hom =
        (R.collage.mulHom g le_rfl (𝟙 _) (G.right.iso q Y).hom ≫ (G.hom.μ g le_rfl _ _).hom) ≫
          (G.hom.app p q g).map
            (N.collage.mulHom g le_rfl (𝟙 _) (F.right.iso q Y).hom ≫ (F.hom.μ g le_rfl X _).hom)
      rw [Functor.map_comp, Category.assoc, ← G.hom.μ_naturality_assoc,
        R.collage.mulHom_comp_assoc, CategoryTheory.Functor.map_id, Category.comp_id]
    · exact (Category.id_comp _).symm
  · fin_cases i <;> exact heq_of_eq (Iso.ext (Category.id_comp _).symm)

end CentredCollage.Hom

end BraidedDualizability.BrTensModel

end
