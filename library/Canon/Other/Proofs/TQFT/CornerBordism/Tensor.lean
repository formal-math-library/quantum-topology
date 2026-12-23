import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SumHom
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SumUnit
import Canon.Other.Proofs.TQFT.CornerBordism.Bicategory
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Disjoint union on the bicategory of bordisms with corners

Disjoint union of manifolds, bordisms and bordisms with corners is a pseudofunctor in two
variables, the tensor product of the bicategory of bordisms with corners.

## Main definitions

* `Canon.BordismBicategory.tensor`.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.BordismBicategory

open CornerBordism Bordism.Iso

variable {d : ℕ}

/-- The tensor product of the bicategory of bordisms with corners: disjoint union of manifolds,
of bordisms and of classes of bordisms with corners, a pseudofunctor in two variables. Its
constraints are the mapping cylinders of the identifications of the cylinder over a disjoint
union with two cylinders and of a composite of disjoint unions with two composites.

-/
def tensor : Pseudofunctor (BordismBicategory d × BordismBicategory d) (BordismBicategory d) where
  obj p := ⟨p.1.manifold.disjointUnion p.2.manifold⟩
  map f := Bordism.sum f.1 f.2
  map₂ η := sumHom η.1 η.2
  map₂_id f := sumHom_id f.1 f.2
  map₂_comp η θ := sumHom_comp η.1 θ.1 η.2 θ.2
  mapId p := (idCylinderSum p.1.manifold p.2.manifold).symm.toCategoryIso
  mapComp f g := (sumCompSum f.1 g.1 f.2 g.2).toCategoryIso
  map₂_whisker_left {a b c} f {g h} η := by
    change sumHom (hcompHom (𝟙 f.1) η.1) (hcompHom (𝟙 f.2) η.2) =
      (sumCompSum f.1 g.1 f.2 g.2).toCategoryIso.hom ≫
        hcompHom (𝟙 (Bordism.sum f.1 f.2)) (sumHom η.1 η.2) ≫
          (sumCompSum f.1 h.1 f.2 h.2).toCategoryIso.inv
    rw [← Category.assoc, Iso.eq_comp_inv, ← sumHom_id]
    exact sumHom_hcompHom _ _ _ _
  map₂_whisker_right {a b c f g} η h := by
    change sumHom (hcompHom η.1 (𝟙 h.1)) (hcompHom η.2 (𝟙 h.2)) =
      (sumCompSum f.1 h.1 f.2 h.2).toCategoryIso.hom ≫
        hcompHom (sumHom η.1 η.2) (𝟙 (Bordism.sum h.1 h.2)) ≫
          (sumCompSum g.1 h.1 g.2 h.2).toCategoryIso.inv
    rw [← Category.assoc, Iso.eq_comp_inv, ← sumHom_id]
    exact sumHom_hcompHom _ _ _ _
  map₂_associator {a b c e} f g h := by
    change sumHom (assoc f.1 g.1 h.1).toCategoryIso.hom (assoc f.2 g.2 h.2).toCategoryIso.hom =
      (sumCompSum (Bordism.comp f.1 g.1) h.1 (Bordism.comp f.2 g.2) h.2).toCategoryIso.hom ≫
        hcompHom (sumCompSum f.1 g.1 f.2 g.2).toCategoryIso.hom (𝟙 (Bordism.sum h.1 h.2)) ≫
          (assoc (Bordism.sum f.1 f.2) (Bordism.sum g.1 g.2)
              (Bordism.sum h.1 h.2)).toCategoryIso.hom ≫
            hcompHom (𝟙 (Bordism.sum f.1 f.2)) (sumCompSum g.1 h.1 g.2 h.2).toCategoryIso.inv ≫
              (sumCompSum f.1 (Bordism.comp g.1 h.1) f.2
                (Bordism.comp g.2 h.2)).toCategoryIso.inv
    simp only [← Category.assoc]
    rw [Iso.eq_comp_inv, ← cancel_mono ((Bordism.Iso.refl (Bordism.sum f.1 f.2)).comp
      (sumCompSum g.1 h.1 g.2 h.2)).toCategoryIso.hom, Category.assoc _ (hcompHom _ _),
      ← hcompHom_toCategoryIso (Bordism.Iso.refl (Bordism.sum f.1 f.2)), toCategoryIso_refl,
      ← hcompHom_comp,
      Category.comp_id, Iso.inv_hom_id, hcompHom_id, Category.comp_id, ← toCategoryIso_refl,
      ← toCategoryIso_refl, hcompHom_toCategoryIso, hcompHom_toCategoryIso, sumHom_toCategoryIso,
      ← toCategoryIso_trans, ← toCategoryIso_trans, ← toCategoryIso_trans,
      ← toCategoryIso_trans, ← sum_assoc_comp]
    rfl
  map₂_left_unitor {a b} f := by
    change sumHom (leftUnit f.1).toCategoryIso.hom (leftUnit f.2).toCategoryIso.hom =
      (sumCompSum a.1.manifold.idCylinder f.1 a.2.manifold.idCylinder f.2).toCategoryIso.hom ≫
        hcompHom (idCylinderSum a.1.manifold a.2.manifold).symm.toCategoryIso.hom
            (𝟙 (Bordism.sum f.1 f.2)) ≫
          (leftUnit (Bordism.sum f.1 f.2)).toCategoryIso.hom
    rw [← toCategoryIso_refl, hcompHom_toCategoryIso, sumHom_toCategoryIso, sum_leftUnit,
      toCategoryIso_trans, toCategoryIso_trans, Category.assoc]
  map₂_right_unitor {a b} f := by
    change sumHom (rightUnit f.1).toCategoryIso.hom (rightUnit f.2).toCategoryIso.hom =
      (sumCompSum f.1 b.1.manifold.idCylinder f.2 b.2.manifold.idCylinder).toCategoryIso.hom ≫
        hcompHom (𝟙 (Bordism.sum f.1 f.2))
            (idCylinderSum b.1.manifold b.2.manifold).symm.toCategoryIso.hom ≫
          (rightUnit (Bordism.sum f.1 f.2)).toCategoryIso.hom
    rw [← toCategoryIso_refl, hcompHom_toCategoryIso, sumHom_toCategoryIso, sum_rightUnit,
      toCategoryIso_trans, toCategoryIso_trans, Category.assoc]

end Canon.BordismBicategory

end
