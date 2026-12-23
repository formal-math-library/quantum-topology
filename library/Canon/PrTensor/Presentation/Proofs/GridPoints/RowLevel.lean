import Canon.PrTensor.Presentation.Proofs.GridPoints.RowPoint

/-!
# Points of level diagrams of presentable categories

The products of the points of the collages of a level diagram are associative, symmetric and unital.

## Main definitions

* `BraidedDualizability.TensModel.LevelData.pointAssoc`, `pointSymm`, `pointUnitor`: the associator,
  the symmetry and the left unitor of points.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel.LevelData

variable {k : Type u} [Field k] {n : ℕ} {P : Type} [Preorder P] (L : LevelData k n P)
  {T U V TU UV W E S : Fin n → Bool}

/-- The product of points is associative. -/
def pointAssoc (a : IsColourSum T U TU) (b : IsColourSum TU V W) (c : IsColourSum U V UV)
    (d : IsColourSum T UV W) (x : CollagePoint (L.collage T)) (y : CollagePoint (L.collage U))
    (z : CollagePoint (L.collage V)) :
    (L.prod b).point ((L.prod a).point x y) z ≅ (L.prod d).point x ((L.prod c).point y z) :=
  CollagePoint.isoMk (fun _ _ h => L.α a b c d h (x.cell _ _ h) (y.cell _ _ h) (z.cell _ _ h))
    (fun h h' => by
      change (((L.prod b).interchange h h' _ _ _ _).hom ≫ (L.prod b).map _
          (((L.prod a).interchange h h' _ _ _ _).hom ≫
            (L.prod a).map _ (x.compIso h h').hom (y.compIso h h').hom) (z.compIso h h').hom) ≫
          (L.α a b c d _ _ _ _).hom =
        (L.collage _).mulHom h h' (L.α a b c d h (x.cell _ _ h) (y.cell _ _ h) (z.cell _ _ h)).hom
            (L.α a b c d h' (x.cell _ _ h') (y.cell _ _ h') (z.cell _ _ h')).hom ≫
          ((L.prod d).interchange h h' _ _ _ _).hom ≫ (L.prod d).map _ (x.compIso h h').hom
            (((L.prod c).interchange h h' _ _ _ _).hom ≫
              (L.prod c).map _ (y.compIso h h').hom (z.compIso h h').hom)
      have e := L.α_comp a b c d h h' (x.cell _ _ h) (y.cell _ _ h) (z.cell _ _ h)
        (x.cell _ _ h') (y.cell _ _ h') (z.cell _ _ h')
      rw [CollageProduct.map_comp_left, CollageProduct.map_comp_right, Category.assoc,
        Category.assoc, L.α_naturality, reassoc_of% e])
    fun i => by
      change (((L.prod b).unitIso i).hom ≫ (L.prod b).map _
          (((L.prod a).unitIso i).hom ≫ (L.prod a).map _ (x.unitIso i).hom (y.unitIso i).hom)
            (z.unitIso i).hom) ≫ (L.α a b c d _ _ _ _).hom =
        ((L.prod d).unitIso i).hom ≫ (L.prod d).map _ (x.unitIso i).hom
          (((L.prod c).unitIso i).hom ≫ (L.prod c).map _ (y.unitIso i).hom (z.unitIso i).hom)
      have e := L.α_unit a b c d i
      rw [CollageProduct.map_comp_left, CollageProduct.map_comp_right, Category.assoc,
        Category.assoc, L.α_naturality, reassoc_of% e]

/-- The product of points is symmetric. -/
def pointSymm (a : IsColourSum T U W) (b : IsColourSum U T W) (x : CollagePoint (L.collage T))
    (y : CollagePoint (L.collage U)) : (L.prod a).point x y ≅ (L.prod b).point y x :=
  CollagePoint.isoMk (fun _ _ h => L.σ a b h (x.cell _ _ h) (y.cell _ _ h))
    (fun h h' => by
      change (((L.prod a).interchange h h' _ _ _ _).hom ≫
          (L.prod a).map _ (x.compIso h h').hom (y.compIso h h').hom) ≫ (L.σ a b _ _ _).hom =
        (L.collage _).mulHom h h' (L.σ a b h (x.cell _ _ h) (y.cell _ _ h)).hom
            (L.σ a b h' (x.cell _ _ h') (y.cell _ _ h')).hom ≫
          ((L.prod b).interchange h h' _ _ _ _).hom ≫
            (L.prod b).map _ (y.compIso h h').hom (x.compIso h h').hom
      have e := L.σ_comp a b h h' (x.cell _ _ h) (y.cell _ _ h) (x.cell _ _ h') (y.cell _ _ h')
      rw [Category.assoc, L.σ_naturality, reassoc_of% e])
    fun i => by
      change (((L.prod a).unitIso i).hom ≫ (L.prod a).map _ (x.unitIso i).hom (y.unitIso i).hom) ≫
          (L.σ a b _ _ _).hom =
        ((L.prod b).unitIso i).hom ≫ (L.prod b).map _ (y.unitIso i).hom (x.unitIso i).hom
      have e := L.σ_unit a b i
      rw [Category.assoc, L.σ_naturality, reassoc_of% e]

/-- The product of a unit point with a point is this point. -/
def pointUnitor (hE : IsColourEmpty E) (a : IsColourSum E S S) (x : CollagePoint (L.collage S)) :
    (L.prod a).point (L.one hE) x ≅ x :=
  CollagePoint.isoMk (fun _ _ h => L.υ hE a h (x.cell _ _ h))
    (fun h h' => by
      change (((L.prod a).interchange h h' _ _ _ _).hom ≫
          (L.prod a).map _ ((L.one hE).compIso h h').hom (x.compIso h h').hom) ≫
            (L.υ hE a _ _).hom =
        (L.collage _).mulHom h h'
          (L.υ hE a h (x.cell _ _ h)).hom (L.υ hE a h' (x.cell _ _ h')).hom ≫
            (x.compIso h h').hom
      have e := L.υ_comp hE a h h' (x.cell _ _ h) (x.cell _ _ h')
      rw [← Category.comp_id ((L.one hE).compIso h h').hom, CollageProduct.map_comp_left,
        Category.assoc, Category.assoc, L.υ_naturality, reassoc_of% e])
    fun i => by
      change (((L.prod a).unitIso i).hom ≫
          (L.prod a).map _ ((L.one hE).unitIso i).hom (x.unitIso i).hom) ≫ (L.υ hE a _ _).hom =
        (x.unitIso i).hom
      have e := L.υ_unit hE a i
      rw [← Category.comp_id ((L.one hE).unitIso i).hom, CollageProduct.map_comp_left,
        Category.assoc, Category.assoc, L.υ_naturality, reassoc_of% e]

end BraidedDualizability.TensModel.LevelData
