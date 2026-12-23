import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ExtBasic

/-!
# The triangle along the second direction on composite boxes

Rows with products, points, associators and unitors that commute with composition along the first
direction are given, as before the assembly of a plane. If the triangle holds on two boxes next to
each other and composition of the two rows through their common side is universal, it holds on
the composite box.

## Main results

* `BraidedDualizability.BrTensModel.triangle_of_parts`: the triangle on a composite box.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B E AB : Collage k P}
  {o : CollagePoint E} {Φ : CollageProduct A B AB} {Φl : CollageProduct E B B}
  {Φr : CollageProduct A E A}
  (lu : ∀ {i j : P} (h : i ≤ j), (Φl.functor i j h).obj (o.cell i j h) ≅ 𝟭 _)
  (ru : ∀ {i j : P} (h : i ≤ j), (Φr.functor i j h).flip.obj (o.cell i j h) ≅ 𝟭 _)
  (α : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Z : E.Cell i j h) (Y : B.Cell i j h),
    Φ.obj h (Φr.obj h X Z) Y ≅ Φ.obj h X (Φl.obj h Z Y))
  (nat : ∀ {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X') {Z Z' : E.Cell i j h}
    (f' : Z ⟶ Z') {Y Y' : B.Cell i j h} (f'' : Y ⟶ Y'),
    Φ.map h (Φr.map h f f') f'' ≫ (α h X' Z' Y').hom =
      (α h X Z Y).hom ≫ Φ.map h f (Φl.map h f' f''))
  (comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : A.Cell i j h) (Z : E.Cell i j h)
    (Y : B.Cell i j h) (X' : A.Cell j l h') (Z' : E.Cell j l h') (Y' : B.Cell j l h'),
    (Φ.interchange h h' (Φr.obj h X Z) Y (Φr.obj h' X' Z') Y').hom ≫
        Φ.map (h.trans h') (Φr.interchange h h' X Z X' Z').hom (𝟙 _) ≫
          (α (h.trans h') (A.mul h h' X X') (E.mul h h' Z Z') (B.mul h h' Y Y')).hom =
      AB.mulHom h h' (α h X Z Y).hom (α h' X' Z' Y').hom ≫
        (Φ.interchange h h' X (Φl.obj h Z Y) X' (Φl.obj h' Z' Y')).hom ≫
          Φ.map (h.trans h') (𝟙 _) (Φl.interchange h h' Z Y Z' Y').hom)
  (lu_comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (Y : B.Cell i j h) (Y' : B.Cell j l h'),
    (Φl.interchange h h' (o.cell i j h) Y (o.cell j l h') Y').hom ≫
        Φl.map (h.trans h') (o.compIso h h').hom (𝟙 _) ≫
          (lu (h.trans h')).hom.app (B.mul h h' Y Y') =
      B.mulHom h h' ((lu h).hom.app Y) ((lu h').hom.app Y'))
  (ru_comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : A.Cell i j h) (X' : A.Cell j l h'),
    (Φr.interchange h h' X (o.cell i j h) X' (o.cell j l h')).hom ≫
        Φr.map (h.trans h') (𝟙 _) (o.compIso h h').hom ≫
          (ru (h.trans h')).hom.app (A.mul h h' X X') =
      A.mulHom h h' ((ru h).hom.app X) ((ru h').hom.app X'))

/-- The triangle at one box. -/
def Triangle {i j : P} (h : i ≤ j) : Prop :=
  ∀ (X : A.Cell i j h) (Y : B.Cell i j h),
    (α h X (o.cell i j h) Y).hom ≫ Φ.map h (𝟙 X) ((lu h).hom.app Y) =
      Φ.map h ((ru h).hom.app X) (𝟙 Y)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

include nat comp lu_comp ru_comp

/-- The triangle holds on a composite box if it holds on the parts. -/
theorem triangle_of_parts {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (uA : (A.balanced h h').IsBalancedDeligneKellyProduct)
    (uB : (B.balanced h h').IsBalancedDeligneKellyProduct)
    (e₁ : Triangle lu ru α h) (e₂ : Triangle lu ru α h') : Triangle lu ru α (h.trans h') := by
  have nl : ∀ {X X' : A.Cell i l (h.trans h')} (a : X ⟶ X') {Y Y' : B.Cell i l (h.trans h')}
      (b : Y ⟶ Y'),
      Φ.map _ (Φr.map _ a (𝟙 (o.cell i l _))) b ≫ (α _ X' (o.cell i l _) Y').hom ≫
          Φ.map _ (𝟙 X') ((lu (h.trans h')).hom.app Y') =
        ((α _ X (o.cell i l _) Y).hom ≫ Φ.map _ (𝟙 X) ((lu (h.trans h')).hom.app Y)) ≫
          Φ.map _ a b := fun a _ _ b ↦ by
    rw [reassoc_of% nat, CollageProduct.map_comp, Category.assoc, CollageProduct.map_comp,
      Category.comp_id, Category.id_comp]
    congr 2
    simp [bimap]
  have nr : ∀ {X X' : A.Cell i l (h.trans h')} (a : X ⟶ X') {Y Y' : B.Cell i l (h.trans h')}
      (b : Y ⟶ Y'),
      Φ.map _ (Φr.map _ a (𝟙 (o.cell i l _))) b ≫
          Φ.map _ ((ru (h.trans h')).hom.app X') (𝟙 Y') =
        Φ.map _ ((ru (h.trans h')).hom.app X) (𝟙 Y) ≫ Φ.map _ a b := fun a _ _ b ↦ by
    rw [CollageProduct.map_comp, CollageProduct.map_comp, Category.comp_id, Category.id_comp]
    congr 1
    simpa [bimap] using (ru (h.trans h')).hom.naturality a
  intro X Y
  refine app_eq_of_mul uA ((Φr.cocontinuous_right i l _ (o.cell i l _)).comp
      (Φ.cocontinuous_right i l _ Y))
    (Φ.cocontinuous_right i l _ Y)
    (fun X ↦ (α (h.trans h') X (o.cell i l _) Y).hom ≫
      Φ.map (h.trans h') (𝟙 X) ((lu (h.trans h')).hom.app Y))
    (fun X ↦ Φ.map (h.trans h') ((ru (h.trans h')).hom.app X) (𝟙 Y))
    (fun w ↦ ?_) (fun w ↦ ?_) (fun a a' ↦ ?_) X
  · simpa [bimap] using nl w (𝟙 Y)
  · simpa [bimap] using nr w (𝟙 Y)
  refine app_eq_of_mul uB
    (Φ.cocontinuous_left i l _ (Φr.obj (h.trans h') (A.mul h h' a a') (o.cell i l _)))
    (Φ.cocontinuous_left i l _ (A.mul h h' a a'))
    (fun Y ↦ (α (h.trans h') _ (o.cell i l _) Y).hom ≫
      Φ.map (h.trans h') (𝟙 _) ((lu (h.trans h')).hom.app Y))
    (fun Y ↦ Φ.map (h.trans h') ((ru (h.trans h')).hom.app _) (𝟙 Y))
    (fun w ↦ ?_) (fun w ↦ ?_) (fun b b' ↦ ?_) Y
  · simpa [bimap] using nl (𝟙 (A.mul h h' a a')) w
  · simp [bimap]
  rw [← cancel_epi (Φ.interchange h h' _ _ _ _ ≪≫
      Φ.mapIso (h.trans h') (Φr.interchange h h' a (o.cell i j h) a' (o.cell j l h') ≪≫
        Φr.mapIso (h.trans h') (Iso.refl _) (o.compIso h h')) (Iso.refl (B.mul h h' b b'))).hom]
  simp only [Iso.trans_hom, CollageProduct.mapIso_hom, Iso.refl_hom, Category.assoc,
    CollageProduct.map_comp, Category.comp_id]
  rw [ru_comp, ← Category.comp_id (𝟙 (B.mul h h' b b')), ← CollageProduct.map_comp_assoc,
    reassoc_of% nat, reassoc_of% comp, CollageProduct.map_comp, CollageProduct.map_comp,
    Category.comp_id, Category.id_comp, Category.id_comp, lu_comp, ← Collage.mulHom_id A h h' a a',
    ← Φ.interchange_naturality, Collage.mulHom_comp_assoc, e₁, e₂]
  refine (Φ.interchange_naturality h h' _ _ _ _).trans ?_
  simp [Collage.mulHom_id]

end BraidedDualizability.BrTensModel

end
