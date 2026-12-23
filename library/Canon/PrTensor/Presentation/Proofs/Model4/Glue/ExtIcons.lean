import Canon.PrTensor.Presentation.Proofs.Model.CollageProductHom
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ExtBasic

/-!
# Squares of icons on composite boxes

Icons of rows that respect comparisons of products, or of points, on two boxes next to each other
respect them on the composite box. So the rows' icons of a glued plane form an icon of planes as
soon as they do on the old points and on the two last points.

## Main results

* `BraidedDualizability.BrTensModel.icon_product_of_parts`: the square against products.
* `BraidedDualizability.BrTensModel.icon_point_of_parts`: the square against points.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C A' B' C' : Collage k P}
  {Φ : CollageProduct A B C} {Φ' : CollageProduct A' B' C'} {F F' : CollageHom A A'}
  {G G' : CollageHom B B'} {H H' : CollageHom C C'}

/-- An icon commutes with comparisons of composites of cells, on a pair of morphisms. -/
theorem icon_μ_comm (η : F ⟶ F') {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : A.Cell i j h)
    (Y : A.Cell j l h') :
    (F.μ h h' X Y).hom ≫ (η.app i l (h.trans h')).app (A.mul h h' X Y) =
      A'.mulHom h h' ((η.app i j h).app X) ((η.app j l h').app Y) ≫ (F'.μ h h' X Y).hom := by
  rw [Collage.mulHom, Category.assoc]
  exact η.μ_comm h h' X Y

section Product

variable (e : CollageProductHom Φ Φ' F G H) (e' : CollageProductHom Φ Φ' F' G' H')
  (η : F ⟶ F') (θ : G ⟶ G') (ζ : H ⟶ H')

/-- The square of three icons against two comparisons of products at one box. -/
def IconSquare {i j : P} (h : i ≤ j) : Prop :=
  ∀ (X : A.Cell i j h) (Y : B.Cell i j h),
    (e.iso h X Y).hom ≫ (ζ.app i j h).app (Φ.obj h X Y) =
      Φ'.map h ((η.app i j h).app X) ((θ.app i j h).app Y) ≫ (e'.iso h X Y).hom

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

/-- The square of icons against products holds on a composite box if it holds on the parts. -/
theorem icon_product_of_parts {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (uA : (A.balanced h h').IsBalancedDeligneKellyProduct)
    (uB : (B.balanced h h').IsBalancedDeligneKellyProduct)
    (e₁ : IconSquare e e' η θ ζ h) (e₂ : IconSquare e e' η θ ζ h') :
    IconSquare e e' η θ ζ (h.trans h') := by
  have nl : ∀ {X X' : A.Cell i l (h.trans h')} (a : X ⟶ X') {Y Y' : B.Cell i l (h.trans h')}
      (b : Y ⟶ Y'),
      Φ'.map _ ((F.app i l _).map a) ((G.app i l _).map b) ≫
          (e.iso _ X' Y').hom ≫ (ζ.app i l _).app (Φ.obj _ X' Y') =
        ((e.iso _ X Y).hom ≫ (ζ.app i l _).app (Φ.obj _ X Y)) ≫
          (H'.app i l _).map (Φ.map _ a b) := fun a _ _ b ↦ by
    rw [reassoc_of% e.iso_naturality (h.trans h') a b, Category.assoc, NatTrans.naturality]
  have nr : ∀ {X X' : A.Cell i l (h.trans h')} (a : X ⟶ X') {Y Y' : B.Cell i l (h.trans h')}
      (b : Y ⟶ Y'),
      Φ'.map _ ((F.app i l _).map a) ((G.app i l _).map b) ≫
          Φ'.map _ ((η.app i l _).app X') ((θ.app i l _).app Y') ≫ (e'.iso _ X' Y').hom =
        (Φ'.map _ ((η.app i l _).app X) ((θ.app i l _).app Y) ≫ (e'.iso _ X Y).hom) ≫
          (H'.app i l _).map (Φ.map _ a b) := fun a _ _ b ↦ by
    rw [CollageProduct.map_comp_assoc, NatTrans.naturality, NatTrans.naturality,
      ← CollageProduct.map_comp_assoc, e'.iso_naturality (h.trans h') a b, Category.assoc]
  intro X Y
  refine app_eq_of_mul uA ((F.cocontinuous i l _).comp
      (Φ'.cocontinuous_right i l _ ((G.app i l _).obj Y)))
    ((Φ.cocontinuous_right i l _ Y).comp (H'.cocontinuous i l _))
    (fun X ↦ (e.iso (h.trans h') X Y).hom ≫ (ζ.app i l _).app (Φ.obj _ X Y))
    (fun X ↦ Φ'.map (h.trans h') ((η.app i l _).app X) ((θ.app i l _).app Y) ≫
      (e'.iso (h.trans h') X Y).hom)
    (fun w ↦ ?_) (fun w ↦ ?_) (fun a a' ↦ ?_) X
  · simpa [bimap] using nl w (𝟙 Y)
  · simpa [bimap] using nr w (𝟙 Y)
  refine app_eq_of_mul uB ((G.cocontinuous i l _).comp
      (Φ'.cocontinuous_left i l _ ((F.app i l _).obj (A.mul h h' a a'))))
    ((Φ.cocontinuous_left i l _ (A.mul h h' a a')).comp (H'.cocontinuous i l _))
    (fun Y ↦ (e.iso (h.trans h') _ Y).hom ≫ (ζ.app i l _).app (Φ.obj _ _ Y))
    (fun Y ↦ Φ'.map (h.trans h') ((η.app i l _).app _) ((θ.app i l _).app Y) ≫
      (e'.iso (h.trans h') _ Y).hom)
    (fun w ↦ ?_) (fun w ↦ ?_) (fun b b' ↦ ?_) Y
  · simpa [bimap] using nl (𝟙 (A.mul h h' a a')) w
  · simpa [bimap] using nr (𝟙 (A.mul h h' a a')) w
  rw [← cancel_epi (Φ'.interchange h h' _ _ _ _ ≪≫
      Φ'.mapIso (h.trans h') (F.μ h h' a a') (G.μ h h' b b')).hom]
  simp only [Iso.trans_hom, CollageProduct.mapIso_hom, Category.assoc]
  rw [reassoc_of% e.iso_comp h h' a b a' b', NatTrans.naturality,
    reassoc_of% icon_μ_comm ζ h h' (Φ.obj h a b) (Φ.obj h' a' b'), Collage.mulHom_comp_assoc,
    e₁ a b, e₂ a' b', CollageProduct.map_comp_assoc, icon_μ_comm η, icon_μ_comm θ,
    ← CollageProduct.map_comp_assoc, ← reassoc_of% Φ'.interchange_naturality h h',
    e'.iso_comp h h' a b a' b', Collage.mulHom_comp_assoc]

end Product

section Point

variable {o : CollagePoint A} {o' : CollagePoint A'}

/-- The square of an icon against comparisons of points holds on a composite box if it holds on
the parts. -/
theorem icon_point_of_parts (η : F ⟶ F')
    (c : ∀ i j h, o'.cell i j h ≅ (F.app i j h).obj (o.cell i j h))
    (c' : ∀ i j h, o'.cell i j h ≅ (F'.app i j h).obj (o.cell i j h)) {i j l : P} (h : i ≤ j)
    (h' : j ≤ l)
    (hc : (o'.compIso h h').hom ≫ (c i l (h.trans h')).hom =
      A'.mulHom h h' (c i j h).hom (c j l h').hom ≫ (F.μ h h' _ _).hom ≫
        (F.app i l (h.trans h')).map (o.compIso h h').hom)
    (hc' : (o'.compIso h h').hom ≫ (c' i l (h.trans h')).hom =
      A'.mulHom h h' (c' i j h).hom (c' j l h').hom ≫ (F'.μ h h' _ _).hom ≫
        (F'.app i l (h.trans h')).map (o.compIso h h').hom)
    (e₁ : (c i j h).hom ≫ (η.app i j h).app (o.cell i j h) = (c' i j h).hom)
    (e₂ : (c j l h').hom ≫ (η.app j l h').app (o.cell j l h') = (c' j l h').hom) :
    (c i l (h.trans h')).hom ≫ (η.app i l (h.trans h')).app (o.cell i l (h.trans h')) =
      (c' i l (h.trans h')).hom := by
  rw [← cancel_epi (o'.compIso h h').hom, reassoc_of% hc, hc', NatTrans.naturality,
    reassoc_of% icon_μ_comm η h h', Collage.mulHom_comp_assoc, e₁, e₂]

end Point

end BraidedDualizability.BrTensModel

end
