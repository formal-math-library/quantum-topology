import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ProductCoherence

/-!
# Gluing of products of collages

A product of collages on the old points and one on the two last points, equal at the shared point,
are the restrictions of one product on all points. On the crossing cells it is the presented
product; its laws are those of the two sides and of the exchange on crossing cells.

## Main definitions

* `BraidedDualizability.BrTensModel.ProductGlue.glue`: the glued product.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.BrTensModel.ProductGlue

open Canon TensModel
open TensModel.CollageHom (firstLast junction le_junction universal_junction)
open QuadPresentation (IsPresented)

universe u

variable {k : Type u} [Field k] {I : Type} [Preorder I]
  {A B C : Collage k (WithTop (WithTop I))}
  (Φo : CollageProduct (A.restrict (Tail.oldPoints I)) (B.restrict (Tail.oldPoints I))
    (C.restrict (Tail.oldPoints I)))
  (Φl : CollageProduct (A.restrict (Tail.lastPoints I)) (B.restrict (Tail.lastPoints I))
    (C.restrict (Tail.lastPoints I)))
  (hj : atJunctionOld Φo = atJunctionLast Φl) (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

/-- `interchange_assoc`, solved for the exchange across the middle cut. -/
theorem interchange_assoc_middle {P : Type} [Preorder P] {A B C : Collage k P}
    (Φ : CollageProduct A B C) {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : A.Cell i j h) (Y : B.Cell i j h) (X' : A.Cell j l h') (Y' : B.Cell j l h')
    (X'' : A.Cell l p h'') (Y'' : B.Cell l p h'') :
    (Φ.interchange (h.trans h') h'' (A.mul h h' X X') (B.mul h h' Y Y') X'' Y'').hom ≫
        Φ.map (h.trans (h'.trans h'')) (A.assoc h h' h'' X X' X'').hom
            (B.assoc h h' h'' Y Y' Y'').hom ≫
          (Φ.interchange h (h'.trans h'') X Y (A.mul h' h'' X' X'') (B.mul h' h'' Y' Y'')).inv =
      (C.mulRight (h.trans h') h'' (Φ.interchange h h' X Y X' Y').inv (Φ.obj h'' X'' Y'') ≫
        (C.assoc h h' h'' _ _ _).hom) ≫
          C.mulHom h (h'.trans h'') (𝟙 (Φ.obj h X Y))
            (Φ.interchange h' h'' X' Y' X'' Y'').hom := by
  rw [← cancel_mono
      (Φ.interchange h (h'.trans h'') X Y (A.mul h' h'' X' X'') (B.mul h' h'' Y' Y'')).hom,
    Collage.mulHom_id_left]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [← Φ.interchange_assoc h h' h'' X Y X' Y' X'' Y'']
  simp [Collage.mulRight, ← NatTrans.comp_app_assoc, ← Functor.map_comp]

/-- The functors of the glued product. -/
def gluedFunctor : ∀ i j (h : i ≤ j), A.Cell i j h ⥤ B.Cell i j h ⥤ C.Cell i j h
  | some x, some y, h => Φo.functor x y (WithTop.coe_le_coe.1 h)
  | some x, none, _ => crossObj Φo Φl hj hA hB x
  | none, none, _ => (lastProduct Φo Φl hj).functor ⊤ ⊤ le_rfl
  | none, some y, h => absurd h (WithTop.not_top_le_coe y)

/-- The exchange of the glued product. -/
def gluedInterchange : ∀ {i j l : WithTop (WithTop I)} (h : i ≤ j) (h' : j ≤ l)
    (X : A.Cell i j h) (Y : B.Cell i j h) (X' : A.Cell j l h') (Y' : B.Cell j l h'),
    C.mul h h' (((gluedFunctor Φo Φl hj hA hB i j h).obj X).obj Y)
        (((gluedFunctor Φo Φl hj hA hB j l h').obj X').obj Y') ≅
      ((gluedFunctor Φo Φl hj hA hB i l (h.trans h')).obj (A.mul h h' X X')).obj
        (B.mul h h' Y Y')
  | some x, some y, some z, h, h' => fun X Y X' Y' ↦
    Φo.interchange (i := x) (j := y) (l := z) (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h')
      X Y X' Y'
  | some x, some y, none, h, _ => fun X Y Z W ↦
    ((interchangeLast Φo Φl hj hA hB (x := x) (y := y) (WithTop.coe_le_coe.1 h) X Y).app Z).app W
  | some x, none, none, _, _ => fun Z W t u ↦
    ((interchangeFirst Φo Φl hj hA hB x t u).app Z).app W
  | none, none, none, _, _ => fun t u t' u' ↦
    (lastProduct Φo Φl hj).interchange (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl t u t' u'
  | _, none, some z, _, h' => absurd h' (WithTop.not_top_le_coe z)
  | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)

/-- The products of units of the glued product. -/
def gluedUnitIso : ∀ i, C.unit i ≅
    ((gluedFunctor Φo Φl hj hA hB i i le_rfl).obj (A.unit i)).obj (B.unit i)
  | some x => Φo.unitIso x
  | none => (lastProduct Φo Φl hj).unitIso ⊤

/-- The product on all points made from the two products. -/
def glue : CollageProduct A B C where
  functor := gluedFunctor Φo Φl hj hA hB
  cocontinuous_left i j h :=
    match i, j, h with
    | some x, some y, h => Φo.cocontinuous_left x y (WithTop.coe_le_coe.1 h)
    | some x, none, _ => (cross Φo Φl hj hA hB x).cocontinuous_left
    | none, none, _ => (lastProduct Φo Φl hj).cocontinuous_left ⊤ ⊤ le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)
  cocontinuous_right i j h :=
    match i, j, h with
    | some x, some y, h => Φo.cocontinuous_right x y (WithTop.coe_le_coe.1 h)
    | some x, none, _ => (cross Φo Φl hj hA hB x).cocontinuous_right
    | none, none, _ => (lastProduct Φo Φl hj).cocontinuous_right ⊤ ⊤ le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)
  interchange := gluedInterchange Φo Φl hj hA hB
  unitIso := gluedUnitIso Φo Φl hj hA hB
  interchange_naturality {i j l} h h' :=
    match i, j, l, h, h' with
    | some x, some y, some z, h, h' => Φo.interchange_naturality (i := x) (j := y) (l := z)
      (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h')
    | some x, some y, none, h, _ => fun f _ _ g _ _ f' _ _ g' ↦
      interchangeLast_naturality Φo Φl hj hA hB (x := x) (y := y) (WithTop.coe_le_coe.1 h) f g f' g'
    | some x, none, none, _, _ => fun f' _ _ g' _ _ f _ _ g ↦
      interchangeFirst_naturality Φo Φl hj hA hB x f' g' f g
    | none, none, none, _, _ => (lastProduct Φo Φl hj).interchange_naturality (i := ⊤) (j := ⊤)
      (l := ⊤) le_rfl le_rfl
    | _, none, some z, _, h' => absurd h' (WithTop.not_top_le_coe z)
    | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)
  interchange_assoc {i j l p} h h' h'' :=
    match i, j, l, p, h, h', h'' with
    | some x, some y, some z, some v, h, h', h'' => Φo.interchange_assoc (i := x) (j := y)
      (l := z) (p := v) (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h')
      (WithTop.coe_le_coe.1 h'')
    | some x, some y, some z, none, h, h', _ => fun X Y X' Y' Z W ↦
      interchangeLast_assoc Φo Φl hj hA hB (x := x) (y := y) (z := z) (WithTop.coe_le_coe.1 h)
        (WithTop.coe_le_coe.1 h') X Y X' Y' Z W
    | some x, some y, none, none, h, _, _ => fun X Y Z W t u ↦
      interchangeMiddle_assoc Φo Φl hj hA hB (x := x) (y := y) (WithTop.coe_le_coe.1 h)
        X Y Z W t u
    | some x, none, none, none, _, _, _ => fun Z W t u t' u' ↦
      interchangeFirst_assoc Φo Φl hj hA hB x Z W t u t' u'
    | none, none, none, none, _, _, _ => (lastProduct Φo Φl hj).interchange_assoc (i := ⊤)
      (j := ⊤) (l := ⊤) (p := ⊤) le_rfl le_rfl le_rfl
    | _, _, none, some v, _, _, h'' => absurd h'' (WithTop.not_top_le_coe v)
    | _, none, some z, _, _, h', _ => absurd h' (WithTop.not_top_le_coe z)
    | none, some y, _, _, h, _, _ => absurd h (WithTop.not_top_le_coe y)
  interchange_lu {i j} h :=
    match i, j, h with
    | some x, some y, h => Φo.interchange_lu (i := x) (j := y) (WithTop.coe_le_coe.1 h)
    | some x, none, _ => fun Z W ↦ interchangeLast_unit Φo Φl hj hA hB x Z W
    | none, none, _ => (lastProduct Φo Φl hj).interchange_lu (i := ⊤) (j := ⊤) le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)
  interchange_ru {i j} h :=
    match i, j, h with
    | some x, some y, h => Φo.interchange_ru (i := x) (j := y) (WithTop.coe_le_coe.1 h)
    | some x, none, _ => fun Z W ↦ interchangeFirst_unit Φo Φl hj hA hB x Z W
    | none, none, _ => (lastProduct Φo Φl hj).interchange_ru (i := ⊤) (j := ⊤) le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)

/-- On the old points the glued product is the given one. -/
theorem glue_restrict_old : (glue Φo Φl hj hA hB).restrict (Tail.oldPoints I) = Φo := rfl

/-- At the shared point the left exchange is that of the product on the two last points. -/
theorem interchangeLast_junction (X : A.Cell (junction I) (junction I) le_rfl)
    (Y : B.Cell (junction I) (junction I) le_rfl) (Z : A.Cell (junction I) ⊤ le_top)
    (W : B.Cell (junction I) ⊤ le_top) :
    ((interchangeLast Φo Φl hj hA hB (x := (⊤ : WithTop I)) (y := ⊤) le_rfl X Y).app Z).app W =
      (lastProduct Φo Φl hj).interchange (i := firstLast) (j := firstLast) (l := ⊤) le_rfl le_top
        X Y Z W := by
  let η : (lastSource Φo Φl hj hA hB (x := (⊤ : WithTop I)) (y := ⊤) le_rfl X Y).functor ⟶
      (lastTarget Φo Φl hj hA hB (x := (⊤ : WithTop I)) (y := ⊤) le_rfl X Y).functor :=
    { app := fun Z ↦
        { app := fun W ↦ ((lastProduct Φo Φl hj).interchange (i := firstLast) (j := firstLast)
            (l := ⊤) le_rfl le_top X Y Z W).hom
          naturality := fun W W' g ↦ by
            have e := (lastProduct Φo Φl hj).interchange_naturality (i := firstLast)
              (j := firstLast) (l := ⊤) le_rfl le_top (𝟙 X) (𝟙 Y) (𝟙 Z) g
            erw [bimap_id, Collage.mulHom_id_left, Collage.mulHom_id_left, Collage.mulHom_id_left,
              Collage.mulLeft, Collage.mulLeft, CategoryTheory.Functor.map_id, bimap_id_left,
              bimap_id_left] at e
            exact e }
      naturality := fun Z Z' f ↦ by
        ext W
        have e := (lastProduct Φo Φl hj).interchange_naturality (i := firstLast)
          (j := firstLast) (l := ⊤) le_rfl le_top (𝟙 X) (𝟙 Y) f (𝟙 W)
        erw [bimap_id, Collage.mulHom_id_left, Collage.mulHom_id_left, Collage.mulHom_id_left,
          Collage.mulLeft, Collage.mulLeft, Collage.mulLeft, CategoryTheory.Functor.map_id,
          bimap_id_right, bimap_id_right] at e
        exact e }
  refine Iso.ext (NatTrans.congr_app (NatTrans.congr_app (IsPresented.unique
    (universal_junction hA ⊤) (universal_junction hB ⊤)
    (isPresented_interchangeLast Φo Φl hj hA hB (x := (⊤ : WithTop I)) (y := ⊤) le_rfl X Y)
    (θ := η) ?_ (fun _ _ ↦ rfl) fun _ _ ↦ rfl) Z) W)
  intro m m' n n'
  have e := interchange_assoc_inv (lastProduct Φo Φl hj) (i := firstLast) (j := firstLast)
    (l := firstLast) (p := ⊤) le_rfl le_rfl le_top X Y m m' n n'
  rw [lastProduct_interchange Φo Φl hj X Y m m'] at e
  exact e

/-- At the shared point the right exchange is that of the product on the two last points. -/
theorem interchangeFirst_junction (Z : A.Cell (junction I) ⊤ le_top)
    (W : B.Cell (junction I) ⊤ le_top) (t : A.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl)
    (u : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl) :
    ((interchangeFirst Φo Φl hj hA hB ⊤ t u).app Z).app W =
      (lastProduct Φo Φl hj).interchange (i := firstLast) (j := ⊤) (l := ⊤) le_top le_rfl
        Z W t u := by
  let η : (firstSource Φo Φl hj hA hB ⊤ t u).functor ⟶
      (firstTarget Φo Φl hj hA hB ⊤ t u).functor :=
    { app := fun Z ↦
        { app := fun W ↦ ((lastProduct Φo Φl hj).interchange (i := firstLast) (j := ⊤)
            (l := ⊤) le_top le_rfl Z W t u).hom
          naturality := fun W W' g ↦ by
            have e := (lastProduct Φo Φl hj).interchange_naturality (i := firstLast)
              (j := ⊤) (l := ⊤) le_top le_rfl (𝟙 Z) g (𝟙 t) (𝟙 u)
            erw [bimap_id ((lastProduct Φo Φl hj).functor ⊤ ⊤ le_rfl), Collage.mulHom_id_right,
              Collage.mulHom_id_right, Collage.mulHom_id_right, bimap_id_left] at e
            have hz : A.mulRight (i := junction I) le_top le_rfl (𝟙 Z) t = 𝟙 _ := by
              simp [Collage.mulRight]
            erw [hz, bimap_id_left] at e
            exact e }
      naturality := fun Z Z' f ↦ by
        ext W
        have e := (lastProduct Φo Φl hj).interchange_naturality (i := firstLast)
          (j := ⊤) (l := ⊤) le_top le_rfl f (𝟙 W) (𝟙 t) (𝟙 u)
        erw [bimap_id ((lastProduct Φo Φl hj).functor ⊤ ⊤ le_rfl), Collage.mulHom_id_right,
          Collage.mulHom_id_right, Collage.mulHom_id_right, bimap_id_right] at e
        have hw : B.mulRight (i := junction I) le_top le_rfl (𝟙 W) u = 𝟙 _ := by
          simp [Collage.mulRight]
        erw [hw, bimap_id_right] at e
        exact e }
  refine Iso.ext (NatTrans.congr_app (NatTrans.congr_app (IsPresented.unique
    (universal_junction hA ⊤) (universal_junction hB ⊤)
    (isPresented_interchangeFirst Φo Φl hj hA hB ⊤ t u)
    (θ := η) ?_ (fun _ _ ↦ rfl) fun _ _ ↦ rfl) Z) W)
  intro m m' n n'
  exact interchange_assoc_middle (lastProduct Φo Φl hj) (i := firstLast) (j := firstLast)
    (l := ⊤) (p := ⊤) le_rfl le_top le_rfl m m' n n' t u

/-- On the two last points the glued product is the given one. -/
theorem glue_restrict_last : (glue Φo Φl hj hA hB).restrict (Tail.lastPoints I) = Φl := by
  refine Eq.trans ?_ (lastProduct_eq Φo Φl hj)
  have hf : ((glue Φo Φl hj hA hB).restrict (Tail.lastPoints I)).functor =
      (lastProduct Φo Φl hj).functor := by
    funext i j h
    match i, j, h with
    | some ⟨⟩, some ⟨⟩, _ => rfl
    | some ⟨⟩, none, _ => rfl
    | none, none, _ => rfl
    | none, some ⟨⟩, h => exact absurd h (WithTop.not_top_le_coe _)
  refine CollageProduct.ext_of_heq hf (fun {i j l} h h' X Y X' Y' ↦ ?_) fun i ↦ ?_
  · match i, j, l, h, h' with
    | some ⟨⟩, some ⟨⟩, some ⟨⟩, _, _ =>
      exact heq_of_eq (lastProduct_interchange Φo Φl hj X Y X' Y').symm
    | some ⟨⟩, some ⟨⟩, none, _, _ =>
      exact heq_of_eq (interchangeLast_junction Φo Φl hj hA hB X Y X' Y')
    | some ⟨⟩, none, none, _, _ =>
      exact heq_of_eq (interchangeFirst_junction Φo Φl hj hA hB X Y X' Y')
    | none, none, none, _, _ => exact HEq.rfl
    | _, none, some ⟨⟩, _, h' => exact absurd h' (WithTop.not_top_le_coe _)
    | none, some ⟨⟩, _, h, _ => exact absurd h (WithTop.not_top_le_coe _)
  · match i with
    | some ⟨⟩ => exact heq_of_eq (lastProduct_unitIso Φo Φl hj).symm
    | none => exact HEq.rfl

end BraidedDualizability.BrTensModel.ProductGlue

namespace BraidedDualizability.BrTensModel

open Canon TensModel

universe u

/-- Two products of collages equal at the shared point are the restrictions of one product. -/
theorem exists_glue_product {k : Type u} [Field k] {I : Type} [Preorder I]
    {A B C : Collage k (WithTop (WithTop I))} (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram)
    (Φo : CollageProduct (A.restrict (Tail.oldPoints I)) (B.restrict (Tail.oldPoints I))
      (C.restrict (Tail.oldPoints I)))
    (Φl : CollageProduct (A.restrict (Tail.lastPoints I)) (B.restrict (Tail.lastPoints I))
      (C.restrict (Tail.lastPoints I)))
    (h : ProductGlue.atJunctionOld Φo = ProductGlue.atJunctionLast Φl) :
    ∃ Φ : CollageProduct A B C,
      Φ.restrict (Tail.oldPoints I) = Φo ∧ Φ.restrict (Tail.lastPoints I) = Φl :=
  ⟨ProductGlue.glue Φo Φl h hA hB, ProductGlue.glue_restrict_old Φo Φl h hA hB,
    ProductGlue.glue_restrict_last Φo Φl h hA hB⟩

end BraidedDualizability.BrTensModel

end
