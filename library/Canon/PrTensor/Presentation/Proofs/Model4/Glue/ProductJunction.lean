import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ProductConj
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.QuadPresentation
import Canon.PrTensor.Presentation.Proofs.Model.QuadrupleExtension
import Canon.PrTensor.Presentation.Proofs.Model.Spine.HomGlueComparison

/-!
# Products of collages across a shared point

A product of collages on the old points and one on the two last points which agree at the shared
point multiply quadruples of cells meeting there; this is balanced over pairs of cells at the
shared point, so it extends to a bifunctor on the crossing cells.

## Main results

* `BraidedDualizability.BrTensModel.ProductGlue.exists_crossBifunctor`: the bifunctor on crossing
  cells, given on quadruples.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel.ProductGlue

open Canon TensModel
open TensModel.CollageHom (firstLast junction le_junction universal_junction)

universe u

variable {k : Type u} [Field k] {I : Type} [Preorder I]
  {A B C : Collage k (WithTop (WithTop I))}
  (Φo : CollageProduct (A.restrict (Tail.oldPoints I)) (B.restrict (Tail.oldPoints I))
    (C.restrict (Tail.oldPoints I)))
  (Φl : CollageProduct (A.restrict (Tail.lastPoints I)) (B.restrict (Tail.lastPoints I))
    (C.restrict (Tail.lastPoints I)))

/-- What a product on the old points is at the shared point. -/
abbrev atJunctionOld :=
  Φo.restrict (OrderHom.const PUnit.{1} (⊤ : WithTop I))

/-- What a product on the two last points is at the shared point. -/
abbrev atJunctionLast : CollageProduct
    ((A.restrict (Tail.oldPoints I)).restrict (OrderHom.const PUnit.{1} (⊤ : WithTop I)))
    ((B.restrict (Tail.oldPoints I)).restrict (OrderHom.const PUnit.{1} (⊤ : WithTop I)))
    ((C.restrict (Tail.oldPoints I)).restrict (OrderHom.const PUnit.{1} (⊤ : WithTop I))) :=
  Φl.restrict (OrderHom.const PUnit.{1} firstLast)

variable (hj : atJunctionOld Φo = atJunctionLast Φl)

/-- The functors of `Φl`, those of `Φo` at the shared point. -/
def lastFunctors : ∀ i j (h : i ≤ j), (A.restrict (Tail.lastPoints I)).Cell i j h ⥤
    (B.restrict (Tail.lastPoints I)).Cell i j h ⥤ (C.restrict (Tail.lastPoints I)).Cell i j h
  | some ⟨⟩, some ⟨⟩, _ => Φo.functor ⊤ ⊤ le_rfl
  | some _, none, h => Φl.functor _ _ h
  | none, j, h => Φl.functor _ j h

include hj in
/-- The functors with the shared point replaced are those given. -/
theorem lastFunctors_eq : Φl.functor = lastFunctors Φo Φl := by
  funext i j h
  match i, j, h with
  | some ⟨⟩, some ⟨⟩, _ =>
    exact congrArg (fun Φ ↦ CollageProduct.functor Φ PUnit.unit PUnit.unit le_rfl) hj.symm
  | some _, none, _ => rfl
  | none, _, _ => rfl

/-- The product on the two last points, with the functor of `Φo` at the shared point. -/
def lastProduct : CollageProduct (A.restrict (Tail.lastPoints I))
    (B.restrict (Tail.lastPoints I)) (C.restrict (Tail.lastPoints I)) :=
  CollageProductConj.conj Φl (lastFunctors Φo Φl) fun i j h ↦
    eqToIso (congrFun (congrFun (congrFun (lastFunctors_eq Φo Φl hj) i) j) h)

/-- The product with the shared point replaced is the given one. -/
theorem lastProduct_eq : lastProduct Φo Φl hj = Φl :=
  CollageProductConj.conj_eq _ _ _ (lastFunctors_eq Φo Φl hj) rfl

/-- At the shared point the replaced product is the old one. -/
theorem lastProduct_junction : atJunctionLast (lastProduct Φo Φl hj) = atJunctionOld Φo := by
  rw [lastProduct_eq]
  exact hj.symm

/-- At the shared point the two products have the same exchange. -/
theorem lastProduct_interchange (c : A.Cell (junction I) (junction I) le_rfl)
    (d : B.Cell (junction I) (junction I) le_rfl) (c' : A.Cell (junction I) (junction I) le_rfl)
    (d' : B.Cell (junction I) (junction I) le_rfl) :
    (lastProduct Φo Φl hj).interchange (i := firstLast) (j := firstLast) (l := firstLast) le_rfl
        le_rfl c d c' d' =
      Φo.interchange (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl c d c' d' :=
  eq_of_heq (congr_arg_heq (fun Φ ↦ Φ.interchange (i := PUnit.unit) (j := PUnit.unit)
    (l := PUnit.unit) le_rfl le_rfl c d c' d') (lastProduct_junction Φo Φl hj))

/-- At the shared point the two products have the same comparison of units. -/
theorem lastProduct_unitIso : (lastProduct Φo Φl hj).unitIso firstLast = Φo.unitIso ⊤ :=
  eq_of_heq (congr_arg_heq (fun Φ ↦ Φ.unitIso PUnit.unit) (lastProduct_junction Φo Φl hj))

attribute [local instance] prodLeftAction prodRightAction
attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

variable (x : WithTop I)

/-- The product of the values of the two products on quadruples meeting at the shared point. -/
def crossFunctor :
    A.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x) ×
        B.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x) ⥤
      A.Cell (junction I) ⊤ le_top × B.Cell (junction I) ⊤ le_top ⥤
        C.Cell (x : WithTop (WithTop I)) ⊤ le_top :=
  Functor.uncurry.obj (Φo.functor x ⊤ le_top) ⋙ C.comp (le_junction x) le_top ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (Functor.uncurry.obj ((lastProduct Φo Φl hj).functor firstLast ⊤ le_top))

/-- The balancing of the product of the two values. -/
def crossBalance
    (X : A.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x) ×
      B.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x))
    (c : A.Cell (junction I) (junction I) le_rfl × B.Cell (junction I) (junction I) le_rfl)
    (n : A.Cell (junction I) ⊤ le_top × B.Cell (junction I) ⊤ le_top) :
    ((crossFunctor Φo Φl hj x).obj
        ((A.mul (le_junction x) le_rfl X.1 c.1, B.mul (le_junction x) le_rfl X.2 c.2))).obj n ≅
      ((crossFunctor Φo Φl hj x).obj X).obj
        ((A.mul le_rfl le_top c.1 n.1, B.mul le_rfl le_top c.2 n.2)) :=
  C.balanceVia (le_junction x) le_top
    (Φo.interchange (i := x) (j := ⊤) (l := ⊤) le_top le_rfl X.1 X.2 c.1 c.2)
    ((lastProduct Φo Φl hj).interchange (i := firstLast) (j := firstLast) (l := ⊤) le_rfl le_top
      c.1 c.2 n.1 n.2)

/-- The crossing functor on a morphism of pairs on the left. -/
theorem crossFunctor_map_app {X X' : A.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x) ×
      B.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x)} (f : X ⟶ X')
    (n : A.Cell (junction I) ⊤ le_top × B.Cell (junction I) ⊤ le_top) :
    ((crossFunctor Φo Φl hj x).map f).app n =
      C.mulHom (le_junction x) le_top (Φo.map le_top f.1 f.2)
        (𝟙 ((lastProduct Φo Φl hj).obj (i := firstLast) (j := ⊤) le_top n.1 n.2)) := by
  exact (C.mulHom_id_right (le_junction x) le_top _ _).symm

/-- The crossing functor on a morphism of pairs on the right. -/
theorem crossFunctor_obj_map
    (X : A.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x) ×
      B.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x))
    {n n' : A.Cell (junction I) ⊤ le_top × B.Cell (junction I) ⊤ le_top} (g : n ⟶ n') :
    ((crossFunctor Φo Φl hj x).obj X).map g =
      C.mulHom (le_junction x) le_top (𝟙 (Φo.obj (i := x) (j := ⊤) le_top X.1 X.2))
        ((lastProduct Φo Φl hj).map (i := firstLast) (j := ⊤) le_top g.1 g.2) := by
  exact (C.mulHom_id_left (le_junction x) le_top _ _).symm

/-- The crossing functor on the left, in values of the two products. -/
theorem crossFunctor_map_app_pair
    {X X' : A.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x) ×
      B.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x)} (f : X ⟶ X')
    (n : A.Cell (junction I) ⊤ le_top × B.Cell (junction I) ⊤ le_top) :
    ((crossFunctor Φo Φl hj x).map f).app n =
      C.mulHom (le_junction x) le_top (Φo.map le_top f.1 f.2)
        ((lastProduct Φo Φl hj).map (i := firstLast) (j := ⊤) le_top (𝟙 n.1) (𝟙 n.2)) :=
  (crossFunctor_map_app Φo Φl hj x f n).trans (congrArg (C.mulHom (le_junction x) le_top _)
    ((lastProduct Φo Φl hj).map_id (i := firstLast) (j := ⊤) le_top n.1 n.2).symm)

/-- The crossing functor on the right, in values of the two products. -/
theorem crossFunctor_obj_map_pair
    (X : A.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x) ×
      B.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x))
    {n n' : A.Cell (junction I) ⊤ le_top × B.Cell (junction I) ⊤ le_top} (g : n ⟶ n') :
    ((crossFunctor Φo Φl hj x).obj X).map g =
      C.mulHom (le_junction x) le_top (Φo.map le_top (𝟙 X.1) (𝟙 X.2))
        ((lastProduct Φo Φl hj).map (i := firstLast) (j := ⊤) le_top g.1 g.2) :=
  (crossFunctor_obj_map Φo Φl hj x X g).trans
    (congrArg (fun t ↦ C.mulHom (le_junction x) le_top t _)
      (Φo.map_id (i := x) (j := ⊤) le_top X.1 X.2).symm)

/-- `crossBalance` is natural in each of its arguments. -/
theorem crossBalance_naturality
    {X X' : A.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x) ×
      B.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x)} (f : X ⟶ X')
    {c c' : A.Cell (junction I) (junction I) le_rfl × B.Cell (junction I) (junction I) le_rfl}
    (g : c ⟶ c')
    {n n' : A.Cell (junction I) ⊤ le_top × B.Cell (junction I) ⊤ le_top} (e : n ⟶ n') :
    C.mulHom (le_junction x) le_top
        (Φo.map le_top (A.mulHom (le_junction x) le_rfl f.1 g.1)
          (B.mulHom (le_junction x) le_rfl f.2 g.2))
        ((lastProduct Φo Φl hj).map (i := firstLast) (j := ⊤) le_top e.1 e.2) ≫
        (crossBalance Φo Φl hj x X' c' n').hom =
      (crossBalance Φo Φl hj x X c n).hom ≫
        C.mulHom (le_junction x) le_top (Φo.map le_top f.1 f.2)
          ((lastProduct Φo Φl hj).map (i := firstLast) (j := ⊤) le_top
            (A.mulHom le_rfl le_top g.1 e.1) (B.mulHom le_rfl le_top g.2 e.2)) :=
  C.balanceVia_naturality _ _ (g := Φo.map (i := ⊤) (j := ⊤) le_rfl g.1 g.2)
    (Φo.interchange_naturality (i := x) (j := ⊤) (l := ⊤) le_top le_rfl f.1 f.2 g.1 g.2)
    ((lastProduct Φo Φl hj).interchange_naturality (i := firstLast) (j := firstLast) (l := ⊤)
      le_rfl le_top g.1 g.2 e.1 e.2)

/-- The product of the two values is balanced over pairs at the shared point. -/
def crossBalancing : Balancing
    (A.Cell (junction I) (junction I) le_rfl × B.Cell (junction I) (junction I) le_rfl)
    (crossFunctor Φo Φl hj x) where
  balance X c n := crossBalance Φo Φl hj x X c n
  naturality_left {X X'} f c n := by
    rw [crossFunctor_map_app_pair, crossFunctor_map_app_pair]
    have e := crossBalance_naturality Φo Φl hj x f (c := c) (c' := c) ((𝟙 c.1, 𝟙 c.2))
      (n := n) (n' := n) ((𝟙 n.1, 𝟙 n.2))
    simp only [Collage.mulHom_id (B := A), Collage.mulHom_id (B := B)] at e
    simp only [Collage.mulHom_id_right (B := A), Collage.mulHom_id_right (B := B)] at e
    exact e
  naturality_middle X {c c'} g n := by
    rw [crossFunctor_map_app_pair, crossFunctor_obj_map_pair]
    have e := crossBalance_naturality Φo Φl hj x (X := X) (X' := X) ((𝟙 X.1, 𝟙 X.2)) g
      (n := n) (n' := n) ((𝟙 n.1, 𝟙 n.2))
    simp only [Collage.mulHom_id_right (B := A), Collage.mulHom_id_right (B := B),
      Collage.mulHom_id_left (B := A), Collage.mulHom_id_left (B := B)] at e
    exact e
  naturality_right X c {n n'} v := by
    rw [crossFunctor_obj_map_pair, crossFunctor_obj_map_pair]
    have e := crossBalance_naturality Φo Φl hj x (X := X) (X' := X) ((𝟙 X.1, 𝟙 X.2))
      (c := c) (c' := c) ((𝟙 c.1, 𝟙 c.2)) v
    simp only [Collage.mulHom_id (B := A), Collage.mulHom_id (B := B)] at e
    simp only [Collage.mulHom_id_left (B := A), Collage.mulHom_id_left (B := B)] at e
    exact e
  pentagon X c c' n := by
    rw [crossFunctor_map_app, crossFunctor_obj_map]
    have e₁ := Φo.interchange_assoc (i := x) (j := ⊤) (l := ⊤) (p := ⊤) le_top le_rfl le_rfl
      X.1 X.2 c.1 c.2 c'.1 c'.2
    have e₂ := (lastProduct Φo Φl hj).interchange_assoc (i := firstLast) (j := firstLast)
      (l := firstLast) (p := ⊤) le_rfl le_rfl le_top c.1 c.2 c'.1 c'.2 n.1 n.2
    rw [← Collage.mulHom_id_left, ← Collage.mulHom_id_right] at e₁ e₂
    rw [lastProduct_interchange Φo Φl hj c.1 c.2 c'.1 c'.2] at e₂
    exact C.balanceVia_pentagon (le_junction x) le_top _ _ _
      (Φo.interchange (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl c.1 c.2 c'.1 c'.2) _ _ _
      (Φo.mapIso le_top (A.assoc (le_junction x) le_rfl le_rfl X.1 c.1 c'.1)
        (B.assoc (le_junction x) le_rfl le_rfl X.2 c.2 c'.2))
      ((lastProduct Φo Φl hj).mapIso (i := firstLast) (j := ⊤) le_top
        (A.assoc le_rfl le_rfl le_top c.1 c'.1 n.1) (B.assoc le_rfl le_rfl le_top c.2 c'.2 n.2))
      e₁ e₂
  triangle X n := by
    rw [crossFunctor_map_app, crossFunctor_obj_map]
    have e₁ := Φo.interchange_ru (i := x) (j := ⊤) le_top X.1 X.2
    have e₂ := (lastProduct Φo Φl hj).interchange_lu (i := firstLast) (j := ⊤) le_top n.1 n.2
    rw [← Collage.mulHom_id_left] at e₁
    rw [← Collage.mulHom_id_right, lastProduct_unitIso Φo Φl hj] at e₂
    exact C.balanceVia_triangle (le_junction x) le_top _ _ (Φo.unitIso ⊤)
      (Φo.mapIso le_top (A.ru (le_junction x) X.1) (B.ru (le_junction x) X.2))
      ((lastProduct Φo Φl hj).mapIso (i := firstLast) (j := ⊤) le_top
        (A.lu le_top n.1) (B.lu le_top n.2)) e₁ e₂

/-- The bifunctor on crossing cells, given on quadruples meeting at the shared point. -/
theorem exists_crossBifunctor (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram) :
    ∃ H : A.Cell (x : WithTop (WithTop I)) ⊤ le_top ⥤
        B.Cell (x : WithTop (WithTop I)) ⊤ le_top ⥤ C.Cell (x : WithTop (WithTop I)) ⊤ le_top,
      (∀ r, IsCocontinuousLinear k (H.obj r)) ∧
      (∀ r', IsCocontinuousLinear k (H.flip.obj r')) ∧
      ∃ e : quadFunctor (A.balanced (i := (x : WithTop (WithTop I))) (j := junction I) (l := ⊤)
            (le_junction x) le_top)
          (B.balanced (i := (x : WithTop (WithTop I))) (j := junction I) (l := ⊤)
            (le_junction x) le_top) H ≅ crossFunctor Φo Φl hj x,
        (quadBalancing _ _ H).Commutes (crossBalancing Φo Φl hj x)
          fun X n ↦ (e.hom.app X).app n :=
  exists_quadBifunctor (universal_junction hA x) (universal_junction hB x)
    (crossBalancing Φo Φl hj x)
    (fun m' _ ↦ ((Φo.cocontinuous_right x ⊤ le_top m').comp
      (C.cocontinuous_right (le_junction x) le_top _)).of_iso
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
          (Category.comp_id _).trans ((congrArg (fun t ↦ C.mulRight (le_junction x) le_top t _)
            (bimap_id_right (Φo.functor x ⊤ le_top) f m').symm).trans (Category.id_comp _).symm)))
    (fun _ n' ↦ (((lastProduct Φo Φl hj).cocontinuous_right firstLast ⊤ le_top n').comp
      (C.cocontinuous_left (le_junction x) le_top _)).of_iso
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
          (Category.comp_id _).trans ((congrArg (fun t ↦ C.mulLeft (le_junction x) le_top _ t)
            (bimap_id_right ((lastProduct Φo Φl hj).functor firstLast ⊤ le_top) f n').symm).trans
              (Category.id_comp _).symm)))
    (fun m _ ↦ ((Φo.cocontinuous_left x ⊤ le_top m).comp
      (C.cocontinuous_right (le_junction x) le_top _)).of_iso
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
          (Category.comp_id _).trans ((congrArg (fun t ↦ C.mulRight (le_junction x) le_top t _)
            (bimap_id_left (Φo.functor x ⊤ le_top) m f).symm).trans (Category.id_comp _).symm)))
    (fun _ n ↦ (((lastProduct Φo Φl hj).cocontinuous_left firstLast ⊤ le_top n).comp
      (C.cocontinuous_left (le_junction x) le_top _)).of_iso
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
          (Category.comp_id _).trans ((congrArg (fun t ↦ C.mulLeft (le_junction x) le_top _ t)
            (bimap_id_left ((lastProduct Φo Φl hj).functor firstLast ⊤ le_top) n f).symm).trans
              (Category.id_comp _).symm)))

end BraidedDualizability.BrTensModel.ProductGlue

end
