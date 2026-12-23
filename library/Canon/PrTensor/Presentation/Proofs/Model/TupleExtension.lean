/-
Extension of the constraints of a tupling from pure cells.
-/
import Canon.PrTensor.Presentation.Proofs.Model.Trifunctor
import Canon.PrTensor.Presentation.Proofs.Model.LevelComparison
import Canon.PrTensor.Presentation.Proofs.Model.TuplePairing

/-!
# Constraints on pure cells

Morphisms out of products of up to four cells of a tupling are detected on the pure cells of a
single tuple, and the associativity and symmetry that the pairings prescribe there extend to all
cells.

* `BraidedDualizability.TensModel.Tupling.hom_ext₂`: detection for two factors.
* `BraidedDualizability.TensModel.Tupling.exists_α`: associativity.
* `BraidedDualizability.TensModel.Tupling.exists_σ`: symmetry.
-/

noncomputable section

open Canon CategoryTheory
open scoped CategoryTheory.Prod

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P]

/-- A product of cells on a morphism of the second factor. -/
theorem CollageProduct.obj_map {A B C : Collage k P} (Φ : CollageProduct A B C) {i j : P}
    (h : i ≤ j) (X : A.Cell i j h) {Y Y' : B.Cell i j h} (g : Y ⟶ Y') :
    ((Φ.functor i j h).obj X).map g = Φ.map h (𝟙 X) g := by
  simp [bimap]

namespace Tupling

variable {B : Fin m → Collage k P} (M : Tupling B) {E S T U V R TU UV W : Fin m → Bool}
  {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A] {i j : P} {h : i ≤ j}

/-- The product along a splitting. -/
abbrev product (d : IsColourSum T U W) :
    CollageProduct (M.span T).collage (M.span U).collage (M.span W).collage :=
  (M.pairing d).prod

/-- The pure cell of a tuple. -/
abbrev cell (S : Fin m → Bool) {i j : P} (h : i ≤ j) (x : TupleCell B S i j h) :
    (M.span S).collage.Cell i j h :=
  ((M.span S).pure i j h).obj x

/-- The pure cell of a morphism of tuples. -/
abbrev cellMap (S : Fin m → Bool) {i j : P} (h : i ≤ j) {x y : TupleCell B S i j h} (f : x ⟶ y) :
    M.cell S h x ⟶ M.cell S h y :=
  ((M.span S).pure i j h).map f

/-- Morphisms out of a product of two cells are known on the pure cells of one tuple. -/
theorem hom_ext₂ (d : IsColourSum T U W) {G : (M.span W).collage.Cell i j h ⥤ A}
    (hG : IsCocontinuousLinear k G) {X : (M.span T).collage.Cell i j h}
    {Y : (M.span U).collage.Cell i j h} {Z : A} {f g : G.obj ((M.product d).obj h X Y) ⟶ Z}
    (e : ∀ (x : TupleCell B W i j h) (a : M.cell T h ((TupleCell.left d i j h).obj x) ⟶ X)
      (b : M.cell U h ((TupleCell.right d i j h).obj x) ⟶ Y),
      G.map ((M.product d).map h a b) ≫ f = G.map ((M.product d).map h a b) ≫ g) : f = g := by
  refine ((M.span T).isSpanningBase i j h).hom_ext₂ ((M.span U).isSpanningBase i j h)
    (T := (M.product d).functor i j h ⋙ (Functor.whiskeringRight _ _ A).obj G)
    (fun c ↦ ((M.product d).cocontinuous_left i j h c).comp hG)
    (fun c ↦ ((M.product d).cocontinuous_right i j h c).comp hG) fun x u y v ↦ ?_
  let r := (TupleCell.split B d i j h).objObjPreimageIso (x, y)
  let r₁ := ((M.span T).pure i j h).mapIso ((CategoryTheory.Prod.fst _ _).mapIso r)
  let r₂ := ((M.span U).pure i j h).mapIso ((CategoryTheory.Prod.snd _ _).mapIso r)
  have hw : G.map ((M.product d).map h r₁.hom r₂.hom ≫ (M.product d).map h u v) ≫ f =
      G.map ((M.product d).map h r₁.hom r₂.hom ≫ (M.product d).map h u v) ≫ g := by
    rw [CollageProduct.map_comp]
    exact e _ _ _
  rw [Functor.map_comp, Category.assoc, Category.assoc] at hw
  have hw' := (cancel_epi (G.mapIso ((M.product d).mapIso h r₁ r₂)).hom).1 hw
  rw [CollageProduct.map, bimap, Functor.map_comp, Category.assoc, Category.assoc] at hw'
  exact hw'

/-- Morphisms out of a product of three cells are known on the pure cells of one tuple. -/
theorem hom_ext₃ (d₁ : IsColourSum T U TU) (d₂ : IsColourSum TU V W)
    {G : (M.span W).collage.Cell i j h ⥤ A} (hG : IsCocontinuousLinear k G)
    {X : (M.span T).collage.Cell i j h} {Y : (M.span U).collage.Cell i j h}
    {Z : (M.span V).collage.Cell i j h} {O : A}
    {f g : G.obj ((M.product d₂).obj h ((M.product d₁).obj h X Y) Z) ⟶ O}
    (e : ∀ (x : TupleCell B W i j h)
      (a : M.cell T h ((TupleCell.left d₁ i j h).obj ((TupleCell.left d₂ i j h).obj x)) ⟶ X)
      (b : M.cell U h ((TupleCell.right d₁ i j h).obj ((TupleCell.left d₂ i j h).obj x)) ⟶ Y)
      (c : M.cell V h ((TupleCell.right d₂ i j h).obj x) ⟶ Z),
      G.map ((M.product d₂).map h ((M.product d₁).map h a b) c) ≫ f =
        G.map ((M.product d₂).map h ((M.product d₁).map h a b) c) ≫ g) : f = g := by
  refine ((M.span V).isSpanningBase i j h).hom_ext
    (((M.product d₂).cocontinuous_left i j h _).comp hG) fun z c ↦ ?_
  refine M.hom_ext₂ d₁
    (((M.product d₂).cocontinuous_right i j h (M.cell V h z)).comp hG) fun x a b ↦ ?_
  let r := (TupleCell.split B d₂ i j h).objObjPreimageIso (x, z)
  let r₁ := (CategoryTheory.Prod.fst _ _).mapIso r
  let r₂ := (CategoryTheory.Prod.snd _ _).mapIso r
  let s₁ := ((M.span T).pure i j h).mapIso ((TupleCell.left d₁ i j h).mapIso r₁)
  let s₂ := ((M.span U).pure i j h).mapIso ((TupleCell.right d₁ i j h).mapIso r₁)
  let s₃ := ((M.span V).pure i j h).mapIso r₂
  have hw : G.map ((M.product d₂).map h ((M.product d₁).map h s₁.hom s₂.hom) s₃.hom ≫
        (M.product d₂).map h ((M.product d₁).map h a b) c) ≫ f =
      G.map ((M.product d₂).map h ((M.product d₁).map h s₁.hom s₂.hom) s₃.hom ≫
        (M.product d₂).map h ((M.product d₁).map h a b) c) ≫ g := by
    rw [CollageProduct.map_comp, CollageProduct.map_comp]
    exact e _ _ _ _
  rw [Functor.map_comp, Category.assoc, Category.assoc] at hw
  have hw' := (cancel_epi
    (G.mapIso ((M.product d₂).mapIso h ((M.product d₁).mapIso h s₁ s₂) s₃)).hom).1 hw
  have key : (M.product d₂).map h ((M.product d₁).map h a b) c =
      (((M.product d₂).functor i j h).map ((M.product d₁).map h a b)).app _ ≫
        (((M.product d₂).functor i j h).obj _).map c := rfl
  rw [key, Functor.map_comp, Category.assoc, Category.assoc] at hw'
  exact hw'

/-- Morphisms out of a product of four cells are known on the pure cells of one tuple. -/
theorem hom_ext₄ {TUV : Fin m → Bool} (d₁ : IsColourSum T U TU) (d₂ : IsColourSum TU V TUV)
    (d₃ : IsColourSum TUV R W) {G : (M.span W).collage.Cell i j h ⥤ A}
    (hG : IsCocontinuousLinear k G) {X : (M.span T).collage.Cell i j h}
    {Y : (M.span U).collage.Cell i j h} {Z : (M.span V).collage.Cell i j h}
    {O : (M.span R).collage.Cell i j h} {Q : A}
    {f g : G.obj ((M.product d₃).obj h ((M.product d₂).obj h ((M.product d₁).obj h X Y) Z) O) ⟶ Q}
    (e : ∀ (x : TupleCell B W i j h)
      (a : M.cell T h ((TupleCell.left d₁ i j h).obj
        ((TupleCell.left d₂ i j h).obj ((TupleCell.left d₃ i j h).obj x))) ⟶ X)
      (b : M.cell U h ((TupleCell.right d₁ i j h).obj
        ((TupleCell.left d₂ i j h).obj ((TupleCell.left d₃ i j h).obj x))) ⟶ Y)
      (c : M.cell V h ((TupleCell.right d₂ i j h).obj ((TupleCell.left d₃ i j h).obj x)) ⟶ Z)
      (o : M.cell R h ((TupleCell.right d₃ i j h).obj x) ⟶ O),
      G.map ((M.product d₃).map h ((M.product d₂).map h ((M.product d₁).map h a b) c) o) ≫ f =
        G.map ((M.product d₃).map h ((M.product d₂).map h ((M.product d₁).map h a b) c) o) ≫ g) :
    f = g := by
  refine ((M.span R).isSpanningBase i j h).hom_ext
    (((M.product d₃).cocontinuous_left i j h _).comp hG) fun z o ↦ ?_
  refine M.hom_ext₃ d₁ d₂
    (((M.product d₃).cocontinuous_right i j h (M.cell R h z)).comp hG) fun x a b c ↦ ?_
  let r := (TupleCell.split B d₃ i j h).objObjPreimageIso (x, z)
  let r₁ := (CategoryTheory.Prod.fst _ _).mapIso r
  let r₂ := (TupleCell.left d₂ i j h).mapIso r₁
  let s₁ := ((M.span T).pure i j h).mapIso ((TupleCell.left d₁ i j h).mapIso r₂)
  let s₂ := ((M.span U).pure i j h).mapIso ((TupleCell.right d₁ i j h).mapIso r₂)
  let s₃ := ((M.span V).pure i j h).mapIso ((TupleCell.right d₂ i j h).mapIso r₁)
  let s₄ := ((M.span R).pure i j h).mapIso ((CategoryTheory.Prod.snd _ _).mapIso r)
  have hw : G.map ((M.product d₃).map h ((M.product d₂).map h
          ((M.product d₁).map h s₁.hom s₂.hom) s₃.hom) s₄.hom ≫
        (M.product d₃).map h ((M.product d₂).map h ((M.product d₁).map h a b) c) o) ≫ f =
      G.map ((M.product d₃).map h ((M.product d₂).map h
          ((M.product d₁).map h s₁.hom s₂.hom) s₃.hom) s₄.hom ≫
        (M.product d₃).map h ((M.product d₂).map h ((M.product d₁).map h a b) c) o) ≫ g := by
    rw [CollageProduct.map_comp, CollageProduct.map_comp, CollageProduct.map_comp]
    exact e _ _ _ _ _
  rw [Functor.map_comp, Category.assoc, Category.assoc] at hw
  have hw' := (cancel_epi (G.mapIso ((M.product d₃).mapIso h
    ((M.product d₂).mapIso h ((M.product d₁).mapIso h s₁ s₂) s₃) s₄)).hom).1 hw
  have key : (M.product d₃).map h ((M.product d₂).map h ((M.product d₁).map h a b) c) o =
      (((M.product d₃).functor i j h).map
          ((M.product d₂).map h ((M.product d₁).map h a b) c)).app _ ≫
        (((M.product d₃).functor i j h).obj _).map o := rfl
  rw [key, Functor.map_comp, Category.assoc, Category.assoc] at hw'
  exact hw'

/-- Symmetry exists: the isomorphism that the comparisons prescribe on pure cells extends. -/
theorem exists_σ (d₁ : IsColourSum T U W) (d₂ : IsColourSum U T W) (i j : P) (h : i ≤ j) :
    ∃ η : (M.product d₁).functor i j h ≅ ((M.product d₂).functor i j h).flip,
      ∀ x, ((η.hom.app (M.cell T h ((TupleCell.left d₁ i j h).obj x))).app
          (M.cell U h ((TupleCell.right d₁ i j h).obj x))) ≫ ((M.pairing d₂).ν h x).hom =
        ((M.pairing d₁).ν h x).hom := by
  let R := TupleCell.split B d₁ i j h
  let F := ((M.span T).pure i j h).prod ((M.span U).pure i j h) ⋙ (M.product d₁).pairs i j h
  let F' := ((M.span T).pure i j h).prod ((M.span U).pure i j h) ⋙
    Functor.uncurry.obj ((M.product d₂).functor i j h).flip
  let θ : R ⋙ F ≅ R ⋙ F' :=
    NatIso.ofComponents (fun x ↦ (M.pairing d₁).ν h x ≪≫ ((M.pairing d₂).ν h x).symm)
      fun {x y} f ↦ by
        have n₁ := (M.pairing d₁).ν_naturality h f
        have n₂ : M.cellMap W h f ≫ ((M.pairing d₂).ν h y).inv =
            ((M.pairing d₂).ν h x).inv ≫ (M.product d₂).map h
              (M.cellMap U h ((TupleCell.right d₁ i j h).map f))
              (M.cellMap T h ((TupleCell.left d₁ i j h).map f)) := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
          exact ((M.pairing d₂).ν_naturality h f).symm
        have b : (R ⋙ F').map f = (M.product d₂).map h
            (M.cellMap U h ((TupleCell.right d₁ i j h).map f))
            (M.cellMap T h ((TupleCell.left d₁ i j h).map f)) := by
          exact (((M.product d₂).functor i j h).map
            (M.cellMap U h ((TupleCell.right d₁ i j h).map f))).naturality
              (M.cellMap T h ((TupleCell.left d₁ i j h).map f))
        change (M.product d₁).map h (M.cellMap T h ((TupleCell.left d₁ i j h).map f))
            (M.cellMap U h ((TupleCell.right d₁ i j h).map f)) ≫
              ((M.pairing d₁).ν h y).hom ≫ ((M.pairing d₂).ν h y).inv =
          (((M.pairing d₁).ν h x).hom ≫ ((M.pairing d₂).ν h x).inv) ≫ (R ⋙ F').map f
        rw [b, reassoc_of% n₁]
        exact (congrArg (_ ≫ ·) n₂).trans (Category.assoc _ _ _).symm
  let ψ : F ≅ F' :=
    (Functor.FullyFaithful.ofFullyFaithful ((Functor.whiskeringLeft _ _ _).obj R)).preimageIso θ
  obtain ⟨η, hη⟩ := exists_restrictBoth_natIso ((M.span T).isTransformationBase i j h)
    ((M.span U).isTransformationBase i j h)
    ⟨(M.product d₁).cocontinuous_left i j h, (M.product d₁).cocontinuous_right i j h⟩
    (T' := ((M.product d₂).functor i j h).flip)
    ⟨(M.product d₂).cocontinuous_right i j h,
      fun Y ↦ by exact (M.product d₂).cocontinuous_left i j h Y⟩
    (NatIso.ofComponents (fun x ↦ NatIso.ofComponents (fun y ↦ ψ.app (x, y)) fun {y y'} g ↦ by
      have n := ψ.hom.naturality ((𝟙 x, g) : (x, y) ⟶ (x, y'))
      simpa [F, F'] using n)
      fun {x x'} f ↦ NatTrans.ext (funext fun y ↦ by
        have n := ψ.hom.naturality ((f, 𝟙 y) : (x, y) ⟶ (x', y))
        simpa [F, F'] using n))
  refine ⟨η, fun x ↦ ?_⟩
  rw [hη]
  have hψ : ψ.hom.app (R.obj x) = θ.hom.app x :=
    congr_app (Functor.map_preimage ((Functor.whiskeringLeft _ _ _).obj R) θ.hom) x
  change ψ.hom.app (R.obj x) ≫ _ = _
  rw [hψ]
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id _))).trans
    (Category.comp_id _)

/-- Associativity exists: the isomorphism that the comparisons prescribe on pure cells extends. -/
theorem exists_α (d₁ : IsColourSum T U TU) (d₂ : IsColourSum TU V W) (d₃ : IsColourSum U V UV)
    (d₄ : IsColourSum T UV W) (i j : P) (h : i ≤ j) :
    ∃ η : bifunctorComp₁₂ ((M.product d₁).functor i j h) ((M.product d₂).functor i j h) ≅
        bifunctorComp₂₃ ((M.product d₄).functor i j h) ((M.product d₃).functor i j h),
      ∀ x,
        (M.product d₂).map h ((M.pairing d₁).ν h ((TupleCell.left d₂ i j h).obj x)).hom (𝟙 _) ≫
            ((M.pairing d₂).ν h x).hom =
          ((η.hom.app (M.cell T h ((TupleCell.left d₁ i j h).obj
              ((TupleCell.left d₂ i j h).obj x)))).app
            (M.cell U h ((TupleCell.right d₁ i j h).obj
              ((TupleCell.left d₂ i j h).obj x)))).app
            (M.cell V h ((TupleCell.right d₂ i j h).obj x)) ≫
          (M.product d₄).map h (𝟙 _)
              ((M.pairing d₃).ν h ((TupleCell.right d₄ i j h).obj x)).hom ≫
            ((M.pairing d₄).ν h x).hom := by
  let R := TupleCell.split B d₂ i j h ⋙ (TupleCell.split B d₁ i j h).prod (𝟭 _)
  have : ((TupleCell.split B d₁ i j h).prod (𝟭 (TupleCell B V i j h))).IsEquivalence :=
    ((TupleCell.split B d₁ i j h).asEquivalence.prod CategoryTheory.Equivalence.refl)
      |>.isEquivalence_functor
  let F := (((M.span T).pure i j h).prod ((M.span U).pure i j h) ⋙
      (M.product d₁).pairs i j h).prod ((M.span V).pure i j h) ⋙ (M.product d₂).pairs i j h
  let F' := prod.associator _ _ _ ⋙ ((M.span T).pure i j h).prod
      (((M.span U).pure i j h).prod ((M.span V).pure i j h) ⋙ (M.product d₃).pairs i j h) ⋙
    (M.product d₄).pairs i j h
  let θ : R ⋙ F ≅ R ⋙ F' :=
    NatIso.ofComponents
      (fun x ↦ (M.product d₂).mapIso h ((M.pairing d₁).ν h ((TupleCell.left d₂ i j h).obj x))
          (Iso.refl _) ≪≫ (M.pairing d₂).ν h x ≪≫ ((M.pairing d₄).ν h x).symm ≪≫
        (M.product d₄).mapIso h (Iso.refl _)
          ((M.pairing d₃).ν h ((TupleCell.right d₄ i j h).obj x)).symm)
      fun {x y} f ↦ by
        have n₁ := (M.pairing d₁).ν_naturality h ((TupleCell.left d₂ i j h).map f)
        have n₂ := (M.pairing d₂).ν_naturality h f
        have n₃ := (M.pairing d₃).ν_naturality h ((TupleCell.right d₄ i j h).map f)
        have n₄ := (M.pairing d₄).ν_naturality h f
        change (M.product d₂).map h ((M.product d₁).map h _ _) _ ≫
            (M.product d₂).map h _ (𝟙 _) ≫ _ ≫ _ ≫ (M.product d₄).map h (𝟙 _) _ =
          ((M.product d₂).map h _ (𝟙 _) ≫ _ ≫ _ ≫ (M.product d₄).map h (𝟙 _) _) ≫
            (M.product d₄).map h _ ((M.product d₃).map h _ _)
        have c₁ : (M.product d₂).map h ((M.product d₁).map h
              (M.cellMap T h ((TupleCell.left d₁ i j h).map ((TupleCell.left d₂ i j h).map f)))
              (M.cellMap U h ((TupleCell.right d₁ i j h).map ((TupleCell.left d₂ i j h).map f))))
              (M.cellMap V h ((TupleCell.right d₂ i j h).map f)) ≫
            (M.product d₂).map h ((M.pairing d₁).ν h ((TupleCell.left d₂ i j h).obj y)).hom
              (𝟙 _) =
          (M.product d₂).map h ((M.pairing d₁).ν h ((TupleCell.left d₂ i j h).obj x)).hom (𝟙 _) ≫
            (M.product d₂).map h (M.cellMap TU h ((TupleCell.left d₂ i j h).map f))
              (M.cellMap V h ((TupleCell.right d₂ i j h).map f)) := by
          rw [CollageProduct.map_comp, CollageProduct.map_comp, n₁, Category.comp_id,
            Category.id_comp]
        have c₄ : (M.product d₄).map h (M.cellMap T h ((TupleCell.left d₄ i j h).map f))
              (M.cellMap UV h ((TupleCell.right d₄ i j h).map f)) ≫
            (M.product d₄).map h (𝟙 _)
              ((M.pairing d₃).ν h ((TupleCell.right d₄ i j h).obj y)).inv =
          (M.product d₄).map h (𝟙 _)
              ((M.pairing d₃).ν h ((TupleCell.right d₄ i j h).obj x)).inv ≫
            (M.product d₄).map h (M.cellMap T h ((TupleCell.left d₄ i j h).map f))
              ((M.product d₃).map h
                (M.cellMap U h ((TupleCell.left d₃ i j h).map ((TupleCell.right d₄ i j h).map f)))
                (M.cellMap V h
                  ((TupleCell.right d₃ i j h).map ((TupleCell.right d₄ i j h).map f)))) := by
          rw [CollageProduct.map_comp, CollageProduct.map_comp, Category.comp_id, Category.id_comp]
          refine congrArg (fun t ↦ (M.product d₄).map h _ t) ?_
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
          exact n₃.symm
        have n₄' : M.cellMap W h f ≫ ((M.pairing d₄).ν h y).inv =
            ((M.pairing d₄).ν h x).inv ≫ (M.product d₄).map h
              (M.cellMap T h ((TupleCell.left d₄ i j h).map f))
              (M.cellMap UV h ((TupleCell.right d₄ i j h).map f)) := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
          exact n₄.symm
        erw [reassoc_of% c₁, reassoc_of% n₂, reassoc_of% n₄', c₄]
        simp only [Category.assoc]
        rfl
  let ψ : F ≅ F' :=
    (Functor.FullyFaithful.ofFullyFaithful ((Functor.whiskeringLeft _ _ _).obj R)).preimageIso θ
  obtain ⟨η, hη⟩ := ((M.span T).isTransformationBase i j h).exists_trifunctorIso
    ((M.span U).isTransformationBase i j h) ((M.span V).isTransformationBase i j h)
    (isCocontinuousTrilinear_comp₁₂ ((M.product d₁).cocontinuous_left i j h)
      ((M.product d₁).cocontinuous_right i j h) ((M.product d₂).cocontinuous_left i j h)
      ((M.product d₂).cocontinuous_right i j h))
    (isCocontinuousTrilinear_comp₂₃ ((M.product d₄).cocontinuous_left i j h)
      ((M.product d₄).cocontinuous_right i j h) ((M.product d₃).cocontinuous_left i j h)
      ((M.product d₃).cocontinuous_right i j h))
    (fun x y z ↦ ψ.app ((x, y), z))
    (fun {x x'} f y z ↦ by
      have n := ψ.hom.naturality (((f, 𝟙 y), 𝟙 z) : ((x, y), z) ⟶ ((x', y), z))
      change (M.product d₂).map h ((M.product d₁).map h (((M.span T).pure i j h).map f)
          (((M.span U).pure i j h).map (𝟙 y))) (((M.span V).pure i j h).map (𝟙 z)) ≫ _ =
        _ ≫ (M.product d₄).map h (((M.span T).pure i j h).map f) ((M.product d₃).map h
          (((M.span U).pure i j h).map (𝟙 y)) (((M.span V).pure i j h).map (𝟙 z))) at n
      simp only [CategoryTheory.Functor.map_id, bimap, Category.comp_id, bimap_id,
        bifunctorComp₁₂, bifunctorComp₂₃, Iso.app_hom] at n ⊢
      exact n)
    (fun x {y y'} g z ↦ by
      have n := ψ.hom.naturality (((𝟙 x, g), 𝟙 z) : ((x, y), z) ⟶ ((x, y'), z))
      change (M.product d₂).map h ((M.product d₁).map h (((M.span T).pure i j h).map (𝟙 x))
          (((M.span U).pure i j h).map g)) (((M.span V).pure i j h).map (𝟙 z)) ≫ _ =
        _ ≫ (M.product d₄).map h (((M.span T).pure i j h).map (𝟙 x)) ((M.product d₃).map h
          (((M.span U).pure i j h).map g) (((M.span V).pure i j h).map (𝟙 z))) at n
      simp only [CategoryTheory.Functor.map_id, bimap, NatTrans.id_app, Category.id_comp,
        Category.comp_id, bifunctorComp₁₂, bifunctorComp₂₃, bifunctorComp₁₂Obj_map_app, Iso.app_hom,
        bifunctorComp₂₃Obj_map_app] at n ⊢
      exact n)
    (fun x y {z z'} e ↦ by
      have n := ψ.hom.naturality (((𝟙 x, 𝟙 y), e) : ((x, y), z) ⟶ ((x, y), z'))
      change (M.product d₂).map h ((M.product d₁).map h (((M.span T).pure i j h).map (𝟙 x))
          (((M.span U).pure i j h).map (𝟙 y))) (((M.span V).pure i j h).map e) ≫ _ =
        _ ≫ (M.product d₄).map h (((M.span T).pure i j h).map (𝟙 x)) ((M.product d₃).map h
          (((M.span U).pure i j h).map (𝟙 y)) (((M.span V).pure i j h).map e)) at n
      simp only [CategoryTheory.Functor.map_id, bimap_id, bimap, NatTrans.id_app, Category.id_comp,
        bifunctorComp₁₂, bifunctorComp₂₃, bifunctorComp₁₂Obj_obj_map, Iso.app_hom,
        bifunctorComp₂₃Obj_obj_map] at n ⊢
      exact n)
  refine ⟨η, fun x ↦ ?_⟩
  rw [hη]
  have hψ : ψ.hom.app (R.obj x) = θ.hom.app x :=
    congr_app (Functor.map_preimage ((Functor.whiskeringLeft _ _ _).obj R) θ.hom) x
  change _ = ψ.hom.app (R.obj x) ≫ _
  rw [hψ]
  have key : (M.product d₄).map h (𝟙 _)
        ((M.pairing d₃).ν h ((TupleCell.right d₄ i j h).obj x)).inv ≫
      (M.product d₄).map h (𝟙 (M.cell T h ((TupleCell.left d₄ i j h).obj x)))
        ((M.pairing d₃).ν h ((TupleCell.right d₄ i j h).obj x)).hom ≫
          ((M.pairing d₄).ν h x).hom = ((M.pairing d₄).ν h x).hom := by
    rw [← Category.assoc, CollageProduct.map_comp, Category.comp_id, Iso.inv_hom_id,
      CollageProduct.map_id, Category.id_comp]
  symm
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans
      (Iso.inv_hom_id _)))).trans (Category.comp_id _))))

end Tupling

end BraidedDualizability.TensModel

end
