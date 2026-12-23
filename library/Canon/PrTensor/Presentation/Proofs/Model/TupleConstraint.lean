/-
The associator, the symmetry and the unitor of a tupling.
-/
import Canon.PrTensor.Presentation.Proofs.Model.TupleExtension

/-!
# Constraints of a tupling

The associator, symmetry and left unit isomorphism of a tupling are chosen as the extensions of
the comparisons on pure cells; they are natural and take the prescribed values there.

* `BraidedDualizability.TensModel.Tupling.α`, `BraidedDualizability.TensModel.Tupling.σ`,
  `BraidedDualizability.TensModel.Tupling.υ`: the three constraints.
-/

noncomputable section

open Canon CategoryTheory
open scoped CategoryTheory.Prod

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P] {B : Fin m → Collage k P}

/-- Naturality of a transformation of functors of three variables in all of them at once. -/
theorem naturality₃ {C₁ C₂ C₃ C₄ : Type (u + 1)} [Category.{u} C₁] [Category.{u} C₂]
    [Category.{u} C₃] [Category.{u} C₄] {F G : C₁ ⥤ C₂ ⥤ C₃ ⥤ C₄} (η : F ⟶ G)
    {X X' : C₁} (f : X ⟶ X') {Y Y' : C₂}
    (g : Y ⟶ Y') {Z Z' : C₃} (e : Z ⟶ Z') :
    ((F.map f).app Y).app Z ≫ ((F.obj X').map g).app Z ≫ ((F.obj X').obj Y').map e ≫
        ((η.app X').app Y').app Z' =
      ((η.app X).app Y).app Z ≫ ((G.map f).app Y).app Z ≫ ((G.obj X').map g).app Z ≫
        ((G.obj X').obj Y').map e := by
  rw [((η.app X').app Y').naturality, ← NatTrans.comp_app_assoc ((F.obj X').map g),
    (η.app X').naturality, NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc ((F.map f).app Y),
    ← NatTrans.comp_app (F.map f) (η.app X'), η.naturality, NatTrans.comp_app,
    NatTrans.comp_app_assoc]

namespace TupleCell

variable {E : Fin m → Bool} {i j : P} {h : i ≤ j}

variable (B) in
/-- The tuple at an empty colour. -/
def nil (hE : IsColourEmpty E) (i j : P) (h : i ≤ j) : TupleCell B E i j h :=
  fun s ↦ (Bool.false_ne_true ((hE s.1).symm.trans s.2)).elim

/-- Tuples at an empty colour are isomorphic. -/
def emptyIso (hE : IsColourEmpty E) (x y : TupleCell B E i j h) : x ≅ y :=
  Pi.isoMk fun s ↦ (Bool.false_ne_true ((hE s.1).symm.trans s.2)).elim

theorem hom_eq (hE : IsColourEmpty E) {x y : TupleCell B E i j h} (f g : x ⟶ y) : f = g :=
  funext fun s ↦ (Bool.false_ne_true ((hE s.1).symm.trans s.2)).elim

end TupleCell

namespace Tupling

variable (M : Tupling B) {E S T U V TU UV W : Fin m → Bool} {i j l : P}

/-- Morphisms out of a composite of two cells, each a product of two, are known on pure cells. -/
theorem hom_ext₂_mul (d : IsColourSum T U W) (h : i ≤ j) (h' : j ≤ l)
    {X : (M.span T).collage.Cell i j h} {Y : (M.span U).collage.Cell i j h}
    {X' : (M.span T).collage.Cell j l h'} {Y' : (M.span U).collage.Cell j l h'}
    {O : (M.span W).collage.Cell i l (h.trans h')}
    {f g : (M.span W).collage.mul h h' ((M.product d).obj h X Y) ((M.product d).obj h' X' Y') ⟶ O}
    (e : ∀ (x : TupleCell B W i j h) (a : M.cell T h ((TupleCell.left d i j h).obj x) ⟶ X)
      (b : M.cell U h ((TupleCell.right d i j h).obj x) ⟶ Y) (y : TupleCell B W j l h')
      (a' : M.cell T h' ((TupleCell.left d j l h').obj y) ⟶ X')
      (b' : M.cell U h' ((TupleCell.right d j l h').obj y) ⟶ Y'),
      (M.span W).collage.mulHom h h' ((M.product d).map h a b) ((M.product d).map h' a' b') ≫ f =
        (M.span W).collage.mulHom h h' ((M.product d).map h a b) ((M.product d).map h' a' b') ≫
          g) : f = g := by
  refine M.hom_ext₂ d ((M.span W).collage.cocontinuous_right h h' _) fun x a b ↦ ?_
  refine M.hom_ext₂ d ((M.span W).collage.cocontinuous_left h h' _) fun y a' b' ↦ ?_
  have e' := e x a b y a' b'
  rw [← Category.id_comp ((M.product d).map h a b), ← Category.comp_id ((M.product d).map h' a' b'),
    ← Collage.mulHom_comp, Category.assoc, Category.assoc, Collage.mulHom_id_left,
    Collage.mulHom_id_right] at e'
  exact e'

/-- Morphisms out of a composite of two cells, each a product of three, are known on pure cells. -/
theorem hom_ext₃_mul (d₁ : IsColourSum T U TU) (d₂ : IsColourSum TU V W) (h : i ≤ j) (h' : j ≤ l)
    {X : (M.span T).collage.Cell i j h} {Y : (M.span U).collage.Cell i j h}
    {Z : (M.span V).collage.Cell i j h} {X' : (M.span T).collage.Cell j l h'}
    {Y' : (M.span U).collage.Cell j l h'} {Z' : (M.span V).collage.Cell j l h'}
    {O : (M.span W).collage.Cell i l (h.trans h')}
    {f g : (M.span W).collage.mul h h' ((M.product d₂).obj h ((M.product d₁).obj h X Y) Z)
      ((M.product d₂).obj h' ((M.product d₁).obj h' X' Y') Z') ⟶ O}
    (e : ∀ (x : TupleCell B W i j h)
      (a : M.cell T h ((TupleCell.left d₁ i j h).obj ((TupleCell.left d₂ i j h).obj x)) ⟶ X)
      (b : M.cell U h ((TupleCell.right d₁ i j h).obj ((TupleCell.left d₂ i j h).obj x)) ⟶ Y)
      (c : M.cell V h ((TupleCell.right d₂ i j h).obj x) ⟶ Z) (y : TupleCell B W j l h')
      (a' : M.cell T h' ((TupleCell.left d₁ j l h').obj ((TupleCell.left d₂ j l h').obj y)) ⟶ X')
      (b' : M.cell U h' ((TupleCell.right d₁ j l h').obj ((TupleCell.left d₂ j l h').obj y)) ⟶ Y')
      (c' : M.cell V h' ((TupleCell.right d₂ j l h').obj y) ⟶ Z'),
      (M.span W).collage.mulHom h h' ((M.product d₂).map h ((M.product d₁).map h a b) c)
          ((M.product d₂).map h' ((M.product d₁).map h' a' b') c') ≫ f =
        (M.span W).collage.mulHom h h' ((M.product d₂).map h ((M.product d₁).map h a b) c)
          ((M.product d₂).map h' ((M.product d₁).map h' a' b') c') ≫ g) : f = g := by
  refine M.hom_ext₃ d₁ d₂ ((M.span W).collage.cocontinuous_right h h' _) fun x a b c ↦ ?_
  refine M.hom_ext₃ d₁ d₂ ((M.span W).collage.cocontinuous_left h h' _) fun y a' b' c' ↦ ?_
  have e' := e x a b c y a' b' c'
  rw [← Category.id_comp ((M.product d₂).map h ((M.product d₁).map h a b) c),
    ← Category.comp_id ((M.product d₂).map h' ((M.product d₁).map h' a' b') c'),
    ← Collage.mulHom_comp, Category.assoc, Category.assoc, Collage.mulHom_id_left,
    Collage.mulHom_id_right] at e'
  exact e'

/-- Associativity. -/
def α (d₁ : IsColourSum T U TU) (d₂ : IsColourSum TU V W) (d₃ : IsColourSum U V UV)
    (d₄ : IsColourSum T UV W) (h : i ≤ j) (X : (M.span T).collage.Cell i j h)
    (Y : (M.span U).collage.Cell i j h) (Z : (M.span V).collage.Cell i j h) :
    (M.product d₂).obj h ((M.product d₁).obj h X Y) Z ≅
      (M.product d₄).obj h X ((M.product d₃).obj h Y Z) :=
  (((M.exists_α d₁ d₂ d₃ d₄ i j h).choose.app X).app Y).app Z

theorem α_pure (d₁ : IsColourSum T U TU) (d₂ : IsColourSum TU V W) (d₃ : IsColourSum U V UV)
    (d₄ : IsColourSum T UV W) (h : i ≤ j) (x : TupleCell B W i j h) :
    (M.α d₁ d₂ d₃ d₄ h (M.cell T h ((TupleCell.left d₁ i j h).obj
          ((TupleCell.left d₂ i j h).obj x)))
        (M.cell U h ((TupleCell.right d₁ i j h).obj ((TupleCell.left d₂ i j h).obj x)))
        (M.cell V h ((TupleCell.right d₂ i j h).obj x))).hom ≫
      (M.product d₄).map h (𝟙 _) ((M.pairing d₃).ν h ((TupleCell.right d₄ i j h).obj x)).hom ≫
        ((M.pairing d₄).ν h x).hom =
    (M.product d₂).map h ((M.pairing d₁).ν h ((TupleCell.left d₂ i j h).obj x)).hom (𝟙 _) ≫
      ((M.pairing d₂).ν h x).hom :=
  ((M.exists_α d₁ d₂ d₃ d₄ i j h).choose_spec x).symm

@[reassoc]
theorem α_naturality (d₁ : IsColourSum T U TU) (d₂ : IsColourSum TU V W)
    (d₃ : IsColourSum U V UV) (d₄ : IsColourSum T UV W) (h : i ≤ j)
    {X X' : (M.span T).collage.Cell i j h} (f : X ⟶ X') {Y Y' : (M.span U).collage.Cell i j h}
    (g : Y ⟶ Y') {Z Z' : (M.span V).collage.Cell i j h} (e : Z ⟶ Z') :
    (M.product d₂).map h ((M.product d₁).map h f g) e ≫ (M.α d₁ d₂ d₃ d₄ h X' Y' Z').hom =
      (M.α d₁ d₂ d₃ d₄ h X Y Z).hom ≫ (M.product d₄).map h f ((M.product d₃).map h g e) := by
  unfold α
  generalize (M.exists_α d₁ d₂ d₃ d₄ i j h).choose = η
  have n := naturality₃ η.hom f g e
  simp only [bifunctorComp₁₂, bifunctorComp₂₃, bifunctorComp₁₂Obj_map_app,
    bifunctorComp₁₂Obj_obj_map, bifunctorComp₂₃Obj_map_app, bifunctorComp₂₃Obj_obj_map] at n
  simp only [bimap, Functor.map_comp, NatTrans.comp_app, Category.assoc, Iso.app_hom]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans n)

/-- Symmetry. -/
def σ (d₁ : IsColourSum T U W) (d₂ : IsColourSum U T W) (h : i ≤ j)
    (X : (M.span T).collage.Cell i j h) (Y : (M.span U).collage.Cell i j h) :
    (M.product d₁).obj h X Y ≅ (M.product d₂).obj h Y X :=
  ((M.exists_σ d₁ d₂ i j h).choose.app X).app Y

theorem σ_pure (d₁ : IsColourSum T U W) (d₂ : IsColourSum U T W) (h : i ≤ j)
    (x : TupleCell B W i j h) :
    (M.σ d₁ d₂ h (M.cell T h ((TupleCell.left d₁ i j h).obj x))
        (M.cell U h ((TupleCell.right d₁ i j h).obj x))).hom ≫ ((M.pairing d₂).ν h x).hom =
      ((M.pairing d₁).ν h x).hom :=
  (M.exists_σ d₁ d₂ i j h).choose_spec x

@[reassoc]
theorem σ_naturality (d₁ : IsColourSum T U W) (d₂ : IsColourSum U T W) (h : i ≤ j)
    {X X' : (M.span T).collage.Cell i j h} (f : X ⟶ X') {Y Y' : (M.span U).collage.Cell i j h}
    (g : Y ⟶ Y') :
    (M.product d₁).map h f g ≫ (M.σ d₁ d₂ h X' Y').hom =
      (M.σ d₁ d₂ h X Y).hom ≫ (M.product d₂).map h g f := by
  let η := (M.exists_σ d₁ d₂ i j h).choose.hom
  have n₁ := congr_app (η.naturality f) Y
  have n₂ := (η.app X').naturality g
  simp at n₁ n₂
  simp [bimap, σ]

/-- The unit isomorphism exists: the comparison of the pairing prescribes it on pure cells. -/
theorem exists_υ (hE : IsColourEmpty E) (d : IsColourSum E S S) (i j : P) (h : i ≤ j) :
    ∃ η : ((M.product d).functor i j h).obj (M.cell E h (TupleCell.nil B hE i j h)) ≅ 𝟭 _,
      ∀ x, η.hom.app (M.cell S h x) = (M.product d).map h (M.cellMap E h
          (TupleCell.emptyIso hE _ ((TupleCell.left d i j h).obj x)).hom) (𝟙 _) ≫
        ((M.pairing d).ν h x).hom := by
  refine Exists.imp (fun η hη x ↦ hη x) (((M.span S).isTransformationBase i j h).exists_natIso
    (G := ((M.product d).functor i j h).obj (M.cell E h (TupleCell.nil B hE i j h))) (G' := 𝟭 _)
    ((M.product d).cocontinuous_left i j h _)
    ⟨inferInstance, inferInstance, inferInstance⟩
    (NatIso.ofComponents (fun x ↦ (M.product d).mapIso h
      (((M.span E).pure i j h).mapIso
        (TupleCell.emptyIso hE _ ((TupleCell.left d i j h).obj x)))
      (Iso.refl (M.cell S h ((TupleCell.right d i j h).obj x))) ≪≫
        (M.pairing d).ν h x) fun {x y} f ↦ ?_))
  have c : (M.product d).map h (𝟙 (M.cell E h (TupleCell.nil B hE i j h))) (M.cellMap S h f) ≫
        (M.product d).map h (M.cellMap E h
          (TupleCell.emptyIso hE _ ((TupleCell.left d i j h).obj y)).hom) (𝟙 _) =
      (M.product d).map h (M.cellMap E h
          (TupleCell.emptyIso hE _ ((TupleCell.left d i j h).obj x)).hom) (𝟙 _) ≫
        (M.product d).map h (M.cellMap E h ((TupleCell.left d i j h).map f))
          (M.cellMap S h ((TupleCell.right d i j h).map f)) := by
    rw [CollageProduct.map_comp, CollageProduct.map_comp, Category.id_comp, Category.comp_id,
      Category.id_comp, ← Functor.map_comp]
    rw [TupleCell.hom_eq hE ((TupleCell.emptyIso hE _ _).hom ≫ (TupleCell.left d i j h).map f)
      (TupleCell.emptyIso hE _ _).hom]
    rfl
  change (((M.product d).functor i j h).obj _).map (M.cellMap S h f) ≫ _ ≫ _ =
    (_ ≫ _) ≫ M.cellMap S h f
  rw [CollageProduct.obj_map]
  erw [reassoc_of% c, Category.assoc]
  exact (congrArg (_ ≫ ·) ((M.pairing d).ν_naturality h f)).trans (Category.assoc _ _ _).symm

/-- The unit isomorphism. -/
def υ (hE : IsColourEmpty E) (d : IsColourSum E S S) (h : i ≤ j)
    (X : (M.span S).collage.Cell i j h) :
    (M.product d).obj h (M.cell E h (TupleCell.nil B hE i j h)) X ≅ X :=
  (M.exists_υ hE d i j h).choose.app X

theorem υ_pure (hE : IsColourEmpty E) (d : IsColourSum E S S) (h : i ≤ j)
    (x : TupleCell B S i j h) :
    (M.υ hE d h (M.cell S h x)).hom = (M.product d).map h (M.cellMap E h
        (TupleCell.emptyIso hE _ ((TupleCell.left d i j h).obj x)).hom) (𝟙 _) ≫
      ((M.pairing d).ν h x).hom :=
  (M.exists_υ hE d i j h).choose_spec x

theorem υ_naturality (hE : IsColourEmpty E) (d : IsColourSum E S S) (h : i ≤ j)
    {X X' : (M.span S).collage.Cell i j h} (f : X ⟶ X') :
    (M.product d).map h (𝟙 (M.cell E h (TupleCell.nil B hE i j h))) f ≫ (M.υ hE d h X').hom =
      (M.υ hE d h X).hom ≫ f := by
  rw [← CollageProduct.obj_map]
  exact (M.exists_υ hE d i j h).choose.hom.naturality f

end Tupling

end BraidedDualizability.TensModel

end
