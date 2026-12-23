import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.PairBifunctor
import Canon.PrTensor.Presentation.Proofs.Model.Level
import Canon.PrTensor.Presentation.Proofs.Model.ProductEquivalence

/-!
# Deligne–Kelly products of the cells of two collages

For two collages we choose, over each pair of points, a coded Deligne–Kelly product of their
categories of cells, together with compositions, cocontinuous linear in each variable, that act
componentwise on pure tensors.

## Main definitions

* `BraidedDualizability.TensModel.CollageBases`: such a choice.

## Main results

* `BraidedDualizability.TensModel.nonempty_collageBases`: a choice exists.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P]

namespace Collage

variable (A B : Collage k P)

/-- The pairs of cells of two collages between two points. -/
abbrev Pair (i j : P) (h : i ≤ j) : Type (u + 1) := A.Cell i j h × B.Cell i j h

/-- Componentwise composition of pairs of cells. -/
def pairComp {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    Pair A B i j h ⥤ Pair A B j l h' ⥤ Pair A B i l (h.trans h') where
  obj x := ((A.comp h h').obj x.1).prod ((B.comp h h').obj x.2)
  map f := NatTrans.prod ((A.comp h h').map f.1) ((B.comp h h').map f.2)
  map_id x := by ext y <;> simp
  map_comp f g := by ext y <;> simp

/-- The componentwise associator of pairs. -/
def pairAssoc {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (x : Pair A B i j h)
    (y : Pair A B j l h') (z : Pair A B l p h'') :
    ((pairComp A B (h.trans h') h'').obj (((pairComp A B h h').obj x).obj y)).obj z ≅
      ((pairComp A B h (h'.trans h'')).obj x).obj (((pairComp A B h' h'').obj y).obj z) :=
  Iso.prod (A.assoc h h' h'' x.1 y.1 z.1) (B.assoc h h' h'' x.2 y.2 z.2)

/-- The componentwise left unitor of pairs. -/
def pairLu {i j : P} (h : i ≤ j) (x : Pair A B i j h) :
    ((pairComp A B le_rfl h).obj (A.unit i, B.unit i)).obj x ≅ x :=
  Iso.prod (A.lu h x.1) (B.lu h x.2)

/-- The componentwise right unitor of pairs. -/
def pairRu {i j : P} (h : i ≤ j) (x : Pair A B i j h) :
    ((pairComp A B h le_rfl).obj x).obj (A.unit j, B.unit j) ≅ x :=
  Iso.prod (A.ru h x.1) (B.ru h x.2)

/-- The left unitor of pairs is natural. -/
theorem pairLu_naturality {i j : P} (h : i ≤ j) {x y : Pair A B i j h} (f : x ⟶ y) :
    ((pairComp A B le_rfl h).obj (A.unit i, B.unit i)).map f ≫ (pairLu A B h y).hom =
      (pairLu A B h x).hom ≫ f :=
  Prod.ext (A.lu_naturality h f.1) (B.lu_naturality h f.2)

/-- The right unitor of pairs is natural. -/
theorem pairRu_naturality {i j : P} (h : i ≤ j) {x y : Pair A B i j h} (f : x ⟶ y) :
    ((pairComp A B h le_rfl).map f).app (A.unit j, B.unit j) ≫ (pairRu A B h y).hom =
      (pairRu A B h x).hom ≫ f :=
  Prod.ext (A.ru_naturality h f.1) (B.ru_naturality h f.2)

/-- The associator of pairs is natural in the first pair. -/
theorem pairAssoc_naturality_left {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    {x x' : Pair A B i j h} (f : x ⟶ x') (y : Pair A B j l h') (z : Pair A B l p h'') :
    ((pairComp A B _ h'').map (((pairComp A B h h').map f).app y)).app z ≫
        (pairAssoc A B h h' h'' x' y z).hom =
      (pairAssoc A B h h' h'' x y z).hom ≫ ((pairComp A B h _).map f).app _ :=
  Prod.ext (A.assoc_naturality_left h h' h'' f.1 y.1 z.1)
    (B.assoc_naturality_left h h' h'' f.2 y.2 z.2)

/-- The associator of pairs is natural in the middle pair. -/
theorem pairAssoc_naturality_middle {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (x : Pair A B i j h) {y y' : Pair A B j l h'} (g : y ⟶ y') (z : Pair A B l p h'') :
    ((pairComp A B _ h'').map (((pairComp A B h h').obj x).map g)).app z ≫
        (pairAssoc A B h h' h'' x y' z).hom =
      (pairAssoc A B h h' h'' x y z).hom ≫
        ((pairComp A B h _).obj x).map (((pairComp A B h' h'').map g).app z) :=
  Prod.ext (A.assoc_naturality_middle h h' h'' x.1 g.1 z.1)
    (B.assoc_naturality_middle h h' h'' x.2 g.2 z.2)

/-- The associator of pairs is natural in the last pair. -/
theorem pairAssoc_naturality_right {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (x : Pair A B i j h) (y : Pair A B j l h') {z z' : Pair A B l p h''} (e : z ⟶ z') :
    ((pairComp A B _ h'').obj (((pairComp A B h h').obj x).obj y)).map e ≫
        (pairAssoc A B h h' h'' x y z').hom =
      (pairAssoc A B h h' h'' x y z).hom ≫
        ((pairComp A B h _).obj x).map (((pairComp A B h' h'').obj y).map e) :=
  Prod.ext (A.assoc_naturality_right h h' h'' x.1 y.1 e.1)
    (B.assoc_naturality_right h h' h'' x.2 y.2 e.2)

end Collage

open Collage

/-- Coded Deligne products of the cells of two collages, with a composition that agrees with the
componentwise one on pairs. -/
structure CollageBases (A B : Collage k P) where
  /-- The product of two cells. -/
  hom : ∀ i j : P, i ≤ j → PrCode k
  /-- The pairs in their product. -/
  box : ∀ (i j : P) (h : i ≤ j), Pair A B i j h ⥤ (hom i j h).Obj
  /-- It is a Deligne product. -/
  isDeligneProduct : ∀ i j h, IsDeligneKellyProduct k (Functor.curry.obj (box i j h))
  /-- The pairs are a base. -/
  isBase : ∀ i j h, IsBase k (box i j h)
  /-- The composition. -/
  comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    (hom i j h).Obj ⥤ (hom j l h').Obj ⥤ (hom i l (h.trans h')).Obj
  cocontinuous_left : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : (hom i j h).Obj),
    IsCocontinuousLinear k ((comp h h').obj X)
  cocontinuous_right : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (Y : (hom j l h').Obj),
    IsCocontinuousLinear k ((comp h h').flip.obj Y)
  /-- The comparison on pairs. -/
  e : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : Pair A B i j h) (y : Pair A B j l h'),
    ((comp h h').obj ((box i j h).obj x)).obj ((box j l h').obj y) ≅
      (box i l (h.trans h')).obj (((pairComp A B h h').obj x).obj y)
  e_left : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) {x x' : Pair A B i j h} (f : x ⟶ x')
    (y : Pair A B j l h'),
    ((comp h h').map ((box i j h).map f)).app ((box j l h').obj y) ≫ (e h h' x' y).hom =
      (e h h' x y).hom ≫ (box i l (h.trans h')).map (((pairComp A B h h').map f).app y)
  e_right : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : Pair A B i j h)
    {y y' : Pair A B j l h'} (g : y ⟶ y'),
    ((comp h h').obj ((box i j h).obj x)).map ((box j l h').map g) ≫ (e h h' x y').hom =
      (e h h' x y).hom ≫ (box i l (h.trans h')).map (((pairComp A B h h').obj x).map g)

/-- Any two collages have such products. -/
theorem nonempty_collageBases (A B : Collage k P) : Nonempty (CollageBases A B) := by
  choose C p hd hb using fun (i j : P) (h : i ≤ j) ↦
    exists_codedProduct (A.hom i j h) (B.hom i j h)
  have hcomp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
      ∃ T : (C i j h).Obj ⥤ (C j l h').Obj ⥤ (C i l (h.trans h')).Obj,
        (∀ X, IsCocontinuousLinear k (T.obj X)) ∧ (∀ Y, IsCocontinuousLinear k (T.flip.obj Y)) ∧
        ∃ e : ∀ x y, (T.obj ((p i j h).obj x)).obj ((p j l h').obj y) ≅
            (p i l (h.trans h')).obj (((pairComp A B h h').obj x).obj y),
          (∀ {x x'} (f : x ⟶ x') y, (T.map ((p i j h).map f)).app ((p j l h').obj y) ≫
              (e x' y).hom = (e x y).hom ≫
                (p i l (h.trans h')).map (((pairComp A B h h').map f).app y)) ∧
          ∀ x {y y'} (g : y ⟶ y'), (T.obj ((p i j h).obj x)).map ((p j l h').map g) ≫
              (e x y').hom = (e x y).hom ≫
                (p i l (h.trans h')).map (((pairComp A B h h').obj x).map g) := by
    intro i j l h h'
    exact (hd i j h).exists_bifunctor (hd j l h')
      (pairComp A B h h' ⋙ (Functor.whiskeringRight _ _ _).obj (p i l (h.trans h')))
      (fun x ↦ (hd i l (h.trans h')).isCocontinuousBilinear.prod_comp
        (A.cocontinuous_left h h' x.1) (B.cocontinuous_left h h' x.2))
      (fun y ↦ ((hd i l (h.trans h')).isCocontinuousBilinear.prod_comp
        (A.cocontinuous_right h h' y.1) (B.cocontinuous_right h h' y.2)).of_iso
          (Functor.curry.mapIso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
            (fun f ↦ (Category.comp_id _).trans (Category.id_comp _).symm))))
  choose T hT hT' e he he' using @hcomp
  exact ⟨{
    hom := C
    box := p
    isDeligneProduct := hd
    isBase := hb
    comp := T
    cocontinuous_left := hT
    cocontinuous_right := hT'
    e := e
    e_left := he
    e_right := he' }⟩

end BraidedDualizability.TensModel

end
