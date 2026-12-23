import Canon.PrTensor.Presentation.Proofs.Model.Interchange
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Composites of cells in a product of collages

When a product of two Morita collages is a Deligne–Kelly product of categories of cells on a base
of pairs, its composites are balanced Deligne–Kelly products: products and composition
interchange.

## Main results

* `BraidedDualizability.TensModel.CollageProduct.isBalancedDeligneKellyProduct`: the interchange
  law for a product of collages.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Canon
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace BraidedDualizability.TensModel.CollageProduct

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C : Collage k P}
  (Φ : CollageProduct A B C)

/-- A product on pairs of cells. -/
abbrev pairs (i j : P) (h : i ≤ j) : A.Cell i j h × B.Cell i j h ⥤ C.Cell i j h :=
  Functor.uncurry.obj (Φ.functor i j h)

theorem interchange_naturality_pairs {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {x x' : A.Cell i j h × B.Cell i j h} (f : x ⟶ x')
    {y y' : A.Cell j l h' × B.Cell j l h'} (g : y ⟶ y') :
    C.mulHom h h' ((Φ.pairs i j h).map f) ((Φ.pairs j l h').map g) ≫
        (Φ.interchange h h' x'.1 x'.2 y'.1 y'.2).hom =
      (Φ.interchange h h' x.1 x.2 y.1 y.2).hom ≫ (Φ.pairs i l (h.trans h')).map
        (A.mulHom h h' f.1 g.1 ×ₘ B.mulHom h h' f.2 g.2) :=
  Φ.interchange_naturality h h' f.1 f.2 g.1 g.2

theorem interchange_naturality_left {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {x x' : A.Cell i j h × B.Cell i j h} (f : x ⟶ x') (y : A.Cell j l h' × B.Cell j l h') :
    C.mulRight h h' ((Φ.pairs i j h).map f) ((Φ.pairs j l h').obj y) ≫
        (Φ.interchange h h' x'.1 x'.2 y.1 y.2).hom =
      (Φ.interchange h h' x.1 x.2 y.1 y.2).hom ≫ (Φ.pairs i l (h.trans h')).map
        (A.mulRight h h' f.1 y.1 ×ₘ B.mulRight h h' f.2 y.2) := by
  have e := Φ.interchange_naturality_pairs h h' f (𝟙 y)
  simpa [Collage.mulHom, Collage.mulLeft] using e

theorem interchange_naturality_right {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (x : A.Cell i j h × B.Cell i j h) {y y' : A.Cell j l h' × B.Cell j l h'} (g : y ⟶ y') :
    C.mulLeft h h' ((Φ.pairs i j h).obj x) ((Φ.pairs j l h').map g) ≫
        (Φ.interchange h h' x.1 x.2 y'.1 y'.2).hom =
      (Φ.interchange h h' x.1 x.2 y.1 y.2).hom ≫ (Φ.pairs i l (h.trans h')).map
        (A.mulLeft h h' x.1 g.1 ×ₘ B.mulLeft h h' x.2 g.2) := by
  have e := Φ.interchange_naturality_pairs h h' (𝟙 x) g
  simpa [Collage.mulHom, Collage.mulRight] using e

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

/-- Over a point a product is a monoidal functor. -/
@[implicit_reducible]
def pairsMonoidal (j : P) : (Φ.pairs j j le_rfl).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Φ.unitIso j
      μIso := fun x y => Φ.interchange le_rfl le_rfl x.1 x.2 y.1 y.2
      μIso_hom_natural_left := fun f y => Φ.interchange_naturality_left le_rfl le_rfl f y
      μIso_hom_natural_right := fun x f => Φ.interchange_naturality_right le_rfl le_rfl x f
      associativity := fun x y z =>
        Φ.interchange_assoc le_rfl le_rfl le_rfl x.1 x.2 y.1 y.2 z.1 z.2
      left_unitality := fun x => (Φ.interchange_lu le_rfl x.1 x.2).symm
      right_unitality := fun x => (Φ.interchange_ru le_rfl x.1 x.2).symm }

attribute [local instance] pairsMonoidal prodLeftAction prodRightAction

/-- The interchange as comparisons of actions on pairs. -/
def baseActions {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    BaseActions (Φ.pairs j j le_rfl) (Φ.pairs i j h) (Φ.pairs j l h') where
  right x c := Φ.interchange h le_rfl x.1 x.2 c.1 c.2
  left c y := Φ.interchange le_rfl h' c.1 c.2 y.1 y.2
  right_naturality f _ _ g := Φ.interchange_naturality_pairs h le_rfl f g
  left_naturality g _ _ f := Φ.interchange_naturality_pairs le_rfl h' g f
  right_assoc x c c' := by
    have e := Φ.interchange_assoc h le_rfl le_rfl x.1 x.2 c.1 c.2 c'.1 c'.2
    have hinv : (Φ.pairs i j h).map
        ((A.assoc h le_rfl le_rfl x.1 c.1 c'.1).hom ×ₘ (B.assoc h le_rfl le_rfl x.2 c.2 c'.2).hom) ≫
      (Φ.pairs i j h).map
        ((A.assoc h le_rfl le_rfl x.1 c.1 c'.1).inv ×ₘ
          (B.assoc h le_rfl le_rfl x.2 c.2 c'.2).inv) = 𝟙 _ := by
      rw [← Functor.map_comp, ← (Φ.pairs i j h).map_id]
      exact congrArg _ (Prod.ext (Iso.hom_inv_id _) (Iso.hom_inv_id _))
    change C.mulLeft h le_rfl ((Φ.pairs i j h).obj x)
          (Φ.interchange le_rfl le_rfl c.1 c.2 c'.1 c'.2).hom ≫
        (Φ.interchange h le_rfl x.1 x.2 _ _).hom ≫ (Φ.pairs i j h).map
          ((A.assoc h le_rfl le_rfl x.1 c.1 c'.1).inv ×ₘ
            (B.assoc h le_rfl le_rfl x.2 c.2 c'.2).inv) =
      (C.assoc h le_rfl le_rfl _ _ _).inv ≫
        C.mulRight h le_rfl (Φ.interchange h le_rfl x.1 x.2 c.1 c.2).hom _ ≫
          (Φ.interchange h le_rfl _ _ c'.1 c'.2).hom
    rw [Iso.eq_inv_comp]
    simp only [← Category.assoc] at e ⊢
    refine (congrArg (· ≫ _) e.symm).trans ?_
    rw [Category.assoc]
    exact (congrArg (_ ≫ ·) hinv).trans (Category.comp_id _)
  left_assoc c c' y := Φ.interchange_assoc le_rfl le_rfl h' c.1 c.2 c'.1 c'.2 y.1 y.2
  right_unit x := Φ.interchange_ru h x.1 x.2
  left_unit y := Φ.interchange_lu h' y.1 y.2

theorem isCocontinuousBilinear_pairs (i j : P) (h : i ≤ j) :
    IsCocontinuousBilinear k (Functor.curry.obj (Φ.pairs i j h)) where
  cocontinuousLinear_left X := (Φ.cocontinuous_left i j h X).of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp [pairs]) :
      (Φ.functor i j h).obj X ≅ (Functor.curry.obj (Φ.pairs i j h)).obj X)
  cocontinuousLinear_right Y := (Φ.cocontinuous_right i j h Y).of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp [pairs]) :
      (Φ.functor i j h).flip.obj Y ≅ (Functor.curry.obj (Φ.pairs i j h)).flip.obj Y)

variable {Φ}

/-- Products and composition interchange: composites in a product of two Morita collages which is
a Deligne–Kelly product with pairs as bases are balanced Deligne–Kelly products. -/
theorem isBalancedDeligneKellyProduct (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram)
    (hΦ : ∀ i j h, IsDeligneKellyProduct k (Φ.functor i j h))
    (hb : ∀ i j h, IsBase k (Φ.pairs i j h)) {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    (C.balanced h h').IsBalancedDeligneKellyProduct := by
  refine isBalancedDeligneKellyProduct_of_isDeligneKellyProduct (Φ.baseActions h h') (hb j j le_rfl)
    (hb i j h) (hb j l h') (fun c => C.cocontinuous_right h le_rfl c)
    (fun X => C.cocontinuous_left h le_rfl X) (fun c => C.cocontinuous_left le_rfl h' c)
    (fun X => C.cocontinuous_right le_rfl h' X) (Φ.isCocontinuousBilinear_pairs i j h)
    (Φ.isCocontinuousBilinear_pairs j l h') (hA.universal h h') (hB.universal h h')
    (hΦ i l (h.trans h')) (C.balanced h h')
    ⟨fun X => C.cocontinuous_left h h' X, fun Y => C.cocontinuous_right h h' Y⟩
    (NatIso.ofComponents
      (fun x => NatIso.ofComponents (fun y => Φ.interchange h h' x.1 x.2 y.1 y.2)
        fun g => Φ.interchange_naturality_right h h' x g)
      fun f => NatTrans.ext (funext fun y => Φ.interchange_naturality_left h h' f y)) ?_
  intro x c y
  change ((C.mulRight h h' (Φ.interchange h le_rfl x.1 x.2 c.1 c.2).inv _) ≫
      (C.assoc h le_rfl h' _ _ _).hom ≫
        C.mulLeft h h' _ (Φ.interchange le_rfl h' c.1 c.2 y.1 y.2).hom) ≫
      (Φ.interchange h h' x.1 x.2 _ _).hom =
    (Φ.interchange h h' _ _ y.1 y.2).hom ≫
      bimap (Φ.functor i l (h.trans h')) (A.assoc h le_rfl h' x.1 c.1 y.1).hom
        (B.assoc h le_rfl h' x.2 c.2 y.2).hom
  simp only [Category.assoc]
  rw [← Φ.interchange_assoc h le_rfl h' x.1 x.2 c.1 c.2 y.1 y.2]
  have hinv : C.mulRight h h' (Φ.interchange h le_rfl x.1 x.2 c.1 c.2).inv
      (((Φ.functor j l h').obj y.1).obj y.2) ≫
    C.mulRight h h' (Φ.interchange h le_rfl x.1 x.2 c.1 c.2).hom
      (((Φ.functor j l h').obj y.1).obj y.2) = 𝟙 _ := by
    simp [Collage.mulRight, ← NatTrans.comp_app, ← Functor.map_comp]
  exact (reassoc_of% hinv) _

end BraidedDualizability.TensModel.CollageProduct

end
