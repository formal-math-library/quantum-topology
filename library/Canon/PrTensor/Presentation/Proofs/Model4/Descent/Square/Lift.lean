import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneInterchange
import Canon.Other.Proofs.Category.DeligneKellyProduct

/-!
# Lifts across a square of four boxes

In a plane take four boxes meeting at a corner, over `i ≤ j ≤ l` and `p ≤ q ≤ r`. A functor `K` on
the composites along `P`, balanced over the box from `i` to `l` at `q`, is lifted by a bifunctor
`H` on the composites along `Q` when both agree on quadruples, compatibly with the balancing. The
associators along `P` then give a comparison `H (t ⊗ d, t') ≅ H (t, d ⊗ t')` on sextuples, and
sliding objects of the three inner boxes along `Q` commutes with it.

## Main definitions and results

* `BraidedDualizability.BrTensModel.Plane.SquareLift`: lifts.
* `BraidedDualizability.BrTensModel.Plane.SquareLift.slide`: the comparison on sextuples.
* `BraidedDualizability.BrTensModel.Plane.SquareLift.slide_vassoc`: its compatibility with the
  associators along `Q`.
-/

noncomputable section

open CategoryTheory Limits

open Canon (BalancedFunctor IsCocontinuousBilinear IsCocontinuousLinear)

namespace BraidedDualizability.BrTensModel.Plane

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] (A : Plane k P Q)
  {i j l : P} (h : i ≤ j) (h' : j ≤ l) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

section Balanced

variable {A} {g g'} {hil : i ≤ l}
  (K : BalancedFunctor k ((A.col i l hil).Cell q q le_rfl) ((A.col i l hil).Cell p q g)
    ((A.col i l hil).Cell q r g') L)

/-- A functor balanced over a box of a plane, as a bifunctor of boxes. -/
abbrev boxFunctor : A.Cell i l hil p q g ⥤ A.Cell i l hil q r g' ⥤ L := K.toFunctor

/-- The balancing of a functor balanced over a box, with composition along `Q`. -/
abbrev boxBalance (x : A.Cell i l hil p q g) (c : A.Cell i l hil q q le_rfl)
    (y : A.Cell i l hil q r g') :
    ((boxFunctor K).obj (A.vmul g le_rfl hil x c)).obj y ≅
      ((boxFunctor K).obj x).obj (A.vmul le_rfl g' hil c y) :=
  K.balance x c y

/-- The balancing is natural in all three variables. -/
@[reassoc]
theorem boxBalance_naturality {x x' : A.Cell i l hil p q g} (f : x ⟶ x')
    {c c' : A.Cell i l hil q q le_rfl} (f₁ : c ⟶ c') {y y' : A.Cell i l hil q r g'}
    (f₂ : y ⟶ y') :
    bimap (boxFunctor K) ((A.vprod g le_rfl).map hil f f₁) f₂ ≫
        (boxBalance K x' c' y').hom =
      (boxBalance K x c y).hom ≫
        bimap (boxFunctor K) f ((A.vprod le_rfl g').map hil f₁ f₂) := by
  have e₁ : ((boxFunctor K).map ((((A.vprod g le_rfl).functor i l hil).map f).app c)).app y ≫
        (boxBalance K x' c y).hom =
      (boxBalance K x c y).hom ≫ ((boxFunctor K).map f).app (A.vmul le_rfl g' hil c y) :=
    K.balance_naturality_left f c y
  have e₂ : ((boxFunctor K).map ((((A.vprod g le_rfl).functor i l hil).obj x').map f₁)).app y ≫
        (boxBalance K x' c' y).hom =
      (boxBalance K x' c y).hom ≫
        ((boxFunctor K).obj x').map ((((A.vprod le_rfl g').functor i l hil).map f₁).app y) :=
    K.balance_naturality_middle x' f₁ y
  have e₃ : ((boxFunctor K).obj (A.vmul g le_rfl hil x' c')).map f₂ ≫
        (boxBalance K x' c' y').hom =
      (boxBalance K x' c' y).hom ≫
        ((boxFunctor K).obj x').map ((((A.vprod le_rfl g').functor i l hil).obj c').map f₂) :=
    K.balance_naturality_right x' c' f₂
  simp only [bimap, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [e₃, reassoc_of% e₂, reassoc_of% e₁]

end Balanced

set_option genSizeOf false in
set_option genInjectivity false in
/-- A bifunctor on the composites along `Q` that agrees on quadruples, compatibly with balancings,
with a balanced functor on the composites along `P`. -/
structure SquareLift (K : BalancedFunctor k ((A.col i l (h.trans h')).Cell q q le_rfl)
    ((A.col i l (h.trans h')).Cell p q g) ((A.col i l (h.trans h')).Cell q r g') L) where
  /-- The bifunctor. -/
  H : A.Cell i j h p r (g.trans g') ⥤ A.Cell j l h' p r (g.trans g') ⥤ L
  /-- It is cocontinuous linear in each variable. -/
  bilinear : IsCocontinuousBilinear k H
  /-- The agreement on quadruples. -/
  comparison : ∀ (m : A.Cell i j h p q g) (m' : A.Cell j l h' p q g)
    (n : A.Cell i j h q r g') (n' : A.Cell j l h' q r g'),
    (H.obj (A.vmul g g' h m n)).obj (A.vmul g g' h' m' n') ≅
      ((boxFunctor K).obj ((A.row p q g).mul h h' m m')).obj ((A.row q r g').mul h h' n n')
  /-- The agreement is natural. -/
  comparison_naturality : ∀ {m₁ m₂ : A.Cell i j h p q g} (f₁ : m₁ ⟶ m₂)
    {m₁' m₂' : A.Cell j l h' p q g} (f₁' : m₁' ⟶ m₂') {n₁ n₂ : A.Cell i j h q r g'}
    (f₂ : n₁ ⟶ n₂) {n₁' n₂' : A.Cell j l h' q r g'} (f₂' : n₁' ⟶ n₂'),
    bimap H ((A.vprod g g').map h f₁ f₂) ((A.vprod g g').map h' f₁' f₂') ≫
        (comparison m₂ m₂' n₂ n₂').hom =
      (comparison m₁ m₁' n₁ n₁').hom ≫
        bimap (boxFunctor K) ((A.row p q g).mulHom h h' f₁ f₁')
          ((A.row q r g').mulHom h h' f₂ f₂')
  /-- The agreement commutes with the balancings over the two boxes at `q`. -/
  comparison_balance : ∀ (m : A.Cell i j h p q g) (c : A.Cell i j h q q le_rfl)
    (n : A.Cell i j h q r g') (m' : A.Cell j l h' p q g) (c' : A.Cell j l h' q q le_rfl)
    (n' : A.Cell j l h' q r g'),
    bimap H (A.vassoc g le_rfl g' h m c n).hom (A.vassoc g le_rfl g' h' m' c' n').hom ≫
        (comparison m m' (A.vmul le_rfl g' h c n) (A.vmul le_rfl g' h' c' n')).hom =
      (comparison (A.vmul g le_rfl h m c) (A.vmul g le_rfl h' m' c') n n').hom ≫
        bimap (boxFunctor K) (A.interchange g le_rfl h h' m c m' c').hom (𝟙 _) ≫
          (boxBalance K ((A.row p q g).mul h h' m m') ((A.row q q le_rfl).mul h h' c c')
            ((A.row q r g').mul h h' n n')).hom ≫
            bimap (boxFunctor K) (𝟙 _) (A.interchange le_rfl g' h h' c n c' n').inv

end BraidedDualizability.BrTensModel.Plane

end
