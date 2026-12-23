/-
The associativity equivalence of the composition of bimodule categories, as a relation.
-/
import Canon.TensorCat.Balanced
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.BimoduleFunctor
import Canon.TensorCat.TC.Composite

/-!
# The associator of the composition of bimodule categories

Let `M`, `N`, `K` be finite bimodule categories that can be composed: `M` from `A` to `B`,
`N` from `B` to `C`, `K` from `C` to `D`. Composing in the two possible orders takes four
composites, each presented by its universal balanced functor,

* `P = M ⊠ N` and then `X = P ⊠ K`,
* `Q = N ⊠ K` and then `Y = M ⊠ Q`.

`TensorCat.FinBimodCat.Composite.IsAssociator cP cX cQ cY a` states that the 2-morphism
`a : X ⟶ Y` is the associativity equivalence `(M ⊠ N) ⊠ K ≃ M ⊠ (N ⊠ K)` of the relative
Deligne tensor product: `a ((m ⊠ n) ⊠ x) ≅ m ⊠ (n ⊠ x)`, compatibly with the balancings over
`B` and over `C` and with the outer actions of `A` and `D`. No such equivalence is chosen:
the relative Deligne tensor product is presented by its universal property, and a
2-morphism in this relation to the four presentations is unique up to isomorphism.

The relation itself, `TensorCat.IsAssociator bP bX bQ bY a`, is stated for any four balanced
functors of bimodule categories `bP : M × N → P`, `bX : P × K → X`, `bQ : N × K → Q` and
`bY : M × Q → Y`, universal or not, whose functors of one variable are linear for the outer
actions (`CategoryTheory.Functor.LeftLinear`, `CategoryTheory.Functor.RightLinear`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]

section Relation

variable {A B C D : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P]
variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X] [BimoduleCategory A D X]
variable {Y : Type u} [Category.{v} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y] [BimoduleCategory A D Y]

/-- The bimodule functor `a : X → Y` matches the two ways of composing the balanced functors
`bP : M × N → P`, `bX : P × K → X`, `bQ : N × K → Q` and `bY : M × Q → Y`, whose functors of
one variable are linear for the outer actions: the four are balanced functors of bimodule
categories, that is, their lineators are natural in the other variable and compatible with
each other and with the balancing (`BalancedFunctor.IsBimoduleBalanced`), and there are
isomorphisms `e m n x : a (bX (bP (m, n), x)) ≅ bY (m, bQ (n, x))` such that
* `e` is natural in `m`, `n` and `x`;
* `e` takes the balancing over `B`, which on the left is that of `bP` and on the right is
  that of `bY` followed by the left lineator of `bQ`, from one side to the other;
* `e` takes the balancing over `C`, which on the left is the right lineator of `bP`
  followed by the balancing of `bX` and on the right is the balancing of `bQ`, from one
  side to the other;
* `e` takes the left lineators of `bP`, `bX` and `a` to the left lineator of `bY`;
* `e` takes the right lineators of `bX` and `a` to the right lineators of `bQ` and `bY`.

All lineators are Mathlib's `δₗ` and `δᵣ`: those of a balanced functor `b` are the lineators
of the functors `b (-, n)` and `b (m, -)`. The four functors are not asked to be universal;
for presentations of composites this is `FinBimodCat.Composite.IsAssociator`. -/
def IsAssociator [BimoduleCategory A B M] [BimoduleCategory B C N] [BimoduleCategory C D K]
    [BimoduleCategory A C P] [BimoduleCategory B D Q] (bP : BalancedFunctor k B M N P)
    [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
    (bX : BalancedFunctor k C P K X)
    [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
    [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
    (bQ : BalancedFunctor k C N K Q)
    [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
    [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
    (bY : BalancedFunctor k B M Q Y)
    [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
    [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
    (a : BimoduleFunctor k A D X Y) : Prop :=
  bP.IsBimoduleBalanced A C ∧ bX.IsBimoduleBalanced A D ∧ bQ.IsBimoduleBalanced B D ∧
    bY.IsBimoduleBalanced A D ∧
  ∃ e : ∀ (m : M) (n : N) (x : K),
      a.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x),
    (∀ {m m' : M} {n n' : N} {x x' : K} (f : m ⟶ m') (g : n ⟶ n') (h : x ⟶ x'),
      a.toFunctor.map ((bX.functor.map ((bP.functor.map f).app n ≫
            (bP.functor.obj m').map g)).app x ≫
          (bX.functor.obj ((bP.functor.obj m').obj n')).map h) ≫ (e m' n' x').hom =
        (e m n x).hom ≫ (bY.functor.map f).app ((bQ.functor.obj n).obj x) ≫
          (bY.functor.obj m').map ((bQ.functor.map g).app x ≫ (bQ.functor.obj n').map h)) ∧
    (∀ (m : M) (β : B) (n : N) (x : K),
      a.toFunctor.map ((bX.functor.map (bP.balancing m β n).hom).app x) ≫
          (e m (β ⊙ₗ n) x).hom ≫ (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n) =
        (e (m ⊙ᵣ β) n x).hom ≫ (bY.balancing m β ((bQ.functor.obj n).obj x)).hom) ∧
    (∀ (m : M) (n : N) (γ : C) (x : K),
      a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom) ≫
          (e m n (γ ⊙ₗ x)).hom =
        (e m (n ⊙ᵣ γ) x).hom ≫ (bY.functor.obj m).map (bQ.balancing n γ x).hom) ∧
    (∀ (α : A) (m : M) (n : N) (x : K),
      a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) ≫
          δₗ a.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
            (α ⊴ₗ (e m n x).hom) =
        (e (α ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m) ∧
    ∀ (m : M) (n : N) (x : K) (d : D),
      a.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d) ≫
          δᵣ a.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d ≫
            ((e m n x).hom ⊵ᵣ d) =
        (e m n (x ⊙ᵣ d)).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
          δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d

end Relation

namespace FinBimodCat

variable {A B C D : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B} {N : FinBimodCat k B C}
  {K : FinBimodCat k C D} {P : FinBimodCat k A C} {Q : FinBimodCat k B D}
  {X Y : FinBimodCat k A D}

/-- The 2-morphism `a : X ⟶ Y` is the associativity equivalence of the composition of
1-morphisms in the 3-category of finite tensor categories, that is, of the relative Deligne
tensor product of the finite bimodule categories `M` from `A` to `B`, `N` from `B` to `C`
and `K` from `C` to `D`. Here `cP` presents `P` as the composite of `M` and `N` and `cX`
presents `X` as the composite of `P` and `K`, so that `X` is `(M ⊠ N) ⊠ K`, while `cQ`
presents `Q` as the composite of `N` and `K` and `cY` presents `Y` as the composite of `M`
and `Q`, so that `Y` is `M ⊠ (N ⊠ K)`. The condition is that there are isomorphisms
`a ((m ⊠ n) ⊠ x) ≅ m ⊠ (n ⊠ x)`, natural in `m`, `n` and `x`, that take the balancings over
`B` and over `C` and the lineators for the actions of `A` and `D` on one side to those on
the other (`TensorCat.IsAssociator`, for the universal functors of the four composites).
Two 2-morphisms in this relation to the same presentations are isomorphic.

See more: standard notion (associativity constraint of the relative tensor product of bimodule categories)
Convention: composites are presented by universal balanced functors and not constructed, so the associativity constraint is stated as a relation between a bimodule functor and four presentations; it determines the functor up to isomorphism. -/
def Composite.IsAssociator (cP : Composite M N P) (cX : Composite P K X) (cQ : Composite N K Q)
    (cY : Composite M Q Y) (a : X ⟶ Y) : Prop :=
  TensorCat.IsAssociator cP.functor cX.functor cQ.functor cY.functor a

end FinBimodCat

end TensorCat
