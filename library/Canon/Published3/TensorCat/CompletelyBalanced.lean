/-
Functors of three variables that are balanced over two monoidal categories.
-/
import Canon.TensorCat.Balanced
import Canon.TensorCat.Bimodule

/-!
# Completely balanced functors

Let a monoidal category `C` act on `M` from the right, let `N` be a `C`–`D`-bimodule category and
let `D` act on `P` from the left.  A functor of three variables `M × N × P → L` is completely
balanced when objects of `C` can be moved from the first variable to the second and objects of `D`
from the second to the third, and the two moves commute with each other.  They serve to compare the
iterated relative tensor products `(M ⊠_C N) ⊠_D P` and `M ⊠_C (N ⊠_D P)`, as balanced functors of
two variables serve to define one relative tensor product.

## Main definition

* `Published3.CompletelyBalancedFunctor k C D M N P L`: completely balanced functors, right exact
  and linear in each variable.
-/

namespace Published3

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

/-- A **completely balanced** functor from `M × N × P` to `L`, where the monoidal category `C` acts
on `M` from the right, `N` is a `C`–`D`-bimodule category and `D` acts on `P` from the left: a
functor `F` of three variables that is right exact and `k`-linear in each variable, with
isomorphisms `F (m ⊙ᵣ c, n, p) ≅ F (m, c ⊙ₗ n, p)` and `F (m, n ⊙ᵣ d, p) ≅ F (m, n, d ⊙ₗ p)`,
natural in all variables, such that
* each of the two satisfies the pentagon and the triangle of a balanced functor of two variables;
* the two ways from `F (m ⊙ᵣ c, n ⊙ᵣ d, p)` to `F (m, c ⊙ₗ n, d ⊙ₗ p)` agree: one may move `c`
  first and then `d`, with the middle associator of `N` in between, or `d` first and then `c`.

Convention: the functor of three variables is given in curried form `M ⥤ N ⥤ P ⥤ L`.

See more: standard notion (Greenough, Monoidal 2-structure of bimodule categories) -/
structure CompletelyBalancedFunctor (k : Type w) [Field k]
    (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (D : Type u) [Category.{v} D] [MonoidalCategory D]
    (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
    (N : Type u) [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
    [MonoidalRightAction D N] [BimoduleCategory C D N]
    (P : Type u) [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction D P]
    (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] where
  /-- The underlying functor of three variables, `m ↦ n ↦ p ↦ F (m, n, p)`. -/
  functor : M ⥤ N ⥤ P ⥤ L
  /-- The functor is right exact and `k`-linear in the first variable. -/
  isRightExactLinear (n : N) (p : P) : IsRightExactLinear k ((functor.flip.obj n).flip.obj p)
  /-- The functor is right exact and `k`-linear in the second and in the third variable. -/
  isRightExactBilinear (m : M) : IsRightExactBilinear k (functor.obj m)
  /-- The first balancing `F (m ⊙ᵣ c, n, p) ≅ F (m, c ⊙ₗ n, p)`. -/
  balancingFst (m : M) (c : C) (n : N) (p : P) :
    ((functor.obj (m ⊙ᵣ c)).obj n).obj p ≅ ((functor.obj m).obj (c ⊙ₗ n)).obj p
  /-- The second balancing `F (m, n ⊙ᵣ d, p) ≅ F (m, n, d ⊙ₗ p)`. -/
  balancingSnd (m : M) (n : N) (d : D) (p : P) :
    ((functor.obj m).obj (n ⊙ᵣ d)).obj p ≅ ((functor.obj m).obj n).obj (d ⊙ₗ p)
  /-- The first balancing is natural in the four variables. -/
  balancingFst_naturality {m m' : M} {c c' : C} {n n' : N} {p p' : P} (f : m ⟶ m') (x : c ⟶ c')
      (g : n ⟶ n') (h : p ⟶ p') :
    ((functor.map (f ⊙ᵣₘ x)).app n).app p ≫ ((functor.obj (m' ⊙ᵣ c')).map g).app p ≫
        ((functor.obj (m' ⊙ᵣ c')).obj n').map h ≫ (balancingFst m' c' n' p').hom =
      (balancingFst m c n p).hom ≫ ((functor.map f).app (c ⊙ₗ n)).app p ≫
        ((functor.obj m').map (x ⊙ₗₘ g)).app p ≫ ((functor.obj m').obj (c' ⊙ₗ n')).map h
  /-- The second balancing is natural in the four variables. -/
  balancingSnd_naturality {m m' : M} {n n' : N} {d d' : D} {p p' : P} (f : m ⟶ m') (g : n ⟶ n')
      (y : d ⟶ d') (h : p ⟶ p') :
    ((functor.map f).app (n ⊙ᵣ d)).app p ≫ ((functor.obj m').map (g ⊙ᵣₘ y)).app p ≫
        ((functor.obj m').obj (n' ⊙ᵣ d')).map h ≫ (balancingSnd m' n' d' p').hom =
      (balancingSnd m n d p).hom ≫ ((functor.map f).app n).app (d ⊙ₗ p) ≫
        ((functor.obj m').map g).app (d ⊙ₗ p) ≫ ((functor.obj m').obj n').map (y ⊙ₗₘ h)
  /-- The pentagon of the first balancing. -/
  pentagonFst (m : M) (c c' : C) (n : N) (p : P) :
    ((functor.map (αᵣ m c c').hom).app n).app p ≫ (balancingFst (m ⊙ᵣ c) c' n p).hom ≫
        (balancingFst m c (c' ⊙ₗ n) p).hom =
      (balancingFst m (c ⊗ c') n p).hom ≫ ((functor.obj m).map (αₗ c c' n).hom).app p
  /-- The pentagon of the second balancing. -/
  pentagonSnd (m : M) (n : N) (d d' : D) (p : P) :
    ((functor.obj m).map (αᵣ n d d').hom).app p ≫ (balancingSnd m (n ⊙ᵣ d) d' p).hom ≫
        (balancingSnd m n d (d' ⊙ₗ p)).hom =
      (balancingSnd m n (d ⊗ d') p).hom ≫ ((functor.obj m).obj n).map (αₗ d d' p).hom
  /-- The triangle of the first balancing. -/
  triangleFst (m : M) (n : N) (p : P) :
    (balancingFst m (𝟙_ C) n p).hom ≫ ((functor.obj m).map (λₗ n).hom).app p =
      ((functor.map (ρᵣ m).hom).app n).app p
  /-- The triangle of the second balancing. -/
  triangleSnd (m : M) (n : N) (p : P) :
    (balancingSnd m n (𝟙_ D) p).hom ≫ ((functor.obj m).obj n).map (λₗ p).hom =
      ((functor.obj m).map (ρᵣ n).hom).app p
  /-- The two balancings commute, up to the middle associator of `N`. -/
  consistency (m : M) (c : C) (n : N) (d : D) (p : P) :
    (balancingFst m c (n ⊙ᵣ d) p).hom ≫
        ((functor.obj m).map (BimoduleCategory.middleAssocIso c n d).inv).app p ≫
          (balancingSnd m (c ⊙ₗ n) d p).hom =
      (balancingSnd (m ⊙ᵣ c) n d p).hom ≫ (balancingFst m c n (d ⊙ₗ p)).hom

end Published3
