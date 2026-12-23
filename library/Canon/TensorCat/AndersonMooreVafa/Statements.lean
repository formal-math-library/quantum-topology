import Canon.TensorCat.GaussSum
import Canon.TensorCat.GlobalDim
import Canon.TensorCat.Modular
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Algebraic.Basic

/-!
# The Anderson-Moore-Vafa theorem

In a pre-modular category over an algebraically closed field of characteristic zero the twists
of the simple objects are roots of unity, with orders bounded in terms of the categorical
dimension; in a modular category the same holds for the Gauss sum divided by a square root of
the dimension.  The statement is `TensorCat.anderson_moore_vafa`.

An element `ζ` of finite order `n` has order dividing an algebraic number `a` when `a / n` is
an algebraic integer.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The Anderson-Moore-Vafa theorem.  Let `C` be a pre-modular category with twist `θ` over
an algebraically closed field `F` of characteristic zero, with categorical dimension `D`, and
let `r` be a square root of `D`.  Then `D` is a nonzero algebraic number, and:

* the twist of each simple object is a root of unity, of some order `n`, and `D^2 r / n` is an
  algebraic integer;
* if `C` is modular, let `S` be the matrix whose entry at the classes `i`, `j` is the S-matrix
  entry of the dual class of `i` and `j`, and let `T` be the diagonal matrix of the twists.
  Then `(S T)^3 = τ S^2` for the Gauss sum `τ` of the twists, `τ / r` is a root of unity, of
  some order `m`, and `4 D^2 r N / m` is an algebraic integer, where `N` is the number of
  classes of simple objects.

Catalogue: qt-cor-anderson-moore-vafa-theorem
First proved or stated (we believe): Anderson, Moore (1988), Rationality in conformal field theory [finite-order twists, rational central charge]; Vafa (1988), Toward classification of conformal theories [same result, another method]; Etingof (2002), On Vafa's theorem for tensor categories [order bounds for modular categories]. -/
theorem anderson_moore_vafa
    {F : Type w} [Field F] [IsAlgClosed F] [CharZero F] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear F C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [IsFusion F C] [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsPremodular F θ) (r : F) (hr : r ^ 2 = globalDim F C) :
    (globalDim F C ≠ 0 ∧ IsAlgebraic ℚ (globalDim F C)) ∧
    (∀ j : SimpleClass C, IsOfFinOrder (twistScalar F θ j.out) ∧
      IsIntegral ℤ (globalDim F C ^ 2 * r / (orderOf (twistScalar F θ j.out) : F))) ∧
    (IsModular F θ →
      (Matrix.of (fun i j : SimpleClass C => sMatrix F θ (SimpleClass.dual F i) j) *
          Matrix.diagonal fun j : SimpleClass C => twistScalar F θ j.out) ^ 3 =
        gaussSum F θ 1 •
          Matrix.of (fun i j : SimpleClass C => sMatrix F θ (SimpleClass.dual F i) j) ^ 2 ∧
      IsOfFinOrder (gaussSum F θ 1 / r) ∧
      IsIntegral ℤ (4 * (globalDim F C ^ 2 * r) * (Fintype.card (SimpleClass C) : F) /
        (orderOf (gaussSum F θ 1 / r) : F))) :=
  sorry

end TensorCat
