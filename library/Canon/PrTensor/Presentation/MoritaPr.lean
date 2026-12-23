/-
The Morita categories of algebras in the 2-category of locally presentable linear categories.
-/
import Canon.HigherCat.PointedMorita
import Canon.PrTensor.Presentation.PrOp2
import Canon.TensorCat.TC.Presentation.ChainRows

/-!
# The Morita categories of algebras in `Pr`

The locally presentable linear categories over a field `k`, with the cocontinuous linear functors
and the natural transformations, form a symmetric monoidal `(∞, 2)`-category `Pr`.  The algebras in
`Pr` with `n` compatible multiplications, the `E_n`-algebras, are the objects of a symmetric
monoidal `(n + 2)`-category, their Morita category.  For `n = 1` it is the 3-category `Tens` of
tensor categories, and for `n = 2` the 4-category `BrTens` of braided tensor categories.

## Main definitions

* `PrTensor.prRows k`: the symmetric monoidal `(∞, 2)`-category `Pr`, given by its rows.
* `PrTensor.IsLevelwiseEquivalent A B`: the functors `A` and `B` from Segal's category `Γ` to n-uple
  simplicial spaces, possibly of different universes, are levelwise weakly equivalent.
* `PrTensor.IsMoritaPr k n A`: the functor `A` is the Morita category of algebras with `n`
  compatible multiplications in `Pr`.
-/

universe v v' u

open CategoryTheory HigherCat
open InfinityCat (NFin)
open ComparisonTheorems.TCPresentation (rows rowsProj)

namespace PrTensor

/-- The symmetric monoidal `(∞, 2)`-category `Pr` of locally presentable `k`-linear categories,
cocontinuous `k`-linear functors and natural transformations, given by its rows: for every ordinal
`[l]` the infinity-category of finite families of such categories, with the chains of `l`
composable 2-cells between the functors of several variables as morphisms, and its projection to
the nerve of the category of pointed finite sets. -/
def prRows (k : Type u) [Field k] :
    rows (PrOp2.{u} k) ⟶ (Functor.const _).obj NFin.{u + 2} :=
  rowsProj (PrOp2.proj k)

/-- Two functors `A` and `B` from Segal's category `Γ` to n-uple simplicial spaces, possibly of
different universes, are *levelwise equivalent* if, lifted to a common universe, they are joined to
a third such functor by natural maps that are weak homotopy equivalences at every level. -/
def IsLevelwiseEquivalent {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{v'} n) : Prop :=
  ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{max v v'} n)
    (a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v', v} ⟶ C)
    (b : B ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v, v'} ⟶ C),
    ∀ m K, IsWeakEquivalence ((a.app m).app K) ∧ IsWeakEquivalence ((b.app m).app K)

/-- A functor `A` from Segal's category `Γ` to (n+2)-uple simplicial spaces, with Kan complexes as
its spaces, *is the Morita category of algebras with `n` compatible multiplications in* `Pr`, the
symmetric monoidal `(∞, 2)`-category of locally presentable `k`-linear categories, if it is
levelwise equivalent to a Morita `Γ`-object `B` of the rows of `Pr`.  It exists for `n ≥ 1`
(`PrTensor.exists_isMoritaPr`) and is unique (`PrTensor.IsMoritaPr.isLevelwiseEquivalent`).

So the objects of `A⟨1⟩` are the `E_n`-algebras in `Pr`; for `1 ≤ i ≤ n` its `i`-morphisms are
bimodules between `(i - 1)`-morphisms, with `n - i` compatible multiplications, and are composed by
relative tensor products; its `(n + 1)`-morphisms are the cocontinuous linear functors that commute
with all actions up to coherent isomorphism, and its `(n + 2)`-morphisms the natural
transformations that respect the actions.  The other values of `A` carry the tensor product.  For
`n = 2` this is the 4-category `BrTens` of braided tensor categories
(`PrTensor.IsMoritaPr.nonempty_brTensPresentation`), and for `n = 1` the 3-category `Tens` of tensor
categories (`PrTensor.IsMoritaPr.nonempty_tensPresentation`).

See more: brochier-jordan-snyder-dualizability p.30
See more: brochier-jordan-snyder-dualizability p.31
See more: brochier-jordan-snyder-dualizability p.32
Convention: Haugseng's model without pointings, in the even higher form of Johnson-Freyd and Scheimbauer, as the source takes it; the spaces of `A` may be of any universe. -/
def IsMoritaPr (k : Type u) [Field k] (n : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1 + 1)) : Prop :=
  (∀ m K, SSet.KanComplex ((A.obj m).obj K)) ∧
    ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (n + 1 + 1),
      IsMoritaRows (prRows k) n B ∧ IsLevelwiseEquivalent A B

end PrTensor
