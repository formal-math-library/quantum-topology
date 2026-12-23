/-
The total complex of a functor from the cube to the Burnside category.
-/
import Canon.Lemmas.Links3.Burnside.TotalBoundary
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The total complex of a Burnside functor

The chain complex of a functor from the cube category `2^n` to the Burnside category: in every
degree the free abelian groups on the sets of the functor over the vertices of one weight, with the
signed sum of the linearised correspondences of the edges as boundary.

## Main definition

* `Published3.BurnsideFunctor.totalComplex F hs k`: this complex, for a sign assignment `s` and
  shifted up by `k`.
-/

universe u

open CategoryTheory Burnside

namespace Published3.BurnsideFunctor

variable {n : ℕ} (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u})
  {s : (Fin n → Bool) → (Fin n → Bool) → ZMod 2}

/-- The **total complex** of a functor `F` from the cube `2^n` to the Burnside category, for a sign
assignment `s`: the chain complex with the sum of the free abelian groups on the sets `F v`, over
the vertices `v` with `|v| + k = m`, in degree `m`, and the boundary
`Published3.BurnsideFunctor.boundary`. It is the total complex of the cube of abelian groups that
arises from `F` by linearisation, and the reduced cellular chain complex of a `k`-dimensional
realisation of `F`, which has a cell of dimension `k + |v|` for every element of `F v`.

See more: standard notion (the total complex of a functor from the cube to the Burnside category; Lawson, Lipshitz, Sarkar, Khovanov homotopy type, Burnside category, and products, Definition 2.1 and Proposition 6.1)
Convention: degrees are shifted up by `k`; `k = 0` gives the complex that starts in degree `0`. -/
noncomputable def totalComplex (hs : IsCubeSignAssignment s) (k : ℕ) :
    ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ChainComplex.of (fun m => ModuleCat.of ℤ (Chain F k m))
    (fun m => ModuleCat.ofHom (boundary F s k m)) fun m =>
      ModuleCat.hom_ext (LinearMap.ext fun c => boundary_boundary F k m hs c)

end Published3.BurnsideFunctor
