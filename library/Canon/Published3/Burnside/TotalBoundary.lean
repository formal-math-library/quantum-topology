/-
The boundary of the total complex of a functor from the cube to the Burnside category.
-/
import Canon.Burnside.Bicategory
import Canon.Burnside.Cube
import Canon.Lemmas.Burnside.ChainLength
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.Interval.Set.Defs

/-!
# The boundary of the total complex of a Burnside functor

A functor from the cube category `2^n` to the Burnside category becomes a cube of free abelian
groups when every finite set is replaced by the free abelian group on it and every correspondence by
the homomorphism that counts its elements. With signs on the edges of the cube that make its squares
anticommute, the cube of groups has a total complex. This is the reduced cellular chain complex of a
realisation of the functor, whose cells are the elements of its sets.

## Main definitions

* `Published3.BurnsideFunctor.linearization A`: the homomorphism of free abelian groups of a
  correspondence `A`.
* `Published3.IsCubeSignAssignment s`: the signs `(-1)^s` of the edges of the cube make its squares
  anticommute.
* `Published3.BurnsideFunctor.boundary F s k m`: the boundary from degree `m + 1` to degree `m`.
-/

universe u

open CategoryTheory Burnside

namespace Published3

/-- A **sign assignment** on the cube `{0, 1}^n`: an element `s u v` of `𝔽₂` for every edge of the
cube, that is for `u > v` with `|u| = |v| + 1`, such that for all `u > w` with `|u| = |w| + 2` the
sum of `s u v + s v w` over the vertices `v` with `u > v > w` is `1`.

See more: lawson-lipshitz-sarkar-burnside p.6
Convention: `s` is recorded for all pairs of vertices; only its values on edges matter. -/
def IsCubeSignAssignment {n : ℕ} (s : (Fin n → Bool) → (Fin n → Bool) → ZMod 2) : Prop :=
  ∀ u w : Fin n → Bool, w < u → (Cube.mk u).weight = (Cube.mk w).weight + 2 →
    ∑ᶠ v ∈ Set.Ioo w u, (s u v + s v w) = 1

namespace BurnsideFunctor

/-- The **linearisation** of a correspondence `A` from `X` to `Y`: the homomorphism from the free
abelian group on `X` to the free abelian group on `Y` that sends `x` to the sum of the targets of
the elements of `A` with source `x`.

See more: standard notion (the functor from the Burnside category to abelian groups; transposed to (4.23) of Lawson, Lipshitz, Sarkar, Khovanov homotopy type, Burnside category, and products) -/
noncomputable def linearization {X Y : FiniteSet.{u}} (A : Correspondence X Y) :
    (X.carrier →₀ ℤ) →ₗ[ℤ] (Y.carrier →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => ∑ᶠ a ∈ {a | A.source a = x}, Finsupp.single (A.target a) 1

variable {n : ℕ} (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u})

/-- The chains of degree `m` of the functor `F` on the cube, shifted up by `k`: a combination of the
elements of `F v` for every vertex `v` of weight `m - k`. -/
abbrev Chain (k m : ℕ) : Type u :=
  ∀ v : {v : Cube n // v.weight + k = m}, (F.obj ⟨v.1⟩).carrier →₀ ℤ

open scoped Classical in
/-- The **boundary of the total complex** of a functor `F` from the cube `2^n` to the Burnside
category, with respect to `s`. The group of chains of degree `m` is the sum of the free abelian
groups on the sets `F v` over the vertices `v` with `|v| + k = m`. The component of the boundary
from the vertex `u` to the vertex `v` is `(-1)^(s u v)` times the linearisation of the
correspondence `F (u ⟶ v)` if `u > v` and `|u| = |v| + 1`, and zero otherwise.

See more: standard notion (the total complex of a cube of abelian groups; Lawson, Lipshitz, Sarkar, Khovanov homotopy type, Burnside category, and products, Definition 2.1)
Convention: degrees are shifted up by `k`; with `k = 0` the degree is the weight of the vertex. -/
noncomputable def boundary (s : (Fin n → Bool) → (Fin n → Bool) → ZMod 2) (k m : ℕ) :
    Chain F k (m + 1) →ₗ[ℤ] Chain F k m :=
  LinearMap.pi fun v => ∑ u : Fin n → Bool,
    if h : v.1.vertex ≤ u ∧ (Cube.mk u).weight + k = m + 1 then
      (-1 : ℤ) ^ (s u v.1.vertex).val •
        linearization (F.map (⟨⟨⟨h.1⟩⟩⟩ : (⟨⟨u⟩⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨v.1⟩)) ∘ₗ
          LinearMap.proj (⟨⟨u⟩, h.2⟩ : {v : Cube n // v.weight + k = m + 1})
    else 0

end BurnsideFunctor

end Published3
