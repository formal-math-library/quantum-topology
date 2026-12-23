/-
The underlying object of an E_n-algebra.
-/
import Canon.InfinityCat.DeltaMonoidal

/-!
# The underlying object of an `E_n`-algebra

The algebras with `n` compatible multiplications in an infinity-category `p : C ⟶ N((Δⁿ)ᵒᵖ)` with
`n` compatible tensor products are the sections of `p` that send inert edges to coCartesian edges
(`InfinityCat.IsDeltaAlg (𝟙 _) p`).  The value of such a section at `([1], …, [1])` is the
underlying object of the algebra.

## Main definition

* `Published3.underlyingObject A`: the underlying object of the algebra `A`.
-/

universe u

open CategoryTheory Simplicial

namespace Published3

/-- The **underlying object** of the `E_n`-algebra `A` in an infinity-category `C` with `n`
compatible tensor products: the value of the section `A` at `([1], …, [1])`.

See more: gaitsgory-rozenblyum-vol1 p.74
Convention: an algebra is a section over `N((Δⁿ)ᵒᵖ)`, the source's case being `n = 1`; the definition is made for any map from there to `C`. -/
def underlyingObject {n : ℕ} {C : SSet.{u}} (A : InfinityCat.NDelta.{u} n ⟶ C) : C _⦋0⦌ :=
  A.app _ (InfinityCat.NDelta.corolla n)

end Published3
