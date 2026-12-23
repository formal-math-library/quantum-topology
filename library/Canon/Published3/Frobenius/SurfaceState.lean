import Canon.Published3.Frobenius.Handle
import Canon.Published3.Surface.ClosedSurfaceType

/-!
# The states of surfaces with crosscaps

A two-dimensional topological field theory for unoriented surfaces gives the circle a commutative
Frobenius algebra `X` with an involution and an element `θ`, the state of the Möbius band.  Such a
theory gives every connected surface with one boundary circle an element of `X`, its state.

## Main definitions

* `Published3.Frobenius.crosscapState θ k`: the power `θ ^ k`, the state of a disc with `k`
  crosscaps.
* `Published3.Frobenius.surfaceState θ t`: the state of a surface of type `t` from which a disc is
  removed.
-/

open CategoryTheory MonoidalCategory MonObj

namespace Published3.Frobenius

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} [FrobeniusObj X]

/-- The **state of a disc with `k` crosscaps**, for the state `θ` of the Möbius band: the `k`-th
power of `θ`, the product of `k` factors `θ` for the multiplication of `X`.

See more: standard textbooks -/
def crosscapState (θ : 𝟙_ C ⟶ X) : ℕ → (𝟙_ C ⟶ X)
  | 0 => η[X]
  | k + 1 => (λ_ (𝟙_ C)).inv ≫ (crosscapState θ k ⊗ₘ θ) ≫ μ[X]

/-- The **state of a surface of type `t`** from which a disc is removed, in the two-dimensional
theory for unoriented surfaces whose extended Frobenius algebra is `X` with the crosscap element
`θ`: the state of genus `g` of `X` for the orientable surface of genus `g`, and `θ ^ k` for the
nonorientable surface with `k` crosscaps.

See more: standard textbooks -/
def surfaceState (θ : 𝟙_ C ⟶ X) : ClosedSurfaceType → (𝟙_ C ⟶ X)
  | .orientable g => genusState X g
  | .nonorientable k => crosscapState θ k

end Published3.Frobenius
