/-
The universal construction on decorated cobordisms.
-/
import Canon.DGGPR.CobordismOperations
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# The universal construction

An invariant `τ` of closed decorated cobordisms pairs the free space on the cobordisms out of the
empty surface into a surface `S` with the cobordisms from `S` into the empty surface, by gluing.
The universal construction takes the quotient of this free space by the right radical of the
pairing, and a cobordism acts on it by gluing.

## Main definitions

* `ReshetikhinTuraev.cobordismVector obj map u`: the linear map from the free space on the
  cobordisms out of the empty surface to the space of their target.
* `ReshetikhinTuraev.IsUniversalConstruction k τ obj map u`: the spaces and maps are those of the
  universal construction on `τ`.
-/

open CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe w v u

namespace ReshetikhinTuraev

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}

/-- The linear map from the free space on the cobordisms out of the empty surface into `S` that
takes the cobordism `H` to the vector `map H` has at `1`, read through `u`. -/
def cobordismVector (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty) (S : DecoratedSurface C) :
    (DecoratedCobordism DecoratedSurface.empty S →₀ k) →ₗ[k] obj S :=
  Finsupp.linearCombination k fun H => (u.hom ≫ map H).hom (1 : k)

/-- The spaces `obj` with the maps `map` are the **universal construction** on the function `τ`
of closed cobordisms: the free space `T(S)` on the cobordisms out of the empty surface into `S`
maps onto the space of `S`, a combination going to zero exactly when it is in the right radical
of the pairing `β(N, H) = τ(N ∘ H)` with the cobordisms `N` from `S` into the empty surface; a
cobordism `M` takes the class of `H` to the class of `M ∘ H`; and the space of the empty surface
is the line by `[X] ↦ τ(X)`, so that the theory gives back `τ` on closed cobordisms.

The Reshetikhin–Turaev case takes for `τ` the numbers `τ(M, T, n)` of a modular category:
`ReshetikhinTuraev.IsGraphTQFT` is this notion with those numbers on connected cobordisms.

See more: cmrss-reshetikhin-turaev-tqfts p.13
See more: bcgp-non-semisimple-tqft p.2
See more: cmrss-reshetikhin-turaev-tqfts p.14
Convention: up to isomorphism, T(S) mapping onto the space; τ is any invariant, as in BHMV, C any category with duals; u is V(∅) = k by [X] ↦ τ(X), as for multiplicative τ with τ(∅) = 1, so τ with no such line (τ = 0) has none; N ∘ H is any representative, one exists; all cobordisms count (semisimple theory). -/
structure IsUniversalConstruction
    (τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k)
    (obj : DecoratedSurface C → ModuleCat.{w} k)
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty) : Prop where
  /-- The classes of the cobordisms out of the empty surface span. -/
  surjective_vector : ∀ S : DecoratedSurface C, Function.Surjective (cobordismVector k map u S)
  /-- The kernel is the right radical of the pairing. -/
  vector_eq_zero_iff : ∀ (S : DecoratedSurface C)
    (c : DecoratedCobordism DecoratedSurface.empty S →₀ k),
    cobordismVector k map u S c = 0 ↔ ∀ (N : DecoratedCobordism S DecoratedSurface.empty)
      (X : DecoratedCobordism DecoratedSurface.empty S →
        DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty),
      (∀ H, DecoratedCobordism.IsGluing H N (X H)) → Finsupp.linearCombination k (τ ∘ X) c = 0
  /-- A cobordism takes the class of `H` to the class of its composite with `H`. -/
  map_vector : ∀ {S T : DecoratedSurface C} (H : DecoratedCobordism DecoratedSurface.empty S)
    (M : DecoratedCobordism S T) (X : DecoratedCobordism DecoratedSurface.empty T),
    H.IsGluing M X → (map M).hom ((u.hom ≫ map H).hom (1 : k)) = (u.hom ≫ map X).hom (1 : k)
  /-- The space of the empty surface is the line by `τ`. -/
  map_closed : ∀ X : DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty,
    u.hom ≫ map X ≫ u.inv = τ X • 𝟙 (𝟙_ (ModuleCat.{w} k))

end ReshetikhinTuraev

end
