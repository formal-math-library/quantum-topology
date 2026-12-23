/-
Maps that induce isomorphisms of local homology at a point.
-/
import Canon.AlgebraicTopology.RelativeHomology

/-!
# Isomorphisms of local homology

A map that takes its value at the point `x` only there, near `x`, induces homomorphisms of the
local homology groups `H_i(X, X ∖ {x})` at `x` into those at the image point.  In the top degree of
a manifold this homomorphism is the multiplication by the local degree.

## Main definitions

* `Published2.InvarianceOfDomain.IsLocalHomologyIso f x`: the homomorphisms induced by `f` at `x`
  are isomorphisms in all degrees.
-/

open AlgebraicTopology Set

universe u

namespace Published2.InvarianceOfDomain

/-- The map `f : X → Y` is an *isomorphism of local homology* at the point `x`: there is an open
neighbourhood `U` of `x` on which `f` is continuous and takes the value `f x` only at `x`, and for
every `i ≥ 0` the homomorphism `H_i(U, U ∖ {x}; ℤ) → H_i(Y, Y ∖ {f x}; ℤ)` induced by `f` is
bijective.  When the points of `X` are closed, the group on the left is the local homology
`H_i(X, X ∖ {x}; ℤ)` by excision, whatever `U`.  Between manifolds of one dimension the condition
says that the local degree of `f` at `x` is `1` or `-1`.

See more: Friedl, Algebraic topology I-VI
Convention: the local homology of the source is read on an open neighbourhood on which the point is alone over its image. -/
def IsLocalHomologyIso {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (x : X) : Prop :=
  ∃ (U : Set X) (_ : IsOpen U) (hx : x ∈ U) (hc : ContinuousOn f U)
    (hne : ∀ y ∈ U, f y = f x → y = x), ∀ i : ℕ,
    Function.Bijective (relativeHomology.map ℤ (⟨fun y => f y.1, hc.domRestrict⟩ : C(U, Y))
      (subset_univ ({(⟨x, hx⟩ : U)}ᶜ : Set U)) (subset_univ ({f x}ᶜ : Set Y)) (mapsTo_univ _ _)
      (fun (y : U) hy h => hy (show y = ⟨x, hx⟩ from
        Subtype.ext (hne y.1 y.2 (mem_singleton_iff.1 h)))) i).hom

end Published2.InvarianceOfDomain
