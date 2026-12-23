import Canon.Sutured.Basic
import Canon.TopManifold.Submanifold

/-!
# Surfaces in the class of `R₊`

Whether a sutured manifold is taut depends on the surfaces that compete with `R₊`: those properly
embedded surfaces, with boundary in the annuli and tori, that represent the same class in
`H₂(M, γ; ℤ)`.

## Main definition

* `Published2.SuturedManifold.IsHomologousToRPlus γ S`: `S` represents the class of `R₊(γ)`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Published2.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : Sutured.SuturedManifold o)

/-- A properly embedded surface `S` in a sutured manifold, with boundary in the annuli and tori,
**represents the class of `R₊(γ)`** in `H₂(M, γ; ℤ)` for some orientation of `S`.

The classes of `R₊(γ)` and `S` are equal when the difference of the two surfaces is the boundary of
a 3-chain, up to a chain in the annuli and tori. The coefficients of the chain form an integer
function `n` on `M` that is constant near each point off `S`, has the value one on `R₊(γ)` and zero
on `R₋(γ)`, and increases by one across `S`, in the direction of the positive normal of `S`.

See more: ni-knot-floer-fibred p.6
Convention: the surface is a locally flat proper submanifold that avoids `R(γ)`; its orientation is not fixed, each of its components may be oriented in either way. -/
def IsHomologousToRPlus (S : Set M) : Prop :=
  TopManifold.IsProperSubmanifold 3 2 S ∧ Disjoint S γ.surfaceR ∧
    ∃ n : M → ℤ, (∀ x ∉ S, ∀ᶠ y in 𝓝 x, n y = n x) ∧
      (∀ x ∈ γ.rPlus, n x = 1) ∧ (∀ x ∈ γ.rMinus, n x = 0) ∧
      ∀ x ∈ S, ∃ k, (∀ᶠ y in 𝓝[Sᶜ] x, n y = k ∨ n y = k + 1) ∧
        (∃ᶠ y in 𝓝[Sᶜ] x, n y = k) ∧ ∃ᶠ y in 𝓝[Sᶜ] x, n y = k + 1

end Published2.SuturedManifold
