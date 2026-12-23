/-
The summands of sutured Floer homology over the field with two elements.
-/
import Canon.Sutured.Floer

/-!
# Sutured Floer homology modulo two, one `Spin^c` structure at a time

Over the field with two elements the complex of an admissible balanced diagram needs no
orientations, and it splits along the `Spin^c` structures of its generators.

## Main definition

* `Sutured.BalancedDiagram.spincHomologyModTwo D T J s`: the homology over `F₂` of the complex of
  the generators `x` with `s(x) = s`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ) [Nonempty D.Surface]
  (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))

/-- The homology over the field with two elements of the complex spanned by the generators in
`G`.  The coefficient of `y` in the differential of `x` is the number modulo two of the rigid
`J`-holomorphic disks from `x` to `y` of Maslov index one with multiplicity zero in the outer
regions. -/
def homologyModTwoOn (J : T.Path) (G : Set D.Generator) : ModuleCat (ZMod 2) :=
  HeegaardFloer.differentialHomology (Finsupp.linearCombination (ZMod 2)
    fun x : ↥G => ∑ᶠ y : ↥G, Finsupp.single y
      (HeegaardFloer.diskCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) J.1 ((x : D.Generator) : D.SymProduct)
        ((y : D.Generator) : D.SymProduct) (D.IsCounted x y)))

/-- The summand `SFH(Σ, α, β, s)` over the field with two elements: the homology of the complex
spanned by the generators `x` with `s(x) = s`, with the disks counted modulo two.

See more: jtz-naturality-mapping-class p.114 ; jtz-naturality-mapping-class p.8 ; juhasz-holomorphic-discs-sutured p.18
Convention: coefficients in the field with two elements, so no orientations; an infinite count is zero, excluded for admissible diagrams and generic J. -/
def spincHomologyModTwo (J : T.Path) (s : γ.Spinc) : ModuleCat (ZMod 2) :=
  D.homologyModTwoOn T J {x | D.IsGeneratorSpinc x s}

end Sutured.BalancedDiagram
