/-
Twisted characters that realize an ideal triangulation.
-/
import Canon.Skein.TwistedCharacterVariety
import Canon.Hyperbolic.PleatedSurface

/-!
# Twisted characters that realize an ideal triangulation

A point of the twisted character variety of a surface `S` is the class of a pair of an
`SL₂(ℂ)`-character of `π₁(S)` and a spin structure of `S`, under the diagonal action of
`H¹(S; ℤ/2)`.  Forgetting the spin structure and composing with the projection from `SL₂(ℂ)` to
`PSL₂(ℂ)` gives its image in the `PSL₂(ℂ)`-character variety, and the twisted character realizes
an ideal triangulation of `S` when this image does: when it is the class of the homomorphism to
`PSL₂(ℂ)` of a pleated surface whose pleating locus is the triangulation.

## Main definitions

* `Skein.TwistedCharacterVariety.Realizes T r`: the twisted character `r` realizes the ideal
  triangulation `T`.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace Skein

open Manifold Manifold.PuncturedTangentBundle Surface

/-- The point `r` of the twisted character variety of the surface `S` *realizes* the ideal
triangulation `T` of `S`: its image in the `PSL₂(ℂ)`-character variety of `S`, obtained by
forgetting the spin structure and composing with the projection from `SL₂(ℂ)` to `PSL₂(ℂ)`,
realizes `T`.  On representatives: `r` is the class of a pair `(χ, ξ)` of an `SL₂(ℂ)`-character
`χ` of `π₁(S, x₀)` and a spin structure `ξ` in which `χ` realizes `T` in the sense of
`Hyperbolic.RealizesIdealTriangulation`, that is, `χ` is the character of a homomorphism `ρ`
from `π₁(S, x₀)` to `SL₂(ℂ)` whose composite with the projection to `PSL₂(ℂ)` is the
homomorphism of a pleated surface with pleating locus `T`.  The sign twist of `ρ` by a class of
`H¹(S; ℤ/2)` has the same composite to `PSL₂(ℂ)`, so the condition holds for one pair of the
class if and only if it holds for all of them, and the spin structure does not enter it.

See more: bonahon-wong-representations-II p.18
See more: bonahon-wong-representations-II p.10
Convention: the image in the `PSL₂(ℂ)`-character variety is not formed as a point of a variety: a homomorphism to `PSL₂(ℂ)` represents the image of the class of `(χ, ξ)` when it is the composite with the projection of a homomorphism to `SL₂(ℂ)` of character `χ`, as in `Hyperbolic.RealizesIdealTriangulation`; on a punctured surface, whose fundamental group is free, every homomorphism to `PSL₂(ℂ)` lifts to `SL₂(ℂ)` and two lifts differ by a sign twist. `x₀` is the foot point of the tangent vector `v₀` at which the spin structures are based. -/
def TwistedCharacterVariety.Realizes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type u} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S} {F' E' : Type*}
    (T : Surface.IdealTriangulation S F' E') (r : TwistedCharacterVariety I S v₀) : Prop :=
  ∃ (χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)))
    (ξ : SpinStructureB I S v₀),
    TwistedCharacterVariety.mk χ ξ = r ∧ Hyperbolic.RealizesIdealTriangulation T χ.1

end Skein
