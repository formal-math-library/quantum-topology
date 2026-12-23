/-
The twisted character variety of a surface, the quotient of characters and spin structures.
-/
import Canon.Skein.TwistedCharacter

/-!
# The twisted character variety of a surface

The group `H¹(S; ℤ/2)` of a surface `S` acts on the `SL₂(ℂ)`-characters of `π₁(S)` by sign
twisting and on the spin structures of `S`, which differ from one another by their obstruction
classes. The twisted character variety of Bonahon and Wong of a connected surface is the quotient of the product of
the set of the characters with the set of the spin structures by the diagonal action.

## Main definitions

* `Skein.TwistedCharacterVariety I S v₀`: the twisted character variety of the surface `S`.
* `Skein.TwistedCharacterVariety.mk χ ξ`: the class of a character `χ` and a spin structure `ξ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Manifold Manifold.PuncturedTangentBundle Surface

/-- **The twisted character variety** `R^Spin_{PSL₂(ℂ)}(S)` of a connected surface `S`: the quotient
`(R_{SL₂(ℂ)}(S) × Spin(S)) / H¹(S; ℤ/2)` of the product of the `SL₂(ℂ)`-character variety of
`S` with the set of the spin structures of `S` by the diagonal action of `H¹(S; ℤ/2)`. A class
`α`, a homomorphism from `π₁(S)` to `{1, -1}`, acts on the characters by sign twisting,
`(α r)(γ) = (-1)^{α(γ)} r(γ)`, and on the spin structures by the action under which two spin
structures differ by their obstruction class, `SpinStructureB.twist`.

See more: bonahon-wong-representations-II p.17
See more: bonahon-wong-quantum-traces p.11
See more: bonahon-wong-representations-I p.12
Convention: `S` is connected, as π₁(S) asks; if non-orientable, outside the source, it has no point; a point of the character variety is the trace function of a homomorphism `π₁(S, x₀) → SL₂(ℂ)`, `x₀` the foot point of `v₀`; `H¹(S; ℤ/2)` is `π₁(S, x₀) →* ℤˣ`. -/
def TwistedCharacterVariety {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I 1 S] [ConnectedSpace S] (v₀ : PuncturedTangentBundle I S) : Type _ :=
  TwistedCharacter I S v₀

/-- The point of the twisted character variety given by a character `χ` of `π₁(S, x₀)` and a
spin structure `ξ`: the class of the pair `(χ, ξ)`. -/
def TwistedCharacterVariety.mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}
    (χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)))
    (ξ : SpinStructureB I S v₀) : TwistedCharacterVariety I S v₀ :=
  Quotient.mk _ (χ, ξ)

end Skein
