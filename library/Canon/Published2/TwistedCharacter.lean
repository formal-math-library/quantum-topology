/-
Twisted characters of a surface: the relation of pairs, the class of a pair and the traces.
-/
import Canon.Skein.TwistedCharacterVariety

/-!
# Twisted characters

The twisted character variety of a surface `S` is the quotient of the pairs `(χ, σ)`, of an
`SL₂(ℂ)`-character `χ` of `π₁(S)` and a spin structure `σ` of `S`, by the action of `H¹(S; ℤ/2)`.
The number `(-1) ^ σ(K) χ(K)` of a closed curve `K` depends only on the class of the pair. It is the
value on the curve of the trace homomorphism of the skein algebra at `A = 1`, and the trace of the
twisted character on the curve is its opposite.

## Main definitions

* `Published2.TwistedCharacter.AreTwistRelated`: two pairs have the same class.
* `Published2.TwistedCharacter.ofPair`: the class of a pair.
* `Published2.TwistedCharacter.traceMap`: the value `(-1) ^ σ(K) χ(K)`.
* `Published2.TwistedCharacter.curveTrace`: the trace of a twisted character.
-/

open scoped Manifold ContDiff
open CharacterVariety Manifold Manifold.PuncturedTangentBundle

noncomputable section

namespace Published2.TwistedCharacter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}

/-- Two pairs `(χ, σ)` and `(χ', σ')`, each of an `SL₂(ℂ)`-character of `π₁(S)` and a spin structure
of the connected surface `S`, are **related by a twist** if a class `α` of `H¹(S; ℤ/2)` carries the
first to the second: `χ'(γ) = (-1) ^ α(γ) χ(γ)`, and `σ'` differs from `σ` by `α`.

See more: bonahon-wong-representations-I p.12
Convention: `α` is a homomorphism from `π₁(S)` to `{1, -1}`; a spin structure is given by its signs on the loops `g` of non-zero tangent vectors, and `α` multiplies them by its sign on the loop of the feet. -/
def AreTwistRelated
    (p q : characterSet (FundamentalGroup S (proj v₀)) × Surface.SpinStructureB I S v₀) : Prop :=
  ∃ α : FundamentalGroup S (proj v₀) →* ℤˣ,
    (∀ γ, traceFunction γ q.1 = ((α γ : ℤ) : ℂ) * traceFunction γ p.1) ∧
      ∀ g, q.2.toMonoidHom g = p.2.toMonoidHom g * α (FundamentalGroup.map proj v₀ g)

/-- The **twisted character of a pair**: the image of an `SL₂(ℂ)`-character `χ` of `π₁(S)` and a
spin structure `σ` of `S` in the twisted character variety, the quotient by the action of
`H¹(S; ℤ/2)`.

See more: bonahon-wong-representations-I p.12 -/
def ofPair (χ : characterSet (FundamentalGroup S (proj v₀))) (σ : Surface.SpinStructureB I S v₀) :
    Skein.TwistedCharacterVariety I S v₀ :=
  Skein.TwistedCharacterVariety.mk χ σ

/-- The **trace of a twisted character** `r` on a closed curve `K`: the number `Tr r(K)` whose
opposite is the value of the trace map `Tr_r` of the skein algebra on the class of `K`. For the
class `r` of a pair `(χ, σ)` it is `-(-1) ^ σ(K) χ(K)`.

See more: bonahon-wong-representations-I p.13
Convention: the curve is given by the homotopy class `g` of the loop of its velocity vectors. -/
def curveTrace (r : Skein.TwistedCharacterVariety I S v₀)
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) : ℂ :=
  Skein.TwistedCharacter.trace r g

/-- The value of the **trace map** `Tr_r` of a twisted character `r`, from the skein algebra at
`A = 1` to `ℂ`, on the class of a knot `K`. For the class `r` of a pair `(χ, σ)` it is
`(-1) ^ σ(K) χ(K)`, which does not depend on the pair.

See more: bonahon-wong-representations-I p.11
Convention: the knot is a closed curve of the surface with vertical framing, given by the homotopy class `g` of the loop of its velocity vectors. -/
def traceMap (r : Skein.TwistedCharacterVariety I S v₀)
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) : ℂ :=
  -curveTrace r g

end Published2.TwistedCharacter
