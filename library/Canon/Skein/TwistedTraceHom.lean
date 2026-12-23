/-
The twisted trace homomorphism of a twisted character on the skein algebra at `A = 1`.
-/
import Canon.Skein.BarrettHom
import Canon.Skein.TraceHom
import Canon.Skein.TwistedCharacter

/-!
# The twisted trace homomorphism of a twisted character

A twisted character `r` of an oriented surface `S` is the class of a pair `(r̂, σ)`, where `r̂`
is a representation of the fundamental group of `S` in `SL₂(ℂ)`, taken through its character,
and `σ` is a spin structure.  Its twisted trace homomorphism is the composite `Tr_r̂ ∘ B_σ` of
the Barrett homomorphism of `σ`, from the Kauffman bracket skein algebra of `S` at `A = 1` to
the one at `A = -1`, with the trace homomorphism of `r̂`, from the skein algebra at `A = -1` to
`ℂ`.

## Main definitions

* `Skein.IsTwistedTraceHom o r T`: the homomorphism of algebras `T` from the skein algebra at
  `A = 1` to `ℂ` is the twisted trace homomorphism of the twisted character `r`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Manifold Manifold.PuncturedTangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The homomorphism of algebras `T`, from the Kauffman bracket skein algebra of the connected
oriented surface `S` over `ℂ` with parameter `A = 1` to `ℂ`, is the *twisted trace homomorphism*
`Tr_r` of the twisted character `r` of `S`.  This means that `r` is the class of a pair
`(r̂, σ)`, of the character of a representation `r̂` of the fundamental group of `S` in `SL₂(ℂ)`
and a spin structure `σ` of `S`, for which `T` is the composite `Tr_r̂ ∘ B_σ`: first a Barrett
homomorphism `B_σ` of the spin structure, from the skein algebra at `A = 1` to the skein algebra
at `A = -1`, then the trace homomorphism `Tr_r̂` of the representation, from the skein algebra
at `A = -1` to `ℂ`.

The twisted characters are the classes of such pairs under the action of the homomorphisms from
the fundamental group to `{1, -1}`, and two representations with the same character give the
same pair.

On a surface without boundary, as in the source, a twisted character has at most one twisted
trace homomorphism, whichever pair represents it and whichever Barrett homomorphism is taken:
the composite sends the class of a simple closed curve `K` to `(-1) ^ σ(K) Tr r̂(K)`, which
depends on the twisted character alone, and these classes generate the skein algebra.  A surface
with boundary is allowed, with the same condition.

See more: bonahon-wong-representations-I p.11
See more: bonahon-wong-representations-I p.12
See more: bonahon-wong-representations-I p.11
See more: bonahon-wong-representations-I p.12
Convention: a relation between `r` and `T`, the Barrett homomorphism being given by a relation too; the fundamental group is based at the foot point of `v₀`, the vector at which spin structures are based; the surface is connected and Hausdorff. -/
def IsTwistedTraceHom [T2Space S] [ConnectedSpace S] (o : Manifold.Orientation I S)
    {v₀ : PuncturedTangentBundle I S} (r : TwistedCharacter I S v₀)
    (T : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ] ℂ) : Prop :=
  ∃ (ρ : FundamentalGroup S (proj v₀) →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (ξ : Surface.SpinStructureB I S v₀)
    (B : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ]
      SkeinModule (thickenedOrientation o) ℂ (-1)),
    r = TwistedCharacter.mk ⟨CharacterVariety.character ρ, Set.mem_range_self ρ⟩ ξ ∧
      IsBarrettHom o ξ B ∧
      T = (SkeinAlgebra.traceHom Fact.out o (proj v₀) ρ).comp B

end Skein
