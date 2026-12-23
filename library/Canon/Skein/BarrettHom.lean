/-
The Barrett homomorphism between the skein algebras of a surface at `A = 1` and `A = -1`.
-/
import Canon.Surface.SpinStructure
import Canon.Skein.CurveClass

/-!
# The Barrett homomorphism of a spin structure

For a spin structure `σ` on an oriented surface `S`, Barrett's homomorphism is a homomorphism of
algebras from the Kauffman bracket skein algebra of `S` at `A = 1` to the one at `A = -1`.  It
sends the class of a framed link `K` to plus or minus the class of the same link, the sign being
`(-1) ^ (k + σ(K))` for `k` the number of components of `K` and `σ(K)` the monodromy of the
framing of `K` with respect to `σ`.

## Main definitions

* `Skein.IsBarrettHom o ξ B`: the homomorphism of algebras `B` from the skein algebra at `A = 1`
  to the skein algebra at `A = -1` is the Barrett homomorphism of the spin structure `ξ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Manifold Manifold.PuncturedTangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The homomorphism of algebras `B`, from the Kauffman bracket skein algebra of the connected
oriented surface `S` with parameter `A = 1` to the one with parameter `A = -1`, is the *Barrett
homomorphism* of the spin structure `ξ` of `S`: for every system of `k` pairwise disjoint
simple closed curves `γ₁, …, γₖ` of `S`, it sends the class of the system at `A = 1` to
`(-1) ^ k ξ(γ₁) ⋯ ξ(γₖ)` times the class of the system at `A = -1`.  Here the class of the
system is the class of the framed link `K` with `k` components that stands over the curves with
vertical framing, and `ξ(γᵢ) = ±1` is the value of the spin structure on the tangent lift of `γᵢ`,
the loop of its velocity vectors.

This is Barrett's rule `[K] ↦ (-1) ^ (k + σ(K)) [K]`; such links generate both algebras, so it
fixes `B`.  The circle of a coordinate disc has `ξ = -1`, so its class is sent to itself.
The coefficients are any commutative ring `R`; the source takes the complex numbers.

See more: bonahon-wong-representations-I p.11
See more: bonahon-wong-representations-I p.12
See more: bonahon-wong-representations-I p.11
Convention: `S` is connected, as where the source uses `π₁(S)`, p.15, and for `SpinStructureB`; on several components read the rule on each. The sign `(-1) ^ (k + σ(K))`, `(-1) ^ σ(K)` the product of `ξ` on tangent lifts, is imposed on vertical links over `k` disjoint simple curves; they generate, so fix `B`. -/
def IsBarrettHom [T2Space S] [ConnectedSpace S] (o : Manifold.Orientation I S)
    {R : Type*} [CommRing R]
    {v₀ : PuncturedTangentBundle I S} (ξ : Surface.SpinStructureB I S v₀)
    (B : SkeinModule (thickenedOrientation o) R 1 →ₐ[R]
      SkeinModule (thickenedOrientation o) R (-1)) : Prop :=
  ∀ (k : ℕ) (γ : Fin k → C(Circle, S)), (∀ i, Function.Injective (γ i)) →
    (Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) →
    ∀ (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ i (Circle.exp t)))
      (hreg : ∀ i (t : ℝ), mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ i (Circle.exp t)) t ≠ 0),
      (∀ i z, I.IsInteriorPoint (γ i z)) →
      ∀ h : Fin k → FundamentalGroup (PuncturedTangentBundle I S) v₀,
        (∀ i, FundamentalGroup.RepresentsLoop (h i) (tangentLift (γ i) (hγ i) (hreg i))) →
          B (curveClass o R 1 (⋃ i, Set.range (γ i))) =
            ((-1) ^ k * ∏ i, (((ξ.toMonoidHom (h i) : ℤˣ) : ℤ) : R)) •
              curveClass o R (-1) (⋃ i, Set.range (γ i))

end Skein
