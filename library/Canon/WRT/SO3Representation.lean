/-
The SO(3) quantum representation of a mapping class group at a root of unity of order r or 2r.
-/
import Canon.WRT.BHMVSpace
import Canon.Skein.CurveClass
import Canon.Surface.Curve
import Canon.Surface.MappingClassGroup
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The `SO(3)` representation where `A²` is a primitive `r`-th root of unity

Let `r ≥ 3` be odd and `A²` a primitive `r`-th root of unity, so that `A` has order `r` or `2r`.
The theory `V_r` of Blanchet, Habegger, Masbaum and Vogel at `A` has the colours `0, 2, …, r - 3`,
and it gives a projective representation of the mapping class group of every closed oriented
surface.

A mapping class acts by the operator `V_f` of the mapping cylinder of its representatives `f`, which
carries the operator of a coloured curve `γ` to that of `f(γ)`.  Up to a scalar it is the only
automorphism of the space with this property, and so the property is taken as the definition.  The
colours are even: where `A` has order `r`, the operators of curves with odd colours change their
signs with the spin structure that the surface has in the 3-sphere.

That this is the representation by mapping cylinders is proved: for prime `r ≥ 5`, at both orders of
`A` and for every surface, by
`RefinedNotions.SO3Theory.exists_linearEquiv_isSO3Representation_iff`, and at order `2r` for every odd
`r ≥ 3` by `RefinedNotions.SO3Representation.isSO3Representation_iff_isBHMVRepresentation`.

## Main definitions

* `WRT.CarriesColouredCurves s A f T`: the automorphism `T` carries the operators of coloured curves
  to those of their images under `f`.
* `WRT.IsSO3Representation s r A ρ`: the homomorphism `ρ` is the quantum representation of `V_r` at
  `A` on `WRT.BHMVSpace s ℂ A`.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace WRT

open Skein

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The automorphism `T` of the space of the Heegaard splitting `s` **carries coloured curves as `f`
does**: for every simple closed curve `γ` of the surface and every even colour `n`, the composite
`T ∘ op_n(γ) ∘ T⁻¹` is `op_n(f(γ))`.  Here `op_n(γ)`, the operator of `γ` with the colour `n`, is
the Chebyshev polynomial `S_n` of the operator of `γ`. -/
def CarriesColouredCurves (s : HeegaardSplitting oF g) (A : ℂˣ) (f : F ≃ₜ F)
    (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) : Prop :=
  ∀ γ : Set F, Surface.IsSimpleClosedCurve γ → ∀ n : ℕ, Even n →
    T.conj (aeval (skeinOperator s ℂ A (curveClass oF ℂ A γ)) (Chebyshev.S ℂ n)) =
      aeval (skeinOperator s ℂ A (curveClass oF ℂ A (f '' γ))) (Chebyshev.S ℂ n)

/-- Let `r ≥ 3` be odd and `A²` a primitive `r`-th root of unity.  The homomorphism `ρ` from the
mapping class group of `F` to the linear automorphisms of the space of the Heegaard splitting `s`
modulo their centre, the nonzero scalars, is the **`SO(3)` quantum representation** of index `r` at
`A`: for every orientation-preserving diffeomorphism `f` of `F`, the automorphisms with the class
`ρ [f]` are those that carry coloured curves as `f` does.

For prime `r ≥ 5` the space of `s` is the space `V_r` that the construction of Blanchet, Habegger,
Masbaum and Vogel gives the surface at this `A`, and `ρ` is the quantum representation exactly if it
sends the class of every `f` to the class of the operator of its mapping cylinder
(`RefinedNotions.SO3Theory.exists_linearEquiv_isSO3Representation_iff`).

See more: larsen-wang-density-so-3 p.3 ; larsen-wang-density-so-3 p.4 ; freedman-walker-wang p.10
Convention: V_r(F) at A is the skein form `BHMVSpace`; ρ[f], the class of the operator of the mapping cylinder, is given by the law V_f Op(γ) V_f⁻¹ = Op(f(γ)) for curves with the even colours of V_r, which determines V_f up to a scalar. -/
def IsSO3Representation (s : HeegaardSplitting oF g) (r : ℕ) (A : ℂˣ)
    (ρ : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)) : Prop :=
  Odd r ∧ 3 ≤ r ∧ IsPrimitiveRoot (A ^ 2) r ∧
    ∀ (f : Surface.diffeoGroup oF (∅ : Set F)) (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
      QuotientGroup.mk T = ρ (QuotientGroup.mk f) ↔ CarriesColouredCurves s A f T

end WRT
