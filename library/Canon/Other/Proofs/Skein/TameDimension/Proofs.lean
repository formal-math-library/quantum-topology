import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.Assembly
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.DimensionBounds
import Canon.Other.Proofs.Skein.Finiteness.Proofs
import Canon.Other.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.Skein.Tame
import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.CharacterVariety.Representation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.SetTheory.Cardinal.ENat

/-!
# Tame skein modules and character schemes: proof
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

open CharacterVariety Skein

-- the instance by which the statement finds the additive monoid of the character ring
attribute [local instance high] AddSubgroupClass.toAddSubmonoidClass

/-- The dimension bounds of Detcherry, Kalfagianni and Sikora for tame skein modules.

Route: as in the source, the upper bounds and the bound on the kernel of `A + 1` come from
specialising at `-1` and the lower bound from independent functionals with the characters as
classical shadows at a primitive root of order `2 N`
(`Skein.dimension_bounds_of_shadowSupport`, `Skein.exists_root_characterVariety_subset_shadowSupport`),
the finite dimension over `ℚ(A)` being `skeinModule_finite_proved`. Irreducible characters are
taken through the matrix fibres at a Heegaard surface, central ones through the bracket with
cores coloured by the `SO(3)` Kirby colour. Departure: for non-central abelian characters the
source quotes the invariants of closed manifolds of Costantino, Geer and Patureau-Mirand as
adapted by Detcherry; here renormalised values of the unrolled quantum group give a functional
beside a link in space, which passes to the manifold by filling the cores in one at a time,
their meridians not going to `±1`. -/
theorem tame_skeinModule_dimension_bounds_proved (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : ManifoldOrientation (𝓡 3) M) (x₀ : M)
    (h : IsTame (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) :
    (Cardinal.toENat (Cardinal.mk (characterVariety (FundamentalGroup M x₀))) ≤
        Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) ∧
      Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) ≤
        Cardinal.toENat (Module.rank ℂ (characterRing (FundamentalGroup M x₀)))) ∧
    Cardinal.toENat (Module.rank ℚ (RestrictScalars ℚ ℚ[T;T⁻¹]
        (Submodule.torsionBy ℚ[T;T⁻¹] (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)
          (LaurentPolynomial.T 1 + 1)))) ≤
      Cardinal.toENat (Module.rank ℂ (nilradical (characterRing (FundamentalGroup M x₀)))) ∧
    (IsReduced (characterRing (FundamentalGroup M x₀)) →
      Cardinal.toENat (Module.rank (RatFunc ℚ)
          (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))) =
        Cardinal.toENat (Cardinal.mk (characterVariety (FundamentalGroup M x₀))) ∧
      plusOneTorsion (SkeinModule o ℚ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) = ⊥) := by
  have : Module.Finite (RatFunc ℚ)
      (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) :=
    skeinModule_finite_proved M o
  exact dimension_bounds_of_shadowSupport
    (fun _ hN h3 => exists_root_characterVariety_subset_shadowSupport hN h3) h

end Canon
