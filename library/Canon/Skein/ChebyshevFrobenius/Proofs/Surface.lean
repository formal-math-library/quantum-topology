/-
The Chebyshev-Frobenius map of a thickened surface: proof.
-/
import Canon.Skein.ChebyshevFrobenius.Statements
import Canon.Lemmas.Skein.ChebyshevFrobenius.SurfaceHom

/-!
# The Chebyshev-Frobenius map of a thickened surface: proof

The map threading `T_N` is a homomorphism of algebras, and the simple closed curves of the
interior generate the skein algebra, so it is the homomorphism of Bonahon and Wong.
-/

open scoped Manifold ContDiff
open Polynomial

namespace Skein

-- the manifold structure of `ℝ` is to be found as in the statement, through addition
attribute [local instance high] ContMDiffAdd.toIsManifold

/-- **The Chebyshev-Frobenius map of a thickened surface is the homomorphism of Bonahon and
Wong.**

Route: the map exists (`Skein.KCF.exists_isChebyshevFrobenius`) because threading `T_N` respects
the skein relation at `ε` (`Skein.KCF.threadLink_chebyshev_of_isSkeinTriple`) and the relation of a
trivial component (`Skein.KCF.threadLink_of_isTrivialUnion` with
`Skein.eval_chebyshev_neg_sq_add_inv_sq`).  The two cases of Lê's Section 7 come in the opposite
order.  A crossing of two components is carried to the once-punctured torus
(`Skein.KCF.exists_crossLambda`), where the product of two threaded curves
(`Skein.Punctured.chebyshev_slopeClass_mul`) stands in for his Proposition 6.1 on the
twice-punctured disc; his transparency and his filtrations by arcs are not needed.  A crossing of a
component with itself is reduced to this case by a second Reidemeister move
(`Skein.KCF.threadLink_chebyshev_of_isSkeinTripleAt_self`), with the factor `-ε³` of a twist of the
framing (`Skein.KCF.threadLink_chebyshev_of_isFramingTwist`).

On a thickened surface threading is compatible with stacking
(`Skein.map_mul_of_map_mk_eq_thread`), which gives the homomorphism of algebras
`Skein.KCF.exists_algHom_isChebyshevFrobenius`; uniqueness as a linear map is
`Skein.IsChebyshevFrobenius.eq`.  The value on a loop, `T_N` in the algebra, is Lê's Remark 0.1,
`Skein.IsChebyshevFrobenius.map_curveClass_carrier`.  The source leaves implicit that simple
closed curves generate the skein algebra, which gives the comparison with Bonahon and Wong's
homomorphism: `Skein.KCF.adjoin_interior_curveClass_eq_top`, through
`Skein.KCF.isChebyshevFrobeniusHom_iff_eq`. -/
theorem SkeinAlgebra.chebyshevFrobenius_eq_bonahonWong_proved {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] [T2Space S] (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    (ξ : ℂˣ) (hξ : IsOfFinOrder ξ) :
    ∃ Ch : SkeinModule (thickenedOrientation o) ℂ (ξ ^ orderOf (ξ ^ 4) ^ 2) →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ ξ,
      IsChebyshevFrobenius (orderOf (ξ ^ 4)) Ch.toLinearMap ∧
      (∀ f : SkeinModule (thickenedOrientation o) ℂ (ξ ^ orderOf (ξ ^ 4) ^ 2) →ₗ[ℂ]
          SkeinModule (thickenedOrientation o) ℂ ξ,
        IsChebyshevFrobenius (orderOf (ξ ^ 4)) f → f = Ch.toLinearMap) ∧
      (∀ K : Knot.Link I S 1,
        Ch (curveClass o ℂ (ξ ^ orderOf (ξ ^ 4) ^ 2) K.carrier) =
          aeval (curveClass o ℂ ξ K.carrier) (Chebyshev.C ℂ (orderOf (ξ ^ 4)))) ∧
      IsChebyshevFrobeniusHom o ξ Ch ∧
      ∀ g : SkeinModule (thickenedOrientation o) ℂ (ξ ^ orderOf (ξ ^ 4) ^ 2) →ₐ[ℂ]
          SkeinModule (thickenedOrientation o) ℂ ξ,
        IsChebyshevFrobeniusHom o ξ g → g = Ch := by
  have hprim : IsPrimitiveRoot ((ξ : ℂ) ^ 4) (orderOf (ξ ^ 4)) := by
    rw [← Units.val_pow_eq_pow_val, ← orderOf_units]
    exact IsPrimitiveRoot.orderOf _
  obtain ⟨Ch, hCh⟩ := KCF.exists_algHom_isChebyshevFrobenius hE o ξ (hξ.pow (n := 4)).orderOf_pos
    hprim
  refine ⟨Ch, hCh, fun f hf => hf.eq hCh, fun K => hCh.map_curveClass_carrier K, ?_, fun g hg => ?_⟩
  · exact (KCF.isChebyshevFrobeniusHom_iff_eq hE hξ (g := Ch) hCh).2 rfl
  · exact (KCF.isChebyshevFrobeniusHom_iff_eq hE hξ (g := g) hCh).1 hg

end Skein
