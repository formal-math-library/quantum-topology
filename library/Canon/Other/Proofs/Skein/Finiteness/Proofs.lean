import Canon.Other.Proofs.Lemmas.Skein.Finiteness.GraphSpanning
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Manifold
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProbes
import Canon.Other.Proofs.Skein.SkeinModule
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Proof: skein modules of closed 3-manifolds are finite

The variable of the field of rational functions is transcendental, so in every connected graph
model the probes tell the states apart; the states span in every model. The counting criterion on
the two graphs of a Morse function then bounds the dimension of the skein module.
-/

noncomputable section

open scoped Manifold ContDiff
open Function

namespace Canon

/-- Evaluation of an integer polynomial at the variable of `ℚ(A)` is injective. -/
lemma injective_aeval_ratFunc_X :
    Injective (@Polynomial.aeval ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra (RatFunc ℚ))
      ((Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) : RatFunc ℚ)) := by
  rw [Subsingleton.elim (Ring.toIntAlgebra (RatFunc ℚ)) (RatFunc.instAlgebraOfPolynomial ℚ ℤ)]
  intro p q h
  have hmap : ∀ p : Polynomial ℤ, Polynomial.aeval (RatFunc.X : RatFunc ℚ) p =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := fun p => by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [ha, hb]
    | monomial n a => simp [← Polynomial.C_mul_X_pow_eq_monomial, RatFunc.algebraMap_X]
  rw [Units.val_mk0, hmap, hmap] at h
  exact Polynomial.map_injective _ Int.cast_injective (RatFunc.algebraMap_injective ℚ h)

/-- Witten's finiteness conjecture for skein modules of closed oriented 3-manifolds.

Route: the published proof quotes the identification of the bracket skein module with the skein
module of `SL₂` (its Proposition 2.10) and its Theorem 4.8, which rests on deformation
quantisation modules of a Lagrangian pair. Departure: neither is used. A Morse function gives two
graph models, everything off the spine of the first being isotopic into the second
(`GraphSplitting.exists_graphModels`); in each, the Temperley–Lieb states span
with colours bounded linearly in the number of crossings with the levels
(`Skein.GraphModel.hasStateSpanning`) and are told apart by probes
(`Skein.GraphModel.hasStateProbes`: loops round rows reduce by
`Skein.Encircling.exists_reduces_of_dvd`, joined states evaluate by
`Skein.GraphModel.mk_eq_pow_smul_empty_of_splitTangles`), as soon as `A` is transcendental
(`injective_aeval_ratFunc_X`). Comparing the numbers of states bounds the dimension
(`SkeinModule.finite_of_hasStates`). -/
theorem skeinModule_finite_proved (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : ManifoldOrientation (𝓡 3) M) :
    Module.Finite (RatFunc ℚ)
      (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) :=
  SkeinModule.finite_of_hasStates
    (fun _ _ _ _ _ _ Γ hc => Γ.hasStateSpanning _ hc)
    (fun _ _ _ _ _ _ Γ hc => Γ.hasStateProbes hc injective_aeval_ratFunc_X)
    M o

end Canon
