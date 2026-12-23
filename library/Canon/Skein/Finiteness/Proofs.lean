/-
The proof of the finiteness of skein modules of closed 3-manifolds over `ℚ(A)`.
-/
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Bridge.Proofs.Skein.Transfer
import Canon.Other.Proofs.Skein.Finiteness.Proofs
import Canon.Skein.Finiteness.Statements

/-!
# Proof of the finiteness of skein modules

## Main results

* `Skein.finiteDimensional_skeinModule_ratFunc_proved`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Skein

/-- Witten's finiteness conjecture, the theorem of Gunningham, Jordan and Safronov: the skein module
of a closed oriented 3-manifold over `ℚ(A)` is finite-dimensional.

Route: transfer to a manifold in `Type` charted on space by
`Skein.OtherBridge.exists_euclidean_model`; there the module of embedded annuli is that of links
with vector fields (`Skein.OtherBridge.skeinModuleEquiv`), which is finite by
`Canon.skeinModule_finite_proved`. Departure: that proof does not pass through skein modules of
`SL₂` (Proposition 2.10 and Theorem 4.8 of the source) or deformation quantisation (its Theorems
2.32 and 3.6 and Corollary 4.2). A Morse function gives two graphs that split the manifold
(`Canon.GraphSplitting.exists_graphModels`); on each of them states span the skein module
(`Canon.Skein.GraphModel.hasStateSpanning`) and are told apart by probes
(`Canon.Skein.GraphModel.hasStateProbes`), as `A` is transcendental
(`Canon.injective_aeval_ratFunc_X`); the numbers of states bound the dimension
(`Canon.SkeinModule.finite_of_hasStates`). -/
theorem finiteDimensional_skeinModule_ratFunc_proved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 3)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    (o : Manifold.Orientation I M) :
    FiniteDimensional (RatFunc ℚ)
      (SkeinModule o (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_eq_succ (n := 2) hE
  obtain ⟨N, _, _, _, _, _, o', Φ, hΦ⟩ := OtherBridge.exists_euclidean_model (I := I) hE o
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  let e := OtherBridge.skeinModuleEquiv o' (by simp) (RatFunc ℚ)
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  have := Canon.skeinModule_finite_proved N o'.toOther
  exact Module.Finite.equiv ((SkeinModule.mapEquiv Φ hΦ).trans e.symm).symm

end Skein
