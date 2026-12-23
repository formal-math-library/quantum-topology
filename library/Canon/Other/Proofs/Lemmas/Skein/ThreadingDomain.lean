import Canon.Other.Proofs.Lemmas.Skein.Generation
import Canon.Other.Proofs.Skein.ChebyshevFrobenius

/-!
# Central values of Chebyshev–Frobenius homomorphisms

The simple closed curves generate the skein algebra, so the image of a Chebyshev–Frobenius
homomorphism is central as soon as the threaded simple curves are.

## Main results

* `Canon.IsChebyshevThreading.mem_center`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F}

/-- A Chebyshev–Frobenius homomorphism has central values when the threaded simple curves are
central. -/
theorem IsChebyshevThreading.mem_center [T2Space F] (hE : Module.finrank ℝ E = 2) {R : Type*}
    [CommRing R] {ε ζ : Rˣ} {m : ℕ} {Ch : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ}
    (hCh : IsChebyshevThreading m Ch)
    (hcurve : ∀ γ : SimpleClosedCurve I F,
      aeval (γ.skein o R ζ) (Chebyshev.C R m) ∈ Subalgebra.center R (SkeinAlgebra o R ζ))
    (x : SkeinAlgebra o R ε) : Ch x ∈ Subalgebra.center R (SkeinAlgebra o R ζ) := by
  have hle : Algebra.adjoin R (Set.range fun γ : SimpleClosedCurve I F =>
      SkeinAlgebra.mk o R ε γ.flatLift) ≤ (Subalgebra.center R (SkeinAlgebra o R ζ)).comap Ch :=
    Algebra.adjoin_le <| by
      rintro _ ⟨γ, rfl⟩
      show Ch (γ.skein o R ε) ∈ Subalgebra.center R (SkeinAlgebra o R ζ)
      rw [hCh γ]
      exact hcurve γ
  rw [SkeinAlgebra.adjoin_simpleClosedCurve_eq_top o R ε hE] at hle
  exact hle trivial

end Canon

end
