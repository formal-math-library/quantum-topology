import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Assembly
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Skein algebras of surfaces are free modules

The flat lifts of the diagrams, one for each multicurve, are a basis of the skein algebra of a
surface, over every ring and at every parameter.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F] [ChartedSpace H F]
  [IsManifold I ∞ F] (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein algebra of a surface is a free module. -/
theorem free (hE : finrank ℝ E = 2) : Module.Free R (SkeinAlgebra o R A) := by
  have hps := isIntervalBundleWithZeroSection_prod I F
  obtain ⟨b, -⟩ := IsIntervalBundleWithZeroSection.exists_basis
    (o := Skein.thickeningOrientation o) (R := R) (A := A) hE hps
    (c := fun q => (Quot.out q).flatLift) fun q =>
      ⟨Quot.out q, Quot.out_eq q, ⟨_, hps⟩, Equiv.refl _, fun _ _ => rfl⟩
  exact Module.Free.of_basis b

end Canon.SkeinAlgebra
