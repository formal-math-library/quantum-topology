import Canon.Other.Proofs.Lemmas.Skein.DiagramIsotopy
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Product
import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# The flat lifts of the multicurves as a basis

If every choice of framed lifts of the multicurves in the zero section of a thickened surface
gives a basis of the skein module, the classes of the flat lifts form a basis of the skein algebra
indexed by multicurves.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F]
  [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- The multicurve basis by flat lifts, given one for every choice of framed lifts. -/
theorem exists_flatLift_basis (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (hfree : ∀ c : Multicurve I F → FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      (∀ q, ∃ D : SimpleDiagram I F, (Quot.mk _ D : Multicurve I F) = q ∧
        D.IsFramedLift (fun x => (x, middleHeight)) (c q)) →
      ∃ b : Module.Basis (Multicurve I F) R (SkeinModule (thickeningOrientation o) R A),
        ∀ q, b q = SkeinModule.mk (thickeningOrientation o) R A (c q)) :
    ∃ b : Module.Basis (Multicurve I F) R (SkeinAlgebra o R A),
      ∀ D, b (Multicurve.mk D) = SkeinAlgebra.mk o R A D.flatLift := by
  obtain ⟨b, hb⟩ := hfree (fun q => (Quot.out q).flatLift) fun q =>
    ⟨Quot.out q, Quot.out_eq q, ⟨_, isIntervalBundleWithZeroSection_prod I F⟩, Equiv.refl _,
      fun _ _ => rfl⟩
  refine ⟨b, fun D => (hb _).trans ?_⟩
  exact SkeinAlgebra.mk_eq_of_isIsotopic o R A (SimpleDiagram.IsIsotopic.flatLift
    (SimpleDiagram.isIsotopic_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact (Quot.out_eq _))))

end Canon

end
