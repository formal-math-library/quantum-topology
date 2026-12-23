import Canon.Other.Proofs.Lemmas.Skein.Diagram.Monomials
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Product
import Canon.Other.Proofs.Skein.IntervalBundle
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The multicurve basis of a skein algebra

If every choice of framed lifts of the multicurves gives a basis of the skein module of a
thickened surface, the flat lifts of simple diagrams span the skein algebra and those of distinct
multicurves are independent.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] (o : ManifoldOrientation I F)
  {R : Type*} [CommRing R] {A : Rˣ}

/-- A basis for each choice of lifts gives spanning and independent flat lifts. -/
theorem span_and_linearIndependent_flatLift
    (hfree : ∀ c : Multicurve I F → FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      (∀ q, ∃ D : SimpleDiagram I F, (Quot.mk _ D : Multicurve I F) = q ∧
        D.IsFramedLift (fun x => (x, ⟨1 / 2, by norm_num, by norm_num⟩)) (c q)) →
      ∃ b : Module.Basis (Multicurve I F) R (SkeinModule (Skein.thickeningOrientation o) R A),
        ∀ q, b q = SkeinModule.mk (Skein.thickeningOrientation o) R A (c q)) :
    Submodule.span R (Set.range fun D : SimpleDiagram I F => mk o R A D.flatLift) = ⊤ ∧
      LinearIndependent R fun q : Multicurve I F => mk o R A (Quot.out q).flatLift := by
  obtain ⟨b, hb⟩ := hfree (fun q => (Quot.out q).flatLift) fun q =>
    ⟨Quot.out q, Quot.out_eq q,
      ⟨_, isIntervalBundleWithZeroSection_prod I F⟩, Equiv.refl _, fun _ _ => rfl⟩
  refine ⟨?_, ?_⟩
  · show Submodule.span R (Set.range fun D : SimpleDiagram I F =>
      SkeinModule.mk (Skein.thickeningOrientation o) R A D.flatLift) = ⊤
    refine eq_top_iff.2 (b.span_eq.symm.le.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨q, rfl⟩
    rw [hb]
    exact Submodule.subset_span ⟨Quot.out q, rfl⟩
  · have := b.linearIndependent
    rw [show (b : Multicurve I F → _) = fun q => SkeinModule.mk _ R A (Quot.out q).flatLift from
      funext hb] at this
    exact this

end Canon.SkeinAlgebra

end
