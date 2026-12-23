import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ComponentMoves
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Product
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TrivialCircle
import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# The class of a flat loop that bounds a disc

In the skein algebra of an oriented surface the flat lift of a simple closed curve that bounds a
disc is a unit multiple of `-(A² + A⁻²)`.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- A flat loop that bounds a disc is a unit multiple of `-(A² + A⁻²)`. -/
theorem SimpleClosedCurve.exists_mk_flatLift_of_boundsDisc (hE : finrank ℝ E = 2)
    (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ) {γ : SimpleClosedCurve I F}
    (hγ : γ.BoundsDisc) :
    ∃ u : Rˣ, SkeinAlgebra.mk o R A γ.flatLift =
      ((u : R) * -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • (1 : SkeinAlgebra o R A) := by
  obtain ⟨n, hn⟩ := mk_boundsDisc_isFramingMultiple (o := thickeningOrientation o) (A := A)
    (L := γ.flatLift) (i := (⟨0, Nat.one_pos⟩ : Fin γ.flatLift.numComponents))
    (isIntervalBundleWithZeroSection_prod I F) hE (by simp [hE])
    (fun j hj => absurd (Fin.ext (by
      have : (j : ℕ) < 1 := j.2
      simp only
      omega)) hj) γ hγ fun _ => rfl
  refine ⟨(-(A ^ 3)) ^ n, ?_⟩
  have he : (γ.flatLift.omitComponent ⟨0, Nat.one_pos⟩).IsIsotopic (FramedLink.emptyLink _ _) := by
    have hcard : (γ.flatLift.omitComponent ⟨0, Nat.one_pos⟩).numComponents = 0 :=
      show Fintype.card {j : Fin γ.flatLift.numComponents // j ≠ ⟨0, Nat.one_pos⟩} = 0 from
        Fintype.card_eq_zero_iff.2 ⟨fun j => j.2 (Fin.ext (by
          have : ((j.1 : Fin γ.flatLift.numComponents) : ℕ) < 1 := j.1.2
          simp only
          omega))⟩
    exact FramedLink.isIsotopic_of_band_eq (finCongr hcard) fun j => (Fin.cast hcard j).elim0
  refine hn.trans ?_
  rw [SkeinModule.mk_eq_mk_of_isIsotopic he, smul_smul]
  rfl

end Canon

end
