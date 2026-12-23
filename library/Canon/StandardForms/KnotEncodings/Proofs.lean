/-
Tame knots as subsets of the 3-sphere and smooth parametrised knots: proof.
-/
import Canon.StandardForms.KnotEncodings.Statements
import Canon.StandardForms.KnotEncodings.Proofs.Encodings

/-!
# Proof that the two encodings of knots agree
-/

open scoped Manifold
open Metric

namespace StandardForms.KnotEncodings

/-- Smooth knots have tame images, every tame knot is equivalent to a smooth one, equivalence of
images is smooth ambient isotopy up to reversal, and homeomorphic complements give smooth ambient
isotopy up to reversal and mirror image.

Route: tameness of images is the tubular neighbourhood theorem, `Canon.IsSmoothKnot.isTameKnot`
with `Knot.isTame_iff_isTameKnot`.  A tame knot becomes smooth by straightening its tube
(Moise's theorem), `Canon.IsTameKnot.exists_knot_areAmbientIsotopic`.  That in the sphere oriented
equivalence is isotopy is `Knot.isotopicB_refl_of_homeomorphPreserves`; topologically isotopic
images give smoothly isotopic knots up to reversal by
`Knot.Link.isotopicB_or_reverse_of_ambientIsotopic_carrier`, made ambient by
`Knot.Link.IsotopicB.exists_diffeomorph_family_sphere`.  The knot complement theorem of Gordon and
Luecke is `Knot.coarseEquivalent_of_homeomorph_compl_proved`; an orientation-reversing
homeomorphism is composed with the reflection by `Canon.areIsotopic_refl_or_trans_sphereFlip`.
Departures: the source only asserts that oriented equivalence is isotopy; here it is proved, and
the isotopy is made smooth. -/
theorem two_encodings_of_knots_agree_proved :
    (∀ k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsTame k.carrier) ∧
    (∀ K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.IsTame K →
      ∃ k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        Knot.OrientationPreservingEquivalent K k.carrier) ∧
    (∀ k₁ k₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.OrientationPreservingEquivalent k₁.carrier k₂.carrier ↔
        Knot.SmoothAmbientIsotopic (𝓡 3) (k₁ 0) (k₂ 0) ∨
          Knot.SmoothAmbientIsotopic (𝓡 3) (k₁ 0) (k₂.reverse 0)) ∧
    (∀ k₁ k₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Nonempty (k₁.complement ≃ₜ k₂.complement) →
        Knot.SmoothAmbientIsotopic (𝓡 3) (k₁ 0) (k₂ 0) ∨
          Knot.SmoothAmbientIsotopic (𝓡 3) (k₁ 0) (k₂.reverse 0) ∨
          Knot.SmoothAmbientIsotopic (𝓡 3) (k₁ 0) (k₂.sphereMirror 0) ∨
          Knot.SmoothAmbientIsotopic (𝓡 3) (k₁ 0) (k₂.sphereMirror.reverse 0)) :=
  ⟨isTame_carrier, fun _ hK => exists_orientationPreservingEquivalent_carrier hK,
    orientationPreservingEquivalent_carrier_iff,
    fun k₁ k₂ h => smoothAmbientIsotopic_of_homeomorph_compl k₁ k₂ h⟩

end StandardForms.KnotEncodings
