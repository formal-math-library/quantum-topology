/-
Smooth knots and tame knots of the 3-sphere: comparison of the two encodings.
-/
import Canon.Bridge.Proofs.Knot.HomeomorphEquivalenceComparison
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Bridge.Proofs.Knot.Tame
import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Knot.Complement
import Canon.Knot.GordonLuecke.Complement.Proofs
import Canon.Knot.Quandle.Proofs.KnotGroup
import Canon.Knot.SphereMirror
import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Smooth knots and tame knots of the 3-sphere

Smooth knots have tame images, every tame knot is equivalent to a smooth one, and for smooth
knots equivalence of images by orientation-preserving homeomorphisms is smooth ambient isotopy up
to the direction.  With the knot complement theorem, homeomorphic complements give smooth ambient
isotopy up to direction and mirror image.

## Main results

* `StandardForms.KnotEncodings.isTame_carrier`
* `StandardForms.KnotEncodings.exists_orientationPreservingEquivalent_carrier`
* `StandardForms.KnotEncodings.orientationPreservingEquivalent_carrier_iff`
* `StandardForms.KnotEncodings.smoothAmbientIsotopic_of_homeomorph_compl`
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace StandardForms.KnotEncodings

/-- The unit sphere of Euclidean four-space. -/
private abbrev S3 : Set (EuclideanSpace ℝ (Fin 4)) := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The image of a smooth knot of the 3-sphere is a tame knot. -/
theorem isTame_carrier (k : Knot.Link (𝓡 3) S3 1) : Knot.IsTame k.carrier :=
  Knot.isTame_iff_isTameKnot.2 k.isSmoothKnot_carrier.isTameKnot

/-- Ambient isotopic subsets of the 3-sphere are carried onto each other by an
orientation-preserving homeomorphism. -/
theorem orientationPreservingEquivalent_of_ambientIsotopic {A B : Set S3}
    (h : Knot.AmbientIsotopic A B) : Knot.OrientationPreservingEquivalent A B := by
  obtain ⟨φ, hφ, h0, h1⟩ := h
  exact ⟨φ 1, Sphere.isOrientationPreserving_of_isotopy isOpen_univ
    (h := fun p => φ p.2 p.1) (hφ.comp continuous_swap) (fun t => (φ t).injective)
    (fun x => by simp [h0]) (fun _ => rfl), h1⟩

/-- Subsets of the 3-sphere that an orientation-preserving homeomorphism carries onto each other
are ambient isotopic: the homeomorphism is isotopic to the identity. -/
theorem ambientIsotopic_of_orientationPreservingEquivalent {A B : Set S3}
    (h : Knot.OrientationPreservingEquivalent A B) : Knot.AmbientIsotopic A B := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨φ, hφ, h0, h1⟩ := Canon.exists_family_of_isotopicB
    (Knot.isotopicB_refl_of_homeomorphPreserves
      (Knot.homeomorphPreserves_iff_preservesSphereOrientation.2 hg))
  exact ⟨φ, hφ, Homeomorph.ext h0, congrArg (· '' A) (funext h1)⟩

/-- Every tame knot of the 3-sphere is carried onto the image of a smooth knot by an
orientation-preserving homeomorphism. -/
theorem exists_orientationPreservingEquivalent_carrier {K : Set S3} (hK : Knot.IsTame K) :
    ∃ k : Knot.Link (𝓡 3) S3 1, Knot.OrientationPreservingEquivalent K k.carrier := by
  obtain ⟨L, hL⟩ := (Knot.isTame_iff_isTameKnot.1 hK).exists_knot_areAmbientIsotopic
  rw [Knot.Link.sphereImage_eq_carrier_toSphere L.1 (finCongr L.2.symm)] at hL
  exact ⟨_, orientationPreservingEquivalent_of_ambientIsotopic hL.ambientIsotopic⟩

/-- Isotopic knots of the 3-sphere are smoothly ambient isotopic, by isotopy extension. -/
theorem smoothAmbientIsotopic_of_isotopicB {k k' : Knot.Link (𝓡 3) S3 1}
    (h : k.IsotopicB k') : Knot.SmoothAmbientIsotopic (𝓡 3) (k 0) (k' 0) := by
  obtain ⟨ψ, hψ, h0, h1⟩ := h.exists_diffeomorph_family_sphere
  exact ⟨k.isManifold, k.t2Space, ψ, hψ, h0, funext (h1 0)⟩

/-- A knot with one component has as its image the range of that component. -/
theorem range_eq_carrier (k : Knot.Link (𝓡 3) S3 1) : Set.range (k 0) = k.carrier := by
  ext x
  simp [Knot.Link.carrier]

/-- Knots with ambient isotopic images are smoothly ambient isotopic up to the direction. -/
theorem smoothAmbientIsotopic_or_reverse {k k' : Knot.Link (𝓡 3) S3 1}
    (h : Knot.AmbientIsotopic k.carrier k'.carrier) :
    Knot.SmoothAmbientIsotopic (𝓡 3) (k 0) (k' 0) ∨
      Knot.SmoothAmbientIsotopic (𝓡 3) (k 0) (k'.reverse 0) := by
  rcases Knot.Link.isotopicB_or_reverse_of_ambientIsotopic_carrier h with h₁ | h₁
  · exact Or.inl (smoothAmbientIsotopic_of_isotopicB h₁)
  · refine Or.inr (smoothAmbientIsotopic_of_isotopicB ?_)
    have h₂ := h₁.reverse
    rwa [Knot.Link.reverse_reverse] at h₂

/-- The images of two smooth knots of the 3-sphere correspond under an orientation-preserving
homeomorphism exactly when one knot is smoothly ambient isotopic to the other or to its
reverse. -/
theorem orientationPreservingEquivalent_carrier_iff (k k' : Knot.Link (𝓡 3) S3 1) :
    Knot.OrientationPreservingEquivalent k.carrier k'.carrier ↔
      Knot.SmoothAmbientIsotopic (𝓡 3) (k 0) (k' 0) ∨
        Knot.SmoothAmbientIsotopic (𝓡 3) (k 0) (k'.reverse 0) := by
  refine ⟨fun h => smoothAmbientIsotopic_or_reverse
    (ambientIsotopic_of_orientationPreservingEquivalent h), fun h => ?_⟩
  refine orientationPreservingEquivalent_of_ambientIsotopic ?_
  rcases h with h | h
  · have := h.ambientIsotopic_range
    rwa [range_eq_carrier, range_eq_carrier] at this
  · have := h.ambientIsotopic_range
    rw [range_eq_carrier, range_eq_carrier] at this
    rwa [show k'.reverse.carrier = k'.carrier from Knot.Link.carrier_reorient _ _] at this

/-- The image of the mirror image is the reflected image. -/
theorem carrier_sphereMirror (k : Knot.Link (𝓡 3) S3 1) :
    k.sphereMirror.carrier = Canon.sphereFlip '' k.carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [Knot.Link.sphereMirror, Knot.Link.carrier_rotate]
  refine Set.image_congr fun x _ => Subtype.ext ?_
  change Knot.sphereMirrorMap x = _
  rw [Knot.sphereMirrorMap_apply]
  rfl

/-- Smooth knots of the 3-sphere with homeomorphic complements are smoothly ambient isotopic up
to direction and mirror image.

Route: the complement theorem `Knot.coarseEquivalent_of_homeomorph_compl_proved`; the homeomorphism
of the sphere, or its composite with the reflection, is isotopic to the identity by
`Canon.areIsotopic_refl_or_trans_sphereFlip`. -/
theorem smoothAmbientIsotopic_of_homeomorph_compl (k k' : Knot.Link (𝓡 3) S3 1)
    (h : Nonempty (↥k.carrierᶜ ≃ₜ ↥k'.carrierᶜ)) :
    Knot.SmoothAmbientIsotopic (𝓡 3) (k 0) (k' 0) ∨
      Knot.SmoothAmbientIsotopic (𝓡 3) (k 0) (k'.reverse 0) ∨
      Knot.SmoothAmbientIsotopic (𝓡 3) (k 0) (k'.sphereMirror 0) ∨
      Knot.SmoothAmbientIsotopic (𝓡 3) (k 0) (k'.sphereMirror.reverse 0) := by
  obtain ⟨f, hf⟩ := Knot.coarseEquivalent_of_homeomorph_compl_proved _ _ (isTame_carrier k)
    (isTame_carrier k') h
  rcases Canon.areIsotopic_refl_or_trans_sphereFlip f with hi | hi
  · rcases smoothAmbientIsotopic_or_reverse
      (Canon.AreAmbientIsotopic.ambientIsotopic ⟨f, hi, hf⟩) with h₁ | h₁
    · exact Or.inl h₁
    · exact Or.inr (Or.inl h₁)
  · have hm : ⇑(f.trans Canon.sphereFlip) '' k.carrier = k'.sphereMirror.carrier := by
      rw [carrier_sphereMirror, ← hf, ← Set.image_comp]
      rfl
    rcases smoothAmbientIsotopic_or_reverse
      (Canon.AreAmbientIsotopic.ambientIsotopic ⟨_, hi, hm⟩) with h₁ | h₁
    · exact Or.inr (Or.inr (Or.inl h₁))
    · exact Or.inr (Or.inr (Or.inr h₁))

end StandardForms.KnotEncodings

end
