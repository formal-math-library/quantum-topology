/-
Tame knots as subsets of the 3-sphere and smooth parametrised knots: the two encodings agree.
-/
import Canon.Knot.Complement
import Canon.Knot.OrientationPreservingEquivalence
import Canon.Knot.SmoothAmbient
import Canon.Knot.SphereMirror
import Canon.Knot.Tame

/-!
# Two encodings of knots agree

A knot of the 3-sphere is given either as a subset that has a tube, up to orientation-preserving
homeomorphisms of the sphere, or as a smooth parametrised curve, up to smooth ambient isotopy.
Taking images passes from the second encoding to the first, and forgets exactly the direction in
which the knot is run through.
-/

open scoped Manifold
open Metric

namespace StandardForms.KnotEncodings

/-- **The two encodings of knots agree.**  In the 3-sphere:

* the image of a smooth knot is a tame knot, a subset that is the core of an embedded solid torus
  that is a neighbourhood of it;
* every tame knot is carried onto the image of some smooth knot by an orientation-preserving
  homeomorphism of the sphere;
* the images of two smooth knots correspond under such a homeomorphism exactly when the first
  knot is smoothly ambient isotopic to the second or to the reverse of the second;
* two smooth knots with homeomorphic complements are smoothly ambient isotopic up to reversal and
  mirror image: the first is so related to one of the second, its reverse, its mirror image and
  the reverse of its mirror image.

Catalogue: qt-thm-w-std-two-encodings-of-knots-agree
Convention: a smooth knot is a parametrised knot and smooth ambient isotopy respects the parameter; as a change of parameter of degree one is itself realised by an ambient isotopy, this is ambient isotopy of oriented knots. -/
theorem two_encodings_of_knots_agree :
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
  sorry

end StandardForms.KnotEncodings
