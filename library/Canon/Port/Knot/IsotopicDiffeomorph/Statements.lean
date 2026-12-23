/-
Ambient isotopic smooth knots of the 3-sphere: statement of the diffeomorphism between them.
-/
import Canon.Knot.Ambient
import Canon.Knot.Framing
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Isotopic smooth knots differ by a diffeomorphism

A topological ambient isotopy between two smooth knots of the 3-sphere can be traded for a smooth
map of the sphere that preserves its orientation.
-/

open scoped Manifold ContDiff
open Metric

namespace Canon.Port

/-- Let `K` and `L` be smooth knots in the 3-sphere with its standard orientation, each with a
tubular neighbourhood parametrised by `S¹ × ℂ` that preserves orientation and is zero-framed,
that is, whose longitude `t ↦ T (t, 1)` is null-homologous in the complement of the knot (has
linking number zero with it).  If the images of `K` and `L` are ambient isotopic through
homeomorphisms, then an orientation-preserving diffeomorphism `D` of the sphere maps the image
of `K` onto the image of `L`.

Catalogue: qt-thm-w-port-isseifertframedtube-exists-diffeomorph-of-areambientisotopic -/
theorem exists_diffeomorph_of_ambientIsotopic
    (K L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ∃ T : Knot.Tube K,
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ T.IsZeroFramed)
    (hL : ∃ T : Knot.Tube L,
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ T.IsZeroFramed)
    (h : Knot.AmbientIsotopic K.carrier L.carrier) :
    ∃ D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) D ∧
        D '' K.carrier = L.carrier :=
  sorry

end Canon.Port
