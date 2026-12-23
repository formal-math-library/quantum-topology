import Canon.Lemmas.Knot.SphereMirrorReflected
import Canon.Lemmas.Knot.SphereReflection
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Complement

/-!
# The complement of the mirror image of a knot

* `KashaevVolumeConjecture.isHyperbolic_sphereMirror`: the mirror image of a hyperbolic knot is
  hyperbolic.
-/

open scoped Manifold

namespace KashaevVolumeConjecture

open VolumeConjecture.Expansion

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The complement of the mirror image of a knot is homeomorphic to that of the knot. -/
theorem nonempty_homeomorph_complement_sphereMirror
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Nonempty (↥K.complement ≃ₜ ↥K.sphereMirror.complement) := by
  obtain ⟨φ, -⟩ := exists_complement_diffeomorph (L := K) (L' := K.sphereMirror)
    Braid.reflectDiffeomorph
    (by rw [Knot.Link.sphereMirror_eq_reflected, Knot.Link.carrier_mapDiffeo])
  exact ⟨φ.toHomeomorph⟩

/-- The mirror image of a hyperbolic knot is hyperbolic. -/
theorem isHyperbolic_sphereMirror (hK : K.IsHyperbolic) : K.sphereMirror.IsHyperbolic :=
  isHyperbolic_of_homeomorph (nonempty_homeomorph_complement_sphereMirror K).some hK

end KashaevVolumeConjecture
