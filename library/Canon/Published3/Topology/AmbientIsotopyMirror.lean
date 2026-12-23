/-
The mirror image of an ambient isotopy of Euclidean 3-space.
-/
import Canon.Knot.Standard
import Canon.Published2.AmbientIsotopy.Basic

/-!
# The mirror image of an ambient isotopy

The reflection of `ℝ³` in a plane turns a motion of the whole space into another one.  A link that
is carried along by the first motion has a mirror image that is carried along by the second, and so
the mirror images of isotopic links are isotopic.

## Main definition

* `Published2.AmbientIsotopy.mirror φ`: the mirror image of the ambient isotopy `φ`.
-/

open scoped Manifold ContDiff

namespace Published2

namespace AmbientIsotopy

/-- The *mirror image* of an ambient isotopy `φ` of `ℝ³`: the conjugate of `φ` by the reflection
`σ(x, y, z) = (x, y, -z)` in the plane `z = 0`.  At the time `t` it is the diffeomorphism
`σ ∘ φ_t ∘ σ`, where `φ_t` is the diffeomorphism of `φ` at this time.  If `φ` carries a link to
another one, then its mirror image carries the mirror image of the first to that of the second.

See more: standard textbooks
Convention: the mirror is the plane `z = 0`, as for the mirror image of a link. -/
noncomputable def mirror
    (φ : AmbientIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    AmbientIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  track := (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr Knot.mirrorMap.toDiffeomorph).trans
    φ.track).trans ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr Knot.mirrorMap.toDiffeomorph)
  fst_track p := φ.fst_track (p.1, Knot.mirrorMap p.2)
  track_zero x := by
    change ((φ.track (0, Knot.mirrorMap x)).1, Knot.mirrorMap (φ.track (0, Knot.mirrorMap x)).2) = _
    rw [φ.track_zero]
    refine Prod.ext rfl (PiLp.ext fun i => ?_)
    change Knot.mirrorMap (Knot.mirrorMap x) i = x i
    fin_cases i <;> simp [Knot.mirrorMap_apply]

end AmbientIsotopy

end Published2
