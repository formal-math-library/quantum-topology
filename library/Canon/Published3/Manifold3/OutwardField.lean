/-
Vector fields without zeros on 3-manifolds with torus ends, directed out of the ends.
-/
import Canon.Published3.Manifold3.TorusEnds
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Outward vector fields on 3-manifolds with torus ends

The smooth Euler structures of a compact 3-manifold are classes of vector fields without zeros that
are directed outside on the boundary.  On a manifold with torus ends, where the boundary is at
infinity, such a field leads out of every end.

## Main definition

* `Published3.TorusEndedManifold.IsOutwardField M v`: the vector field `v` on `M` has no zeros and
  leads out of the ends.
-/

namespace Published3.TorusEndedManifold

open Filter
open scoped Manifold ContDiff

universe u v

variable {ι : Type v} (M : TorusEndedManifold.{u} ι)

/-- An **outward vector field** on a 3-manifold with torus ends: a smooth vector field without zeros
which from some point on leads out of the ends.  There it crosses the tori `T² × {t}` of each end
transversely, in the direction of growing `t`.

See more: turaev-surgery-formula-torsions-sw p.3
Convention: the relative vector fields of the source, for a manifold whose boundary is at infinity: cut off at a large height `t`, it is a compact manifold with the tori `T² × {t}` as boundary, and the field is directed outside there; the field is smooth. -/
structure IsOutwardField (v : ∀ x : M.carrier, TangentSpace (𝓡 3) x) : Prop where
  /-- The field is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M.carrier)
  /-- It has no zeros. -/
  ne_zero (x : M.carrier) : v x ≠ 0
  /-- Near infinity it leads out of the ends. -/
  eventually_torusEnd : ∀ᶠ t : ℝ in atTop, ∀ i q,
    ∃ w : TangentSpace (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (q, t), 0 < w.2 ∧
      mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (M.torusEnd i) (q, t) w =
        v (M.torusEnd i (q, t))

end Published3.TorusEndedManifold
