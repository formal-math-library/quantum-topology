import Canon.Lemmas.Topology.MappingTorus.Basic
import Mathlib.Dynamics.Flow

/-!
# The suspension flow of a mapping torus

The translations of the real coordinate of `X × ℝ` descend to the mapping torus of a homeomorphism
`φ` of `X`: they are a flow that moves every fibre along the circle direction.

## Main definitions

* `Published3.MappingTorus.suspensionFlow φ`: the flow.
-/

namespace Published3.MappingTorus

variable {X : Type*} [TopologicalSpace X]

/-- The **suspension flow** on the mapping torus of a homeomorphism `φ` of `X`: the flow in the
circle direction, which in the time `t` carries the class of `(x, s)` to the class of `(x, s + t)`.

See more: standard textbooks
Convention: `(x, 0)` is glued to `(φ x, 1)`, so the flow carries the point `x` of the fibre at height zero to the point `φ⁻¹ x` of this fibre in the time `1`. -/
def suspensionFlow (φ : X ≃ₜ X) : Flow ℝ (MappingTorusB φ) where
  toFun t := Quotient.map (fun a => (a.1, a.2 + t)) (by
    rintro a _ ⟨n, rfl⟩
    exact ⟨n, Prod.ext rfl (add_right_comm _ _ _)⟩)
  cont' := ((IsOpenMap.id.prodMap (MappingTorusB.isOpenMap_mk φ)).isQuotientMap
    (continuous_id.prodMap (MappingTorusB.continuous_mk φ))
    (Function.surjective_id.prodMap (MappingTorusB.mk_surjective φ))).continuous_iff.2
      ((MappingTorusB.continuous_mk φ).comp
        (by fun_prop : Continuous fun p : ℝ × X × ℝ => (p.2.1, p.2.2 + p.1)))
  map_add' s t := MappingTorusB.ind φ fun a =>
    congrArg (MappingTorusB.mk φ) (Prod.ext rfl (by
      change a.2 + (s + t) = a.2 + t + s
      ring))
  map_zero' := MappingTorusB.ind φ fun a =>
    congrArg (MappingTorusB.mk φ) (Prod.ext rfl (add_zero a.2))

end Published3.MappingTorus
