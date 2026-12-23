/-
Maps out of the cone on a simplicial set, and the functoriality of the cone.
-/
import Canon.Published3.SimplicialSet.Cone

/-!
# Maps between cones

The cone on a simplicial set `L` is the cylinder `L × Δ[1]` with its end `L × {1}` collapsed to a
point, so a map out of the cone is a map out of the cylinder that is constant on this end.

## Main definitions

* `Published3.simplicialCone.desc h x hx`: the map out of the cone given by such a map `h`.
* `Published3.simplicialCone.map f`: the map of cones induced by a map `f` of simplicial sets.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial SSet

namespace Published3.simplicialCone

variable {L M X : SSet.{u}}

/-- The map out of the cone on `L` given by a map `h` out of the cylinder `L × Δ[1]` that is
constant, with value the vertex `x`, on the end `L × {1}`: it is `h` on the cylinder and sends the
cone point to `x`.

See more: lurie-htt p.257 -/
noncomputable def desc (h : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) (hx : ι₁ ≫ h = const x) :
    simplicialCone L ⟶ X :=
  pushout.desc h (yonedaEquiv.symm x) (by rw [hx, yonedaEquiv_symm_zero, comp_const])

/-- The map of cones induced by a map `f` of simplicial sets: it is `f × Δ[1]` on the cylinders and
sends the cone point to the cone point.

See more: lurie-htt p.257 -/
noncomputable def map (f : L ⟶ M) : simplicialCone L ⟶ simplicialCone M :=
  pushout.map _ _ _ _ (f ▷ Δ[1]) (𝟙 Δ[0]) f (ι₁_comp f)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

end Published3.simplicialCone
