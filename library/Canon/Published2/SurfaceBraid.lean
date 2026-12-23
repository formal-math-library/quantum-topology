/-
Pure braids of a surface in which one strand moves.
-/
import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Pure braids in which one strand moves

A pure braid of a surface is a loop of ordered configurations of points, up to homotopy. A loop that
starts at one of the points and avoids the others gives such a braid: this point runs along the loop
while the others stand still. The loops round the handles of the surface give the generators of the
braid group of the surface that do not come from a disc.

## Main definitions

* `Published2.SurfaceBraid.pushStrand x i`: the homomorphism that sends a loop of the point `i` of
  the configuration `x` to the braid in which only this point moves.
-/

namespace Published2.SurfaceBraid

variable {ι X : Type*} [DecidableEq ι]

private theorem injective_update {x : ι → X} (hx : Function.Injective x) {i : ι} {p : X}
    (hp : ∀ j ≠ i, p ≠ x j) : Function.Injective (Function.update x i p) := fun a b h => by
  by_cases ha : a = i <;> by_cases hb : b = i
  · rw [ha, hb]
  · subst ha
    exact absurd (by simpa [hb] using h) (hp b hb)
  · subst hb
    exact absurd (by simpa [ha] using h.symm) (hp a ha)
  · exact hx (by simpa [ha, hb] using h)

/-- For an ordered configuration `x` of points of `X`, the homomorphism from the fundamental group
of the complement of all points but `x i` to the group of the pure braids at `x`. It sends a loop to
the braid in which the point with the label `i` runs along the loop and the others stand still.

See more: paris-braid-groups-artin p.9
See more: cdm-vassiliev-book p.361
Convention: the points move in any space, which in the sources is a surface or the plane. -/
noncomputable def pushStrand [TopologicalSpace X] (x : TopCat.configurationSpace ι X) (i : ι) :
    FundamentalGroup {p : X // ∀ j ≠ i, p ≠ x.1 j} ⟨x.1 i, fun _ hj h => hj (x.2 h.symm)⟩ →*
      FundamentalGroup (TopCat.configurationSpace ι X) x :=
  FundamentalGroup.mapOfEq
    ⟨fun p => ⟨Function.update x.1 i p, injective_update x.2 p.2⟩,
      continuous_induced_rng.2 (by
        exact (continuous_const (y := x.1)).update i continuous_subtype_val)⟩
    (Subtype.ext (Function.update_eq_self i x.1))

end Published2.SurfaceBraid
