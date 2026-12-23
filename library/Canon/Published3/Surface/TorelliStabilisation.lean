/-
The stabilisation maps of Torelli groups.
-/
import Canon.Lemmas.Links3.Surface.SubsurfaceExtension

/-!
# Stabilisation of Torelli groups

A diffeomorphism of a subsurface that acts trivially on the homology of the subsurface, extended by
the identity, acts trivially on the homology of the whole surface. So the Torelli group of a surface
of genus `k` with one boundary circle maps to that of a surface of genus `g`, for every choice of
`k` of the `g` handles.

## Main definition

* `Published3.BoundaryAut.torelliStabilise e`: this homomorphism.
-/

namespace Published3

/-- The **stabilisation map of Torelli groups**, from the Torelli group of a surface of genus `k`
with one boundary circle to that of a surface of genus `g`: the extension by the identity from the
subsurface of genus `k` given by a choice `e` of `k` of the `g` handles. The mapping classes are
given by their action on the fundamental group.

See more: standard notion (stabilisation maps of Torelli groups)
Convention: the order embedding `e` chooses the handles, which need not be consecutive; the subsurface is the one of `BoundaryAut.stabilise`. -/
noncomputable def BoundaryAut.torelliStabilise {k g : ℕ} (e : Fin k ↪o Fin g) :
    BoundaryAut.torelli k →* BoundaryAut.torelli g :=
  ((BoundaryAut.stabilise e).comp (BoundaryAut.torelli k).subtype).codRestrict _ fun φ =>
    BoundaryAut.stabilise_mem_torelli e φ.2

end Published3
