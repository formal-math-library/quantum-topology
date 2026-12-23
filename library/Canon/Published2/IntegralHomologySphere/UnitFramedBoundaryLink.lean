/-
Unit-framed boundary links, the framed links of the boundary link filtration of homology spheres.
-/
import Canon.Manifold3.FiniteType

/-!
# Unit-framed boundary links

The boundary link filtration of the module of integral homology 3-spheres is spanned by the
alternating sums of the surgeries on unit-framed boundary links. These are the links whose
components bound disjoint surfaces, with every component framed by `1` or by `-1`.

## Main definition

* `Published2.IntegralHomologySphere.IsUnitFramedBoundaryLink T`: the link with the framing given
  by the tube `T` is a unit-framed boundary link.
-/

open scoped Manifold

namespace Published2.IntegralHomologySphere

/-- The link `L` of a 3-manifold `M`, framed by the tube `T`, is a **unit-framed boundary link**:
its components bound pairwise disjoint compact connected oriented surfaces in `M`, and the framing
of each component is `1` or `-1`.

See more: ohtsuki-problems-invariants p.145
Convention: a framed link is a link with a tube around it; the source's manifold is an integral homology sphere, and the same reading is used in any 3-manifold. -/
def IsUnitFramedBoundaryLink {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) : Prop :=
  L.IsBoundaryLink ∧ T.HasUnitFraming

end Published2.IntegralHomologySphere
