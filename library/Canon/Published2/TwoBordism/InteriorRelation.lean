/-
The relation between the first cohomologies of the faces of a bordism with corners.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Published2.TwoBordism.Faces

/-!
# The interior relation of a bordism with corners

A bordism `W` with corners between two surfaces `S` and `T` with the same boundary carries
Lagrangian subspaces from `S` to `T`: it relates the classes of `S` and `T` that are the
restrictions of one class of `W` which vanishes on the sides.  The classes related are interior,
they vanish on the boundary of `S` and of `T`.  For closed surfaces the relation is the Lagrangian
of all pairs of restrictions, with which the weight of a composite of extended bordisms is
corrected.

## Main definition

* `Published2.TwoBordism.interiorRelation W`: the relation of `W`.
-/

noncomputable section

namespace Published2.TwoBordism

open AlgebraicTopology BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- The **interior relation** of a bordism `W` with corners from `S` to `T`: the linear relation
between the first real cohomologies of `S` and `T` that consists of the pairs of restrictions to the
source and the target of one class of `W` whose restriction to the sides vanishes.  It is an
auxiliary construction: the weight of a composite of extended bordisms with corners is corrected
with subspaces that such relations carry from one surface to the other.  All classes related are
interior, they vanish on the boundaries of the surfaces.

See more: K. Walker, On Witten's 3-manifold invariants (1991)
Original citation: Turaev, Quantum invariants of knots and 3-manifolds.
See more: Hansen, Reshetikhin–Turaev invariants of Seifert 3–manifolds and a rational surgery formula,
arXiv:math/0111057 (closed surfaces)
Convention: an auxiliary construction; for surfaces, the case of Walker and Turaev, homology classes are replaced by their Poincaré dual cohomology classes, as for `Export.boundaryRelation`; the dimension is free. -/
def interiorRelation (W : BordismB.TwoBordism S T) :
    Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1 × singularCohomologyB ℝ T.carrier ℝ 1) :=
  (LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 (verticalInclusion W))).map
    ((singularCohomologyB.map ℝ ℝ 1 ((horizontalInclusion W).comp ⟨Sum.inl, continuous_inl⟩)).prod
      (singularCohomologyB.map ℝ ℝ 1 ((horizontalInclusion W).comp ⟨Sum.inr, continuous_inr⟩)))

end Published2.TwoBordism
