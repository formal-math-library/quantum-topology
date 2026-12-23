import Canon.Manifold3.WeakReducibility

/-!
# Curves that bound discs on one side of a surface

A simple closed curve in a smooth three-manifold bounds a disc in a subset `U` when it is the
boundary circle of a smoothly embedded closed disc whose interior lies in `U`.  For the interior
`U` of a handlebody and curves on its boundary surface these are the meridian curves; a family of
such curves with pairwise disjoint discs is what cuts the handlebody open.

## Main definitions

* `Published2.BoundingDiscs.BoundsDiscIn U C`: the curve `C` bounds a disc in `U`.
* `Published2.BoundingDiscs.BoundDisjointDiscsIn U C`: the curves `C i` bound disjoint discs in `U`.
-/

namespace Published2.BoundingDiscs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ι : Type*}

/-- The subset `C` of the smooth three-manifold `M` **bounds a disc in** `U`: it is the boundary
circle of a smoothly embedded closed disc all of whose other points lie in `U`.

See more: jtz-naturality-mapping-class p.120
Convention: `U` is any subset, in the source the interior of a handlebody whose boundary surface contains the curve, which is then a meridian curve; the disc may touch the surface along its boundary circle in any way. -/
def BoundsDiscIn (U C : Set M) : Prop :=
  ∃ D : Set M, Manifold3.IsSmoothDisc D C ∧ D \ C ⊆ U

/-- The subsets `C i` of the smooth three-manifold `M` **bound disjoint discs in** `U`: they are
the boundary circles of pairwise disjoint smoothly embedded closed discs, all of whose other points
lie in `U`.

See more: jtz-naturality-mapping-class p.13
Convention: `U` is any subset, in the source one side of a surface that contains the curves; the family may be empty or infinite. -/
def BoundDisjointDiscsIn (U : Set M) (C : ι → Set M) : Prop :=
  ∃ D : ι → Set M, (∀ i, Manifold3.IsSmoothDisc (D i) (C i) ∧ D i \ C i ⊆ U) ∧
    Pairwise fun i j => Disjoint (D i) (D j)

end Published2.BoundingDiscs
