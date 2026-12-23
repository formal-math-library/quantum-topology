/-
Surfaces in a filled 3-manifold and their position with respect to the new solid tori.
-/
import Canon.Published2.ThreeManifold.ReducingSphere
import Mathlib.Analysis.Complex.Circle

/-!
# Minimal reducing spheres of a filled 3-manifold

A 3-manifold `M` that is obtained by Dehn filling, for instance by surgery on a knot, contains the
solid tori of the filling.  A sphere in `M` can be moved so that it meets them in meridian discs;
without the centres of these discs it is a punctured sphere in the manifold that was filled, such as
the exterior of the knot.

The solid tori are given by maps `g i : D² × S¹ → M`, as in `Published2.DehnFilling.IsFillingBy`.

## Main definitions

* `Published2.DehnFilling.puncturedSurface g S`: the part of the surface `S` off the cores.
* `Published2.DehnFilling.MeetsInDiscs g S n`: the surface `S` meets the solid tori in `n` meridian
  discs.
* `Published2.DehnFilling.IsMinimalReducingSphere g S`: `S` is a reducing sphere for which this
  number is as small as possible.
-/

namespace Published2.DehnFilling

variable {ι M : Type*}

/-- The **punctured surface** that is left of a surface `S` in a filled 3-manifold `M` when the
cores `g i ({0} × S¹)` of the solid tori `g i (D² × S¹)` are drilled out: the part of `S` that lies
off the cores.  If `S` is a sphere that meets the cores in finitely many points, it is a planar
surface.

See more: purcell-hyperbolic-knot-theory p.178
Convention: only the cores are removed, not open neighbourhoods of them, so that the punctures are points; defined for all maps `g i` and all subsets `S`. -/
def puncturedSurface (g : ι → Metric.closedBall (0 : ℂ) 1 × Circle → M) (S : Set M) : Set M :=
  S \ ⋃ i, Set.range fun z => g i (0, z)

/-- The surface `S` meets the solid tori `g i (D² × S¹)` in exactly `n` **meridian discs**: the
points of the solid tori on `S` are those of `n` discs `g i (D² × {z})`.

See more: standard textbooks
Convention: the meridian discs are the discs `D² × {z}` of the given parametrisations `g i`. -/
def MeetsInDiscs (g : ι → Metric.closedBall (0 : ℂ) 1 × Circle → M) (S : Set M) (n : ℕ) : Prop :=
  ∃ F : Finset (ι × Circle), F.card = n ∧ ∀ i x, g i x ∈ S ↔ (i, x.2) ∈ F

/-- The subset `S` of the filled 3-manifold `M` is a **minimal reducing sphere**: a reducing sphere
that meets the solid tori `g i (D² × S¹)` of the filling in meridian discs, and in the smallest
number of discs that occurs among the reducing spheres of `M`.

See more: standard textbooks
Convention: the reducing spheres that do not meet the solid tori in meridian discs `g i (D² × {z})` of the given parametrisations are left out of the comparison. -/
def IsMinimalReducingSphere [TopologicalSpace M]
    (g : ι → Metric.closedBall (0 : ℂ) 1 × Circle → M) (S : Set M) : Prop :=
  ThreeManifold.IsReducingSphere S ∧ ∃ n, MeetsInDiscs g S n ∧
    ∀ S' m, ThreeManifold.IsReducingSphere S' → MeetsInDiscs g S' m → n ≤ m

end Published2.DehnFilling
