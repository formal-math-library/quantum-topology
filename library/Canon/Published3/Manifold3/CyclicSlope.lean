/-
Slopes whose Dehn filling has cyclic fundamental group.
-/
import Canon.Manifold3.DehnFilling
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Cyclic slopes

Let `M` be a 3-manifold whose boundary is a torus.  The cyclic surgery theorem bounds the distance
of the slopes along which a Dehn filling of `M` has cyclic fundamental group: unless `M` is Seifert
fibred, the distance `Manifold3.slopeDistance` of two such slopes is at most `1`.

## Main definition

* `Published3.IsCyclicSlope T c`: the slope of the curve `c` on the boundary torus `T` is cyclic.
-/

universe u

namespace Published3

/-- The slope of the closed curve `c` on the boundary torus `T` of the 3-manifold `M` is **cyclic**
if the Dehn filling of `M` along `c`, in which `c` bounds a disc, has cyclic fundamental group,
finite or infinite.

See more: boyer-zhang-exceptional-surgery-knots p.2
Convention: a slope is given by one of its curves, in either direction; the trivial group is cyclic; the filling is unique up to homeomorphism, and its fundamental group is taken at some base point, as the source's `M` is connected; `M` may have a boundary beside `T`. -/
def IsCyclicSlope {M : Type u} [TopologicalSpace M] (T : Set M) (c : Circle → M) : Prop :=
  ∃ (N : Type u) (_ : TopologicalSpace N) (x : N),
    Manifold3.IsDehnFilling M (fun _ : Unit => T) (fun _ => c) N ∧ IsCyclic (FundamentalGroup N x)

end Published3
