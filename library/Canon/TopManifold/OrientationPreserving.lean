/-
Maps between oriented topological manifolds which preserve the orientations.
-/
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.TopManifold.Basic
import Canon.TopManifold.Orientation

/-!
# Oriented topological manifolds and orientation-preserving maps

An oriented topological manifold is a topological manifold, possibly with boundary, together with
an orientation in singular homology.  A map preserves orientation on a set when, at the interior
points in that set, it carries the local orientation of the source to that of the target.

## Main definitions

* `TopManifold.OrientedManifold n`: the oriented topological manifolds of dimension `n`.
* `TopManifold.Orientation.PreservesOn o o' f U`: the map `f` preserves orientation on `U`.
* `TopManifold.OrientedManifold.Homeomorphic M N`: some homeomorphism from `M` onto `N` preserves
  orientation.
-/

open AlgebraicTopology Set Topology

universe u

namespace TopManifold

/-- An oriented topological manifold of dimension `n`, possibly with boundary: a space which is a
topological manifold, with a chosen orientation.  It need not be compact or connected.

See more: standard textbooks
Convention: topological manifolds are Hausdorff and second countable, and an orientation is a locally consistent choice of generators of the local homology of the interior, as in `TopManifold.Orientation`. -/
structure OrientedManifold (n : ℕ) where
  /-- The set of points. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  /-- The space is a manifold of dimension `n`, possibly with boundary. -/
  isTopologicalManifold : IsTopologicalManifold n carrier
  /-- The chosen orientation. -/
  orientation : Orientation n carrier

instance OrientedManifold.instTopologicalSpace {n : ℕ} (M : OrientedManifold.{u} n) :
    TopologicalSpace M.carrier :=
  M.topologicalSpace

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The map `f : M → N` preserves the orientations `o` and `o'` on the set `U`.  Write `W` for the
set of the interior points of `M` at which `U` is a neighbourhood, an open subset of the interior
of `M`; for open `U` it consists of the interior points in `U`.  Then `f` sends `W` into the
interior of `N` by a continuous injective map `g`, and at every point `x` of `W` the local
orientations correspond: by excision the inclusion of `W` gives `H_n(W | x) ≅ H_n(M ∖ ∂M | x)`, and
the class `α` of `μ_x` there is sent to `μ'_(f x)` by `g`.  Boundary points, at which an
orientation has no value, play no part.

See more: standard textbooks
Convention: preservation is read in local homology and is asked only at the interior points of `M` that lie in the interior of `U`, which for open `U` are all interior points of `M` in `U`. -/
def Orientation.PreservesOn (o : Orientation n M) (o' : Orientation n N) (f : M → N) (U : Set M) :
    Prop :=
  ∃ (hm : ∀ x : ↥(manifoldInterior n M), (x : M) ∈ interior U → f x ∈ manifoldInterior n N)
    (hc : Continuous fun x : {x : ↥(manifoldInterior n M) // (x : M) ∈ interior U} =>
      (⟨f x.1, hm x.1 x.2⟩ : ↥(manifoldInterior n N)))
    (hi : Function.Injective fun x : {x : ↥(manifoldInterior n M) // (x : M) ∈ interior U} =>
      (⟨f x.1, hm x.1 x.2⟩ : ↥(manifoldInterior n N))),
    ∀ x : {x : ↥(manifoldInterior n M) // (x : M) ∈ interior U},
      ∃ α : homologyAlong ℤ ({x} : Set {x : ↥(manifoldInterior n M) // (x : M) ∈ interior U}) n,
        (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x n).hom α =
            (o.toFun x.1).val ∧
          (homologyAlong.map ℤ _ hc hi x n).hom α =
            (o'.toFun ⟨f x.1, hm x.1 x.2⟩).val

/-- The oriented manifolds `M` and `N` are homeomorphic as oriented manifolds: some homeomorphism
from `M` onto `N` carries the orientation of `M` to that of `N`.

See more: standard textbooks
Convention: the homeomorphism need not be smooth; preservation of orientation is that of `TopManifold.Orientation.PreservesOn` on the whole manifold. -/
def OrientedManifold.Homeomorphic (M N : OrientedManifold.{u} n) : Prop :=
  ∃ h : M.carrier ≃ₜ N.carrier, M.orientation.PreservesOn N.orientation h univ

end TopManifold
