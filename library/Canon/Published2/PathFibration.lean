import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval

/-!
# The mapping path fibration

Every continuous map `f : X → Y` is a homotopy equivalence followed by a fibration.  The space in
between is the mapping path space `P_f`, whose points are a point of `X` together with a path of
`Y` that starts at its image.

## Main definitions

* `Published2.PathFibration.Space f`: the mapping path space `P_f`.
* `Published2.PathFibration.proj f`: the mapping path fibration `P_f → Y`, the end of the path.
* `Published2.PathFibration.incl f`: the homotopy equivalence `X → P_f`, by constant paths.
* `Published2.PathFibration.source f`: its homotopy inverse `P_f → X`, which forgets the path.
-/

universe u v

open unitInterval

namespace Published2.PathFibration

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

/-- The **mapping path space** `P_f` of a continuous map `f : X → Y`: its elements are the pairs
`(x, α)` of a point `x` of `X` and a path `α : [0, 1] → Y` with `α 0 = f x`.  It is a subspace of
the product of `X` with the space of all paths of `Y`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.136.
See more: May, A Concise Course in Algebraic Topology, Ch. 7 §1 and §3; Cohen, Bundles, Manifolds, and
Homotopy
Convention: any topological spaces are allowed, and the space of paths has the compact-open topology. -/
def Space : Type (max u v) :=
  {z : X × C(I, Y) // z.2 0 = f z.1}

/-- The topology of the mapping path space as a subspace of the product. -/
instance : TopologicalSpace (Space f) :=
  instTopologicalSpaceSubtype

/-- The **mapping path fibration** `P_f → Y` of a continuous map `f : X → Y`: the pair `(x, α)`
goes to the end `α 1` of the path.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.136.
See more: May, A Concise Course in Algebraic Topology, Ch. 7 §1 and §3; Cohen, Bundles, Manifolds, and
Homotopy -/
def proj : C(Space f, Y) where
  toFun z := z.1.2 1
  continuous_toFun :=
    (continuous_eval_const 1).comp (continuous_snd.comp continuous_subtype_val)

/-- The map `X → P_f` that sends `x` to the pair of `x` and the constant path at `f x`, the homotopy
equivalence in the factorisation of `f : X → Y` through its mapping path space.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.137.
See more: May, A Concise Course in Algebraic Topology, Ch. 7 §3 -/
def incl : C(X, Space f) where
  toFun x := ⟨(x, ContinuousMap.const I (f x)), rfl⟩
  continuous_toFun :=
    (continuous_id.prodMk (ContinuousMap.continuous_const'.comp f.continuous)).subtype_mk _

/-- The projection `P_f → X` of the mapping path space, `(x, α) ↦ x`, a homotopy inverse of the
inclusion of `X` by constant paths.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.137.
See more: May, A Concise Course in Algebraic Topology, Ch. 7 §3 -/
def source : C(Space f, X) where
  toFun z := z.1.1
  continuous_toFun := continuous_fst.comp continuous_subtype_val

end Published2.PathFibration
