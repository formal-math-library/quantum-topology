/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.ZMod.Defs

/-!
# The boundary of infinite chains modulo 2

A simplicial chain modulo 2 is a function from simplices to `ℤ/2`.  In a locally finite complex
the boundary is also defined for chains with infinitely many simplices.

## Main definitions

* `Published3.modTwoBoundary K c`: the boundary modulo 2 of the chain `c` of the complex `K`.
-/

namespace Published3

variable {V : Type*}

/-- The **boundary modulo 2** of a simplicial chain `c` of the complex `K`, which may have
infinitely many simplices.  Its coefficient at a simplex `s` is the sum of the coefficients of `c`
at the simplices of one dimension more that have `s` as a face.  For a chain of triangles and an
edge `s` it is the sum over the triangles that contain this edge.

Original citation: Munkres, Elements of Algebraic Topology.
See more: Bartmann, Keller, The complex property of the boundary operator on simplicial complexes,
arXiv:2605.21069, Section 1; Bottinelli, Kaiser, The first uniformly finite homology group with
coefficients in Z, arXiv:2001.04857, Section 2
Convention: the complex is meant to be locally finite. At a simplex where the sum has infinitely many nonzero terms the value is `0`. -/
noncomputable def modTwoBoundary (K : PreAbstractSimplicialComplex V) (c : K.faces → ZMod 2)
    (s : K.faces) : ZMod 2 :=
  ∑ᶠ t ∈ {t : K.faces | s.1 ⊆ t.1 ∧ t.1.card = s.1.card + 1}, c t

end Published3
