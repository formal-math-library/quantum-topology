import Canon.Published3.Surface.FlagSurfacePart

/-!
# The boundary of a surface given by flags

The flags on the boundary of a surface given by flags are those that `switch 2` fixes: their sides
are not glued to others.

## Main definitions

* `Published3.FlagSurface.boundary`: the flags on the boundary.
* `Published3.FlagSurface.BoundaryComponent`: the circles that make up the boundary.
* `Published3.FlagSurface.double`: two copies of the surface, glued along the boundary.
* `Published3.FlagSurface.IsDisc`: the surface is a disc.
-/

namespace Published3.FlagSurface

variable {Φ : Type*}

/-- The **boundary** of a surface given by flags: the set of the flags on it.

Original citation: Lienhardt, N-dimensional generalized combinatorial maps and cellular quasi-manifolds.
See more: standard notion (Jones, Unstable maps, arXiv:1810.02143, §2 (after Lienhardt, 1994)) -/
def boundary (S : FlagSurface Φ) : Set Φ :=
  {x | S.switch 2 x = x}

/-- The **boundary components** of a surface given by flags, the circles that make up its boundary:
the classes of flags on the boundary under the equivalence relation that joins two of them if they
have the same vertex or the same edge.

Original citation: Lienhardt, N-dimensional generalized combinatorial maps and cellular quasi-manifolds.
See more: standard notion (Jones, Unstable maps, arXiv:1810.02143, §2 (after Lienhardt, 1994)) -/
def BoundaryComponent (S : FlagSurface Φ) : Type _ :=
  Quot fun x y : S.boundary => S.cellOf 0 x = S.cellOf 0 y ∨ S.cellOf 1 x = S.cellOf 1 y

open scoped Classical in
private theorem double_involutive (S : FlagSurface Φ) (k : Fin 3) :
    Function.Involutive fun x : Φ × Bool =>
      (S.switch k x.1, if S.switch k x.1 = x.1 then !x.2 else x.2) := fun x => by
  by_cases h : S.switch k x.1 = x.1
  · simp [h]
  · simp [h, Ne.symm h, S.switch_switch]

open scoped Classical in
/-- The **double** of a surface given by flags: two copies of it, glued along their boundaries.  The
copies are numbered by `Bool`.  A switch acts on every copy as on the surface, but where it fixes a
flag of the surface it exchanges the two copies of the flag.

See more: standard notion (Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, §9.1, proof of
Proposition 9.1.2 (after Bryant and Singerman, 1985); Purcell, Hyperbolic Knot Theory,
arXiv:2002.12652, Definition 13.18) -/
noncomputable def double (S : FlagSurface Φ) : FlagSurface (Φ × Bool) where
  switch k := Function.Involutive.toPerm
    (fun x => (S.switch k x.1, if S.switch k x.1 = x.1 then !x.2 else x.2)) (S.double_involutive k)
  switch_switch k := S.double_involutive k
  switch_comm x := by
    have h : S.switch 2 (S.switch 0 x.1) = S.switch 0 x.1 ↔ S.switch 2 x.1 = x.1 := by
      rw [← S.switch_comm, (S.switch 0).apply_eq_iff_eq]
    simp [S.switch_comm, S.switch_zero_ne, h]
  switch_zero_ne x h := S.switch_zero_ne x.1 (congrArg Prod.fst h)
  switch_one_ne x h := S.switch_one_ne x.1 (congrArg Prod.fst h)
  switch_two_ne x h := S.switch_two_ne x.1 (congrArg Prod.fst h)

/-- The surface is a **disc**: it is connected, its boundary is not empty and its Euler
characteristic is one.

See more: standard notion (Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358,
§23.1 (classification, Table 23.1); §23.2 (Euler's formula): the classification of compact surfaces;
Gathmann, Plane Algebraic Curves, Lemma and Definition 5.14) -/
def IsDisc [Finite Φ] (S : FlagSurface Φ) : Prop :=
  (∃ x ∈ S.boundary, S.component x = Set.univ) ∧ S.eulerChar = 1

end Published3.FlagSurface
