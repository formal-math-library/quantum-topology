/-
The invariants which classify open-closed surfaces.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The invariants of an open-closed surface

An open-closed surface is a compact oriented surface part of whose boundary, the black boundary, is
cut into circles and intervals. Up to diffeomorphisms which fix the black boundary it is determined
by the genus and the number of windows of its components and by the open boundary permutation.

* `Published3.OpenClosedInvariants C I`: these invariants, for a black boundary with the circles `C`
  and the intervals `I`.
* `Published3.OpenClosedInvariants.Iso`: two surfaces have the same invariants, up to the names of
  their components.
* `Published3.OpenClosedInvariants.disjointUnion`: the invariants of the disjoint union.
* `Published3.OpenClosedInvariants.boundaryCount`, `Published3.OpenClosedInvariants.eulerChar`: the
  number of boundary circles and the Euler characteristic of a component.
* `Published3.OpenClosedInvariants.totalEulerChar`: the Euler characteristic of the whole surface.
-/

namespace Published3

/-- The **invariants of an open-closed surface** whose black boundary consists of the circles in the
finite set `C` and the intervals in the finite set `I`: its set of connected components, the
component on which each circle and each interval lies, the open boundary permutation, and the window
number and the genus of every component.

The open boundary permutation `next` sends an interval to the one which follows it on the same
circle of the boundary, in the direction given by the orientation of the surface. A window is a
circle of the boundary that does not meet the black boundary.

See more: lauda-pfeiffer-open-closed-strings p.17 ; lauda-pfeiffer-open-closed-strings p.26
Convention: there is a single boundary colour; the invariants are listed for every component of a surface that need not be connected, and a component may have no boundary; the circles and intervals of the source and of the target of a cobordism are counted together. -/
structure OpenClosedInvariants (C I : Type*) [Finite C] [Finite I] where
  /-- The connected components of the surface. -/
  Component : Type
  /-- The surface has finitely many components. -/
  [finite : Finite Component]
  /-- The component on which a circle of the black boundary lies. -/
  circleComponent : C → Component
  /-- The component on which an interval of the black boundary lies. -/
  intervalComponent : I → Component
  /-- The open boundary permutation. -/
  next : Equiv.Perm I
  /-- An interval and the next one lie on the same component. -/
  intervalComponent_next : ∀ i, intervalComponent (next i) = intervalComponent i
  /-- The number of windows of a component. -/
  windows : Component → ℕ
  /-- The genus of a component. -/
  genus : Component → ℕ

namespace OpenClosedInvariants

variable {C I C' I' : Type*} [Finite C] [Finite I] [Finite C'] [Finite I']

/-- An **isomorphism** between the invariants of two open-closed surfaces with the same black
boundary: the open boundary permutations are equal, and a bijection between the components carries
the components of the circles and intervals, the window numbers and the genera of the first surface
to those of the second one.

See more: lauda-pfeiffer-open-closed-strings p.39
Convention: for surfaces that need not be connected the invariants are compared component by component. -/
structure Iso (S T : OpenClosedInvariants C I) where
  /-- The bijection between the components. -/
  component : S.Component ≃ T.Component
  circleComponent : ∀ c, component (S.circleComponent c) = T.circleComponent c
  intervalComponent : ∀ i, component (S.intervalComponent i) = T.intervalComponent i
  next : S.next = T.next
  windows : ∀ x, T.windows (component x) = S.windows x
  genus : ∀ x, T.genus (component x) = S.genus x

/-- The invariants of the **disjoint union** of two open-closed surfaces: the components and the
black boundary are the disjoint unions of those of the two surfaces, and every component keeps its
invariants.

See more: lauda-pfeiffer-open-closed-strings p.16 -/
def disjointUnion (S : OpenClosedInvariants C I) (T : OpenClosedInvariants C' I') :
    OpenClosedInvariants (C ⊕ C') (I ⊕ I') where
  Component := S.Component ⊕ T.Component
  finite := haveI := S.finite; haveI := T.finite; inferInstance
  circleComponent := Sum.map S.circleComponent T.circleComponent
  intervalComponent := Sum.map S.intervalComponent T.intervalComponent
  next := Equiv.sumCongr S.next T.next
  intervalComponent_next := by
    rintro (i | i) <;> simp [S.intervalComponent_next, T.intervalComponent_next]
  windows := Sum.elim S.windows T.windows
  genus := Sum.elim S.genus T.genus

/-- The number of boundary circles of the component `x` of an open-closed surface, as a surface
whose corners are forgotten: the circles of its black boundary, its windows, and the circles which
contain intervals of the black boundary. The last ones are the cycles of the open boundary
permutation on the intervals of `x`, fixed points included.

See more: standard notion (number of boundary components of a compact surface) -/
noncomputable def boundaryCount (S : OpenClosedInvariants C I) (x : S.Component) : ℕ :=
  {c | S.circleComponent c = x}.ncard + S.windows x +
    (Quotient.mk (Equiv.Perm.SameCycle.setoid S.next) '' {i | S.intervalComponent i = x}).ncard

/-- The **Euler characteristic** `2 - 2 g - b` of the component `x` of an open-closed surface, for
its genus `g` and the number `b` of its boundary circles.

See more: standard notion (classification of compact surfaces) -/
noncomputable def eulerChar (S : OpenClosedInvariants C I) (x : S.Component) : ℤ :=
  2 - 2 * S.genus x - S.boundaryCount x

/-- The **Euler characteristic** of an open-closed surface, the sum of the Euler characteristics of
its components.

See more: standard notion (classification of compact surfaces) -/
noncomputable def totalEulerChar (S : OpenClosedInvariants C I) : ℤ :=
  ∑ᶠ x, S.eulerChar x

end OpenClosedInvariants

end Published3
