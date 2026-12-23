import Mathlib.Topology.Covering.Quotient

/-!
# Principal bundles with discrete structure group

Fields of a gauge theory with finite gauge group `G`: principal `G`-bundles over a space `X`,
their isomorphisms over `X`, their gauge groups and their isomorphism classes.
-/

universe u v

open MulOpposite

namespace Canon.FiniteGauge

/-- A principal bundle over `X` whose structure group `G` carries the discrete topology: a space
`P` with a right action of `G` (an action of `Gᵐᵒᵖ`) and a map to `X` identifying `X` with the orbit
space, the action being free in the topological sense that every point has a neighbourhood disjoint
from its non-trivial translates. So `P → X` is a regular covering.


-/
structure PrincipalBundle (G : Type u) [Group G] (X : Type v) [TopologicalSpace X] where
  /-- The total space. -/
  TotalSpace : Type (max u v)
  /-- The topology of the total space. -/
  [topologicalSpace : TopologicalSpace TotalSpace]
  /-- The right action of the structure group. -/
  [mulAction : MulAction Gᵐᵒᵖ TotalSpace]
  /-- The bundle projection. -/
  proj : TotalSpace → X
  /-- The projection is the quotient by the free, properly discontinuous action. -/
  isQuotientCoveringMap : IsQuotientCoveringMap proj Gᵐᵒᵖ

namespace PrincipalBundle

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] {P Q R : PrincipalBundle G X}

instance instTopologicalSpaceTotalSpace (P : PrincipalBundle G X) :
    TopologicalSpace P.TotalSpace :=
  P.topologicalSpace

instance instMulActionTotalSpace (P : PrincipalBundle G X) : MulAction Gᵐᵒᵖ P.TotalSpace :=
  P.mulAction

/-- An isomorphism of principal bundles over the same base: a homeomorphism of total spaces that
commutes with the right action and with the projections.


-/
structure Iso (P Q : PrincipalBundle G X) where
  /-- The homeomorphism of total spaces. -/
  toHomeomorph : P.TotalSpace ≃ₜ Q.TotalSpace
  /-- Equivariance. -/
  map_smul' : ∀ (g : Gᵐᵒᵖ) (p : P.TotalSpace), toHomeomorph (g • p) = g • toHomeomorph p
  /-- The isomorphism covers the identity of the base. -/
  proj_apply' : ∀ p : P.TotalSpace, Q.proj (toHomeomorph p) = P.proj p

namespace Iso

instance : CoeFun (Iso P Q) fun _ ↦ P.TotalSpace → Q.TotalSpace :=
  ⟨fun φ ↦ φ.toHomeomorph⟩

end Iso

/-- The gauge group of a bundle: its automorphisms over the base.


-/
abbrev Aut (P : PrincipalBundle G X) :=
  Iso P P

end PrincipalBundle

/-- The set of isomorphism classes of principal `G`-bundles over `X`.


-/
def IsoClasses (G : Type u) [Group G] (X : Type v) [TopologicalSpace X] :=
  Quot fun P Q : PrincipalBundle G X ↦ Nonempty (P.Iso Q)

/-- The isomorphism class `[P]` of a bundle `P`, as a point of the set of classes.


-/
def PrincipalBundle.isoClass {G : Type u} [Group G] {X : Type v} [TopologicalSpace X]
    (P : PrincipalBundle G X) : IsoClasses G X :=
  Quot.mk _ P

end Canon.FiniteGauge
