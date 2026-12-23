/-
Principal bundles for a group acting on the total space on the right.
-/
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Principal bundles with a right action

A principal `G`-bundle over a space `B` is a fibre bundle `π : P → B` with fibre `G` whose
structure group is `G`, acting on the fibre `G` by left translations.  The changes of local
trivialisation are left translations exactly when the local trivialisations carry one action
of `G` on the total space `P`, from the right, to the right multiplication of `G` on the second
factor of `U × G`.  The bundle is recorded here by that right action `p · g`, written `op g • p`
as an action of the opposite group.

## Main definitions

* `IsRightPrincipalBundle G π`: the map `π`, from a space with a right action of `G`, is a
  principal `G`-bundle.
-/

open MulOpposite

/-- The map `π : P → B`, from a space `P` on which the group `G` acts on the right, is a
principal `G`-bundle: every point of `B` lies in the base set `U` of a local trivialisation
`e : π ⁻¹' U ≃ U × G` of `π` with fibre `G` that carries the action of `g` to the right
multiplication by `g` on the second factor.  Two such trivialisations differ over a point of
the base by a left translation of `G`, so `π` is a fibre bundle with fibre `G` whose structure
group is `G` acting on itself by left translations.

See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Definition 2.5; Freed, Bordism: old and new,
Definition 9.33
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.97.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Definition 2.5; Freed, Bordism: old and new,
Definition 9.33
Convention: the structure group is recorded by the right action `p · g` of `G` on the total space, written `op g • p` for the opposite group; the local trivialisations of the bundle are those that carry it to right multiplication on `G`. -/
def IsRightPrincipalBundle (G : Type*) [Group G] [TopologicalSpace G] {P B : Type*}
    [TopologicalSpace P] [TopologicalSpace B] [MulAction Gᵐᵒᵖ P] (π : P → B) : Prop :=
  ∀ b : B, ∃ e : Bundle.Trivialization G π, b ∈ e.baseSet ∧
    ∀ p ∈ e.source, ∀ g : G, op g • p ∈ e.source ∧ e (op g • p) = ((e p).1, (e p).2 * g)
