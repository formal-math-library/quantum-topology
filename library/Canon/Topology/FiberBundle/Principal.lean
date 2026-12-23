/-
Principal bundles, bundled as objects whose structure group acts from the right, together with
the condition of being numerable.
-/
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.PartitionOfUnity

/-!
# Principal bundles as objects

Locally, a principal bundle with group `G` over `B` looks like `B × G`, and the local pieces are
glued along left translations of `G`. Right multiplication commutes with these translations, so
it survives the gluing and gives a right action of `G` on the whole total space. We take that
action as the primitive datum, and ask for local trivialisations carrying it to right
multiplication in the `G`-coordinate.

## Main definitions

* `PrincipalBundle G B`: principal `G`-bundles over `B`. Such a bundle consists of a total space
  `E`, a projection `proj` and a right action, where `p · g` is spelled `op g • p`.
* `PrincipalBundle.IsNumerable`: the base has a numerable cover over whose members the bundle is
  equivariantly trivial.
-/

open Bundle MulOpposite

universe u

/-- A principal `G`-bundle over `B`: a space `E` on which `G` acts continuously from the right,
together with a map `proj` to `B` that is unchanged by the action and that is, near every point
of `B`, equivariantly the product with `G`: some local trivialisation `e` with fibre `G` around
the point satisfies `(e (p · g)).2 = (e p).2 * g` on its source. For a topological group these are
the fibre bundles with fibre `G` whose structure group `G` acts by left translations, each given by
a maximal collection of charts: `PrincipalBundle.maximal_iff_exists_principalBundle`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.97.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Definition 2.5; Freed, Differential geometry,
Definition 9.33
Convention: the structure group is recorded through the right action on the total space, written `op g • p`; `G` is asked only to be a group with a topology, so for a topological group, the standing assumption of the source, these are exactly the source's bundles, and continuity of the operations of `G` is assumed where it is used. -/
structure PrincipalBundle (G : Type*) [Group G] [TopologicalSpace G]
    (B : Type*) [TopologicalSpace B] where
  /-- The space lying over the base. -/
  E : Type u
  /-- The topology carried by `E`. -/
  [topologicalSpace : TopologicalSpace.{u} E]
  /-- The action of `G` on `E` from the right, as a left action of the opposite group. -/
  [mulAction : MulAction (MulOpposite G) E]
  /-- Continuity of the action in both variables together. -/
  [continuousSMul : ContinuousSMul (MulOpposite G) E]
  /-- The bundle map from `E` down to `B`. -/
  proj : E → B
  /-- The projection is invariant under the action, so each fibre is preserved. -/
  proj_smul : ∀ (a : MulOpposite G) (x : E), proj (a • x) = proj x
  /-- Around any point of the base there is a local trivialisation compatible with the action. -/
  exists_trivialization : ∀ y : B, ∃ φ : Trivialization G proj,
    y ∈ φ.baseSet ∧ ∀ x ∈ φ.source, ∀ h : G, (φ (op h • x)).2 = (φ x).2 * h

attribute [instance] PrincipalBundle.topologicalSpace
attribute [instance] PrincipalBundle.mulAction
attribute [instance] PrincipalBundle.continuousSMul

/-- Numerability of a principal bundle `P`: the base admits a locally finite partition of unity
whose indices are the equivariant local trivialisations of `P`, each function being supported in
the base set of its index. This amounts to having a numerable open cover of the base such that
`P` restricted to any member is equivariantly trivial.

See more: standard textbooks
Convention: the numerable cover is given by a subordinate partition of unity, with closed supports inside the base sets, indexed by the trivialisations themselves. -/
def PrincipalBundle.IsNumerable {G : Type*} [Group G] [TopologicalSpace G]
    {B : Type*} [TopologicalSpace B] (P : PrincipalBundle.{u} G B) : Prop :=
  ∃ f : PartitionOfUnity
      {φ : Trivialization G P.proj //
        ∀ x ∈ φ.source, ∀ h : G, (φ (op h • x)).2 = (φ x).2 * h} B,
    f.IsSubordinate fun φ ↦ φ.1.baseSet
