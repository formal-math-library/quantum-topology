import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The fixed-point subspace of a subgroup

For a group `G` acting on a topological space `X` and a subgroup `H` of `G`, the `H`-fixed points
`X^H` are the points of `X` fixed by every element of `H`, with the subspace topology.
-/

universe u v

/-- The `H`-fixed-point subspace `X^H` of a `G`-space `X`, for a subgroup `H` of `G`: the points
`x` of `X` with `h • x = x` for all `h` in `H`, with the subspace topology coming from `X`.
Convention: the topology of `G` is not used, so `G` is any group acting on the topological space
`X` and `H` any subgroup.  When `X` is Hausdorff and each element of `G` acts continuously, `X^H`
is a closed subspace of `X`.
See more: schwede-global-homotopy-theory p.756
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.90.
See more: Schwede, Global homotopy theory, arXiv:1802.09382, Appendix B, opening paragraphs -/
def MulAction.fixedPointSubspace {G : Type v} [Group G] (H : Subgroup G) (X : Type u)
    [TopologicalSpace X] [MulAction G X] : TopCat.{u} :=
  TopCat.of {x : X // ∀ h ∈ H, h • x = x}
