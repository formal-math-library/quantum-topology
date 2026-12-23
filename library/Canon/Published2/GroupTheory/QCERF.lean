import Canon.GroupTheory.QuasiconvexSubgroup
import Canon.GroupTheory.SubgroupSeparable

/-!
# Groups with separable quasiconvex subgroups

## Main definitions

* `Published2.IsQCERF G`: the quasiconvex subgroups of the group `G` are separable.
-/

namespace Published2

/-- The group `G` is **QCERF**, or quasiconvex subgroup separable: every subgroup that is
quasiconvex with respect to some finite generating set of `G` is separable.

See more: Agol, Groves, Manning, Residual finiteness, QCERF, and fillings of hyperbolic groups,
arXiv:0802.0709, Introduction (before Theorem 0.1) (after Haglund, Wise, 2008)
Convention: the notion is for finitely generated groups, above all for word-hyperbolic ones, in which quasiconvexity does not depend on the finite generating set; for a group that is not finitely generated the condition is empty. -/
def IsQCERF (G : Type*) [Group G] : Prop :=
  ∀ S : Set G, S.Finite → Subgroup.closure S = ⊤ →
    ∀ H : Subgroup G, H.IsQuasiconvex S → H.IsSeparable

end Published2
