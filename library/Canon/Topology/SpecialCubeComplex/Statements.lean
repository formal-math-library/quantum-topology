/-
The fundamental group of a compact special cube complex.
-/
import Canon.GroupTheory.QuasiconvexSubgroup
import Canon.GroupTheory.RightAngledArtinGroup
import Canon.GroupTheory.VirtualRetract
import Canon.GroupTheory.WordHyperbolic
import Canon.Topology.SpecialCubeComplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Compact special cube complexes

The theorem of Haglund and Wise: fundamental groups of compact special cube complexes are
subgroups of right-angled Artin groups, and in the word-hyperbolic case their quasiconvex
subgroups are virtual retracts.
-/

universe u

namespace CubeComplex

/-- **Haglund–Wise.** Let `X` be a compact connected space with a special cube complex structure:
nonpositively curved, all hyperplanes two-sided, none intersecting or directly osculating itself,
no two inter-osculating. For every base point the fundamental group embeds in a finitely generated
right-angled Artin group; and if it is word-hyperbolic, each subgroup that is quasiconvex with
respect to some finite generating set is a virtual retract.

Catalogue: qt-thm-w-step-special-cube-complexes -/
theorem IsSpecial.exists_injective_toRightAngledArtinGroup_and_isVirtualRetract {X : Type u}
    [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] {K : CubeComplex X}
    (hK : K.IsSpecial) (x : X) :
    (∃ (n : ℕ) (Γ : SimpleGraph (Fin n))
        (f : FundamentalGroup X x →* Γ.RightAngledArtinGroup), Function.Injective f) ∧
      (Group.IsWordHyperbolic (FundamentalGroup X x) →
        ∀ S : Set (FundamentalGroup X x), S.Finite → Subgroup.closure S = ⊤ →
          ∀ H : Subgroup (FundamentalGroup X x), H.IsQuasiconvex S → H.IsVirtualRetract) := sorry

end CubeComplex
