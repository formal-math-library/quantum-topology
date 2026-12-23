/-
Virtual specialness of cubulated hyperbolic groups.
-/
import Canon.GroupTheory.WordHyperbolic
import Canon.Topology.CATZeroCubeComplex
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Cubulated hyperbolic groups are virtually special

Agol's theorem: a word-hyperbolic group with a proper cocompact action on a CAT(0) cube complex
has a subgroup of finite index that acts freely with special quotient.
-/

universe u v

namespace CubeComplex

/-- **Agol.** Let a word-hyperbolic group `G` act on a CAT(0) cube complex `K`, each element by an
automorphism of the complex, properly discontinuously and with compact orbit space. Then a
subgroup `H` of finite index acts freely, and its orbit space carries the structure `L` of the
quotient cube complex, which is special.

Catalogue: qt-thm-w-step-cubulated-hyperbolic-groups-are-virtually-special -/
theorem IsCATZero.exists_finiteIndex_isSpecial_quotient {G : Type u} [Group G]
    (hG : Group.IsWordHyperbolic G) {X : Type v} [TopologicalSpace X] [MulAction G X]
    {K : CubeComplex X} (hK : K.IsCATZero) (haction : K.IsCubicalAction G)
    [ProperlyDiscontinuousSMul G X] [CompactSpace (MulAction.orbitRel.Quotient G X)] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ IsCancelSMul H X ∧
      ∃ L : CubeComplex (MulAction.orbitRel.Quotient H X),
        K.IsQuotientComplex H L ∧ L.IsSpecial := sorry

end CubeComplex
