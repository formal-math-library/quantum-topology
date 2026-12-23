import Canon.Bridge.Proofs.HigherCat.DeloopDense.Core
import Canon.Bridge.Proofs.Tangle.Higher.Tower.Cobordism
import Canon.Bridge.Proofs.Tangle.Higher.Tower.Comparison
import Canon.Bridge.Proofs.Tangle.Higher.Tower.Sources
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceLevels
import Canon.Tangle.Higher.Tower.Statements

/-!
# Proof that the tangle hypothesis implies the cobordism hypothesis

The colimit of the stabilisation sequences of framed tangles is equivalent to framed bordisms at
every level, a symmetric monoidal complete `k`-fold Segal space is equivalent to the homotopy
limit of the tower of its deloopings, and the two together carry evaluation at the point from
tangles to framed bordisms.
-/

open CategoryTheory Opposite Simplicial HigherBord HigherCat

namespace HigherTangle

/-- The tangle hypothesis in dimension `k` implies the framed cobordism hypothesis in dimension
`k`, by the comparison of framed bordisms with the colimit of framed tangles.

Route: follows Lurie's observation after Example 4.4.5.  Remark 4.4.3, that framed bordisms are
the direct limit of the tangle categories, is
`HigherTangle.Bridge.isWeakEquivalence_colimitToBord_app`, from
`HigherTangle.Bridge.isWeakEquivalence_desc_tangSequence` at the levels of every shifted sequence.
That a symmetric monoidal structure is the compatible family of its `E_m`-monoidal structures is
`HigherCat.Bridge.isWeakEquivalence_toDeloopTower`.  The deduction that symmetric monoidal
functors out of bordisms are the homotopy limit of those out of tangles is
`HigherTangle.Bridge.isWeakEquivalence_toTowerLimit_app` with
`HigherTangle.Bridge.isWeakEquivalence_postcomp_tangleComparison`, and the passage from the
tangle hypothesis to the cobordism hypothesis is
`HigherTangle.Bridge.cobordism_hypothesis_of_tangle_hypothesis`.  Departures: Remark 4.4.3 is
proved by an explicit inverse up to homotopy, which places a bounded tuple of bordisms among the
tangles and carries its framing to a path of planes through spare coordinates, rather than
appealing to the contractibility of the spaces of embeddings; the deduction works with homotopy
coherent transformations, comparing the tower of tangles with the restrictions of framed bordisms
through the diagonal of a double tower (`HigherCat.Bridge.isWeakEquivalence_toSourceTower`), and
shows the source's tacit step on deloopings level by level from the Segal conditions; the tangle
hypothesis enters from codimension `1` on, so the tower is projected to its stage `1`. -/
theorem symmMonoidalFun_equiv_towerLimit_and_tangle_implies_cobordism_proved (k : ℕ) :
    (∀ K, IsWeakEquivalence ((Tang.colimitToBord k).app K)) ∧
    (∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k, IsSymmetricMonoidalComplete C →
      ∀ K, IsWeakEquivalence ((Tang.toTowerLimit k C).app K)) ∧
    ((∀ (m : ℕ) (X : NUpleSimplicialSpace.{0} (m + k)), 0 < m → IsKMonoidal m 0 X →
        AdmitsAdjoints m X → HasAdjoints X → ∀ x : X.Obj,
          IsEssentiallyConstant (Tang.monoidalFun m k (pointedDiagram X x)) ∧
            IsWeakEquivalence (Tang.monoidalFun.evalPoint m k (pointedDiagram X x))) →
      ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k, IsSymmetricMonoidalComplete C → HasDuals C →
        IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma k k) C) ∧
          IsWeakEquivalence (PBordFrGamma.evalPoint k C)) := by
  have hLim : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k, IsSymmetricMonoidalComplete C →
      ∀ K, IsWeakEquivalence ((Tang.toTowerLimit k C).app K) := fun C hC K =>
    Bridge.isWeakEquivalence_toTowerLimit_app C K
      (HigherCat.Bridge.isWeakEquivalence_toDeloopTower hC _)
      (Bridge.isWeakEquivalence_postcomp_tangleComparison K
        (fun _ _ hc X => Bridge.isWeakEquivalence_desc_tangSequence hc X) C
        fun y => (hC.2 y.1).2.1 _)
  exact ⟨Bridge.isWeakEquivalence_colimitToBord_app k, hLim,
    fun H C hC hd => Bridge.cobordism_hypothesis_of_tangle_hypothesis H (hLim C hC) hC hd⟩

end HigherTangle
