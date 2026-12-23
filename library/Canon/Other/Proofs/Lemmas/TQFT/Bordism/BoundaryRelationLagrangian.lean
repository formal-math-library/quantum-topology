import Canon.Other.Proofs.Lemmas.Algebra.MaslovSum
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.LocalGenerator
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryDuality
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.TQFT.BordismCategory

/-!
# Half lives, half dies

The boundary relation of a bordism of surfaces is Lagrangian. For a cylinder this says that the cup
product form of a surface is non-degenerate, so a bordism carries Lagrangians to Lagrangians.
-/

noncomputable section

namespace Canon

open scoped _root_.Manifold
open CategoryTheory MonoidalCategory

namespace Bordism

variable {X Y : ClosedOrientedManifold 2}

/-- Half lives, half dies: the boundary relation of a bordism of surfaces is Lagrangian. -/
theorem isLagrangian_boundaryRelation (W : Bordism X Y) :
    IsLagrangian (relationForm X.cupForm Y.cupForm) W.boundaryRelation := by
  obtain ⟨zX, zY, c, hI, hμ, hX, hY, hc, hac⟩ := W.exists_isAcyclicOn_capTheory
  exact le_antisymm
    (fun p hp => W.mem_boundaryRelation_of_isAcyclicOn hX hY hc hI hμ hac hp)
    W.boundaryRelation_le_orthogonal

end Bordism

namespace ClosedOrientedManifold

/-- The cup product form of a closed oriented surface is non-degenerate. -/
theorem cupForm_nondegenerate (S : ClosedOrientedManifold 2) : S.cupForm.Nondegenerate := by
  have hrad : ∀ v, (∀ u, S.cupForm u v = 0) → v = 0 := fun v hv => by
    have h : ((v, 0) : RealFirstCohomology S.carrier × RealFirstCohomology S.carrier) ∈
        (Bordism.cylinder (Diffeomorph.refl (𝓡 2) S.carrier _)
          (isOrientationPreserving_id S.orientation)).boundaryRelation := by
      rw [← (Bordism.isLagrangian_boundaryRelation _)]
      intro q _
      show relationForm S.cupForm S.cupForm q (v, 0) = 0
      simp [hv]
    have h := (Bordism.boundaryRelation_cylinder (Diffeomorph.refl (𝓡 2) S.carrier _)
      (isOrientationPreserving_id S.orientation) (v, 0)).1 h
    exact (RealFirstCohomology.map_id_apply v).symm.trans h.symm
  exact ⟨fun v hv => hrad v fun u => by
    rw [← LinearMap.IsAlt.neg S.cupForm_isAlt, hv, neg_zero],
    hrad⟩

end ClosedOrientedManifold

/-- Exchanging the two sides of a Lagrangian relation gives a Lagrangian relation. -/
theorem IsLagrangian.swap {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {ω : LinearMap.BilinForm ℝ V} {ω' : LinearMap.BilinForm ℝ W} {N : Submodule ℝ (V × W)}
    (h : IsLagrangian (relationForm ω ω') N) :
    IsLagrangian (relationForm ω' ω) (N.comap (LinearMap.prod (LinearMap.snd ℝ W V)
      (LinearMap.fst ℝ W V))) := by
  have key : ∀ p q : W × V, relationForm ω' ω p q = -relationForm ω ω' p.swap q.swap :=
    fun p q => by simp [add_comm]
  refine Submodule.ext fun p => ⟨fun hp => ?_, fun hp q hq => ?_⟩
  · show p.swap ∈ N
    rw [← h]
    intro q hq
    show relationForm ω ω' q p.swap = 0
    have := hp q.swap hq
    rw [show relationForm ω' ω q.swap p = 0 ↔ relationForm ω ω' q p.swap = 0 by
      rw [key, neg_eq_zero, Prod.swap_swap]] at this
    exact this
  · show relationForm ω' ω q p = 0
    rw [key, h.apply_eq_zero (show q.swap ∈ N from hq) (show p.swap ∈ N from hp), neg_zero]

namespace Bordism

variable {X Y : ClosedOrientedManifold 2} (W : Bordism X Y)

/-- The image of a Lagrangian under a bordism is Lagrangian. -/
theorem isLagrangian_relationImage {L : Submodule ℝ (RealFirstCohomology X.carrier)}
    (hL : IsLagrangian X.cupForm L) :
    IsLagrangian Y.cupForm (relationImage W.boundaryRelation L) :=
  IsLagrangian.relationImage X.cupForm_isAlt Y.cupForm_isAlt X.cupForm_nondegenerate
    Y.cupForm_nondegenerate W.isLagrangian_boundaryRelation hL

/-- The preimage of a Lagrangian under a bordism is Lagrangian. -/
theorem isLagrangian_relationPreimage {L : Submodule ℝ (RealFirstCohomology Y.carrier)}
    (hL : IsLagrangian Y.cupForm L) :
    IsLagrangian X.cupForm (relationPreimage W.boundaryRelation L) := by
  convert IsLagrangian.relationImage Y.cupForm_isAlt X.cupForm_isAlt Y.cupForm_nondegenerate
    X.cupForm_nondegenerate W.isLagrangian_boundaryRelation.swap hL using 1
  ext v
  simp [mem_relationImage, mem_relationPreimage]

/-- A bordism pushes Lagrangians to Lagrangians. -/
theorem isLagrangian_pushLagrangian {L : Submodule ℝ (RealFirstCohomology X.carrier)}
    (hL : IsLagrangian X.cupForm L) : IsLagrangian Y.cupForm (W.pushLagrangian L) := by
  rw [pushLagrangian_eq]; exact W.isLagrangian_relationImage hL

/-- A bordism pulls Lagrangians back to Lagrangians. -/
theorem isLagrangian_pullLagrangian {L : Submodule ℝ (RealFirstCohomology Y.carrier)}
    (hL : IsLagrangian Y.cupForm L) : IsLagrangian X.cupForm (W.pullLagrangian L) := by
  rw [pullLagrangian_eq]; exact W.isLagrangian_relationPreimage hL

end Bordism

namespace Bord

variable {X Y Z X' Y' : Bord 2}

/-- The boundary relation of a morphism of the bordism category. -/
def boundaryRelation : (X ⟶ Y) →
    Submodule ℝ
      (RealFirstCohomology X.manifold.carrier × RealFirstCohomology Y.manifold.carrier) :=
  Quotient.lift Bordism.boundaryRelation fun _ _ h => Bordism.IsEquivalent.boundaryRelation_eq h

@[simp]
theorem boundaryRelation_homMk (W : Bordism X.manifold Y.manifold) :
    boundaryRelation (homMk W) = W.boundaryRelation := rfl

/-- The boundary relation of a composite is the composite relation. -/
theorem boundaryRelation_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    boundaryRelation (f ≫ g) = relationComp (boundaryRelation f) (boundaryRelation g) := by
  obtain ⟨W, rfl⟩ := homMk_surjective f
  obtain ⟨V, rfl⟩ := homMk_surjective g
  exact W.boundaryRelation_comp V

/-- The boundary relation of a morphism is Lagrangian. -/
theorem isLagrangian_boundaryRelation (f : X ⟶ Y) :
    IsLagrangian (relationForm X.manifold.cupForm Y.manifold.cupForm) (boundaryRelation f) := by
  obtain ⟨W, rfl⟩ := homMk_surjective f
  exact W.isLagrangian_boundaryRelation

end Bord

end Canon

end
