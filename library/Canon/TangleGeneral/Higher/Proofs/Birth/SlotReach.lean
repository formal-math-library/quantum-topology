import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach

/-!
# Discrete values along reached deformations

A map to a discrete set takes the same value on the two ends of a deformation of data, so it takes
on each datum of the new middle of the part at the births the value on what a deformation reached
from the squeeze makes of it at the end.  The slots of the middle are such maps.

## Main results

* `TangleGeneral.Higher.SimplexData.Stage.app_deform_one_eq_of_chain`: along chains.
* `TangleGeneral.Higher.app_deform_one_eq_of_isReached_birthNewSqueeze`: **after the squeeze.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

/-- **A map to a discrete set is constant along chains from the identity.** -/
theorem SimplexData.Stage.app_deform_one_eq_of_chain {X : SSet.{0}} {S : SimplexData X} {N : ℕ}
    (Φ : Fin (N + 1) → S.Stage)
    (h₀ : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((Φ 0).deform (fun _ ↦ 0) D) = S.toSimplex D)
    (hjoin : ∀ (i : Fin N) (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((Φ i.castSucc).deform (fun _ ↦ 1) D) =
        S.toSimplex ((Φ i.succ).deform (fun _ ↦ 0) D))
    {T : Type} (q : X ⟶ Canon.discreteSSet T) {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    q.app L (S.toSimplex ((Φ (Fin.last N)).deform (fun _ ↦ 1) D)) =
      q.app L (S.toSimplex D) := by
  have h := HomotopyClass.mk_comp_congr_left (SimplexData.Stage.mk_id_eq_of_chain Φ h₀ hjoin) q
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((eq_of_homotopyClass_mk_eq_discrete h).symm.trans (Category.id_comp q)) L) (S.toSimplex D)
  exact ((congrArg (q.app L) ((Φ (Fin.last N)).deformed_eq rfl fun _ ↦ 1)).symm.trans e :)

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {G G₀ : MarkCondition k (n + 1) (Mark k n)}
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hQ : IsOpenCondition Q)
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B) (hn : 1 ≤ n)
  (hG : IsGoodOffHorizontal π G)
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π G₀).IsCentreCondition P}
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (h : IsCentredStep (newMarking π G₀) (oneNewSub π G hP))
  (T : SimplexData ((birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
    ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet))

/-- **A map to a discrete set has on what a deformation reached from the squeeze makes of a datum
its value on the datum.** -/
theorem app_deform_one_eq_of_isReached_birthNewSqueeze {last : T.Stage}
    (hreach : SimplexData.Stage.IsReached (birthNewSqueeze hπ hQ hB hn hG hBP h T) last)
    {U : Type}
    (q : ((birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
      ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet) ⟶ Canon.discreteSSet U)
    {L : SimplexCategoryᵒᵖ} (D : T.Data L) :
    q.app L (T.toSimplex (last.deform (fun _ ↦ 1) D)) = q.app L (T.toSimplex D) := by
  obtain ⟨c, Ψ, rfl, hjoin₀, hjoin⟩ := hreach
  have := SimplexData.Stage.app_deform_one_eq_of_chain
    (birthStages hπ hQ hB hn hG hBP h T Ψ)
    (birthStages_zero hπ hQ hB hn hG hBP h T Ψ)
    (birthStages_join hπ hQ hB hn hG hBP h T Ψ hjoin₀ hjoin) q D
  rwa [show birthStages hπ hQ hB hn hG hBP h T Ψ (Fin.last (c + 3)) = Ψ (Fin.last c) from rfl]
    at this

end TangleGeneral.Higher

end
