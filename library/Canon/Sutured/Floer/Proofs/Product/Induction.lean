/-
Down a hierarchy the germs of a piece without two odd parts are onto.
-/
import Canon.KnotFloer.Proofs.Fibred.PairSheets
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Induction
import Canon.Sutured.Floer.Proofs.Product.OppositeDescent
import Canon.Sutured.Floer.Proofs.Product.Rigidity

/-!
# Germs onto without two odd parts

Isolated flows pass back along every good sheet, and two odd parts of a child give two of its
piece.  In a piece without two the opposite classes of the descent are opposite on the whole
piece, so the germs along the edge are onto if they are in the pieces without stages.

## Main results

* `FarFloer.Sutured.isGermOnto_of_children`
* `FarFloer.Sutured.hasIsolatedFlow_and_isGermOnto_of_base`
-/

noncomputable section

open Set Filter Topology Canon Canon.Sutured Canon.Sutured.Piece FarFloer.FibredDetection
open scoped Manifold ContDiff

namespace FarFloer.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {P : Piece N}

/-- **The step of the descent.**  The children of two good sheets of opposite classes on the edge
give a piece an isolated flow and, if it has no two odd parts, germs onto. -/
theorem isGermOnto_of_children {φ ψ : N → ℂ} (hE : P.HasEdgeSutures) (hf : P.filled = ∅)
    (hg : IsGoodSheet P φ) (hg' : IsGoodSheet P ψ) (hr : P.HasReachingRim φ)
    (hr' : P.HasReachingRim ψ)
    (hl : HasLiftOn (fun x => sheetClass φ x * sheetClass ψ x) P.edge)
    (H : ∀ Q, P.IsChild φ Q ∨ P.IsChild ψ Q → Q.IsTaut ∧ Q.sutures.Nonempty ∧
      (HasIsolatedFlow o Q.height Q.sign ∧
        (¬ HasTwoParts o Q.height Q.sign → IsGermOnto Q.height Q.sign))) :
    HasIsolatedFlow o P.height P.sign ∧
      (¬ HasTwoParts o P.height P.sign → IsGermOnto P.height P.sign) := by
  refine ⟨TautFlow.hasIsolatedFlow_of_children hg.1 hg.2.1 hr hf fun Q hQ =>
    (H Q (.inl hQ)).2.2.1, fun hno => ?_⟩
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨ε, -, hε⟩ := hg.1.exists_isAdmissibleWidth one_pos
  obtain ⟨η, -, hη⟩ := hg'.1.exists_isAdmissibleWidth one_pos
  have hflow : ∀ P', P.IsChildOfWidth φ ε P' → HasIsolatedFlow o P'.height P'.sign :=
    fun P' hP' => (H P' (.inl ⟨ε, hP'⟩)).2.2.1
  have hflow' : ∀ P', P.IsChildOfWidth ψ η P' → HasIsolatedFlow o P'.height P'.sign :=
    fun P' hP' => (H P' (.inr ⟨η, hP'⟩)).2.2.1
  have hnull : IsNullSheet P (φ * ψ) :=
    isNullSheet_mul_of_not_hasTwoParts hg.1 hg'.1 hg.2.1 hr hε hflow hno hl
  refine isGermOnto_of_sheets (isOrientableManifold_of_manifoldOrientation o.toOther) hE hf hno
    hg.1 hg'.1 hg.2.1 hg'.2.1 hr hnull hε hη (fun χ hχ Q hQ => ?_)
    (fun P' hP' => ⟨hflow P' hP', (H P' (.inl ⟨ε, hP'⟩)).2.2.2 fun h =>
      hno (hasTwoParts_of_child hg.1 hg.2.1 hr hP' hflow h)⟩)
    fun P' hP' => (H P' (.inr ⟨η, hP'⟩)).2.2.2 fun h =>
      hno (hasTwoParts_of_child hg'.1 hg'.2.1 hr' hP' hflow' h)
  obtain ⟨h1, h2, -⟩ := H Q (by rcases hχ with rfl | rfl; exacts [.inl hQ, .inr hQ])
  exact ⟨h1, h2⟩

/-- **Isolated flows and germs down a hierarchy.**  A taut piece with bounded chains of stages has
an isolated flow and, if it has no two odd parts, germs onto, when the pieces without stages
have. -/
theorem hasIsolatedFlow_and_isGermOnto_of_base (hP : P.IsTaut) (hE : P.HasEdgeSutures)
    (hf : P.filled = ∅) (hne : P.side ≠ univ) (hr : Chartwise.DiscsRetreat univ P.side)
    (hL : ∃ L, ∀ n, P.HasChain n → n ≤ L)
    (base : ∀ Q : Piece N, Q.IsTaut → Q.HasEdgeSutures → Q.filled = ∅ → Q.side ≠ univ →
      Chartwise.DiscsRetreat univ Q.side → (∀ n, ¬ Q.HasChain n) →
        HasIsolatedFlow o Q.height Q.sign ∧
          (¬ HasTwoParts o Q.height Q.sign → IsGermOnto Q.height Q.sign)) :
    HasIsolatedFlow o P.height P.sign ∧
      (¬ HasTwoParts o P.height P.sign → IsGermOnto P.height P.sign) :=
  property_of_oppositeDescent o.toOther
    (C := fun R => HasIsolatedFlow o R.height R.sign ∧
      (¬ HasTwoParts o R.height R.sign → IsGermOnto R.height R.sign))
    base (fun _ _ _ _ hE hf hg hg' hr hr' _ _ hl H =>
      isGermOnto_of_children hE hf hg hg' hr hr' hl H)
    hP hE hf hne hr hL

end FarFloer.Sutured

end
