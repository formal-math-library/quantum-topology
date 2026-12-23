/-
Two odd parts of one component give two of the whole.
-/
import Canon.KnotFloer.Proofs.Fibred.TwoPartsUnion
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowUnion
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.TwoPartsTransfer

/-!
# Two parts on the union of the components

If one component of a sutured manifold is a piece with two odd parts and every component has a
flow model, the manifold is a copy of a side of one closed manifold with two odd parts: an odd
part together with the isolated states of the other components is an odd part.

## Main results

* `FarFloer.Sutured.hasTwoParts_sumElim`
* `FarFloer.Sutured.exists_sideCopy_hasTwoParts_of_components`
-/

noncomputable section

open Set Filter Function Topology TopologicalSpace
open Canon Canon.Sutured FarFloer.FibredDetection FarFloer.Sutured.TautFlow
open scoped Manifold ContDiff

namespace FarFloer.Sutured

variable {N₁ N₂ : Type} [TopologicalSpace N₁] [T2Space N₁] [CompactSpace N₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁] [IsManifold (𝓡 3) ∞ N₁]
  [TopologicalSpace N₂] [T2Space N₂] [CompactSpace N₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂] [IsManifold (𝓡 3) ∞ N₂]
  {o₁ : Manifold.Orientation (𝓡 3) N₁} {o₂ : Manifold.Orientation (𝓡 3) N₂}
  {h₁ s₁ : N₁ → ℝ} {h₂ s₂ : N₂ → ℝ}

/-- Two parts on one manifold and an isolated flow on another give two parts on their disjoint
union. -/
theorem hasTwoParts_sumElim [Nonempty N₁] [Nonempty N₂] (hh₁ : Chartwise.IsCompactSide h₁)
    (hh₂ : Chartwise.IsCompactSide h₂) (hs₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s₂) (H₁ : HasTwoParts o₁ h₁ s₁)
    (H₂ : HasIsolatedFlow o₂ h₂ s₂) :
    HasTwoParts (o₁.sum o₂) (Sum.elim h₁ h₂) (Sum.elim s₁ s₂) := by
  have hleft : HasTwoParts (o₁.sum o₂) (Sum.elim h₁ fun _ => -1) (Sum.elim s₁ s₂) :=
    let ⟨hi, hd, ho, hsub, himage, heq⟩ := retraction_left (Classical.arbitrary N₁)
    hasTwoParts_of_embedding (hh₁.contMDiff.continuous.sumElim continuous_const) isOpen_range_inl
      hi hd ho hsub himage heq H₁
  refine Transfers.hasTwoParts ?_ hleft
  have h := transfers_of_disjoint (o := o₁.sum o₂) (ι := Bool) (C := fun _ => 1)
    (hh₁.contMDiff.continuous.sumElim hh₂.contMDiff.continuous) (hs₁.sumElim hs₂)
    (H := fun b => bif b then Sum.elim h₁ (fun _ => -1) else Sum.elim (fun _ => -1) h₂)
    (h := Sum.elim h₁ h₂) (fun b => ?_) ?_ ?_ ?_ (fun _ => one_pos) true ?_
  · simpa only [one_mul, cond_true] using h
  · have hneg : ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X],
        Chartwise.IsCompactSide fun _ : X => (-1 : ℝ) := fun X _ _ =>
      ⟨contMDiff_const, fun y hy => absurd hy (by norm_num),
        by simp only [show ¬(0 : ℝ) ≤ -1 by norm_num, ofPred_false, isCompact_empty]⟩
    cases b
    exacts [isCompactSide_sumElim (hneg N₁) hh₂, isCompactSide_sumElim hh₁ (hneg N₂)]
  · rintro (_ | _) (_ | _) hne
    all_goals first
      | exact absurd rfl hne
      | refine disjoint_left.2 fun y ha hb => ?_
        rcases y with y | y <;> simp at ha hb <;> linarith
  · ext (y | y) <;> simp
  · rintro (_ | _) (y | y) hy
    · simp at hy
      linarith
    · exact eventually_of_mem (isOpen_range_inr.mem_nhds (mem_range_self y))
        (by rintro - ⟨z, rfl⟩; rfl)
    · exact eventually_of_mem (isOpen_range_inl.mem_nhds (mem_range_self y))
        (by rintro - ⟨z, rfl⟩; rfl)
    · simp at hy
      linarith
  · rintro (_ | _) hne
    · simp only [one_mul]
      exact hasIsolatedFlow_sumElim_right hh₂.contMDiff.continuous H₂
    · exact absurd rfl hne

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}

/-- **Two parts of one component.** If every component of a sutured manifold without tori has a
flow model and one is a piece with two odd parts, the manifold is a copy of a side of a closed
oriented manifold with two odd parts. -/
theorem exists_sideCopy_hasTwoParts_of_components (hT : γ.tori = ∅)
    (H : ∀ x : M, HasFlowModelOn γ (connectedComponent x)) (x₀ : M) (U : Opens M)
    [CompactSpace U] (hU : IsClosed (U : Set M)) (hUx : (U : Set M) = connectedComponent x₀)
    {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N} {P : Piece N} {e : U → N}
    (hm : (restrictPart γ U hU).IsPieceModel P e)
    (ho : ∀ x, (𝓡∂ 3).IsInteriorPoint x → (o.restrictOpens U).PreservesAt oN e x)
    (h2 : HasTwoParts oN P.height P.sign) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N) (h s : N → ℝ) (e : M → N),
      Chartwise.IsCompactSide h ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s ∧
        γ.IsSideCopy oN h s e ∧ HasTwoParts oN h s := by
  classical
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents M)
  obtain ⟨g, hg⟩ := exists_isModelOn_of_pieceModel U hU ⟨x₀, hUx ▸ mem_connectedComponent⟩ hm ho
  set S := Finset.univ.erase (ConnectedComponents.mk x₀)
  have hrest : ConnectedComponents.mk ⁻¹' (S : Set (ConnectedComponents M)) = (U : Set M)ᶜ := by
    ext x
    rw [hUx, ← connectedComponents_preimage_singleton (x := x₀)]
    simp [S]
  rcases S.eq_empty_or_nonempty with hS | hS
  · have huniv : (U : Set M) = univ := by
      rw [← compl_empty_iff, ← hrest, hS]
      simp
    rw [huniv] at hg
    exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oN,
      P.height, P.sign, g, P.isCompactSide, P.contMDiff_sign, hg.isSideCopy hT, h2⟩
  obtain ⟨N₂, _, _, _, _, _, o₂, h₂, s₂, e₂, hh₂, hs₂, m₂, F₂⟩ := hasFlowModelOn_preimage H S hS
  rw [hrest] at m₂
  have : Nonempty N := ⟨g x₀⟩
  have : Nonempty N₂ := ⟨e₂ x₀⟩
  have m := hg.union (U := (U : Set M)) U.2 hU.isOpen_compl disjoint_compl_right m₂
  rw [union_compl_self] at m
  exact ⟨N ⊕ N₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    oN.sum o₂, _, _, _, isCompactSide_sumElim P.isCompactSide hh₂, P.contMDiff_sign.sumElim hs₂,
    m.isSideCopy hT, hasTwoParts_sumElim P.isCompactSide hh₂ P.contMDiff_sign hs₂ h2 F₂⟩

end FarFloer.Sutured

end
