import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.EdgeWeight
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.GluedSigns

/-!
# Weights of glued tangles

Let matrices on the boundary edges of the pieces of a gluing agree with matrices of the glued
surface away from the cut, and let the two matrices over each point of the cut pair to the
exchange of the signs. Then the weight of a glued tangle is the sum of the weights of its pieces
over the compatible states.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {A : Type*} [CommRing A] [Algebra (ZMod 2) A]

namespace Skein.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The weight as a combination of the values of opposite signs. -/
lemma edgeValue_eq_sum_signs (M : EdgeMatrix F A) (α : StatedTangle F) :
    α.edgeValue M = ∑ t : α.End → ℤˣ,
      algebraMap (ZMod 2) A (⟨α.toTangle, t⟩ : StatedTangle F).signValue *
        ∏ p, α.endRow M p (t p) := by
  classical
  by_cases hl : α.numLoops = 0
  swap
  · rw [edgeValue, if_neg hl, Finset.sum_eq_zero]
    intro t _
    rw [signValue, if_neg fun h => hl h.1, map_zero, zero_mul]
  have hrow : ∀ i, rowPairing (α.endRow M (i, false)) (α.endRow M (i, true)) =
      ∑ t : Bool → ℤˣ, if t false = t true then 0 else ∏ b, α.endRow M (i, b) (t b) := by
    intro i
    rw [← Equiv.sum_comp (Equiv.boolArrowEquivProd ℤˣ).symm, Fintype.sum_prod_type]
    simp [rowPairing, mul_comm, add_comm]
  rw [edgeValue, if_pos hl]
  simp only [hrow, Fintype.prod_sum]
  rw [← Equiv.sum_comp (Equiv.curry (Fin α.numArcs) Bool ℤˣ)]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : (⟨α.toTangle, t⟩ : StatedTangle F).HasOppositeSigns
  · rw [signValue, if_pos h, map_one, one_mul, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => if_neg (h.2 i)
  · obtain ⟨i, hi⟩ := not_forall_not.1 fun he => h ⟨hl, fun i => he i⟩
    rw [signValue, if_neg h, map_zero, zero_mul]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi)

end Skein.StatedTangle

namespace SurfaceGluing

variable {S : MarkedSurface} {G : SurfaceGluing S} {α : StatedTangle S.punctured}
  {β : ∀ k, Tangle (G.piece k).punctured} (h : G.IsPreimage α.toTangle β)
  (hG : G.BoundaryOverCutOrBoundary)

/-- The states of the pieces with the signs of the tangle and a sign at each crossing. -/
def crossingState (σ : crossings α β → ℤˣ) (k : Fin G.numPieces) (p : (β k).End) : ℤˣ :=
  Sum.elim α.state (fun x => σ x.1) ((endEquiv h hG).symm ⟨k, p⟩)

omit [CommRing A] [Algebra (ZMod 2) A] in
include h hG in
open scoped Classical in
/-- A compatible state is a sign at each crossing. -/
lemma sum_compatibleStates {M : Type*} [AddCommMonoid M] (F : (∀ k, (β k).End → ℤˣ) → M) :
    ∑ s ∈ G.compatibleStates α β, F s = ∑ σ, F (crossingState h hG σ) := by
  classical
  have hpos : ∀ z, endPosition β (endEquiv h hG z) =
      Sum.elim (fun q => (α.endPoint q).proj) (fun x => x.1.1) z := by
    rintro (q | ⟨x, j⟩)
    exacts [endPosition_endOver h q, endPosition_crossingEnd h hG x j]
  have hcross : ∀ (x : crossings α β) q, x.1 ≠ (α.endPoint q).proj := fun x q e =>
    (Finset.mem_filter.1 x.2).2 ⟨q, e.symm⟩
  have hval : ∀ σ (z : α.End ⊕ crossings α β × Bool),
      crossingState h hG σ (endEquiv h hG z).1 (endEquiv h hG z).2 =
        Sum.elim α.state (fun x => σ x.1) z := fun σ z => by
    show Sum.elim _ _ ((endEquiv h hG).symm (endEquiv h hG z)) = _
    rw [Equiv.symm_apply_apply]
  refine Finset.sum_bij' (fun s _ x => s (crossingEnd h hG x false).1 (crossingEnd h hG x false).2)
    (fun σ _ => crossingState h hG σ) (fun _ _ => Finset.mem_univ _) (fun σ _ => ?_)
    (fun s hs => ?_) (fun σ _ => funext fun x => hval σ (.inr (x, false))) fun s hs => ?_
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k p k' p' e => ?_, fun k p q e => ?_⟩
    · obtain ⟨z, hz⟩ := (endEquiv h hG).surjective ⟨k, p⟩
      obtain ⟨z', hz'⟩ := (endEquiv h hG).surjective ⟨k', p'⟩
      have e' : endPosition β (endEquiv h hG z) = endPosition β (endEquiv h hG z') := by
        rw [hz, hz']; exact e
      rw [hpos, hpos] at e'
      show Sum.elim _ _ ((endEquiv h hG).symm ⟨k, p⟩) = Sum.elim _ _ ((endEquiv h hG).symm ⟨k', p'⟩)
      rw [← hz, ← hz', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases z with q | ⟨x, j⟩ <;> rcases z' with q' | ⟨x', j'⟩
      · exact congrArg α.state (α.endPoint_proj_inj e')
      · exact absurd e'.symm (hcross x' q)
      · exact absurd e' (hcross x q')
      · exact congrArg σ (Subtype.ext e')
    · show Sum.elim _ _ ((endEquiv h hG).symm ⟨k, p⟩) = _
      rw [show (⟨k, p⟩ : Σ k, (β k).End) = endEquiv h hG (.inl q) from eq_endOver h e,
        Equiv.symm_apply_apply]
      rfl
  · obtain ⟨-, hs₁, hs₂⟩ := Finset.mem_filter.1 hs
    funext k p
    obtain ⟨z, hz⟩ := (endEquiv h hG).surjective ⟨k, p⟩
    show Sum.elim _ _ ((endEquiv h hG).symm ⟨k, p⟩) = _
    rw [← hz, Equiv.symm_apply_apply]
    rcases z with q | ⟨x, j⟩
    · exact (hs₂ k p q (show endPosition β ⟨k, p⟩ = _ by rw [← hz, hpos]; rfl)).symm
    · refine hs₁ _ _ k p ?_
      show endPosition β (crossingEnd h hG x false) = endPosition β ⟨k, p⟩
      rw [endPosition_crossingEnd, ← hz, hpos]
      rfl
  · refine congrArg F (funext fun k => funext fun p => ?_)
    obtain ⟨-, hs₁, hs₂⟩ := Finset.mem_filter.1 hs
    obtain ⟨z, hz⟩ := (endEquiv h hG).surjective ⟨k, p⟩
    show _ = Sum.elim _ _ ((endEquiv h hG).symm ⟨k, p⟩)
    rw [← hz, Equiv.symm_apply_apply]
    rcases z with q | ⟨x, j⟩
    · exact hs₂ k p q (show endPosition β ⟨k, p⟩ = _ by rw [← hz, hpos]; rfl)
    · refine (hs₁ _ _ k p ?_).symm
      show endPosition β (crossingEnd h hG x false) = endPosition β ⟨k, p⟩
      rw [endPosition_crossingEnd, ← hz, hpos]
      rfl

include h hG in
/-- The weight of a glued tangle is the sum over the compatible states of the weights of its
pieces. -/
theorem sum_prod_edgeValue (M : ∀ k, EdgeMatrix (G.piece k).punctured A)
    (N : EdgeMatrix S.punctured A)
    (hoff : ∀ k z, (𝓡∂ 2).IsBoundaryPoint z → (𝓡∂ 2).IsBoundaryPoint (G.proj k z) →
      (M k).entry z = N.entry (G.proj k z))
    (hcut : ∀ z w : Σ k, (G.piece k).punctured, z ≠ w → G.proj w.1 w.2 = G.proj z.1 z.2 →
      (𝓡∂ 2).IsBoundaryPoint z.2 → ¬(𝓡∂ 2).IsBoundaryPoint (G.proj z.1 z.2) →
      ∀ t t', ∑ σ : ℤˣ, (M z.1).entry z.2 σ t * (M w.1).entry w.2 σ t' =
        if t' = -t then 1 else 0) :
    ∑ s ∈ G.compatibleStates α β,
        ∏ k, (⟨β k, s k⟩ : StatedTangle (G.piece k).punctured).edgeValue (M k) =
      α.edgeValue N := by
  classical
  rw [sum_compatibleStates h hG]
  let E := endEquiv h hG
  let sv : (∀ k, (β k).End → ℤˣ) → A := fun t =>
    ∏ k, algebraMap (ZMod 2) A (⟨β k, t k⟩ : StatedTangle (G.piece k).punctured).signValue
  let pt : (Σ k, (β k).End) → ℤˣ → ℤˣ → A := fun e =>
    (M e.1).entry ((β e.1).endPoint e.2).proj.1
  -- the weights of the pieces, expanded over signs on all their ends
  have hexp : ∀ σ : crossings α β → ℤˣ,
      ∏ k, (⟨β k, crossingState h hG σ k⟩ : StatedTangle (G.piece k).punctured).edgeValue (M k) =
        ∑ t : ∀ k, (β k).End → ℤˣ, sv t * ((∏ q, pt (E (.inl q)) (α.state q)
          (t (E (.inl q)).1 (E (.inl q)).2)) *
          ∏ x, ∏ j, pt (E (.inr (x, j))) (σ x) (t (E (.inr (x, j))).1 (E (.inr (x, j))).2)) := by
    intro σ
    simp only [StatedTangle.edgeValue_eq_sum_signs, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib]
    refine congrArg (sv t * ·) ?_
    refine (Fintype.prod_sigma' fun k p =>
      pt ⟨k, p⟩ (crossingState h hG σ k p) (t k p)).symm.trans ?_
    refine ((E.prod_comp fun e => pt e (crossingState h hG σ e.1 e.2) (t e.1 e.2)).symm.trans
      (Fintype.prod_sum_type _)).trans ?_
    have hE : ∀ z, crossingState h hG σ (E z).1 (E z).2 = Sum.elim α.state (σ ·.1) z := fun z => by
      show Sum.elim _ _ (E.symm (E z)) = _
      rw [Equiv.symm_apply_apply]
    congr 1
    · refine Finset.prod_congr rfl fun q _ => ?_
      exact congrArg (fun a => pt (E (.inl q)) a _) (hE (.inl q))
    · refine (Fintype.prod_prod_type _).trans
        (Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun j _ => ?_)
      exact congrArg (fun a => pt (E (.inr (x, j))) a _) (hE (.inr (x, j)))
  simp only [hexp]
  rw [Finset.sum_comm]
  -- at each crossing the signs are summed to opposite ones
  have hx : ∀ x t t', ∑ σ : ℤˣ, pt (E (.inr (x, false))) σ t * pt (E (.inr (x, true))) σ t' =
      if t' = -t then 1 else 0 := by
    intro x
    have h0 := endPosition_crossingEnd h hG x false
    have h1 := endPosition_crossingEnd h hG x true
    refine hcut ⟨_, ((β _).endPoint (E (.inr (x, false))).2).proj.1⟩
      ⟨_, ((β _).endPoint (E (.inr (x, true))).2).proj.1⟩ (fun e => ?_)
      (congrArg Prod.fst (h1.trans h0.symm)) ((β _).isTangleBand.end_boundary _ _) fun hb => ?_
    · have hsnd := congrArg Prod.snd (h0.trans h1.symm)
      have hinj : Injective fun e : Σ k, (β k).End =>
          ((⟨e.1, ((β e.1).endPoint e.2).proj.1⟩ : Σ k, (G.piece k).punctured),
            (endPosition β e).2) := by
        rintro ⟨k, p⟩ ⟨k', p'⟩ e
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
        obtain rfl : k = k' := congrArg Sigma.fst e₁
        exact congrArg _ ((β k).endPoint_injective (Prod.ext (by simpa using e₁) e₂))
      have : E (.inr (x, false)) = E (.inr (x, true)) := hinj (Prod.ext e hsnd)
      simpa using E.injective this
    · obtain ⟨q, hq⟩ := α.exists_endPoint_of_mem_support
        (show G.framedProj _ ((β _).endPoint (E (.inr (x, false))).2) ∈ α.support from
          (h _).subset ((β _).endPoint_mem_support _)) hb
      exact (Finset.mem_filter.1 x.2).2 ⟨q, (congrArg (·.proj) hq).trans h0⟩
  have hsum : ∀ t : crossings α β → Bool → ℤˣ,
      ∑ σ : crossings α β → ℤˣ, ∏ x, ∏ j, pt (E (.inr (x, j))) (σ x) (t x j) =
        ∏ x, if t x true = -t x false then 1 else 0 := fun t => by
    refine (Fintype.prod_sum fun x σ => ∏ j, pt (E (.inr (x, j))) σ (t x j)).symm.trans
      (Finset.prod_congr rfl fun x _ => ?_)
    refine (Finset.sum_congr rfl fun σ _ => ?_).trans (hx x (t x false) (t x true))
    rw [Fintype.prod_bool, mul_comm]
  simp only [← Finset.mul_sum, hsum]
  -- signs on all ends are signs on the ends of the tangle and at the crossings
  let P : (α.End → ℤˣ) × (crossings α β × Bool → ℤˣ) ≃ ∀ k, (β k).End → ℤˣ :=
    ((Equiv.sumArrowEquivProdArrow _ _ ℤˣ).symm.trans (E.arrowCongr (Equiv.refl ℤˣ))).trans
      (Equiv.piCurry fun _ _ => ℤˣ)
  have hP : ∀ p z, P p (E z).1 (E z).2 = Sum.elim p.1 p.2 z := fun p z => by
    show Sum.elim p.1 p.2 (E.symm (E z)) = _
    rw [Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp P, Fintype.sum_prod_type, StatedTangle.edgeValue_eq_sum_signs]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [hP, Sum.elim_inl, Sum.elim_inr]
  have hq : ∀ q, pt (E (.inl q)) (α.state q) = α.endRow N q := fun q => by
    have he : endPosition β (E (.inl q)) = _ := endPosition_endOver h q
    have hp : G.proj _ ((β _).endPoint (E (.inl q)).2).proj.1 = (α.endPoint q).proj.1 :=
      congrArg Prod.fst he
    refine congrArg (· (α.state q)) ((hoff _ _ ((β _).isTangleBand.end_boundary _ _) ?_).trans
      (congrArg N.entry hp))
    exact hp ▸ α.isTangleBand.end_boundary q.1 q.2
  simp only [hq, ← mul_assoc]
  let u : (crossings α β → Bool) → crossings α β × Bool → ℤˣ := fun c x =>
    if x.2 = c x.1 then 1 else -1
  have hu : Injective u := fun c c' e => funext fun x => by
    have := congrFun e (x, c x)
    by_contra hne
    simp [u, hne] at this
  calc _ = ∑ c, sv (P (τ, u c)) * ∏ q, α.endRow N q (τ q) := by
        refine ((Finset.sum_congr rfl fun c _ => ?_).trans (Fintype.sum_of_injective u hu
          (fun c => (sv (P (τ, u c)) * ∏ q, α.endRow N q (τ q)) *
            ∏ x, if u c (x, true) = -u c (x, false) then 1 else 0) _ (fun v hv => ?_)
          fun c => rfl)).symm
        · rw [Finset.prod_eq_one fun x _ => if_pos (by cases hc : c x <;> simp [u, hc]), mul_one]
        · obtain ⟨x, hne⟩ : ∃ x, v (x, true) ≠ -v (x, false) := by
            by_contra! hall
            refine hv ⟨fun x => decide (v (x, true) = 1), funext fun z => ?_⟩
            obtain ⟨x, j⟩ := z
            rcases Int.units_eq_one_or (v (x, false)) with e | e <;> cases j <;>
              simp [u, hall x, e]
          exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hne))
    _ = _ := by
      rw [← Finset.sum_mul]
      refine congrArg (· * _) ?_
      rw [← sum_prod_signValue h hG τ, map_sum]
      simp only [map_prod]
      rfl

end SurfaceGluing

end Canon

end
