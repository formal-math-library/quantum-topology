import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.PieceGluing.Close
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.PieceGluing.Join
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.PieceGluing.Reverse
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime

/-!
# Pieces glue to a tangle

Loops and paths of framed points, some ends of which are glued in pairs, make up a tangle with
the same framed points whose ends are the free ends of the paths: the glued pairs are joined one
after another, and when none is left every path becomes an arc.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Pieces

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {κ ι : Type} [Fintype κ] [Fintype ι] {P : Pieces F κ ι}

/-- Pieces without glued ends are a tangle. -/
lemma IsValid.exists_tangle_of_unglued (h : P.IsValid) (h0 : P.glued = ∅) :
    ∃ T : Tangle F, T.support = P.support ∧ range T.endPoint = P.freePoints := by
  classical
  let eκ := (Fintype.equivFin κ).symm
  let eι := (Fintype.equivFin ι).symm
  have hfree : ∀ e : ι × Bool, e ∉ P.glued := fun e => by simp [h0]
  let arc : Fin (Fintype.card ι) → ℝ → FramedPoint F := fun a t =>
    P.piece (eι a) (0 + P.len (eι a) * t)
  have hmem : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, 0 + P.len (eι a) * t ∈ Icc 0 (P.len (eι a)) := fun a t ht =>
    ⟨by rw [zero_add]; exact mul_nonneg (h.len_pos _).le ht.1,
      by rw [zero_add]; exact mul_le_of_le_one_right (h.len_pos _).le ht.2⟩
  have hband : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, IsBandWithinAt (arc a) (Icc 0 1) t := fun a t ht =>
    (h.band (eι a) _ (hmem a t ht)).comp_affine (h.len_pos _).ne' fun τ hτ => hmem a τ hτ
  have hend : ∀ a b, arc a (endTime b) = P.endPt (eι a, b) := fun a b => by
    cases b <;> simp [arc, endTime, endPt, endPar]
  have hinj : ∀ a b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (arc a s).proj = (arc b t).proj → a = b ∧ s = t := by
    intro a b s hs t ht e
    rcases h.injective _ _ _ (hmem a s hs) _ (hmem b t ht) e with ⟨e1, e2⟩ | ⟨e', he', -⟩
    · obtain rfl : a = b := eι.injective e1
      exact ⟨rfl, mul_left_cancel₀ (h.len_pos (eι a)).ne' (add_left_cancel e2)⟩
    · exact absurd he' (hfree e')
  refine ⟨⟨Fintype.card κ, Fintype.card ι, fun k => P.loop (eκ k), arc,
    { loops := ⟨fun k t => contMDiffWithinAt_univ.1 (h.loop_band (eκ k) t).1,
        fun k => h.loop_periodic _, fun k l s t e => ?_, fun k t => ?_⟩
      smooth := fun a t ht => (hband a t ht).1
      injective := hinj
      disjoint := fun k a s t ht => h.disjoint _ _ s _ (hmem a t ht)
      loop_height := fun k => h.loop_height _
      arc_height := fun a t ht => h.height _ _ (hmem a t ht)
      loop_interior := fun k => h.loop_interior _
      arc_interior := fun a t ht => h.interior (eι a) _ (hmem a t (Ioo_subset_Icc_self ht))
        fun b _ e => ?_
      end_boundary := fun a b => by rw [hend]; exact h.free_boundary _ (hfree _)
      transverse := fun a b => ?_
      independent := fun a t ht => ?_
      vertical := fun a b => by rw [hend]; exact h.free_vertical _ (hfree _)
      heights_ne := fun p q hpq hs => by
        rw [hend, hend] at hs ⊢
        exact h.free_heights _ (hfree _) _ (hfree _)
          (fun e => hpq (Prod.ext (eι.injective (congrArg Prod.fst e)) (congrArg Prod.snd e :))) hs
              }⟩,
    ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := h.loop_injective _ _ s t e
    exact ⟨eκ.injective e1, e2⟩
  · obtain ⟨v, hv, hi⟩ := (h.loop_band (eκ k) t).2
    rw [curveVelocity, (hasMFDerivWithinAt_univ.1 hv).mfderiv]
    exact hi
  · have hL := h.len_pos (eι a)
    cases b <;> simp only [endPar, cond_true, cond_false, zero_add] at e
    · exact (_root_.mul_pos hL ht.1).ne' e
    · exact (mul_lt_of_lt_one_right hL ht.2).ne e
  · obtain ⟨v, hv, hi⟩ := (hband a _ (endTime_mem b)).2
    have hu := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_Icc zero_lt_one _ (endTime_mem b))
    rw [arcVelocity, hv.mfderivWithin hu]
    obtain ⟨-, w, hw, -⟩ := h.band (eι a) _ (h.endPar_mem (eι a, b))
    have hn := h.free_transverse (eι a, b) (hfree _) w hw
    have hd : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun τ => 0 + P.len (eι a) * τ) (Icc 0 1) (endTime b)
        (P.len (eι a) • ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
        (((hasFDerivAt_id _).const_mul _).const_add _).hasFDerivWithinAt
    have ht' : P.endPar (eι a, b) = 0 + P.len (eι a) * endTime b := by
      cases b <;> simp [endPar, endTime]
    rw [ht'] at hw
    have hc := HasMFDerivWithinAt.comp (g := fun u => (P.piece (eι a) u).proj)
      (f := fun τ => 0 + P.len (eι a) * τ) _ hw hd fun τ hτ => hmem a τ hτ
    have hvw : v 1 = P.len (eι a) • w 1 := (DFunLike.congr_fun (hu.eq hv hc) (1 : ℝ)).trans (by
      show w ((P.len (eι a) • ContinuousLinearMap.id ℝ ℝ) 1) = _
      simp [← map_smul])
    show (v 1).1 0 ≠ 0
    rw [hvw]
    simpa using mul_ne_zero (h.len_pos (eι a)).ne' hn
  · obtain ⟨v, hv, hi⟩ := (hband a t ht).2
    rw [arcVelocity, hv.mfderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht))]
    exact hi
  · refine congrArg₂ (· ∪ ·) (eκ.surjective.iUnion_comp fun k => range (P.loop k)) ?_
    have himg : ∀ a, arc a '' Icc 0 1 = P.piece (eι a) '' Icc 0 (P.len (eι a)) := fun a => by
      show (fun t => P.piece (eι a) (0 + P.len (eι a) * t)) '' _ = _
      rw [← image_image (P.piece (eι a)) (fun t => 0 + P.len (eι a) * t)]
      simp only [zero_add]
      rw [image_mul_left_Icc (h.len_pos _).le zero_le_one, mul_zero, mul_one]
    show ⋃ a, arc a '' Icc 0 1 = _
    rw [funext himg]
    exact eι.surjective.iUnion_comp fun i => P.piece i '' Icc 0 (P.len i)
  · ext z
    simp only [mem_range, freePoints, mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨p, hp⟩ => ⟨_, hfree _, (hend p.1 p.2).symm.trans hp⟩,
      fun ⟨e, _, he⟩ => ⟨(eι.symm e.1, e.2), ?_⟩⟩
    show arc (eι.symm e.1) (endTime e.2) = z
    rw [hend, eι.apply_symm_apply]
    exact he

/-- Valid pieces glue to a tangle with the same framed points, whose ends are the free ends. -/
theorem IsValid.exists_tangle (h : P.IsValid) :
    ∃ T : Tangle F, T.support = P.support ∧ range T.endPoint = P.freePoints := by
  classical
  induction hn : P.glued.card using Nat.strong_induction_on generalizing κ ι with
  | _ n ih =>
    rcases P.glued.eq_empty_or_nonempty with h0 | ⟨e, he⟩
    · exact h.exists_tangle_of_unglued h0
    obtain ⟨i, b⟩ := e
    have hp := h.partner_partner _ he
    have hne := h.partner_ne _ he
    have hm := h.partner_mem _ he
    generalize hq : P.partner (i, b) = q at hp hne hm
    obtain ⟨j, c⟩ := q
    by_cases hij : i = j
    · subst hij
      have hcb : (i, true) ∈ P.glued ∧ P.partner (i, true) = (i, false) := by
        cases b <;> cases c <;> simp_all
      obtain ⟨T, hT, hT'⟩ := ih _ (hn ▸ card_glued_close hcb.1)
        (h.close hcb.1 hcb.2) rfl
      exact ⟨T, hT.trans (support_close h hcb.1 hcb.2),
        hT'.trans (freePoints_close h hcb.1 hcb.2)⟩
    · let r : ι → Bool := fun k => if k = i then !b else if k = j then c else false
      have hr : turnEnd r (i, true) = (i, b) ∧ turnEnd r (j, false) = (j, c) := by
        simp [turnEnd, r, Ne.symm hij]
      have he' : (i, true) ∈ (P.reverse r).glued := by rw [mem_glued_reverse, hr.1]; exact he
      have hp' : (P.reverse r).partner (i, true) = (j, false) := by
        show turnEnd r (P.partner (turnEnd r (i, true))) = _
        rw [hr.1, hq, ← hr.2, turnEnd_turnEnd]
      have h' := h.reverse r
      obtain ⟨T, hT, hT'⟩ := ih _ (by
          rw [← hn, ← card_glued_reverse P r]
          exact card_glued_join (hij := hij) he') (h'.join he' hp' (hij := hij)) rfl
      exact ⟨T, hT.trans ((support_join h' he' hp').trans (support_reverse P r)),
        hT'.trans ((freePoints_join h' he' hp').trans (freePoints_reverse P r))⟩

end Canon.Skein.Pieces

end
