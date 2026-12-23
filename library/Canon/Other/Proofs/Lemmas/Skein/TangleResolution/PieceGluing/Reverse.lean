import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.PieceGluing.Basic

/-!
# Turning pieces round

Some of the paths of a family of pieces may be run backwards; their two ends change places.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Pieces

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {κ ι : Type} [DecidableEq ι] (P : Pieces F κ ι) (r : ι → Bool)

/-- An end of the turned pieces is one of the old pieces. -/
def turnEnd (e : ι × Bool) : ι × Bool := (e.1, xor (r e.1) e.2)

omit [DecidableEq ι] in
@[simp] lemma turnEnd_turnEnd (e : ι × Bool) : turnEnd r (turnEnd r e) = e := by
  obtain ⟨i, b⟩ := e
  cases h : r i <;> simp [turnEnd, h]

omit [DecidableEq ι] in
lemma turnEnd_injective : Function.Injective (turnEnd r) := fun a b h => by
  simpa using congrArg (turnEnd r) h

/-- The pieces with the paths selected by `r` run backwards. -/
def reverse : Pieces F κ ι where
  loop := P.loop
  piece i t := P.piece i (cond (r i) (P.len i - t) t)
  len := P.len
  glued := P.glued.image (turnEnd r)
  partner e := turnEnd r (P.partner (turnEnd r e))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The glued ends of the turned pieces. -/
@[simp] lemma mem_glued_reverse {e : ι × Bool} :
    e ∈ (P.reverse r).glued ↔ turnEnd r e ∈ P.glued := by
  simp only [reverse, Finset.mem_image]
  exact ⟨fun ⟨a, ha, h⟩ => h ▸ by simpa using ha, fun h => ⟨_, h, turnEnd_turnEnd r e⟩⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Turning keeps the number of glued ends. -/
lemma card_glued_reverse : (P.reverse r).glued.card = P.glued.card :=
  Finset.card_image_of_injective _ (turnEnd_injective r)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The point at an end of the turned pieces. -/
lemma endPt_reverse (e : ι × Bool) : (P.reverse r).endPt e = P.endPt (turnEnd r e) := by
  obtain ⟨i, b⟩ := e
  cases h : r i <;> cases b <;> simp [endPt, endPar, reverse, turnEnd, h]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Reading outwards commutes with turning. -/
lemma outward_reverse (e : ι × Bool) : (P.reverse r).outward e = P.outward (turnEnd r e) := by
  funext τ
  obtain ⟨i, b⟩ := e
  cases h : r i <;> cases b <;>
    simp only [outward, reverse, turnEnd, h, cond_true, cond_false, Bool.bne_true, Bool.bne_false,
      Bool.not_false, Bool.not_true] <;> congr 1 <;> ring

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The turned pieces have the same framed points. -/
lemma support_reverse : (P.reverse r).support = P.support := by
  refine congrArg ((⋃ k, range (P.loop k)) ∪ ·) (iUnion_congr fun i => ?_)
  cases h : r i
  · simp [reverse, h]
  · simp only [reverse, h, cond_true]
    rw [← image_image (P.piece i) (fun t => P.len i - t), image_const_sub_Icc, sub_self, sub_zero]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Turning keeps the free points. -/
lemma freePoints_reverse : (P.reverse r).freePoints = P.freePoints := by
  ext z
  simp only [freePoints, mem_image, mem_ofPred_eq, mem_glued_reverse, endPt_reverse]
  exact ⟨fun ⟨e, he, h⟩ => ⟨_, he, h⟩, fun ⟨e, he, h⟩ => ⟨turnEnd r e, by simpa using he,
    by simpa using h⟩⟩

variable {P}

omit [DecidableEq ι] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The time of a turned time, as an affine function of it. -/
lemma cond_sub_eq (i : ι) (t : ℝ) :
    cond (r i) (P.len i - t) t = cond (r i) (P.len i) 0 + cond (r i) (-1) 1 * t := by
  cases r i <;> simp; ring

omit [DecidableEq ι] in
lemma cond_sign_ne_zero (i : ι) : cond (r i) (-1 : ℝ) 1 ≠ 0 := by cases r i <;> norm_num

omit [DecidableEq ι] [IsManifold (𝓡∂ 2) ∞ F] in
lemma cond_sub_mem {i : ι} {t : ℝ} (h : t ∈ Icc 0 (P.len i)) :
    cond (r i) (P.len i - t) t ∈ Icc 0 (P.len i) := by
  cases r i <;> simp only [cond_true, cond_false] <;> [exact h;
    exact ⟨by linarith [h.2], by linarith [h.1]⟩]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The time of an end of the turned pieces is turned to that of the old end. -/
lemma endPar_turnEnd (e : ι × Bool) :
    P.endPar (turnEnd r e) = cond (r e.1) (P.len e.1 - (P.reverse r).endPar e)
      ((P.reverse r).endPar e) := by
  obtain ⟨i, b⟩ := e
  cases h : r i <;> cases b <;> simp [endPar, reverse, turnEnd, h]

/-- Turned pieces are valid. -/
theorem IsValid.reverse (h : P.IsValid) : (P.reverse r).IsValid := by
  have hback : ∀ i t, cond (r i) (P.len i - cond (r i) (P.len i - t) t)
      (cond (r i) (P.len i - t) t) = t := fun i t => by cases r i <;> simp
  have hpar : ∀ e : ι × Bool, (P.reverse r).endPar e =
      cond (r e.1) (P.len e.1 - P.endPar (turnEnd r e)) (P.endPar (turnEnd r e)) := fun e => by
    rw [endPar_turnEnd r e, hback]
  refine ⟨h.len_pos, fun e he => ?_, fun e he => ?_, fun e he => ?_, h.loop_band, h.loop_periodic,
    h.loop_injective, h.loop_height, h.loop_interior, fun i t ht => ?_, fun e he => ?_,
    fun e he => ?_, fun i t ht => h.height i _ (cond_sub_mem r ht), fun i t ht hfree => ?_,
    fun e he => ?_, fun e he v hv => ?_, fun e he => ?_, fun e he e' he' hne hs => ?_,
    fun i j s hs t ht heq => ?_, fun k i s t ht => h.disjoint k i s _ (cond_sub_mem r ht)⟩
  · rw [mem_glued_reverse] at he ⊢
    simpa [Pieces.reverse] using h.partner_mem _ he
  · rw [mem_glued_reverse] at he
    simp [Pieces.reverse, h.partner_partner _ he]
  · rw [mem_glued_reverse] at he
    exact fun he' => h.partner_ne _ he (turnEnd_injective r (by
      simpa [Pieces.reverse] using congrArg id he'))
  · show IsBandWithinAt (fun t => P.piece i (cond (r i) (P.len i - t) t)) (Icc 0 (P.len i)) t
    simp only [cond_sub_eq r i]
    have hb := h.band i _ (cond_sub_mem r ht)
    rw [cond_sub_eq r i t] at hb
    exact hb.comp_affine (cond_sign_ne_zero r i)
      fun τ hτ => by
        show _ + _ * τ ∈ _
        rw [← cond_sub_eq r i τ]; exact cond_sub_mem r hτ
  · rw [mem_glued_reverse] at he
    show IsBandWithinAt (fun t => P.piece e.1 (cond (r e.1) (P.len e.1 - t) t)) univ _
    simp only [cond_sub_eq r e.1]
    have hb := h.band_glued _ he
    rw [endPar_turnEnd r e, cond_sub_eq r e.1] at hb
    exact hb.comp_affine (cond_sign_ne_zero r e.1) fun τ _ => mem_univ _
  · rw [mem_glued_reverse] at he
    rw [outward_reverse]
    refine (h.germ _ he).trans (.of_forall fun τ => ?_)
    show P.outward _ (-τ) = _
    rw [outward_reverse]
    simp [Pieces.reverse]
  · refine h.interior i _ (cond_sub_mem r ht) fun b hb e => ?_
    refine hfree (xor (r i) b) (by simpa [turnEnd] using hb) ?_
    rw [hpar (i, xor (r i) b)]
    simp only [turnEnd, ← Bool.xor_assoc, bne_self_eq_false, Bool.false_bne]
    rw [← e, hback]
  · rw [mem_glued_reverse] at he
    rw [endPt_reverse]
    exact h.free_boundary _ he
  · rw [mem_glued_reverse] at he
    have hm : MapsTo (fun τ => cond (r e.1) (P.len e.1) 0 + cond (r e.1) (-1) 1 * τ)
        (Icc 0 (P.len e.1)) (Icc 0 (P.len e.1)) := fun τ hτ => by
      show _ + _ * τ ∈ _
      rw [← cond_sub_eq r e.1 τ]; exact cond_sub_mem r hτ
    obtain ⟨-, w, hw, -⟩ := h.band e.1 _ (h.endPar_mem (turnEnd r e))
    have hn := h.free_transverse _ he w hw
    have hd : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ)
        (fun τ => cond (r e.1) (P.len e.1) 0 + cond (r e.1) (-1) 1 * τ) (Icc 0 (P.len e.1))
        ((P.reverse r).endPar e) (cond (r e.1) (-1 : ℝ) 1 • ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
        (((hasFDerivAt_id _).const_mul _).const_add _).hasFDerivWithinAt
    rw [endPar_turnEnd r e, cond_sub_eq r e.1] at hw
    have hc := HasMFDerivWithinAt.comp (g := fun u => (P.piece e.1 u).proj)
      (f := fun τ => cond (r e.1) (P.len e.1) 0 + cond (r e.1) (-1) 1 * τ) _ hw hd hm
    have hv' : HasMFDerivWithinAt 𝓘(ℝ) thickeningModel ((fun u => (P.piece e.1 u).proj) ∘
        fun τ => cond (r e.1) (P.len e.1) 0 + cond (r e.1) (-1) 1 * τ) (Icc 0 (P.len e.1))
        ((P.reverse r).endPar e) v := by
      refine hv.congr_of_eventuallyEq (.of_forall fun τ => ?_) ?_ <;>
        simp only [Function.comp_apply, Pieces.reverse, cond_sub_eq r e.1]
    have hu := uniqueDiffOn_Icc (h.len_pos e.1) ((P.reverse r).endPar e) (by
        obtain ⟨i, _ | _⟩ := e <;> simp [endPar, Pieces.reverse, (h.len_pos i).le])
    have hv1 : v 1 = cond (r e.1) (-1 : ℝ) 1 • w 1 := by
      have := (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu).eq hv' hc
      exact (DFunLike.congr_fun this (1 : ℝ)).trans (by
        show w ((cond (r e.1) (-1 : ℝ) 1 • ContinuousLinearMap.id ℝ ℝ) 1) = _
        simp [← map_smul])
    rw [hv1]
    simpa using mul_ne_zero (cond_sign_ne_zero r e.1) hn
  · rw [mem_glued_reverse] at he
    rw [endPt_reverse]
    exact h.free_vertical _ he
  · rw [mem_glued_reverse] at he he'
    rw [endPt_reverse, endPt_reverse] at hs ⊢
    exact h.free_heights _ he _ he' ((turnEnd_injective r).ne hne) hs
  · rcases h.injective i j _ (cond_sub_mem r hs) _ (cond_sub_mem r ht) heq with
      ⟨rfl, e⟩ | ⟨e, he, rfl, hse, rfl, hte⟩
    · exact .inl ⟨rfl, by rw [← hback i s, e, hback i t]⟩
    · refine .inr ⟨turnEnd r e, by simpa using he, rfl, ?_, by simp [Pieces.reverse, turnEnd], ?_⟩
      · rw [hpar, turnEnd_turnEnd, hse]
        exact hback _ s
      · rw [show (P.reverse r).partner (turnEnd r e) = turnEnd r (P.partner e) by
          simp [Pieces.reverse], hpar, turnEnd_turnEnd, hte]
        exact hback _ t

end Canon.Skein.Pieces

end
