import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.PieceGluing.Basic
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.BandPath
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Card

/-!
# Closing a piece to a loop

A path whose finish is glued to its own start becomes a loop; the other pieces stay.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Pieces

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {κ ι : Type} (P : Pieces F κ ι) (i : ι)

/-- An end of a path other than `i`, as an end of the whole family. -/
def otherEnd (e : {k // k ≠ i} × Bool) : ι × Bool := (e.1.1, e.2)

lemma otherEnd_injective : Function.Injective (otherEnd i) := fun a b h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext (Subtype.ext h1) h2

open scoped Classical in
/-- The pieces with the path `i` made into a loop. -/
def close : Pieces F (Option κ) {k // k ≠ i} where
  loop o := o.elim (pathLoop (P.len i) (P.piece i)) P.loop
  piece k := P.piece k.1
  len k := P.len k.1
  glued := P.glued.preimage (otherEnd i) (otherEnd_injective i).injOn
  partner e := if h : (P.partner (otherEnd i e)).1 ≠ i then
    (⟨_, h⟩, (P.partner (otherEnd i e)).2) else e

variable {P i}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The glued ends that remain after closing. -/
lemma mem_glued_close {e : {k // k ≠ i} × Bool} :
    e ∈ (P.close i).glued ↔ otherEnd i e ∈ P.glued := by
  simp [close]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- An end of a remaining path has the old point. -/
lemma endPt_close (e : {k // k ≠ i} × Bool) : (P.close i).endPt e = P.endPt (otherEnd i e) := rfl

section

variable (h : P.IsValid) (he : (i, true) ∈ P.glued) (hp : P.partner (i, true) = (i, false))
include h he hp

/-- The start of the path is glued, to its finish. -/
lemma start_glued : (i, false) ∈ P.glued ∧ P.partner (i, false) = (i, true) :=
  ⟨hp ▸ h.partner_mem _ he, hp ▸ h.partner_partner _ he⟩

/-- The partner of another glued end is on another path. -/
lemma partner_other {e : ι × Bool} (hg : e ∈ P.glued) (hne : e.1 ≠ i) : (P.partner e).1 ≠ i := by
  intro h'
  have h2 := h.partner_partner _ hg
  obtain ⟨j, b⟩ := e
  obtain ⟨hs, hs'⟩ := start_glued h he hp
  generalize hq : P.partner (j, b) = q at h' h2
  obtain ⟨k, c⟩ := q
  obtain rfl : k = i := h'
  cases c
  · exact hne (congrArg Prod.fst (hs'.symm.trans h2)).symm
  · exact hne (congrArg Prod.fst (hp.symm.trans h2)).symm

/-- The partner among the remaining paths is the old one. -/
lemma otherEnd_partner_close {e : {k // k ≠ i} × Bool} (hg : e ∈ (P.close i).glued) :
    otherEnd i ((P.close i).partner e) = P.partner (otherEnd i e) := by
  have hne := partner_other h he hp (mem_glued_close.1 hg) e.1.2
  simp only [Pieces.close, dif_pos hne]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ F] h hp in
/-- Two ends fewer are glued after closing. -/
lemma card_glued_close : (P.close i).glued.card < P.glued.card := by
  classical
  rw [← Finset.card_image_of_injective _ (otherEnd_injective i)]
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · obtain ⟨e, he', rfl⟩ := Finset.mem_image.1 hx
    exact mem_glued_close.1 he'
  · obtain ⟨e, -, h'⟩ := Finset.mem_image.1 (hsub he)
    exact e.1.2 (congrArg Prod.fst h')

/-- Closing keeps the framed points. -/
lemma support_close : (P.close i).support = P.support := by
  have hL := h.len_pos i
  have hend : P.piece i (P.len i) = P.piece i 0 := by
    simpa [endPt, endPar, hp] using (h.endPt_partner he).symm
  have hloop : range (pathLoop (P.len i) (P.piece i)) = P.piece i '' Icc 0 (P.len i) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, ⟨mul_nonneg hL.le (Int.fract_nonneg t),
        mul_le_of_le_one_right hL.le (Int.fract_lt_one t).le⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact ⟨0, by simp [pathLoop, hend]⟩
      · refine ⟨x / P.len i, ?_⟩
        show P.piece i (P.len i * Int.fract (x / P.len i)) = _
        rw [Int.fract_eq_self.2 ⟨div_nonneg hx.1 hL.le, (div_lt_one hL).2 hlt⟩,
          mul_div_cancel₀ _ hL.ne']
  ext z
  simp only [support, close, mem_union, mem_iUnion, Option.exists, Option.elim_none,
    Option.elim_some, hloop, Subtype.exists]
  refine ⟨?_, ?_⟩
  · rintro ((hz | ⟨k, hz⟩) | ⟨k, -, hz⟩)
    exacts [.inr ⟨i, hz⟩, .inl ⟨k, hz⟩, .inr ⟨k, hz⟩]
  · rintro (⟨k, hz⟩ | ⟨k, hz⟩)
    · exact .inl (.inr ⟨k, hz⟩)
    · by_cases hk : k = i
      · exact .inl (.inl (hk ▸ hz))
      · exact .inr ⟨k, hk, hz⟩

/-- Closing keeps the free points. -/
lemma freePoints_close : (P.close i).freePoints = P.freePoints := by
  ext z
  simp only [freePoints, mem_image, mem_ofPred_eq, mem_glued_close, endPt_close]
  refine ⟨fun ⟨e, h1, h2⟩ => ⟨_, h1, h2⟩, fun ⟨⟨k, b⟩, h1, h2⟩ => ?_⟩
  have hk : k ≠ i := fun e => h1 (by
    subst e
    cases b
    exacts [(start_glued h he hp).1, he])
  exact ⟨(⟨k, hk⟩, b), h1, h2⟩

/-- The new loop is a band everywhere. -/
lemma isBandWithinAt_closedLoop (t : ℝ) :
    IsBandWithinAt (pathLoop (P.len i) (P.piece i)) univ t := by
  have hL := h.len_pos i
  have hmem : ∀ t, P.len i * Int.fract t ∈ Icc 0 (P.len i) := fun t =>
    ⟨mul_nonneg hL.le (Int.fract_nonneg t),
      mul_le_of_le_one_right hL.le (Int.fract_lt_one t).le⟩
  show IsBandWithinAt (pathLoop (P.len i) (P.piece i)) univ t
  have hb : IsBandWithinAt (P.piece i) univ (P.len i * Int.fract t) := by
    rcases eq_or_lt_of_le (hmem t).1 with e | e
    · rw [← e]
      exact h.band_glued (i, false) (start_glued h he hp).1
    · refine (h.band i _ (hmem t)).mono_of_mem_nhdsWithin ?_
      rw [nhdsWithin_univ]
      exact Icc_mem_nhds e (mul_lt_of_lt_one_right hL (Int.fract_lt_one t))
  rw [show P.len i * Int.fract t = -(P.len i * ⌊t⌋) + P.len i * t by rw [Int.fract]; ring] at hb
  refine (hb.comp_affine hL.ne' fun τ _ => mem_univ _).congr ?_ (by
    show P.piece i (P.len i * Int.fract t) = _
    rw [Int.fract]; ring_nf)
  rw [nhdsWithin_univ]
  have hgerm : ∀ᶠ τ in 𝓝 (0 : ℝ), P.piece i (P.len i + τ) = P.piece i τ := by
    have h0 := h.germ _ he
    rw [hp] at h0
    exact h0.mono fun τ hτ => by simpa [outward] using hτ
  have hleft : ∀ᶠ τ : ℝ in 𝓝 t, τ < ⌊t⌋ →
      P.piece i (P.len i + P.len i * (τ - ⌊t⌋)) = P.piece i (P.len i * (τ - ⌊t⌋)) := by
    rcases eq_or_lt_of_le (Int.floor_le t) with e | e
    · have hten : Tendsto (fun τ => P.len i * (τ - ⌊t⌋)) (𝓝 t) (𝓝 0) := by
        have := ((continuous_id.sub (continuous_const (y := (⌊t⌋ : ℝ)))).const_mul
          (P.len i)).tendsto t
        simpa [e] using this
      exact (hten.eventually hgerm).mono fun τ hτ _ => hτ
    · exact (lt_mem_nhds e).mono fun τ hτ hτ' => absurd hτ' hτ.le.not_gt
  filter_upwards [hleft, gt_mem_nhds (Int.lt_floor_add_one t),
    lt_mem_nhds (show (⌊t⌋ : ℝ) - 1 < t by linarith [Int.floor_le t])] with τ h₁ h₂ h₃
  rcases lt_or_ge τ ⌊t⌋ with hτ | hτ
  · have hf : ⌊τ⌋ = ⌊t⌋ - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    show P.piece i (P.len i * Int.fract τ) = _
    rw [Int.fract, hf]
    convert h₁ hτ using 2 <;> push_cast <;> ring
  · show P.piece i (P.len i * Int.fract τ) = _
    rw [Int.fract, Int.floor_eq_iff.2 ⟨hτ, h₂⟩]
    congr 1; ring

/-- Closed pieces are valid. -/
theorem IsValid.close : (P.close i).IsValid := by
  have hL := h.len_pos i
  have hmem : ∀ t, P.len i * Int.fract t ∈ Icc 0 (P.len i) := fun t =>
    ⟨mul_nonneg hL.le (Int.fract_nonneg t),
      mul_le_of_le_one_right hL.le (Int.fract_lt_one t).le⟩
  refine ⟨fun k => h.len_pos k.1, fun e hg => ?_, fun e hg => ?_, fun e hg => ?_, ?_, ?_, ?_, ?_,
    ?_, fun k => h.band k.1, fun e hg => h.band_glued _ (mem_glued_close.1 hg), fun e hg => ?_,
    fun k => h.height k.1, fun k t ht hfree => h.interior k.1 t ht fun b hb =>
      hfree b (by simpa [mem_glued_close, otherEnd] using hb),
    fun e hg => h.free_boundary (otherEnd i e) (mt mem_glued_close.2 hg),
    fun e hg => h.free_transverse (otherEnd i e) (mt mem_glued_close.2 hg),
    fun e hg => h.free_vertical (otherEnd i e) (mt mem_glued_close.2 hg),
    fun e hg e' hg' hne => h.free_heights (otherEnd i e) (mt mem_glued_close.2 hg) (otherEnd i e')
      (mt mem_glued_close.2 hg') ((otherEnd_injective i).ne hne),
    fun k l s hs t ht heq => ?_, ?_⟩
  · rw [mem_glued_close, otherEnd_partner_close h he hp hg]
    exact h.partner_mem _ (mem_glued_close.1 hg)
  · refine otherEnd_injective i ?_
    have h' : (P.close i).partner e ∈ (P.close i).glued := by
      rw [mem_glued_close, otherEnd_partner_close h he hp hg]
      exact h.partner_mem _ (mem_glued_close.1 hg)
    rw [otherEnd_partner_close h he hp h', otherEnd_partner_close h he hp hg,
      h.partner_partner _ (mem_glued_close.1 hg)]
  · intro h'
    refine h.partner_ne _ (mem_glued_close.1 hg) ?_
    rw [← otherEnd_partner_close h he hp hg, h']
  · rintro (_ | k) t
    swap
    · exact h.loop_band k t
    exact isBandWithinAt_closedLoop h he hp t
  · rintro (_ | k) t
    · simp [Pieces.close, pathLoop, Int.fract_add_one]
    · exact h.loop_periodic k t
  · rintro (_ | k) (_ | l) s t heq
    · refine ⟨rfl, ?_⟩
      rcases h.injective i i _ (hmem s) _ (hmem t) heq with ⟨-, e⟩ | ⟨e, -, h1, h2, h3, h4⟩
      · obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (mul_left_cancel₀ hL.ne' e).symm
        exact ⟨z, by linarith⟩
      · have hlt : ∀ u : ℝ, P.len i * Int.fract u < P.len i := fun u =>
          mul_lt_of_lt_one_right hL (Int.fract_lt_one u)
        obtain ⟨j, b⟩ := e
        obtain rfl : j = i := h1
        cases b
        · rw [(start_glued h he hp).2] at h4
          exact absurd h4 (hlt t).ne'
        · exact absurd h2 (hlt s).ne'
    · exact absurd heq.symm (h.disjoint l i t _ (hmem s))
    · exact absurd heq (h.disjoint k i s _ (hmem t))
    · exact ⟨congrArg some (h.loop_injective k l s t heq).1, (h.loop_injective k l s t heq).2⟩
  · rintro (_ | k) t
    exacts [h.height i _ (hmem t), h.loop_height k t]
  · rintro (_ | k) t
    swap
    · exact h.loop_interior k t
    refine h.interior i _ (hmem t) fun b hb => absurd ?_ hb
    cases b
    exacts [(start_glued h he hp).1, he]
  · refine (h.germ _ (mem_glued_close.1 hg)).trans (.of_forall fun τ => ?_)
    show P.outward _ (-τ) = P.outward (otherEnd i _) (-τ)
    rw [otherEnd_partner_close h he hp hg]
  · rcases h.injective k.1 l.1 s hs t ht heq with ⟨e1, e2⟩ | ⟨⟨j, b⟩, hg, h1, h2, h3, h4⟩
    · exact .inl ⟨Subtype.ext e1, e2⟩
    · obtain rfl : j = k.1 := h1
      have hg' : (k, b) ∈ (P.close i).glued := mem_glued_close.2 hg
      have hpq : otherEnd i ((P.close i).partner (k, b)) = P.partner (k.1, b) :=
        otherEnd_partner_close h he hp hg'
      refine .inr ⟨(k, b), hg', rfl, h2, Subtype.ext ?_, ?_⟩
      · exact (congrArg Prod.fst hpq).trans h3
      · exact (congrArg P.endPar hpq).trans h4
  · rintro (_ | k) l s t ht heq
    · rcases h.injective i l.1 _ (hmem s) t ht heq with ⟨e, -⟩ | ⟨⟨j, b⟩, hg, h1, -, h3, -⟩
      · exact l.2 e.symm
      · obtain rfl : j = i := h1
        cases b
        · rw [(start_glued h he hp).2] at h3
          exact l.2 h3.symm
        · rw [hp] at h3
          exact l.2 h3.symm
    · exact h.disjoint k l.1 s t ht heq

end

end Canon.Skein.Pieces

end
