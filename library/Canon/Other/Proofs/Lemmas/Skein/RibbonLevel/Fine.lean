import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Admissible

/-!
# Layouts that follow a ribbon graph are fine

Three consecutive pieces of a layout that follows a ribbon graph closely have almost one
direction, and their convex hull is met by the rest of the layout only at the two outer nodes.

## Main results

* `Canon.Skein.RibbonLevel.Strands.Family.Follows.isFine`
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {K : Strands κ Coupon}

/-- Being narrow does not depend on a positive common scale. -/
lemma isNarrow_of_smul {c : ℝ} (hc : 0 < c) {x y : Point}
    (h : Layout.IsNarrow (c • x) (c • y)) : Layout.IsNarrow x y := by
  rw [Layout.IsNarrow, norm_smul, norm_smul, Real.norm_of_nonneg hc.le, real_inner_smul_left,
    real_inner_smul_right] at h
  rw [Layout.IsNarrow]
  nlinarith [mul_pos hc hc]

namespace Strands.Family

variable {N : ℕ} {L : Layout (K.shape N)} {F : K.Family} {s ε δ d r : ℝ}

/-- A layout that follows a ribbon graph closely and has short pieces is fine. -/
theorem Follows.isFine (hF : F.Follows L s ε (3 * δ) d) (B : F.Bounds s ε δ r) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 4) (hε : 0 ≤ ε) (hdr : 3 * d ≤ r) (hN : 3 ≤ δ * (N + 1))
    (hεd : 3 * ε ≤ d * (N + 1)) : L.IsFine := by
  have hM : (0 : ℝ) < N + 1 := by positivity
  have hN3 : 1 ≤ 3 * δ * (N + 1) := by linarith
  intro k u v hu hv k₀ k₂
  obtain ⟨e, jj, hj⟩ := K.exists_segment_eq N k
  rw [← wrap_natCast jj] at hj
  obtain ⟨j, hj0, hjN, rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ j ≤ N ∧ K.pieceAt N e j = k :=
    ⟨_, by omega, by omega, hj⟩
  clear hj jj
  have hpos : ∀ i : Fin K.numEdges, e = .inr i → 0 < j ∧ j < N := by
    rintro i rfl
    constructor
    · by_contra h
      obtain rfl : j = 0 := by omega
      exact stopNode_ne_inl _ _ ((node_first i).symm.trans hu)
    · by_contra h
      obtain rfl : j = N := by omega
      exact stopNode_ne_inl _ _ ((node_last i).symm.trans hv)
  have r₀ : InRange N e (j - 1) := fun he => by
    rcases e with i | i
    · simp at he
    · obtain ⟨h1, h2⟩ := hpos i rfl; omega
  have r₁ : InRange N e j := fun _ => ⟨hj0, hjN⟩
  have r₂ : InRange N e (j + 1) := fun he => by
    rcases e with i | i
    · simp at he
    · obtain ⟨h1, h2⟩ := hpos i rfl; omega
  have hk₀ : k₀ = K.pieceAt N e (j - 1) := by
    refine ((K.shape N).node_true_eq_inl_iff).1 ?_
    rw [node_pieceAt_succ r₀ (by simpa using r₁), sub_add_cancel, hu]
  have hk₂ : k₂ = K.pieceAt N e (j + 1) :=
    ((K.shape N).node_false_eq_inl_iff).1 (by rw [← node_pieceAt_succ r₁ r₂, hv])
  have g₀ := hF.dist_dir_le hN3 r₀ (by omega) (by omega) (right_mem_Icc.2 zero_le_one)
  have g₁ := hF.dist_dir_le hN3 r₁ (by omega) (by omega) (left_mem_Icc.2 zero_le_one)
  have g₁' := hF.dist_dir_le hN3 r₁ (by omega) (by omega) (right_mem_Icc.2 zero_le_one)
  have g₂ := hF.dist_dir_le hN3 r₂ (by omega) (by omega) (left_mem_Icc.2 zero_le_one)
  have hw := piece_subset_window r₁ (by omega) (by omega) (left_mem_Icc.2 zero_le_one)
  have hw' := piece_subset_window r₁ (by omega) (by omega) (right_mem_Icc.2 zero_le_one)
  push_cast at g₀ g₁ g₁' g₂ hw hw'
  rw [sub_add_cancel] at g₀
  rw [add_zero] at g₁ g₂ hw
  refine ⟨isNarrow_of_smul hM ?_, isNarrow_of_smul hM ?_, isNarrow_of_smul hM ?_, ?_⟩
  · rw [hk₀]
    exact B.narrow e _ hw _ _ (g₀.trans (by linarith)) (g₁.trans (by linarith))
  · rw [hk₂]
    exact B.narrow e _ hw' _ _ (g₁'.trans (by linarith)) (g₂.trans (by linarith))
  · rw [hk₀, hk₂]
    refine B.narrow e _ hw _ _ (g₀.trans (by linarith)) 
      ((dist_triangle _ (F.velocity e s (((j : ℝ) + 1) / (N + 1))) _).trans ?_)
    refine (add_le_add g₂ (hF.dist_velocity_le e _ hw _ hw' ?_)).trans (by linarith)
    rw [← sub_div, add_sub_cancel_left, abs_of_pos (div_pos one_pos hM), div_le_iff₀ hM]
    linarith
  intro k' h0 h1 h2 t ht hz
  set α := ((j - 1 : ℤ) : ℝ) / (N + 1) with hα
  set β := ((j + 2 : ℤ) : ℝ) / (N + 1) with hβ
  have hwα : α ∈ K.window e := by
    simpa [hα] using piece_subset_window r₀ (by omega) (by omega) (left_mem_Icc.2 zero_le_one)
  have hwβ : β ∈ K.window e := by
    have e1 : ((j + 2 : ℤ) : ℝ) = ((j + 1 : ℤ) : ℝ) + 1 := by push_cast; ring
    rw [hβ, e1]
    exact piece_subset_window r₂ (by omega) (by omega) (right_mem_Icc.2 zero_le_one)
  have hlen : β - α = 3 / (N + 1) := by rw [hα, hβ]; push_cast; ring
  have hA : L.pos ((K.shape N).node k₀ false) = (path L e α).1 := by
    rw [hα, path_intCast_div, hk₀]
    simpa using (congrArg Prod.fst (grid_pieceAt L r₀ false)).symm
  have hB : L.pos ((K.shape N).node k₂ true) = (path L e β).1 := by
    have g := (congrArg Prod.fst (grid_pieceAt L r₂ true)).symm
    simp only [if_true] at g
    rw [hβ, path_intCast_div, hk₂, g, show j + 1 + 1 = j + 2 by ring]
  have hU : (L.vertex u).1 = (path L e ((j : ℝ) / (N + 1))).1 := by
    rw [path_intCast_div, grid_vertex L r₁ (((K.shape N).node_false_eq_inl_iff).1 hu)]
  have hV : (L.vertex v).1 = (path L e (((j + 1 : ℤ) : ℝ) / (N + 1))).1 := by
    rw [path_intCast_div, grid_vertex L r₂ hk₂]
  let T : Set ℝ := {α, (j : ℝ) / (N + 1), ((j + 1 : ℤ) : ℝ) / (N + 1), β}
  have hT : T ⊆ Icc α β := by
    rintro x (rfl | rfl | rfl | rfl) <;> rw [hα, hβ] <;> push_cast <;>
      constructor <;> gcongr <;> linarith
  have hzT : L.point k' t ∈ convexHull ℝ ((fun x => (path L e x).1) '' T) := by
    simp only [T, image_insert_eq, image_singleton, ← hA, ← hB, ← hU, ← hV]
    exact hz
  obtain ⟨τ, hτ, hz0, htr⟩ := hF.exists_trace hT
    ((isCompact_window (K := K) e).2.ordConnected.out hwα hwβ)
    (by rw [hlen, div_le_iff₀ hM]; linarith)
    (by rw [hlen, mul_div_assoc', div_le_iff₀ hM]; linarith) hε hzT
  have hwτ := (isCompact_window (K := K) e).2.ordConnected.out hwα hwβ hτ
  obtain ⟨e', jj', rfl⟩ := K.exists_segment_eq N k'
  rw [← wrap_natCast jj'] at h0 h1 h2 hz0 htr ⊢
  have r' : InRange N e' (jj' : ℕ) := fun _ => ⟨by omega, by omega⟩
  set τ' := ((((jj' : ℕ) : ℤ) : ℝ) + t) / (N + 1) with hτ'
  have hP : (path L e' τ').1 = L.point (K.pieceAt N e' ((jj' : ℕ) : ℤ)) t :=
    congrArg Prod.fst (path_pieceAt L r' ht)
  have hjN' : (j : ℝ) ≤ N := by exact_mod_cast hjN
  have hj0' : (0 : ℝ) ≤ j := by exact_mod_cast hj0
  have hI' : τ' ∈ Icc (0 : ℝ) 1 := by
    have hj' : ((jj' : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.lt_succ_iff.1 jj'.isLt)
    rw [hτ', mem_Icc, le_div_iff₀ hM, div_le_iff₀ hM]
    push_cast
    constructor <;> linarith [ht.1, ht.2, (jj' : ℕ).cast_nonneg (α := ℝ)]
  have harc : e.isRight → 0 ≤ α ∧ β ≤ 1 := fun he => by
    rcases e with i | i
    · simp at he
    · exact ⟨hwα.1, hwβ.2⟩
  have hloop : τ ∈ Icc (-(1 / 2) : ℝ) (3 / 2) := by
    have hM12 : (12 : ℝ) ≤ N + 1 := by
      have := mul_le_mul_of_nonneg_right hδ' hM.le
      linarith
    have a : -(1 / 2 : ℝ) ≤ α := by rw [hα, le_div_iff₀ hM]; push_cast; linarith
    have b : β ≤ 3 / 2 := by rw [hβ, div_le_iff₀ hM]; push_cast; linarith
    exact ⟨a.trans hτ.1, hτ.2.trans b⟩
  have houter : τ ∉ Ioo α β → (path L e τ).1 = L.pos ((K.shape N).node k₀ false) ∨
      (path L e τ).1 = L.pos ((K.shape N).node k₂ true) := fun hn => by
    rcases hτ.1.eq_or_lt with h | h
    · exact .inl (by rw [hA, h])
    · exact .inr (by rw [hB, le_antisymm hτ.2 (not_lt.1 fun h' => hn ⟨h, h'⟩)])
  rcases hF.eq_or_coupon B hδ hδ' hε hdr hwτ (fun _ => hloop) harc hI' hz0 htr hP with
    ⟨rfl, m, hm, hwm, hmem⟩ | ⟨i, b, i', b', c, rfl, rfl, ⟨p, hp⟩, ⟨p', hp'⟩, hb₁, hb₂⟩
  · by_cases hin : τ' + m ∈ Ioo α β
    · exfalso
      set l : ℤ := ((jj' : ℕ) : ℤ) + m * (N + 1) with hl
      have e1 : τ' + m = ((l : ℝ) + t) / (N + 1) := by
        rw [hl, hτ']; push_cast; field_simp; ring
      have hk' : K.pieceAt N e ((jj' : ℕ) : ℤ) = K.pieceAt N e l := by
        rw [pieceAt, pieceAt, hl, wrap_add_mul]
      rw [e1, hα, hβ, mem_Ioo, div_lt_div_iff_of_pos_right hM,
        div_lt_div_iff_of_pos_right hM] at hin
      have hlo : j - 2 < l := by
        have : ((j - 2 : ℤ) : ℝ) < l := by push_cast at hin ⊢; linarith [hin.1, ht.2]
        exact_mod_cast this
      have hhi : l < j + 2 := by
        have : (l : ℝ) < ((j + 2 : ℤ) : ℝ) := by push_cast at hin ⊢; linarith [hin.2, ht.1]
        exact_mod_cast this
      rcases (show l = j - 1 ∨ l = j ∨ l = j + 1 by omega) with hl' | hl' | hl'
      · exact h0 ((hk'.trans (by rw [hl'])).trans hk₀.symm)
      · exact h1 (hk'.trans (by rw [hl']))
      · exact h2 ((hk'.trans (by rw [hl'])).trans hk₂.symm)
    · have heq := hmem.resolve_left hin
      rw [← hP, ← path_add_intCast L hm, heq]
      exact houter (heq ▸ hin)
  · have hz : (path L (.inr i') τ').1 = (path L (.inr i) τ).1 := by
      rw [hb₁, hb₂, path_endParam, path_endParam, hp, hp']
      rfl
    rw [← hP, hz]
    refine houter fun hn => ?_
    obtain ⟨h0', h1'⟩ := harc rfl
    cases b <;> simp only [endParam, cond_false, cond_true] at hb₁ <;>
      linarith [hn.1, hn.2]

end Strands.Family

end Canon.Skein.RibbonLevel

end
