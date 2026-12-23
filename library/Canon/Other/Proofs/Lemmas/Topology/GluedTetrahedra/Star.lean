import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.Block
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.Relabel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Starring a tetrahedron at its centre

The first tetrahedron is replaced by the four that join its centre to its faces; the `k`-th of
them has the centre as its corner `k`. The glued space does not change.

## Main results

* `Canon.GluedTetrahedra.nonempty_homeomorph_starBlock`
-/

noncomputable section

open Set

namespace Canon.GluedTetrahedra

/-- The `n`-th corner. -/
def cornerIndex (n : ℕ) : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by omega)⟩

/-- The rule of starring the first tetrahedron at its centre. -/
def starBlock : Block where
  oldSize := 1
  newSize := 4
  pull n b := if (b : ℕ) = n then some (0, id) else none
  back _ c := some (c, id)
  inner n b := entry b (Equiv.swap b (cornerIndex n))
  ideal A n := ([0, 1, 2, 3].map fun a : Fin 4 =>
    if a ≠ cornerIndex n && isIdeal A 0 a then 2 ^ a.val else 0).sum

theorem isBlock_starBlock : starBlock.IsBlock := by
  refine ⟨fun n hn b s p h => ?_, fun s hs c n r h => ?_⟩
  · simp only [starBlock] at hn h ⊢
    split_ifs at h with hb
    obtain ⟨rfl, rfl⟩ : 0 = s ∧ id = p := by simpa using h
    exact ⟨by omega, id, by simp [hb], rfl, rfl⟩
  · simp only [starBlock, Option.some.injEq, Prod.mk.injEq] at hs h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨c.isLt, id, by simp [show s = 0 by omega], rfl, rfl⟩

/-- The old weights of a point of the `k`-th new tetrahedron. -/
def starDown (k : Fin 4) (w : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun b => (if b = k then 0 else w.1 b) + w.1 k / 4, fun b => by
    have := w.2.1 b; have := w.2.1 k; dsimp only; split_ifs <;> linarith, by
    have := w.2.2
    simp only [Fin.sum_univ_four] at this ⊢
    fin_cases k <;> simp <;> linarith⟩

/-- A weight depends continuously on the point. -/
@[fun_prop]
theorem continuous_weight (b : Fin 4) : Continuous fun v : stdSimplex ℝ (Fin 4) => v.1 b :=
  (continuous_apply b).comp continuous_subtype_val

/-- The least weight. -/
def leastWeight (v : stdSimplex ℝ (Fin 4)) : ℝ := min (min (v.1 0) (v.1 1)) (min (v.1 2) (v.1 3))

theorem leastWeight_le (v : stdSimplex ℝ (Fin 4)) (b : Fin 4) : leastWeight v ≤ v.1 b := by
  fin_cases b <;> simp [leastWeight]

theorem leastWeight_nonneg (v : stdSimplex ℝ (Fin 4)) : 0 ≤ leastWeight v := by
  simp [leastWeight, v.2.1]

theorem exists_eq_leastWeight (v : stdSimplex ℝ (Fin 4)) : ∃ k, v.1 k = leastWeight v := by
  unfold leastWeight
  rcases min_choice (min (v.1 0) (v.1 1)) (min (v.1 2) (v.1 3)) with e | e <;> rw [e]
  · rcases min_choice (v.1 0) (v.1 1) with e | e <;> rw [e] <;> exact ⟨_, rfl⟩
  · rcases min_choice (v.1 2) (v.1 3) with e | e <;> rw [e] <;> exact ⟨_, rfl⟩

theorem leastWeight_eq_zero {v : stdSimplex ℝ (Fin 4)} {b : Fin 4} (h : v.1 b = 0) :
    leastWeight v = 0 :=
  le_antisymm (h ▸ leastWeight_le v b) (leastWeight_nonneg v)

/-- The weights in the `k`-th new tetrahedron, right when `k` has the least weight. -/
def starUp (k : Fin 4) (v : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun b => if b = k then 3 * leastWeight v + v.1 k else v.1 b - leastWeight v, fun b => by
    have := leastWeight_le v b; have := leastWeight_nonneg v; have := v.2.1 k
    dsimp only
    split_ifs <;> linarith, by
    have := v.2.2
    simp only [Fin.sum_univ_four] at this ⊢
    fin_cases k <;> simp <;> linarith⟩

theorem continuous_starDown (k : Fin 4) : Continuous (starDown k) := by
  refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
  split_ifs <;> fun_prop

@[fun_prop]
theorem continuous_leastWeight : Continuous leastWeight := by
  unfold leastWeight
  fun_prop

theorem continuous_starUp (k : Fin 4) : Continuous (starUp k) := by
  refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
  split_ifs <;> fun_prop

variable {A : Table}

/-- The corner with the least weight. -/
def leastCorner (v : stdSimplex ℝ (Fin 4)) : Fin 4 := (exists_eq_leastWeight v).choose

theorem length_star (h : 1 ≤ A.length) : (starBlock.rebuild A).length = A.length + 3 := by
  rw [Block.length_rebuild]
  simp [starBlock]
  omega

/-- The map from the new points. -/
def starToOld (h : 1 ≤ A.length) (q : Point (starBlock.rebuild A)) : Closed A :=
  if hq : (q.1 : ℕ) < 4 then Quot.mk _ (⟨0, h⟩, starDown (cornerIndex q.1) q.2)
  else Quot.mk _ (⟨q.1 - 3, by have := q.1.isLt; have := length_star h; omega⟩, q.2)

/-- The map from the old points. -/
def starToNew (h : 1 ≤ A.length) (q : Point A) : Closed (starBlock.rebuild A) :=
  if hq : (q.1 : ℕ) < 1 then Quot.mk _ (⟨leastCorner q.2, by
    have := length_star h; have := (leastCorner q.2).isLt; omega⟩, starUp (leastCorner q.2) q.2)
  else Quot.mk _ (⟨q.1 + 3, by have := q.1.isLt; have := length_star h; omega⟩, q.2)

/-- Any corner with the least weight gives the new point. -/
theorem starToNew_eq (h : 1 ≤ A.length) {q : Point A} (hq : (q.1 : ℕ) = 0) {k : Fin 4}
    (hk : q.2.1 k = leastWeight q.2) :
    starToNew h q = Quot.mk _ (⟨k, by have := length_star h; omega⟩, starUp k q.2) := by
  rw [starToNew, dif_pos (by omega)]
  obtain ⟨j, hje, hj⟩ : ∃ j, leastCorner q.2 = j ∧ q.2.1 j = leastWeight q.2 :=
    ⟨_, rfl, (exists_eq_leastWeight q.2).choose_spec⟩
  simp only [hje]
  by_cases hjk : j = k
  · subst hjk; rfl
  have hlt : (j : ℕ) < (starBlock.rebuild A).length := by have := length_star h; omega
  have hne : (k : ℕ) ≠ j := fun e => hjk (Fin.ext e.symm)
  have hcj : cornerIndex j = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hf : ((starBlock.rebuild A).getD j default).face k = entry k (Equiv.swap k j) := by
    rw [Block.face_rebuild hlt, Block.newEntry, Block.pullFace,
      if_pos (show (j : ℕ) < starBlock.newSize from j.isLt)]
    simp [starBlock, hne, hcj]
  refine Quot.sound ⟨k, ?_, (target_eq _ hf).symm, fun b => ?_⟩
  · simp [starUp, Ne.symm hjk, hk]
  · rw [across_eq _ hf]
    rcases eq_or_ne b k with rfl | hbk
    · simp [starUp, hjk, Ne.symm hjk, hk, hj]
    rcases eq_or_ne b j with rfl | hbj
    · simp [starUp, hk, hj]
    · simp [starUp, Equiv.swap_apply_of_ne_of_ne hbk hbj, hbk, hbj]

theorem maps_star (h : 1 ≤ A.length) : starBlock.Maps A (starToOld h) (starToNew h) where
  toOld_shift q hq := ⟨_, by simp [starBlock] at hq ⊢; omega, rfl, dif_neg (by
    simp [starBlock] at hq; omega)⟩
  toNew_shift q hq := ⟨_, by simp [starBlock] at hq ⊢; omega, rfl, dif_neg (by
    simp [starBlock] at hq; omega)⟩
  toOld_outer n b s p hn hp q hq hb := by
    simp only [starBlock] at hn hp
    split_ifs at hp with e
    obtain ⟨rfl, rfl⟩ : 0 = s ∧ id = p := by simpa using hp
    refine ⟨_, rfl, fun c => ?_, dif_pos (hq ▸ hn)⟩
    have : cornerIndex q.1 = b := Fin.ext (by simp only [cornerIndex]; omega)
    rcases eq_or_ne c b with rfl | hc
    · simp [starDown, this, hb]
    · simp [starDown, this, hb, hc]
  toNew_outer s c n r hs hr q hq hc := by
    simp only [starBlock, Option.some.injEq, Prod.mk.injEq] at hs hr
    obtain ⟨rfl, rfl⟩ := hr
    have hm := leastWeight_eq_zero hc
    refine ⟨_, rfl, fun b => ?_, starToNew_eq h (by omega) (hc.trans hm.symm)⟩
    rcases eq_or_ne b c with rfl | hb
    · simp [starUp, hm, hc]
    · simp [starUp, hm, hb]
  toOld_inner q q' b hn hp hb hq' hw := by
    simp only [starBlock, entry, encode_div, encode_mod, permOf_encode] at hn hp hq' hw
    have hbn : (b : ℕ) ≠ q.1 := fun e => by simp [e] at hp
    rw [starToOld, starToOld, dif_pos hn, dif_pos (by omega)]
    refine congrArg (fun w => Quot.mk _ (_, w)) (Subtype.ext (funext fun c => ?_))
    obtain ⟨k, hk⟩ : ∃ k, cornerIndex q.1 = k := ⟨_, rfl⟩
    have hk' : cornerIndex q'.1 = b := Fin.ext (by simp only [cornerIndex]; omega)
    have hbk : b ≠ k := fun e => hbn (by rw [e, ← hk, cornerIndex]; simp; omega)
    simp only [hk] at hw ⊢
    have e₁ : q'.2.1 b = q.2.1 k := by simpa using hw k
    have e₂ : q'.2.1 k = 0 := by simpa [hb] using hw b
    simp only [starDown, hk', e₁]
    rcases eq_or_ne c k with rfl | hck
    · simp [e₂, hbk.symm]
    rcases eq_or_ne c b with rfl | hcb
    · simp [hb, hbk]
    · have := hw c
      rw [Equiv.swap_apply_of_ne_of_ne hcb hck] at this
      simp [this, hck, hcb]
  toNew_inner q q' c hs hb := by simp [starBlock] at hb
  continuous_toOld := continuous_of_forall_cell fun i => by
    by_cases hi : (i : ℕ) < 4 <;> simp only [starToOld, hi, dite_true, dite_false]
    · exact continuous_quot_mk.comp
        ((continuous_const).prodMk (continuous_starDown (cornerIndex i)))
    · exact continuous_quot_mk.comp (Continuous.prodMk_right (⟨i - 3, by
        have := i.isLt; have := length_star h; omega⟩ : Fin A.length))
  continuous_toNew := continuous_of_forall_cell fun i => by
    by_cases hi : (i : ℕ) < 1
    · refine continuous_of_cases (fun k : Fin 4 => {v | v.1 k = leastWeight v})
        (fun k => ?_) exists_eq_leastWeight
        (fun k v => Quot.mk _ (⟨k, by have := length_star h; omega⟩, starUp k v))
        (fun k => continuous_quot_mk.comp (continuous_const.prodMk (continuous_starUp k)))
        fun k v hv => starToNew_eq h (q := (i, v)) (by simp; omega) hv
      exact isClosed_eq ((continuous_apply k).comp continuous_subtype_val)
        (by unfold leastWeight; fun_prop)
    · simp only [starToNew, hi, dite_false]
      exact continuous_quot_mk.comp (Continuous.prodMk_right (⟨i + 3, by
        have := i.isLt; have := length_star h; omega⟩ : Fin (starBlock.rebuild A).length))
  toOld_toNew q hq := by
    simp only [starBlock] at hq
    obtain ⟨k, hk⟩ := exists_eq_leastWeight q.2
    refine ⟨_, starToNew_eq h (by omega) hk, ?_⟩
    rw [starToOld, dif_pos k.isLt]
    refine congrArg (Quot.mk _) (Point.ext' (by simp; omega) fun b => ?_)
    have : cornerIndex k = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    rcases eq_or_ne b k with rfl | hb
    · simp [starDown, starUp, this, hk]
      ring
    · simp [starDown, starUp, this, hk, hb]
      ring
  toNew_toOld q hq := by
    simp only [starBlock] at hq
    refine ⟨_, dif_pos hq, ?_⟩
    set k := cornerIndex q.1 with hk
    have hm : leastWeight (starDown k q.2) = q.2.1 k / 4 := by
      refine le_antisymm (by simpa [starDown] using leastWeight_le (starDown k q.2) k) ?_
      obtain ⟨j, hj⟩ := exists_eq_leastWeight (starDown k q.2)
      rw [← hj]
      have := q.2.2.1 j
      simp only [starDown]
      split_ifs <;> linarith
    rw [starToNew_eq h rfl (k := k) (by rw [hm]; simp [starDown])]
    refine congrArg (Quot.mk _) (Point.ext' (by simp [hk, cornerIndex]; omega) fun b => ?_)
    rcases eq_or_ne b k with rfl | hb
    · simp [starUp, hm]
      simp [starDown]
      ring
    · simp [starUp, hm, hb]
      simp [starDown, hb]
  toOld_ideal n a hn hi := by
    simp only [starBlock] at hn hi
    rw [testBit_maskSum, Bool.and_eq_true, decide_eq_true_iff] at hi
    refine ⟨⟨0, h⟩, a, hi.2, (dif_pos hn).trans (congrArg (fun w => Quot.mk _ (_, w))
      (Subtype.ext (funext fun b => ?_)))⟩
    have := hi.1.symm
    rcases eq_or_ne b (cornerIndex n) with rfl | hb
    · simp [starDown, corner, this]
    · simp [starDown, corner, this, hb]
  toNew_ideal s a hs hi := by
    simp only [starBlock] at hs
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, k ≠ a :=
      ⟨if a = 0 then 1 else 0, by split_ifs with e <;> simp [e, Ne.symm]⟩
    have hz : (corner a : stdSimplex ℝ (Fin 4)).1 k = 0 := by simp [corner, hk]
    have hm := leastWeight_eq_zero hz
    have hlt : (k : ℕ) < (starBlock.rebuild A).length := by have := length_star h; omega
    refine ⟨⟨k, hlt⟩, a, ?_, (starToNew_eq h (by simp; omega) (hz.trans hm.symm)).trans ?_⟩
    · rw [Block.isIdeal_rebuild hlt, if_pos (show (k : ℕ) < starBlock.newSize from k.isLt)]
      simp only [starBlock]
      have : cornerIndex k = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
      rw [testBit_maskSum, this]
      simp [Ne.symm hk, show (s : ℕ) = 0 by omega ▸ hi]
    · refine congrArg (fun w => Quot.mk _ (_, w)) (Subtype.ext (funext fun b => ?_))
      rcases eq_or_ne b k with rfl | hb
      · simp [starUp, hm, hz]
      · simp [starUp, hm, hb]

/-- Starring the first tetrahedron at its centre does not change the glued space. -/
theorem nonempty_homeomorph_starBlock (hA : starBlock.IsClean A) :
    Nonempty (Space A ≃ₜ Space (starBlock.rebuild A)) :=
  Block.nonempty_homeomorph (maps_star hA.1) isBlock_starBlock hA

end Canon.GluedTetrahedra

end
