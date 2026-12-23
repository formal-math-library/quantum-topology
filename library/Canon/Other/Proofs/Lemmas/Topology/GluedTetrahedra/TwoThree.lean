import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.Star

/-!
# Two tetrahedra with a common face as three with a common edge

When the first two tetrahedra of a table are glued by the faces opposite their last corners, with
the corners in order, their union is also that of three tetrahedra round the segment that joins
the two last corners; the `k`-th of them has the last corner of the second as its corner `k`. The
glued space does not change.

## Main results

* `Canon.GluedTetrahedra.nonempty_homeomorph_twoThreeBlock`
-/

noncomputable section

open Set

namespace Canon.GluedTetrahedra

/-- The rule of cutting two tetrahedra with a common face into three. -/
def twoThreeBlock : Block where
  oldSize := 2
  newSize := 3
  pull n b :=
    if (b : ℕ) = n then some (0, id)
    else if (b : ℕ) = 3 then some (1, Equiv.swap (cornerIndex n) 3)
    else none
  back s c :=
    if (c : ℕ) = 3 then none
    else if s = 0 then some (c, id) else some (c, Equiv.swap c 3)
  inner n b := entry b (Equiv.swap b (cornerIndex n))
  ideal A n := ([0, 1, 2, 3].map fun a : Fin 4 =>
    if (if a = cornerIndex n then isIdeal A 1 3
      else isIdeal A 0 a || decide (a ≠ 3) && isIdeal A 1 a) then 2 ^ a.val else 0).sum

theorem isBlock_twoThreeBlock : twoThreeBlock.IsBlock := by
  refine ⟨fun n hn b s p h => ?_, fun s hs c n r h => ?_⟩
  · simp only [twoThreeBlock] at hn h ⊢
    split_ifs at h with hb hb'
    · obtain ⟨rfl, rfl⟩ : 0 = s ∧ id = p := by simpa using h
      refine ⟨by omega, id, ?_, rfl, rfl⟩
      rw [if_neg (by simp only [id_eq]; omega), if_pos rfl]
      simp [hb]
    · obtain ⟨rfl, rfl⟩ : 1 = s ∧ ⇑(Equiv.swap (cornerIndex n) 3) = p := by simpa using h
      obtain rfl : b = 3 := Fin.ext hb'
      have hc : ((cornerIndex n : Fin 4) : ℕ) = n := Nat.mod_eq_of_lt (by omega)
      refine ⟨by omega, Equiv.swap (cornerIndex n) 3, ?_, funext fun x => ?_, funext fun x => ?_⟩
      · rw [Equiv.swap_apply_right, if_neg (by omega), if_neg one_ne_zero, hc]
      all_goals simp
  · simp only [twoThreeBlock] at hs h ⊢
    split_ifs at h with hc h0
    · obtain ⟨rfl, rfl⟩ : (c : ℕ) = n ∧ id = r := by simpa using h
      exact ⟨by omega, id, by simp [h0], rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ : (c : ℕ) = n ∧ ⇑(Equiv.swap c 3) = r := by simpa using h
      have hcc : cornerIndex c = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)
      refine ⟨by omega, Equiv.swap c 3, ?_, funext fun x => ?_, funext fun x => ?_⟩
      · rw [Equiv.swap_apply_left, if_neg (by simpa using Ne.symm hc), hcc, show s = 1 by omega]
        rfl
      all_goals simp

/-! ### The maps -/

/-- The least weight at the common face. -/
def equatorWeight (v : stdSimplex ℝ (Fin 4)) : ℝ := min (min (v.1 0) (v.1 1)) (v.1 2)

theorem equatorWeight_le (v : stdSimplex ℝ (Fin 4)) (k : Fin 3) :
    equatorWeight v ≤ v.1 k.castSucc := by
  fin_cases k <;> simp [equatorWeight]

theorem equatorWeight_nonneg (v : stdSimplex ℝ (Fin 4)) : 0 ≤ equatorWeight v := by
  simp [equatorWeight, v.2.1]

theorem exists_eq_equatorWeight (v : stdSimplex ℝ (Fin 4)) :
    ∃ k : Fin 3, v.1 k.castSucc = equatorWeight v := by
  unfold equatorWeight
  rcases min_choice (min (v.1 0) (v.1 1)) (v.1 2) with e | e <;> rw [e]
  · rcases min_choice (v.1 0) (v.1 1) with e | e <;> rw [e]
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · exact ⟨2, rfl⟩

theorem equatorWeight_eq_zero {v : stdSimplex ℝ (Fin 4)} {k : Fin 3}
    (h : v.1 k.castSucc = 0) : equatorWeight v = 0 :=
  le_antisymm (h ▸ equatorWeight_le v k) (equatorWeight_nonneg v)

@[fun_prop]
theorem continuous_equatorWeight : Continuous equatorWeight := by
  unfold equatorWeight
  fun_prop

/-- The old weights of a point of the `k`-th new tetrahedron; the old tetrahedron is the first
when the weight at the last corner is at least that at the corner `k`. -/
def twoThreeDown (k : Fin 3) (w : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun b => if b = 3 then |w.1 3 - w.1 k.castSucc|
    else (if b = k.castSucc then 0 else w.1 b) + 2 * min (w.1 3) (w.1 k.castSucc) / 3, fun b => by
    have := w.2.1 b; have := le_min (w.2.1 3) (w.2.1 k.castSucc)
    have := abs_nonneg (w.1 3 - w.1 k.castSucc)
    dsimp only; split_ifs <;> linarith, by
    have := w.2.2
    rcases le_total (w.1 3) (w.1 k.castSucc) with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_left h]
      simp only [Fin.sum_univ_four] at this ⊢
      fin_cases k <;> simp at * <;> linarith
    · rw [abs_of_nonneg (by linarith), min_eq_right h]
      simp only [Fin.sum_univ_four] at this ⊢
      fin_cases k <;> simp at * <;> linarith⟩

/-- The weights in the `k`-th new tetrahedron of a point of the old tetrahedron `s`, right when
`k` has the least weight at the common face. -/
def twoThreeUp (s : ℕ) (k : Fin 3) (v : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun b => if b = k.castSucc then v.1 k.castSucc + equatorWeight v / 2 +
        (if s = 0 then 0 else v.1 3)
    else if b = 3 then 3 * equatorWeight v / 2 + (if s = 0 then v.1 3 else 0)
    else v.1 b - equatorWeight v, fun b => by
    have := equatorWeight_nonneg v; have := v.2.1 3; have := v.2.1 k.castSucc
    dsimp only
    split_ifs with h₁ h₂ h₃ h₄
    all_goals first
      | linarith
      | (obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (show b ≠ Fin.last 3 by assumption)
         linarith [equatorWeight_le v j]), by
    have := v.2.2
    simp only [Fin.sum_univ_four] at this ⊢
    fin_cases k <;> split_ifs <;> simp at * <;> linarith⟩

theorem continuous_twoThreeDown (k : Fin 3) : Continuous (twoThreeDown k) := by
  refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
  split_ifs <;> fun_prop

theorem continuous_twoThreeUp (s : ℕ) (k : Fin 3) : Continuous (twoThreeUp s k) := by
  refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
  split_ifs <;> fun_prop

/-- A corner on the common face with the least weight there. -/
def equatorCorner (v : stdSimplex ℝ (Fin 4)) : Fin 3 := (exists_eq_equatorWeight v).choose

variable {A : Table}

theorem length_twoThree (h : 2 ≤ A.length) :
    (twoThreeBlock.rebuild A).length = A.length + 1 := by
  rw [Block.length_rebuild]
  simp [twoThreeBlock]
  omega

/-- The map from the new points. -/
def twoThreeToOld (h : 2 ≤ A.length) (q : Point (twoThreeBlock.rebuild A)) : Closed A :=
  if hq : (q.1 : ℕ) < 3 then
    if q.2.1 (Fin.castSucc ⟨q.1, hq⟩) ≤ q.2.1 3 then
      Quot.mk _ (⟨0, by omega⟩, twoThreeDown ⟨q.1, hq⟩ q.2)
    else Quot.mk _ (⟨1, h⟩, twoThreeDown ⟨q.1, hq⟩ q.2)
  else Quot.mk _ (⟨q.1 - 1, by have := q.1.isLt; have := length_twoThree h; omega⟩, q.2)

/-- The map from the old points. -/
def twoThreeToNew (h : 2 ≤ A.length) (q : Point A) : Closed (twoThreeBlock.rebuild A) :=
  if hq : (q.1 : ℕ) < 2 then Quot.mk _ (⟨equatorCorner q.2, by
    have := length_twoThree h; have := (equatorCorner q.2).isLt; omega⟩,
      twoThreeUp q.1 (equatorCorner q.2) q.2)
  else Quot.mk _ (⟨q.1 + 1, by have := q.1.isLt; have := length_twoThree h; omega⟩, q.2)

/-- The first two tetrahedra are glued by their last faces with the corners in order. -/
structure IsPyramidPair (A : Table) : Prop where
  two_le : 2 ≤ A.length
  target_zero : target A 0 3 = 1
  target_one : target A 1 3 = 0
  across_zero : across A 0 3 = id
  across_one : across A 1 3 = id

variable (h : IsPyramidPair A)
include h

/-- Points on the common face with equal weights are glued. -/
theorem IsPyramidPair.glue {v : stdSimplex ℝ (Fin 4)} (hv : v.1 3 = 0) :
    (Quot.mk _ (⟨0, zero_lt_two.trans_le h.two_le⟩, v) : Closed A) =
      Quot.mk _ (⟨1, h.two_le⟩, v) :=
  Quot.sound ⟨3, hv, h.target_zero.symm, fun b => by rw [h.across_zero]; rfl⟩

/-- The point under a new one with more weight at the second last corner. -/
theorem IsPyramidPair.toOld_eq {q : Point (twoThreeBlock.rebuild A)} (hq : (q.1 : ℕ) < 3)
    (hle : q.2.1 3 ≤ q.2.1 (Fin.castSucc ⟨q.1, hq⟩)) :
    twoThreeToOld h.two_le q = Quot.mk _ (⟨1, h.two_le⟩, twoThreeDown ⟨q.1, hq⟩ q.2) := by
  rw [twoThreeToOld, dif_pos hq]
  split_ifs with h'
  · exact h.glue (by simp [twoThreeDown, le_antisymm hle h'])
  · rfl

/-- Any corner with the least weight on the common face gives the new point. -/
theorem IsPyramidPair.toNew_eq {q : Point A} (hq : (q.1 : ℕ) < 2) {k : Fin 3}
    (hk : q.2.1 k.castSucc = equatorWeight q.2) :
    twoThreeToNew h.two_le q = Quot.mk _ (⟨k, by
      have := length_twoThree h.two_le; have := h.two_le; omega⟩, twoThreeUp q.1 k q.2) := by
  rw [twoThreeToNew, dif_pos hq]
  obtain ⟨j, hje, hj⟩ : ∃ j, equatorCorner q.2 = j ∧ q.2.1 j.castSucc = equatorWeight q.2 :=
    ⟨_, rfl, (exists_eq_equatorWeight q.2).choose_spec⟩
  simp only [hje]
  by_cases hjk : j = k
  · subst hjk; rfl
  have hlt : (j : ℕ) < (twoThreeBlock.rebuild A).length := by
    have := length_twoThree h.two_le; have := h.two_le; omega
  have hne : (k : ℕ) ≠ j := fun e => hjk (Fin.ext e.symm)
  have hcj : cornerIndex j = j.castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hf : ((twoThreeBlock.rebuild A).getD j default).face k.castSucc =
      entry k (Equiv.swap k.castSucc j.castSucc) := by
    rw [Block.face_rebuild hlt, Block.newEntry, Block.pullFace,
      if_pos (show (j : ℕ) < twoThreeBlock.newSize from j.isLt)]
    simp [twoThreeBlock, hne, hcj, show (k : ℕ) ≠ 3 by omega]
  have hjk' : j.castSucc ≠ k.castSucc := fun e => hjk (Fin.castSucc_injective _ e)
  have hk3 : k.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last k
  have hj3 : j.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last j
  refine Quot.sound ⟨k.castSucc, ?_, (target_eq _ hf).symm, fun b => ?_⟩
  · simp [twoThreeUp, hjk'.symm, hk3, hk]
  · rw [across_eq _ hf]
    rcases eq_or_ne b k.castSucc with rfl | hbk
    · simp [twoThreeUp, hjk', hjk'.symm, hk3, hj3, hk, hj]
    rcases eq_or_ne b j.castSucc with rfl | hbj
    · simp [twoThreeUp, hk, hj]
    · simp [twoThreeUp, Equiv.swap_apply_of_ne_of_ne hbk hbj, hbk, hbj]

theorem IsPyramidPair.maps : twoThreeBlock.Maps A (twoThreeToOld h.two_le)
    (twoThreeToNew h.two_le) where
  toOld_shift q hq := ⟨_, by simp [twoThreeBlock] at hq ⊢; omega, rfl, dif_neg (by
    simp [twoThreeBlock] at hq; omega)⟩
  toNew_shift q hq := ⟨_, by simp [twoThreeBlock] at hq ⊢; omega, rfl, dif_neg (by
    simp [twoThreeBlock] at hq; omega)⟩
  toOld_outer n b s p hn hp q hq hb := by
    simp only [twoThreeBlock] at hn hp
    have hk : (q.1 : ℕ) < 3 := hq ▸ hn
    have hk3 : Fin.castSucc ⟨q.1, hk⟩ ≠ (3 : Fin 4) := Fin.castSucc_ne_last _
    split_ifs at hp with e e'
    · obtain ⟨rfl, rfl⟩ : 0 = s ∧ id = p := by simpa using hp
      have hkb : Fin.castSucc ⟨q.1, hk⟩ = b := Fin.ext (by simpa [hq] using e.symm)
      refine ⟨_, rfl, fun c => ?_, (dif_pos hk).trans (if_pos (by rw [hkb, hb]; exact q.2.2.1 3))⟩
      have h3 := q.2.2.1 3
      rcases eq_or_ne c 3 with rfl | hc
      · simp [twoThreeDown, hkb, hb, abs_of_nonneg h3]
      rcases eq_or_ne c b with rfl | hcb
      · simp [twoThreeDown, hkb, hb, hc, min_eq_right h3]
      · simp [twoThreeDown, hkb, hb, hc, hcb, min_eq_right h3]
    · obtain ⟨rfl, rfl⟩ : 1 = s ∧ ⇑(Equiv.swap (cornerIndex n) 3) = p := by simpa using hp
      obtain rfl : b = 3 := Fin.ext e'
      have hkn : cornerIndex n = Fin.castSucc ⟨q.1, hk⟩ :=
        Fin.ext (by simp [cornerIndex, hq]; omega)
      have hnn := q.2.2.1 (Fin.castSucc ⟨q.1, hk⟩)
      refine ⟨_, rfl, fun c => ?_, h.toOld_eq hk (hb ▸ hnn)⟩
      rw [hkn]
      clear hkn
      generalize (⟨q.1, hk⟩ : Fin 3) = k at hk3 hnn ⊢
      rcases eq_or_ne c 3 with rfl | hc
      · simp [twoThreeDown, hk3, hb, min_eq_left hnn]
      rcases eq_or_ne c k.castSucc with rfl | hck
      · simp [twoThreeDown, hb, abs_of_nonneg hnn]
      · simp [twoThreeDown, hb, hc, hck, min_eq_left hnn, Equiv.swap_apply_of_ne_of_ne hck hc]
  toNew_outer s c n r hs hr q hq hc := by
    simp only [twoThreeBlock] at hs hr
    have hc3 : (c : ℕ) ≠ 3 := fun e => by simp [e] at hr
    have hcs : Fin.castSucc ⟨c, by omega⟩ = c := rfl
    have hm := equatorWeight_eq_zero (k := ⟨c, by omega⟩) (hcs ▸ hc)
    have hc3' : c ≠ 3 := fun e => hc3 (by rw [e]; rfl)
    rw [if_neg hc3] at hr
    split_ifs at hr with h0
    · obtain ⟨rfl, rfl⟩ : (c : ℕ) = n ∧ id = r := by simpa using hr
      refine ⟨_, rfl, fun b => ?_, h.toNew_eq (k := ⟨c, by omega⟩) (by omega)
        (by rw [hcs, hc, hm])⟩
      rcases eq_or_ne b c with rfl | hb
      · simp [twoThreeUp, hcs, hc, hm, hq, h0]
      rcases eq_or_ne b 3 with rfl | hb3
      · simp [twoThreeUp, hcs, hm, hq, h0, hb]
      · simp [twoThreeUp, hcs, hm, hb, hb3]
    · obtain ⟨rfl, rfl⟩ : (c : ℕ) = n ∧ ⇑(Equiv.swap c 3) = r := by simpa using hr
      refine ⟨_, rfl, fun b => ?_, h.toNew_eq (k := ⟨c, by omega⟩) (by omega)
        (by rw [hcs, hc, hm])⟩
      rcases eq_or_ne b c with rfl | hb
      · simp [twoThreeUp, hcs, hc, hm, hq, h0, hc3'.symm]
      rcases eq_or_ne b 3 with rfl | hb3
      · simp [twoThreeUp, hcs, hc, hm, hq, h0]
      · simp [twoThreeUp, hcs, hm, hb, hb3, Equiv.swap_apply_of_ne_of_ne hb hb3]
  toOld_inner q q' b hn hp hb hq' hw := by
    simp only [twoThreeBlock, entry, encode_div, encode_mod, permOf_encode] at hn hp hq' hw
    split_ifs at hp with e e'
    have hb3 : (b : ℕ) < 3 := by omega
    have hn' : (q'.1 : ℕ) < 3 := by omega
    obtain ⟨k, hk⟩ : ∃ k, (⟨q.1, hn⟩ : Fin 3) = k := ⟨_, rfl⟩
    have hk' : (⟨q'.1, hn'⟩ : Fin 3).castSucc = b := Fin.ext (by simpa using hq')
    have hci : cornerIndex q.1 = k.castSucc :=
      Fin.ext (by rw [← hk]; simp [cornerIndex]; omega)
    have hbk : b ≠ k.castSucc := fun e₀ => e (by rw [e₀, ← hk]; rfl)
    have hb3' : b ≠ 3 := fun e₀ => e' (by rw [e₀]; rfl)
    have hk3 : k.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last k
    rw [hci] at hw
    have e₁ : q'.2.1 b = q.2.1 k.castSucc := by simpa using hw k.castSucc
    have e₂ : q'.2.1 k.castSucc = 0 := by simpa [hb] using hw b
    have e₃ : q'.2.1 3 = q.2.1 3 := by
      simpa [Equiv.swap_apply_of_ne_of_ne hb3'.symm hk3.symm] using hw 3
    have hd : twoThreeDown ⟨q'.1, hn'⟩ q'.2 = twoThreeDown ⟨q.1, hn⟩ q.2 := by
      refine Subtype.ext (funext fun c => ?_)
      simp only [twoThreeDown, hk, hk', e₁, e₃]
      rcases eq_or_ne c k.castSucc with rfl | hck
      · simp [e₂, hk3, hbk.symm]
      rcases eq_or_ne c b with rfl | hcb
      · simp [hb, hb3', hbk]
      rcases eq_or_ne c 3 with rfl | hc3
      · simp
      · have := hw c
        rw [Equiv.swap_apply_of_ne_of_ne hcb hck] at this
        simp [this, hck, hcb, hc3]
    simp only [twoThreeToOld, dif_pos hn, dif_pos hn', hd, hk, hk', e₁, e₃]
  toNew_inner q q' c hs hb hc hq' hw := by
    simp only [twoThreeBlock] at hs hb
    obtain rfl : c = 3 := by
      by_contra hc3
      rw [if_neg (show (c : ℕ) ≠ 3 from fun e => hc3 (Fin.ext e))] at hb
      split_ifs at hb
    have hw' : q'.2 = q.2 := Subtype.ext (funext fun d => by
      rcases (by omega : (q.1 : ℕ) = 0 ∨ (q.1 : ℕ) = 1) with e | e <;> rw [e] at hw
      · simpa [h.across_zero] using hw d
      · simpa [h.across_one] using hw d)
    have hs' : (q'.1 : ℕ) < 2 := by
      rcases (by omega : (q.1 : ℕ) = 0 ∨ (q.1 : ℕ) = 1) with e | e <;> rw [e] at hq'
      · rw [h.target_zero] at hq'; omega
      · rw [h.target_one] at hq'; omega
    obtain ⟨k, hk⟩ := exists_eq_equatorWeight q.2
    rw [h.toNew_eq hs hk, h.toNew_eq hs' (hw'.symm ▸ hk)]
    refine congrArg (fun w => Quot.mk _ (_, w)) (Subtype.ext (funext fun b => ?_))
    simp [twoThreeUp, hw', hc]
  continuous_toOld := continuous_of_forall_cell fun i => by
    by_cases hi : (i : ℕ) < 3
    · refine continuous_of_cases
        (fun t : Bool => if t then {v | v.1 (Fin.castSucc ⟨i, hi⟩) ≤ v.1 3}
          else {v | v.1 3 ≤ v.1 (Fin.castSucc ⟨i, hi⟩)})
        (fun t => by cases t <;> exact isClosed_le (by fun_prop) (by fun_prop))
        (fun v => (le_total (v.1 (Fin.castSucc ⟨i, hi⟩)) (v.1 3)).elim
          (fun e => ⟨true, e⟩) fun e => ⟨false, e⟩)
        (fun t v => if t then Quot.mk _ (⟨0, by have := h.two_le; omega⟩, twoThreeDown ⟨i, hi⟩ v)
          else Quot.mk _ (⟨1, h.two_le⟩, twoThreeDown ⟨i, hi⟩ v))
        (fun t => by
          cases t <;>
            exact continuous_quot_mk.comp
              (continuous_const.prodMk (continuous_twoThreeDown ⟨i, hi⟩)))
        fun t v hv => ?_
      cases t
      · exact h.toOld_eq (q := (i, v)) hi hv
      · exact (dif_pos hi).trans (if_pos hv)
    · simp only [twoThreeToOld, hi, dite_false]
      exact continuous_quot_mk.comp (Continuous.prodMk_right (⟨i - 1, by
        have := i.isLt; have := length_twoThree h.two_le; omega⟩ : Fin A.length))
  continuous_toNew := continuous_of_forall_cell fun i => by
    by_cases hi : (i : ℕ) < 2
    · refine continuous_of_cases (fun k : Fin 3 => {v | v.1 k.castSucc = equatorWeight v})
        (fun k => isClosed_eq (by fun_prop) (by fun_prop)) exists_eq_equatorWeight
        (fun k v => Quot.mk _ (⟨k, by have := length_twoThree h.two_le; have := h.two_le; omega⟩,
          twoThreeUp i k v))
        (fun k => continuous_quot_mk.comp (continuous_const.prodMk (continuous_twoThreeUp i k)))
        fun k v hv => h.toNew_eq (q := (i, v)) hi hv
    · simp only [twoThreeToNew, hi, dite_false]
      exact continuous_quot_mk.comp (Continuous.prodMk_right (⟨i + 1, by
        have := i.isLt; have := length_twoThree h.two_le; omega⟩ :
          Fin (twoThreeBlock.rebuild A).length))
  toOld_toNew q hq := by
    simp only [twoThreeBlock] at hq
    obtain ⟨k, hk⟩ := exists_eq_equatorWeight q.2
    refine ⟨_, h.toNew_eq hq hk, ?_⟩
    have hk3 : k.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last k
    have h3 := q.2.2.1 3
    have hd : twoThreeDown k (twoThreeUp q.1 k q.2) = q.2 := by
      refine Subtype.ext (funext fun b => ?_)
      rcases eq_or_ne b 3 with rfl | hb3
      · rcases (by omega : (q.1 : ℕ) = 0 ∨ (q.1 : ℕ) = 1) with e | e
        · simp [twoThreeDown, twoThreeUp, hk, hk3.symm, e]
          rw [abs_of_nonneg (by linarith)]
          ring
        · simp [twoThreeDown, twoThreeUp, hk, hk3.symm, e]
          rw [abs_of_nonpos (by linarith)]
          ring
      rcases eq_or_ne b k.castSucc with rfl | hb
      · rcases (by omega : (q.1 : ℕ) = 0 ∨ (q.1 : ℕ) = 1) with e | e
        · simp [twoThreeDown, twoThreeUp, hk, hk3, hk3.symm, e]
          rw [min_eq_right (by linarith)]
          ring
        · simp [twoThreeDown, twoThreeUp, hk, hk3, hk3.symm, e]
          rw [min_eq_left (by linarith)]
          ring
      · rcases (by omega : (q.1 : ℕ) = 0 ∨ (q.1 : ℕ) = 1) with e | e
        · simp [twoThreeDown, twoThreeUp, hk, hk3.symm, e, hb, hb3]
          rw [min_eq_right (by linarith)]
          ring
        · simp [twoThreeDown, twoThreeUp, hk, hk3.symm, e, hb, hb3]
          rw [min_eq_left (by linarith)]
          ring
    rcases (by omega : (q.1 : ℕ) = 0 ∨ (q.1 : ℕ) = 1) with e | e
    · refine (dif_pos k.isLt).trans ((if_pos ?_).trans
        (congrArg (Quot.mk _) (Prod.ext (Fin.ext e.symm) hd)))
      simp [twoThreeUp, hk, hk3.symm, e]
      linarith
    · refine (h.toOld_eq k.isLt ?_).trans
        (congrArg (Quot.mk _) (Prod.ext (Fin.ext e.symm) hd))
      simp [twoThreeUp, hk, hk3.symm, e]
      linarith
  toNew_toOld q hq := by
    simp only [twoThreeBlock] at hq
    obtain ⟨k, hk⟩ : ∃ k, (⟨q.1, hq⟩ : Fin 3) = k := ⟨_, rfl⟩
    have hk3 : k.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last k
    have hm : equatorWeight (twoThreeDown k q.2) =
        2 * min (q.2.1 3) (q.2.1 k.castSucc) / 3 := by
      refine le_antisymm
        ((equatorWeight_le _ k).trans (le_of_eq (by simp [twoThreeDown, hk3]))) ?_
      obtain ⟨j, hj⟩ := exists_eq_equatorWeight (twoThreeDown k q.2)
      rw [← hj]
      have := q.2.2.1 j.castSucc
      have hj3 : j.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last j
      simp only [twoThreeDown, if_neg hj3]
      split_ifs <;> linarith
    have hsel : (twoThreeDown k q.2).1 k.castSucc = equatorWeight (twoThreeDown k q.2) := by
      rw [hm]; simp [twoThreeDown, hk3]
    have hkq : (k : ℕ) = q.1 := by rw [← hk]
    rcases le_total (q.2.1 k.castSucc) (q.2.1 3) with hle | hle
    · have hu : twoThreeUp 0 k (twoThreeDown k q.2) = q.2 := by
        refine Subtype.ext (funext fun b => ?_)
        rcases eq_or_ne b k.castSucc with rfl | hb
        · simp [twoThreeUp, hm]
          simp [twoThreeDown, hk3, min_eq_right hle]
          ring
        rcases eq_or_ne b 3 with rfl | hb3
        · simp [twoThreeUp, hm, hb]
          simp [twoThreeDown, min_eq_right hle, abs_of_nonneg (sub_nonneg.2 hle)]
          ring
        · simp [twoThreeUp, hm, hb, hb3]
          simp [twoThreeDown, hb, hb3]
      refine ⟨_, (dif_pos hq).trans (if_pos (by rw [hk]; exact hle)), ?_⟩
      rw [hk, h.toNew_eq (by simp) hsel]
      exact congrArg (Quot.mk _) (Prod.ext (Fin.ext hkq) hu)
    · have hu : twoThreeUp 1 k (twoThreeDown k q.2) = q.2 := by
        refine Subtype.ext (funext fun b => ?_)
        rcases eq_or_ne b k.castSucc with rfl | hb
        · simp [twoThreeUp, hm]
          simp [twoThreeDown, hk3, min_eq_left hle, abs_of_nonpos (sub_nonpos.2 hle)]
          ring
        rcases eq_or_ne b 3 with rfl | hb3
        · simp [twoThreeUp, hm, hb]
          simp [min_eq_left hle]
          ring
        · simp [twoThreeUp, hm, hb, hb3]
          simp [twoThreeDown, hb, hb3]
      refine ⟨_, h.toOld_eq hq (by rw [hk]; exact hle), ?_⟩
      rw [hk, h.toNew_eq (by simp) hsel]
      exact congrArg (Quot.mk _) (Prod.ext (Fin.ext hkq) hu)
  toOld_ideal n a hn hi := by
    simp only [twoThreeBlock] at hn hi
    rw [testBit_maskSum] at hi
    obtain ⟨k, hk⟩ : ∃ k, (⟨n, hn⟩ : Fin 3) = k := ⟨_, rfl⟩
    have hk3 : k.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last k
    have hci : cornerIndex n = k.castSucc :=
      Fin.ext (by rw [← hk]; simp [cornerIndex]; omega)
    rw [hci] at hi
    rcases eq_or_ne a k.castSucc with rfl | hak
    · rw [if_pos rfl] at hi
      refine ⟨⟨1, h.two_le⟩, 3, hi, (h.toOld_eq hn (by simp [hk, corner, hk3.symm])).trans
        (congrArg (fun w => Quot.mk _ (_, w)) (Subtype.ext (funext fun b => ?_)))⟩
      rcases eq_or_ne b 3 with rfl | hb
      · simp [twoThreeDown, hk, corner, hk3.symm]
      · rcases eq_or_ne b k.castSucc with rfl | hbk <;>
          simp [twoThreeDown, corner, hk3.symm, *]
    rw [if_neg hak, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at hi
    have hd : twoThreeDown k (corner a) = corner a := by
      refine Subtype.ext (funext fun b => ?_)
      rcases eq_or_ne b 3 with rfl | hb
      · rcases eq_or_ne a 3 with rfl | ha <;>
          simp_all [twoThreeDown, corner, hak.symm, Ne.symm]
      rcases eq_or_ne b k.castSucc with rfl | hbk <;> rcases eq_or_ne a 3 with rfl | ha <;>
        simp_all [twoThreeDown, corner, hak.symm, Ne.symm]
    have hF : twoThreeToOld h.two_le (n, corner a) =
        Quot.mk _ (⟨0, by have := h.two_le; omega⟩, corner a) := by
      refine (dif_pos hn).trans ((if_pos ?_).trans (by rw [hk, hd]))
      simp [hk, corner, hak.symm]
      exact (corner a).2.1 3
    rcases hi with hi | ⟨ha, hi⟩
    · exact ⟨_, a, hi, hF⟩
    · exact ⟨_, a, hi, hF.trans (h.glue (by simp [corner, ha.symm]))⟩
  toNew_ideal s a hs hi := by
    simp only [twoThreeBlock] at hs
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, k.castSucc ≠ a :=
      ⟨if a = 0 then 1 else 0, by split_ifs with e <;> simp [e, Ne.symm]⟩
    have hk3 : k.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last k
    have hz : (corner a : stdSimplex ℝ (Fin 4)).1 k.castSucc = 0 := by simp [corner, hk]
    have hm := equatorWeight_eq_zero hz
    have hlt : (k : ℕ) < (twoThreeBlock.rebuild A).length := by
      have := length_twoThree h.two_le; have := h.two_le; omega
    have hci : cornerIndex k = k.castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hflag : ∀ b, isIdeal (twoThreeBlock.rebuild A) k b = if b = k.castSucc then
        isIdeal A 1 3 else isIdeal A 0 b || decide (b ≠ 3) && isIdeal A 1 b := fun b => by
      rw [Block.isIdeal_rebuild hlt, if_pos (show (k : ℕ) < twoThreeBlock.newSize from k.isLt)]
      simp only [twoThreeBlock]
      rw [testBit_maskSum, hci]
    have hG := h.toNew_eq (q := (s, corner a)) hs (hz.trans hm.symm)
    rcases (by omega : (s : ℕ) = 0 ∨ (s : ℕ) = 1) with e | e
    · rw [e] at hi
      refine ⟨⟨k, hlt⟩, a, by simp [hflag, Ne.symm hk, hi], hG.trans
        (congrArg (fun w => Quot.mk _ (_, w)) (Subtype.ext (funext fun b => ?_)))⟩
      rcases eq_or_ne b k.castSucc with rfl | hb
      · simp [twoThreeUp, hm, hz, e]
      rcases eq_or_ne b 3 with rfl | hb3 <;> simp [twoThreeUp, *]
    · rw [e] at hi
      by_cases ha : a = 3
      · subst ha
        refine ⟨⟨k, hlt⟩, k.castSucc, by simp [hflag, hi], hG.trans
          (congrArg (fun w => Quot.mk _ (_, w)) (Subtype.ext (funext fun b => ?_)))⟩
        rcases eq_or_ne b k.castSucc with rfl | hb
        · simp [twoThreeUp, hm, e]
          simp [corner, hk3]
        rcases eq_or_ne b 3 with rfl | hb3 <;> simp [twoThreeUp, *] <;>
          simp [corner, *]
      · refine ⟨⟨k, hlt⟩, a, by simp [hflag, Ne.symm hk, hi, ha], hG.trans
          (congrArg (fun w => Quot.mk _ (_, w)) (Subtype.ext (funext fun b => ?_)))⟩
        rcases eq_or_ne b k.castSucc with rfl | hb
        · simp [twoThreeUp, hm, hz, e]
          simp [corner, Ne.symm ha]
        rcases eq_or_ne b 3 with rfl | hb3 <;> simp [twoThreeUp, *]
        simp [corner, Ne.symm ha, *]

/-- Cutting two tetrahedra with a common face into three does not change the glued space. -/
theorem nonempty_homeomorph_twoThreeBlock (hA : twoThreeBlock.IsClean A) :
    Nonempty (Space A ≃ₜ Space (twoThreeBlock.rebuild A)) :=
  Block.nonempty_homeomorph h.maps isBlock_twoThreeBlock hA

end Canon.GluedTetrahedra

end
