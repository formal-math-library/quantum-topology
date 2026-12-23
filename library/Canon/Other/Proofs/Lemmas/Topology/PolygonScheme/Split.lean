import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Moves

/-!
# Cutting a polygon along a chord

A polygon cut along a chord into two, glued along the chord with no change of sheet, gives an
isomorphic scheme. Backwards, this merges two polygons along a side between them.

## Main results

* `Canon.PolygonScheme.exists_iso_split`
-/

noncomputable section

open Set Metric
open scoped Real

namespace Canon

namespace PolygonScheme

variable {ι ι' α α' G : Type*} [Group G] {P : PolygonScheme ι α G} {Q : PolygonScheme ι' α' G}

/-- The disc onto its lower half. -/
private def lowerHalfMap (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  discMirror (upperHalfMap (discMirror z))

/-- The inverse of the map onto the lower half, extended by its value on the diameter above it. -/
private def lowerHalfInv (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  discMirror (upperHalfInv (discMirror z))

private theorem continuous_lowerHalfMap : Continuous lowerHalfMap :=
  discMirror.continuous.comp (continuous_upperHalfMap.comp discMirror.continuous)

private theorem continuous_lowerHalfInv : Continuous lowerHalfInv :=
  discMirror.continuous.comp (continuous_upperHalfInv.comp discMirror.continuous)

private theorem lowerHalfInv_lowerHalfMap (z : closedBall (0 : ℂ) 1) :
    lowerHalfInv (lowerHalfMap z) = z := by
  simp [lowerHalfInv, lowerHalfMap, upperHalfInv_upperHalfMap]

private theorem lowerHalfMap_lowerHalfInv {z : closedBall (0 : ℂ) 1} (hz : z.1.im ≤ 0) :
    lowerHalfMap (lowerHalfInv z) = z := by
  simp [lowerHalfInv, lowerHalfMap, upperHalfMap_upperHalfInv (z := discMirror z) (by simpa)]

private theorem im_lowerHalfMap_nonpos (z : closedBall (0 : ℂ) 1) :
    (lowerHalfMap z).1.im ≤ 0 := by
  simpa [lowerHalfMap] using im_upperHalfMap_nonneg (discMirror z)

private theorem discMirror_rimTurnPoint (t : ℝ) :
    discMirror (rimTurnPoint t) = rimTurnPoint (1 - t) := by
  simpa [rimTurnPoint] using discMirror_polygonPoint_sub 1 zero_lt_one t

private theorem lowerHalfMap_rimTurnPoint {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    lowerHalfMap (rimTurnPoint t) = rimTurnPoint t := by
  rw [lowerHalfMap, discMirror_rimTurnPoint,
    upperHalfMap_rimTurnPoint.1 ⟨by linarith [ht.2], by linarith [ht.1]⟩, discMirror_rimTurnPoint,
    sub_sub_cancel]

/-- The two halves meet along the chord, run through in opposite senses. -/
private theorem upperHalfMap_eq_lowerHalfMap {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    upperHalfMap (rimTurnPoint (1 / 2 + s / 2)) = lowerHalfMap (rimTurnPoint ((1 - s) / 2)) ∧
      (upperHalfMap (rimTurnPoint (1 / 2 + s / 2)) : ℂ) = Real.cos (π + π * s) := by
  have e : (upperHalfMap (rimTurnPoint (1 / 2 + s / 2)) : ℂ) = Real.cos (π + π * s) := by
    rw [upperHalfMap_rimTurnPoint.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    congr 2
    ring
  refine ⟨Subtype.ext ?_, e⟩
  rw [e, lowerHalfMap, discMirror_rimTurnPoint, coe_discMirror,
    upperHalfMap_rimTurnPoint.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, Complex.conj_ofReal]
  congr 2
  ring

/-- A polygon cut in two along a chord `x`, glued with no change of sheet. -/
theorem exists_iso_split (ε : Option ι ≃ ι') (τ : α × Bool → α' × Bool)
    (hτ : ∀ a, τ (flipSide a) = flipSide (τ a)) (hτi : Function.Injective τ) (x : α' × Bool)
    (hx : ∀ a, τ a ≠ x ∧ τ a ≠ flipSide x) (i₀ : ι) (p q : List (α × Bool)) (hp : p ≠ [])
    (hq : q ≠ []) (hi₀ : P.word i₀ = p ++ q) (hp' : Q.word (ε none) = p.map τ ++ [x])
    (hq' : Q.word (ε (some i₀)) = flipSide x :: q.map τ)
    (hrest : ∀ i, i ≠ i₀ → Q.word (ε (some i)) = (P.word i).map τ)
    (hw : ∀ a, Q.weight (τ a) = P.weight a) (hx1 : Q.weight x = 1) :
    ∃ E : Iso P Q, ∀ i k a, P.IsSide i k a →
      ∃ i' k', Q.IsSide i' k' (τ a) ∧ E.Carries i k i' k' 1 id := by
  classical
  set m := p.length with hm
  set l := q.length with hl
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 (List.length_pos_iff.2 hp)
  have hlR : (0 : ℝ) < l := Nat.cast_pos.2 (List.length_pos_iff.2 hq)
  have hn : (P.word i₀).length = m + l := by simp [hi₀, hm, hl]
  have hn₁ : (Q.word (ε none)).length = m + 1 := by simp [hp', hm]
  have hn₂ : (Q.word (ε (some i₀))).length = l + 1 := by simp [hq', hl]
  -- the three discs onto the disc, its upper and its lower half
  obtain ⟨R₀, hR₀⟩ : ∃ R : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ k < m, ∀ s ∈ Icc (0 : ℝ) 1,
        R (polygonPoint (m + l) (k + s)) = rimTurnPoint ((k + s) / (2 * m))) ∧
      ∀ k < l, ∀ s ∈ Icc (0 : ℝ) 1,
        R (polygonPoint (m + l) ((m + k : ℕ) + s)) = rimTurnPoint (1 / 2 + (k + s) / (2 * l)) := by
    obtain ⟨R, hR⟩ := exists_rimHomeomorph (n := m + l) (by
        exact Nat.add_pos_left (List.length_pos_iff.2 hp) _)
      (fun k s => if k < m then (k + s) / (2 * m) else 1 / 2 + ((k : ℝ) - m + s) / (2 * l))
      (fun k => if k ≤ m then (k : ℝ) / (2 * m) else 1 / 2 + ((k : ℝ) - m) / (2 * l))
      (fun k _ => by
        by_cases h : k < m
        · simp only [h, h.le, Nat.succ_le_of_lt h, ↓reduceIte]
          exact ⟨by fun_prop, fun x _ y _ hxy => div_lt_div_of_pos_right (by linarith)
            (by positivity), by simp, by push_cast; rfl⟩
        · simp only [h, show ¬ k + 1 ≤ m from h, ↓reduceIte]
          refine ⟨by fun_prop, fun x _ y _ hxy => (add_lt_add_iff_left _).2
            (div_lt_div_of_pos_right (by linarith) (by positivity)), ?_, by push_cast; ring⟩
          by_cases h' : k ≤ m
          · obtain rfl : k = m := le_antisymm h' (not_lt.1 h)
            simp only [h', ↓reduceIte]
            field_simp
            ring
          · simp [h'])
      (by
        simp only [show ¬ m + l ≤ m by
          have := List.length_pos_iff.2 hq; omega, Nat.zero_le, ↓reduceIte]
        push_cast
        field_simp
        ring)
    refine ⟨R, fun k hk s hs => ?_, fun k hk s hs => ?_⟩
    · rw [hR k (by omega) s hs, if_pos hk]
    · rw [hR (m + k) (by omega) s hs, if_neg (by omega)]
      push_cast
      congr 1
      ring
  obtain ⟨R₁, hR₁, hR₁'⟩ : ∃ R : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ k < m, ∀ s ∈ Icc (0 : ℝ) 1,
        R (polygonPoint (m + 1) (k + s)) = rimTurnPoint ((k + s) / (2 * m))) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, R (polygonPoint (m + 1) (m + s)) = rimTurnPoint (1 / 2 + s / 2) := by
    obtain ⟨R, hR⟩ := exists_rimHomeomorph (n := m + 1) (Nat.succ_pos _)
      (fun k s => if k < m then (k + s) / (2 * m) else 1 / 2 + s / 2)
      (fun k => if k ≤ m then (k : ℝ) / (2 * m) else 1)
      (fun k hk => by
        by_cases h : k < m
        · simp only [h, h.le, Nat.succ_le_of_lt h, ↓reduceIte]
          exact ⟨by fun_prop, fun x _ y _ hxy => div_lt_div_of_pos_right (by linarith)
            (by positivity), by simp, by push_cast; rfl⟩
        · obtain rfl : k = m := by omega
          simp only [h, show ¬ m + 1 ≤ m from h, le_refl, ↓reduceIte]
          refine ⟨by fun_prop, fun x _ y _ hxy => by linarith, ?_, by ring⟩
          field_simp
          ring)
      (by simp)
    refine ⟨R, fun k hk s hs => ?_, fun s hs => ?_⟩
    · rw [hR k (by omega) s hs, if_pos hk]
    · rw [hR m (by omega) s hs, if_neg (lt_irrefl m)]
  obtain ⟨R₂, hR₂, hR₂'⟩ : ∃ R : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ k < l, ∀ s ∈ Icc (0 : ℝ) 1,
        R (polygonPoint (l + 1) ((k + 1 : ℕ) + s)) = rimTurnPoint (1 / 2 + (k + s) / (2 * l))) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, R (polygonPoint (l + 1) ((0 : ℕ) + s)) = rimTurnPoint (s / 2) := by
    obtain ⟨R, hR⟩ := exists_rimHomeomorph (n := l + 1) (Nat.succ_pos _)
      (fun k s => if k = 0 then s / 2 else 1 / 2 + ((k : ℝ) - 1 + s) / (2 * l))
      (fun k => if k = 0 then 0 else 1 / 2 + ((k : ℝ) - 1) / (2 * l))
      (fun k _ => by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp only [↓reduceIte, zero_add, one_ne_zero]
          exact ⟨by fun_prop, fun x _ y _ hxy => by linarith, by simp, by simp⟩
        · simp only [h.ne', Nat.succ_ne_zero, ↓reduceIte]
          exact ⟨by fun_prop, fun x _ y _ hxy => (add_lt_add_iff_left _).2
            (div_lt_div_of_pos_right (by linarith) (by positivity)), by simp, by push_cast; ring⟩)
      (by simp only [Nat.succ_ne_zero, ↓reduceIte]; push_cast; field_simp; ring)
    refine ⟨R, fun k hk s hs => ?_, fun s hs => ?_⟩
    · rw [hR (k + 1) (by omega) s hs, if_neg (Nat.succ_ne_zero k)]
      push_cast
      congr 1
      ring
    · rw [hR 0 (by omega) s hs, if_pos rfl]
  have hup : ∀ {k : ℕ} {s : ℝ}, k < m → s ∈ Icc (0 : ℝ) 1 →
      ((k : ℝ) + s) / (2 * m) ∈ Icc (0 : ℝ) (1 / 2) := fun {k s} hk hs => by
    have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    exact ⟨div_nonneg (add_nonneg k.cast_nonneg hs.1) (by positivity),
      by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [hs.2]⟩
  have hdown : ∀ {k : ℕ} {s : ℝ}, k < l → s ∈ Icc (0 : ℝ) 1 →
      1 / 2 + ((k : ℝ) + s) / (2 * l) ∈ Icc (1 / 2 : ℝ) 1 := fun {k s} hk hs => by
    have : (k : ℝ) + 1 ≤ l := by exact_mod_cast hk
    have h : ((k : ℝ) + s) / (2 * l) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [hs.2]
    exact ⟨le_add_of_nonneg_right (div_nonneg (add_nonneg k.cast_nonneg hs.1) (by positivity)),
      by linarith⟩
  -- maps to and from the pieces
  let up : closedBall (0 : ℂ) 1 → Q.Realisation := fun w =>
    Q.pt 1 (ε none) (R₁.symm (upperHalfInv w))
  let down : closedBall (0 : ℂ) 1 → Q.Realisation := fun w =>
    Q.pt 1 (ε (some i₀)) (R₂.symm (lowerHalfInv w))
  have hchordx : Q.IsSide (ε none) m x := by simp [IsSide, hp', hm]
  have hchordx' : Q.IsSide (ε (some i₀)) 0 (flipSide x) := by simp [IsSide, hq']
  have hmeet : ∀ w : closedBall (0 : ℂ) 1, w.1.im = 0 → up w = down w := fun w hw0 => by
    have hre : |w.1.re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 w.2)
    obtain ⟨hs₀, hs₁⟩ := abs_le.1 hre
    have hπ := Real.pi_pos
    have hs : Real.arccos (-w.1.re) / π ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Real.arccos_nonneg _) hπ.le, (div_le_one hπ).2 (Real.arccos_le_pi _)⟩
    obtain ⟨e, e'⟩ := upperHalfMap_eq_lowerHalfMap hs
    have hw' : w = upperHalfMap (rimTurnPoint (1 / 2 + Real.arccos (-w.1.re) / π / 2)) := by
      refine Subtype.ext ?_
      rw [e', mul_div_cancel₀ _ hπ.ne', add_comm π, Real.cos_add_pi,
        Real.cos_arccos (by linarith) (by linarith), neg_neg]
      exact Complex.ext rfl hw0
    have hs' : 1 - Real.arccos (-w.1.re) / π ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    change Q.pt 1 _ (R₁.symm (upperHalfInv w)) = Q.pt 1 _ (R₂.symm (lowerHalfInv w))
    conv_lhs => rw [hw', upperHalfInv_upperHalfMap, ← hR₁' _ hs, R₁.symm_apply_apply]
    conv_rhs => rw [hw', e, lowerHalfInv_lowerHalfMap, ← hR₂' _ hs', R₂.symm_apply_apply]
    rw [← hn₁, ← hn₂, Q.pt_eq_of_isSide hchordx hchordx' hs, hx1, mul_one]
  let cut : closedBall (0 : ℂ) 1 → Q.Realisation := fun z =>
    if 0 ≤ (R₀ z).1.im then up (R₀ z) else down (R₀ z)
  have hcut : Continuous cut := Continuous.if_le
    ((Q.continuous_pt _ _).comp (R₁.symm.continuous.comp
      (continuous_upperHalfInv.comp R₀.continuous)))
    ((Q.continuous_pt _ _).comp (R₂.symm.continuous.comp
      (continuous_lowerHalfInv.comp R₀.continuous)))
    continuous_const (Complex.continuous_im.comp (continuous_subtype_val.comp R₀.continuous))
    fun z hz => hmeet _ hz.symm
  have hlow : ∀ z, (R₀ z).1.im ≤ 0 → cut z = down (R₀ z) := fun z hz => by
    by_cases h : 0 ≤ (R₀ z).1.im
    · exact (if_pos h).trans (hmeet _ (le_antisymm hz h))
    · exact if_neg h
  let f : ι → C(closedBall (0 : ℂ) 1, Q.Realisation) := fun i =>
    if i = i₀ then ⟨cut, hcut⟩ else ⟨Q.pt 1 (ε (some i)), Q.continuous_pt _ _⟩
  let g : Option ι → C(closedBall (0 : ℂ) 1, P.Realisation) := fun o => o.elim
    ⟨fun z => P.pt 1 i₀ (R₀.symm (upperHalfMap (R₁ z))), (P.continuous_pt _ _).comp
      (R₀.symm.continuous.comp (continuous_upperHalfMap.comp R₁.continuous))⟩
    fun i => if i = i₀ then
        ⟨fun z => P.pt 1 i₀ (R₀.symm (lowerHalfMap (R₂ z))), (P.continuous_pt _ _).comp
          (R₀.symm.continuous.comp (continuous_lowerHalfMap.comp R₂.continuous))⟩
      else ⟨P.pt 1 i, P.continuous_pt _ _⟩
  let f' : ι' → C(closedBall (0 : ℂ) 1, P.Realisation) := fun i' => g (ε.symm i')
  -- what happens to each side
  have hside : ∀ i k a, P.IsSide i k a → ∃ i' k', Q.IsSide i' k' (τ a) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        f i (polygonPoint (P.word i).length (k + s)) =
          Q.pt 1 i' (polygonPoint (Q.word i').length (k' + s)) ∧
        f' i' (polygonPoint (Q.word i').length (k' + s)) =
          P.pt 1 i (polygonPoint (P.word i).length (k + s)) := by
    intro i k a hk
    rcases eq_or_ne i i₀ with hi | hi
    · subst i
      rw [IsSide, hi₀] at hk
      rcases lt_or_ge k m with h | h
      · rw [List.getElem?_append_left h] at hk
        refine ⟨ε none, k, ?_, fun s hs => ?_⟩
        · rw [IsSide, hp', List.getElem?_append_left (by simpa [hm] using h), List.getElem?_map, hk]
          rfl
        · have e := upperHalfMap_rimTurnPoint.1 (hup h hs)
          have him : 0 ≤ (rimTurnPoint (((k : ℝ) + s) / (2 * m))).1.im :=
            e ▸ im_upperHalfMap_nonneg _
          constructor
          · simp only [f, ↓reduceIte, ContinuousMap.coe_mk, cut, hn, hn₁, hR₀.1 k h s hs,
              if_pos him, up]
            conv_lhs => rw [← e, upperHalfInv_upperHalfMap, ← hR₁ k h s hs, R₁.symm_apply_apply]
          · simp only [f', g, ε.symm_apply_apply, Option.elim_none, ContinuousMap.coe_mk, hn,
              hn₁, hR₁ k h s hs]
            rw [e, ← hR₀.1 k h s hs, R₀.symm_apply_apply]
      · rw [List.getElem?_append_right h] at hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [← hm, Nat.add_sub_cancel_left] at hk
        have hj : j < l := (List.getElem?_eq_some_iff.1 hk).1
        refine ⟨ε (some i₀), j + 1, ?_, fun s hs => ?_⟩
        · simp [IsSide, hq', hk]
        · have e := lowerHalfMap_rimTurnPoint (hdown hj hs)
          have him : (rimTurnPoint (1 / 2 + ((j : ℝ) + s) / (2 * l))).1.im ≤ 0 :=
            e ▸ im_lowerHalfMap_nonpos _
          constructor
          · simp only [f, ↓reduceIte, ContinuousMap.coe_mk, hn, hn₂]
            rw [hlow _ (by rw [hR₀.2 j hj s hs]; exact him)]
            simp only [hR₀.2 j hj s hs, down]
            conv_lhs => rw [← e, lowerHalfInv_lowerHalfMap, ← hR₂ j hj s hs, R₂.symm_apply_apply]
          · simp only [f', g, ε.symm_apply_apply, Option.elim_some, ↓reduceIte,
              ContinuousMap.coe_mk, hn, hn₂, hR₂ j hj s hs]
            rw [e, ← hR₀.2 j hj s hs, R₀.symm_apply_apply]
    · refine ⟨ε (some i), k, ?_, fun s hs => ?_⟩
      · rw [IsSide, hrest i hi, List.getElem?_map, hk]
        rfl
      · simp [f, f', g, hi, hrest i hi]
  have hchord : ∀ s ∈ Icc (0 : ℝ) 1,
      f' (ε none) (polygonPoint (Q.word (ε none)).length (m + s)) =
        f' (ε (some i₀)) (polygonPoint (Q.word (ε (some i₀))).length ((0 : ℕ) + (1 - s))) :=
    fun s hs => by
      simp only [f', g, ε.symm_apply_apply, Option.elim_none, Option.elim_some, ↓reduceIte,
        ContinuousMap.coe_mk, hn₁, hn₂, hR₁' s hs,
        hR₂' (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        (upperHalfMap_eq_lowerHalfMap hs).1]
  have hclass : ∀ i' k' b, Q.IsSide i' k' b →
      (∃ i k a, b = τ a ∧ P.IsSide i k a ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        f' i' (polygonPoint (Q.word i').length (k' + s)) =
          P.pt 1 i (polygonPoint (P.word i).length (k + s))) ∨
      (b = x ∧ i' = ε none ∧ k' = m) ∨ (b = flipSide x ∧ i' = ε (some i₀) ∧ k' = 0) := by
    intro i' k' b hk
    obtain ⟨o, rfl⟩ := ε.surjective i'
    rcases o with _ | i
    · rw [IsSide, hp'] at hk
      rcases lt_or_ge k' m with h | h
      · rw [List.getElem?_append_left (by simpa [hm] using h), List.getElem?_map,
          Option.map_eq_some_iff] at hk
        obtain ⟨a, ha, rfl⟩ := hk
        refine Or.inl ⟨i₀, k', a, rfl, ?_, fun s hs => ?_⟩
        · rw [IsSide, hi₀, List.getElem?_append_left h, ha]
        · simp only [f', g, ε.symm_apply_apply, Option.elim_none, ContinuousMap.coe_mk, hn, hn₁,
            hR₁ k' h s hs]
          rw [upperHalfMap_rimTurnPoint.1 (hup h hs), ← hR₀.1 k' h s hs, R₀.symm_apply_apply]
      · obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.1 hk
        simp [← hm] at hlt
        obtain rfl : k' = m := by omega
        refine Or.inr (Or.inl ⟨?_, rfl, rfl⟩)
        rw [← e]
        simp [hm]
    · rcases eq_or_ne i i₀ with hi | hi
      · subst i
        rw [IsSide, hq'] at hk
        rcases k' with _ | j
        · exact Or.inr (Or.inr ⟨(Option.some.inj hk).symm, rfl, rfl⟩)
        · rw [List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at hk
          obtain ⟨a, ha, rfl⟩ := hk
          have hj : j < l := (List.getElem?_eq_some_iff.1 ha).1
          refine Or.inl ⟨i₀, m + j, a, rfl, ?_, fun s hs => ?_⟩
          · rw [IsSide, hi₀, List.getElem?_append_right (by omega), ← hm,
              Nat.add_sub_cancel_left, ha]
          · simp only [f', g, ε.symm_apply_apply, Option.elim_some, ↓reduceIte,
              ContinuousMap.coe_mk, hn, hn₂, hR₂ j hj s hs]
            rw [lowerHalfMap_rimTurnPoint (hdown hj hs), ← hR₀.2 j hj s hs, R₀.symm_apply_apply]
      · rw [IsSide, hrest i hi, List.getElem?_map, Option.map_eq_some_iff] at hk
        obtain ⟨a, ha, rfl⟩ := hk
        exact Or.inl ⟨i, k', a, rfl, ha, fun s _ => by simp [f', g, hi, hrest i hi]⟩
  have hf : P.IsCompatible f := isCompatible_of_sides f τ hτ (fun _ => 1) (fun _ => id)
    (fun _ => mapsTo_id _) (fun _ _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ a _ _ => by simp [hw]) fun i j k l a hk _ => by
      obtain ⟨i', k', hk', h⟩ := hside i k a hk
      exact ⟨i', k', hk', fun s hs => (h s hs).1⟩
  have hf' : Q.IsCompatible f' := by
    intro i j k l b s hk hl hs
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rcases hclass i k b hk with ⟨i₁, k₁, a, rfl, ha, h⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases hclass j l _ hl with ⟨j₁, l₁, a', e, ha', h'⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · obtain rfl : flipSide a = a' := hτi (by rw [hτ, e])
        rw [h s hs, h' _ hs', hw, smul_pt, mul_one, P.pt_eq_of_isSide ha ha' hs, one_mul]
      · exact absurd (hτ a ▸ e) (hx _).1
      · exact absurd (hτ a ▸ e) (hx _).2
    · rcases hclass j l _ hl with ⟨j₁, l₁, a', e, -⟩ | ⟨e, -⟩ | ⟨-, rfl, rfl⟩
      · exact absurd e.symm (hx _).2
      · exact absurd (congrArg Prod.snd e) (by simp [flipSide])
      · rw [hx1, one_smul]
        exact hchord s hs
    · rw [flipSide_flipSide] at hl
      rcases hclass j l _ hl with ⟨j₁, l₁, a', e, -⟩ | ⟨-, rfl, rfl⟩ | ⟨e, -⟩
      · exact absurd e.symm (hx _).1
      · rw [weight_flipSide, hx1, inv_one, one_smul, hchord _ hs', sub_sub_cancel]
      · exact absurd (congrArg Prod.snd e) (by simp [flipSide])
  refine ⟨Iso.ofCellMaps f f' hf hf' (fun i z => ?_) (fun i' z => ?_), fun i k a hk => ?_⟩
  · rcases eq_or_ne i i₀ with hi | hi
    · subst i
      by_cases h : 0 ≤ (R₀ z).1.im
      · simp [f, f', g, cut, up, h, upperHalfMap_upperHalfInv h]
      · simp [f, f', g, cut, down, h, lowerHalfMap_lowerHalfInv (le_of_not_ge h)]
    · simp [f, f', g, hi]
  · obtain ⟨o, rfl⟩ := ε.surjective i'
    rcases o with _ | i
    · simp [f, f', g, cut, up, im_upperHalfMap_nonneg, upperHalfInv_upperHalfMap]
    · rcases eq_or_ne i i₀ with hi | hi
      · subst i
        simp [f, f', g, hlow, down, im_lowerHalfMap_nonpos, lowerHalfInv_lowerHalfMap]
      · simp [f, f', g, hi]
  · obtain ⟨i', k', hk', h⟩ := hside i k a hk
    exact ⟨i', k', hk', fun s hs => by rw [Iso.ofCellMaps_pt, one_smul]; exact (h s hs).1⟩

end PolygonScheme

end Canon
