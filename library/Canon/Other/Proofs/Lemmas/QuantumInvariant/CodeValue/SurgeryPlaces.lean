import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureRotation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Side
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SurgeryCode

/-!
# The places on the circles of surgery on a closed braid

In the code of surgery on a closed braid on which every strand is over somewhere, each tunnel
begins one piece and ends one, and the crossings on the circles of the pieces and of the components
follow one another as the places at which the strands are over or under do along the closed braid.

## Main definitions

* `Canon.BraidSurgery.pieceAt`: the tunnel at which the piece through a place begins.
* `Canon.BraidSurgery.circleAt`: the upper circle of a crossing.

## Main results

* `Canon.BraidSurgery.isSimple_code`: the code is simple.
* `Canon.BraidSurgery.nextUpper_centre`, `Canon.BraidSurgery.nextUpper_left`,
  `Canon.BraidSurgery.nextUpper_right`: the successors of the crossings.
-/

namespace List

variable {α : Type*} [DecidableEq α] {l : List α} {x y : α}

/-- The cycle of a list sends an entry to the next one. -/
theorem formPerm_apply_of_eq_append (hl : l.Nodup) {A B : List α} (h : l = A ++ x :: y :: B) :
    l.formPerm x = y := by
  have hr : l ~r x :: y :: (B ++ A) := h ▸ isRotated_append
  rw [formPerm_eq_of_isRotated hl hr]
  exact formPerm_apply_head x y _ (hr.nodup_iff.1 hl)

/-- The cycle of a list sends the last entry to the first. -/
theorem formPerm_apply_of_eq_cons_concat (hl : l.Nodup) {A : List α}
    (h : l = y :: (A ++ [x])) : l.formPerm x = y := by
  have hr : l ~r x :: y :: A := h ▸ (isRotated_append (l := y :: A) (l' := [x]))
  rw [formPerm_eq_of_isRotated hl hr]
  exact formPerm_apply_head x y _ (hr.nodup_iff.1 hl)

end List

namespace Canon.BraidSurgery

variable {n m : ℕ} {v : BraidWord (n + 1)}

/-! ### Places -/

theorem underPos_ne_overPos (t : Fin v.length) : underPos v t ≠ overPos v t := by
  unfold underPos overPos
  cases (v.get t).2 <;> simp [Fin.ext_iff]

theorem isTunnel_iff {x : Place v} : isTunnel v x = true ↔ x.2 = overPos v x.1 :=
  decide_eq_true_iff

theorem bridge?_eq_some {x : Place v} {s : Fin v.length} :
    bridge? v x = some s ↔ x = (s, underPos v s) := by
  obtain ⟨t, q⟩ := x
  rw [bridge?]
  split
  · rename_i h
    simp only [Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun e => ⟨e, e ▸ h⟩, And.left⟩
  · rename_i h
    simp only [reduceCtorEq, Prod.mk.injEq, false_iff, not_and]
    rintro rfl e
    exact h e

theorem bridge?_eq_none {x : Place v} : bridge? v x = none ↔ x.2 ≠ underPos v x.1 := by
  simp [bridge?]

/-- The handle of a tunnel is not on the strand through it. -/
theorem not_isTunnel_underPos (s : Fin v.length) : ¬isTunnel v (s, underPos v s) = true :=
  fun h => underPos_ne_overPos s (isTunnel_iff.1 h)

/-- A strand under at a letter moves there. -/
theorem flow_underPos_ne (s : Fin v.length) : flow v (s, underPos v s) ≠ (s, underPos v s) :=
  fun h => by
    have h' : exchange v s (underPos v s) = underPos v s := (Prod.ext_iff.1 h).2
    rw [exchange, underPos] at h'
    cases hb : (v.get s).2 <;> rw [hb] at h' <;> simp [Fin.ext_iff] at h'

/-- Handles are taken once. -/
theorem nodup_filterMap_bridge? {l : List (Place v)} (hl : l.Nodup) :
    (l.filterMap (bridge? v)).Nodup :=
  hl.filterMap fun _ _ _ hb hb' =>
    (bridge?_eq_some.1 hb).trans (bridge?_eq_some.1 hb').symm

/-- The strand through any place comes from the bottom. -/
theorem exists_bottom_sameCycle (x : Place v) :
    ∃ y : Place v, (y.1 : ℕ) = 0 ∧ (flow v).SameCycle y x := by
  suffices ∀ j (x : Place v), (x.1 : ℕ) = j →
      ∃ y : Place v, (y.1 : ℕ) = 0 ∧ (flow v).SameCycle y x from this _ x rfl
  intro j
  induction j with
  | zero => exact fun x hx => ⟨x, hx, Equiv.Perm.SameCycle.refl _ _⟩
  | succ j ih =>
    intro x hx
    obtain ⟨⟨s, q⟩, rfl⟩ := (flow v).surjective x
    have := s.neZero
    change ((finRotate _ s : Fin v.length) : ℕ) = j + 1 at hx
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod] at hx
    have hs : (s : ℕ) = j := by
      rcases lt_or_eq_of_le (show (s : ℕ) + 1 ≤ v.length from s.isLt) with h | h
      · rw [Nat.mod_eq_of_lt h] at hx
        omega
      · rw [h, Nat.mod_self] at hx
        omega
    obtain ⟨y, hy, he⟩ := ih (s, q) hs
    exact ⟨y, hy, Equiv.Perm.sameCycle_apply_right.2 he⟩

/-! ### Pieces -/

variable (v) in
/-- The place `i + 1` steps after a tunnel. -/
def placeAfter (t : Fin v.length) (i : ℕ) : Place v :=
  (flow v)^[i + 1] (t, overPos v t)

theorem placeAfter_succ (t : Fin v.length) (i : ℕ) :
    placeAfter v t (i + 1) = flow v (placeAfter v t i) :=
  Function.iterate_succ_apply' ..

theorem exists_isTunnel_placeAfter (t : Fin v.length) :
    ∃ i, isTunnel v (placeAfter v t i) = true := by
  obtain ⟨i, hi, -, he⟩ := (Equiv.Perm.SameCycle.refl (flow v) (t, overPos v t)).exists_pow_eq''
  refine ⟨i - 1, isTunnel_iff.2 ?_⟩
  rw [placeAfter, Nat.sub_add_cancel hi, Equiv.Perm.iterate_eq_pow, he]

variable (v) in
/-- The number of places on the piece that begins at a tunnel, its last tunnel left out. -/
def pieceLength (t : Fin v.length) : ℕ :=
  Nat.find (exists_isTunnel_placeAfter t)

theorem isTunnel_placeAfter_pieceLength (t : Fin v.length) :
    isTunnel v (placeAfter v t (pieceLength v t)) = true :=
  Nat.find_spec (exists_isTunnel_placeAfter t)

theorem not_isTunnel_placeAfter {t : Fin v.length} {i : ℕ} (hi : i < pieceLength v t) :
    ¬isTunnel v (placeAfter v t i) = true :=
  Nat.find_min (exists_isTunnel_placeAfter t) hi

/-- The piece that begins at a tunnel and its end, by the places after the tunnel. -/
theorem bridges_eq_and_stop_eq (t : Fin v.length) :
    bridges v t = ((List.range (pieceLength v t)).map (placeAfter v t)).filterMap (bridge? v) ∧
      stop v t = (placeAfter v t (pieceLength v t)).1 := by
  set x : Place v := (t, overPos v t) with hx
  set N := ((flow v).cycleOf x).support.card with hN
  set K := pieceLength v t with hK
  have hlist : afterTunnel v t = (List.range (N - 1)).map (placeAfter v t) := by
    refine List.ext_getElem (by simp [afterTunnel, hN, hx]) fun i h₁ h₂ => ?_
    simp [afterTunnel, List.getElem_tail, Equiv.Perm.getElem_toList, placeAfter,
      Equiv.Perm.iterate_eq_pow, pow_succ, Equiv.Perm.mul_apply]
  have hlast : placeAfter v t (N - 1) = x := by
    rw [placeAfter, ← hx]
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]
      rw [hN, Finset.card_eq_zero, Equiv.Perm.support_cycleOf_eq_nil_iff] at h0
      simpa using h0
    · rw [Nat.sub_add_cancel hpos, Equiv.Perm.iterate_eq_pow,
        ← Equiv.Perm.pow_mod_card_support_cycleOf_self_apply]
      simp [hN]
  have hle : K ≤ N - 1 := Nat.find_le (by rw [hlast]; exact isTunnel_iff.2 rfl)
  have hmin : ∀ i < K, isTunnel v (placeAfter v t i) = false := fun i hi =>
    Bool.eq_false_iff.2 (not_isTunnel_placeAfter hi)
  constructor
  · rw [bridges, hlist]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, List.range_add, List.map_append, List.takeWhile_append_of_pos (by simpa using hmin)]
    cases d with
    | zero => simp
    | succ d =>
      simp [List.range_succ_eq_map, isTunnel_placeAfter_pieceLength t, hK]
  · rw [stop, hlist, List.find?_map]
    rcases hle.lt_or_eq with hlt | heq
    · rw [List.find?_range_eq_some.2 ⟨isTunnel_placeAfter_pieceLength t, List.mem_range.2 hlt,
        fun i hi => by simpa using hmin i hi⟩]
      rfl
    · rw [List.find?_eq_none.2 fun i hi => by
        simpa using hmin i ((List.mem_range.1 hi).trans_eq heq.symm)]
      rw [heq, hlast]
      rfl

/-- A handle is on the piece that begins at a tunnel when the strand under at it is one of the
places of that piece. -/
theorem mem_bridges_iff_exists {t s : Fin v.length} :
    s ∈ bridges v t ↔ ∃ i < pieceLength v t, placeAfter v t i = (s, underPos v s) := by
  rw [(bridges_eq_and_stop_eq t).1, List.filterMap_map, List.mem_filterMap]
  exact exists_congr fun i => and_congr List.mem_range bridge?_eq_some

theorem nodup_bridges (t : Fin v.length) : (bridges v t).Nodup :=
  nodup_filterMap_bridge?
    (((Equiv.Perm.nodup_toList _ _).tail).sublist (List.takeWhile_sublist _))

variable (v) in
/-- Every strand of the closed braid is over at some letter. -/
def EveryStrandOver : Prop :=
  ∀ x : Place v, ∃ k, isTunnel v ((flow v).symm^[k + 1] x) = true

open Classical in
variable (v) in
/-- The tunnel at which the piece through a place begins: the last one before the place.

-/
noncomputable def pieceAt (x : Place v) : Fin v.length :=
  if h : ∃ k, isTunnel v ((flow v).symm^[k + 1] x) = true then
    ((flow v).symm^[Nat.find h + 1] x).1
  else x.1

variable (hT : EveryStrandOver v)
include hT

/-- A piece changes at tunnels only. -/
theorem pieceAt_flow (x : Place v) :
    pieceAt v (flow v x) = if isTunnel v x = true then x.1 else pieceAt v x := by
  classical
  have e : ∀ k, (flow v).symm^[k + 1] (flow v x) = (flow v).symm^[k] x := fun k => by
    rw [Function.iterate_succ_apply, Equiv.symm_apply_apply]
  rw [pieceAt, dif_pos (hT _), e]
  split_ifs with hx
  · rw [(Nat.find_eq_zero (hT _)).2 (by rw [e]; exact hx)]
    rfl
  · rw [pieceAt, dif_pos (hT _)]
    have : Nat.find (hT (flow v x)) = Nat.find (hT x) + 1 := by
      refine (Nat.find_eq_iff _).2 ⟨by rw [e]; exact Nat.find_spec (hT x), fun i hi => ?_⟩
      rw [e]
      cases i with
      | zero => exact hx
      | succ i => exact Nat.find_min (hT x) (Nat.succ_lt_succ_iff.1 hi)
    rw [this]

theorem pieceAt_placeAfter {t : Fin v.length} :
    ∀ {i : ℕ}, i ≤ pieceLength v t → pieceAt v (placeAfter v t i) = t
  | 0, _ => by
    rw [placeAfter, Function.iterate_one, pieceAt_flow hT, if_pos (isTunnel_iff.2 rfl)]
  | i + 1, hi => by
    rw [placeAfter_succ, pieceAt_flow hT, if_neg (not_isTunnel_placeAfter hi),
      pieceAt_placeAfter (Nat.le_of_succ_le hi)]

/-- Every place is on the piece through it. -/
theorem exists_placeAfter_eq (x : Place v) :
    ∃ i ≤ pieceLength v (pieceAt v x), placeAfter v (pieceAt v x) i = x := by
  classical
  set j := Nat.find (hT x) with hj
  set y := (flow v).symm^[j + 1] x with hy
  have ht : pieceAt v x = y.1 := by rw [pieceAt, dif_pos (hT x)]
  have hy' : (y.1, overPos v y.1) = y :=
    Prod.ext rfl (isTunnel_iff.1 (Nat.find_spec (hT x))).symm
  have hstep : ∀ i ≤ j, placeAfter v y.1 i = (flow v).symm^[j - i] x := fun i hi => by
    have e : (flow v).symm^[j + 1] x = (flow v).symm^[i + 1] ((flow v).symm^[j - i] x) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    rw [placeAfter, hy', hy, e]
    exact (Function.LeftInverse.iterate (flow v).apply_symm_apply (i + 1)) _
  refine ⟨j, ?_, by rw [ht, hstep j le_rfl, Nat.sub_self]; rfl⟩
  rw [ht]
  refine not_lt.1 fun hlt => Nat.find_min (hT x) (show j - pieceLength v y.1 - 1 < j by omega) ?_
  rw [show j - pieceLength v y.1 - 1 + 1 = j - pieceLength v y.1 by omega, ← hstep _ hlt.le]
  exact isTunnel_placeAfter_pieceLength _

/-- A handle is on the piece of the strand under at it. -/
theorem mem_bridges_iff {t s : Fin v.length} :
    s ∈ bridges v t ↔ pieceAt v (s, underPos v s) = t := by
  rw [mem_bridges_iff_exists]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [← he, pieceAt_placeAfter hT hi.le]
  · rintro rfl
    obtain ⟨i, hi, he⟩ := exists_placeAfter_eq hT (s, underPos v s)
    exact ⟨i, hi.lt_of_ne fun e => not_isTunnel_underPos s
      (he ▸ e ▸ isTunnel_placeAfter_pieceLength _), he⟩

/-- The piece that ends at a tunnel is that of the strand over at it. -/
theorem stop_eq_iff {t u : Fin v.length} : stop v t = u ↔ pieceAt v (u, overPos v u) = t := by
  rw [(bridges_eq_and_stop_eq t).2]
  constructor
  · rintro rfl
    have h : placeAfter v t (pieceLength v t) = ((placeAfter v t (pieceLength v t)).1,
        overPos v (placeAfter v t (pieceLength v t)).1) :=
      Prod.ext rfl (isTunnel_iff.1 (isTunnel_placeAfter_pieceLength t))
    rw [← h, pieceAt_placeAfter hT le_rfl]
  · rintro rfl
    obtain ⟨i, hi, he⟩ := exists_placeAfter_eq hT (u, overPos v u)
    rcases hi.lt_or_eq with hlt | rfl
    · have h : isTunnel v (u, overPos v u) = true := isTunnel_iff.2 rfl
      rw [← he] at h
      exact absurd h (not_isTunnel_placeAfter hlt)
    · rw [he]

omit hT

/-! ### Colours -/

variable {c : Fin (n + 1) → Fin m} (hc : BraidWord.topColours c v = c)
include hc

/-- The colour does not change along the closed braid. -/
theorem colourAt_flow (x : Place v) : colourAt v c (flow v x) = colourAt v c x := by
  obtain ⟨t, q⟩ := x
  have h : colourAt v c (flow v (t, q)) =
      BraidWord.topColours c (v.take ((t : ℕ) + 1)) (exchange v t q) := by
    show BraidWord.topColours c (v.take (finRotate _ t : Fin v.length)) (exchange v t q) = _
    have hval : ((finRotate _ t : Fin v.length) : ℕ) = ((t : ℕ) + 1) % v.length := by
      have := t.neZero
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [hval]
    rcases lt_or_eq_of_le (show (t : ℕ) + 1 ≤ v.length from t.isLt) with ht | ht
    · rw [Nat.mod_eq_of_lt ht]
    · rw [ht, Nat.mod_self, List.take_zero, List.take_length, hc]
      rfl
  rw [h, ← List.take_append_getElem t.isLt]
  erw [BraidWord.topColours_concat]
  simp [colourAt, BraidWord.coloursAbove, exchange]

theorem colourAt_eq_of_sameCycle {x y : Place v} (h : (flow v).SameCycle x y) :
    colourAt v c x = colourAt v c y := by
  obtain ⟨i, -, -, rfl⟩ := h.exists_pow_eq''
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, colourAt_flow hc]
    exact ih (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))

variable (hcyc : ∀ x y : Place v, colourAt v c x = colourAt v c y → (flow v).SameCycle x y)
include hcyc

omit hc in
/-- Every colour is over somewhere when each is one component with a tunnel. -/
theorem everyStrandOver (hover : ∀ l, ∃ x : Place v, colourAt v c x = l ∧ x.2 = overPos v x.1) :
    EveryStrandOver v := fun x => by
  obtain ⟨y, hy, hy'⟩ := hover (colourAt v c x)
  obtain ⟨i, hi, -, he⟩ := (Equiv.Perm.sameCycle_inv.2 (hcyc x y hy.symm)).exists_pow_eq''
  refine ⟨i - 1, isTunnel_iff.2 ?_⟩
  rw [Nat.sub_add_cancel hi, show ((flow v).symm : Place v → Place v) = ⇑(flow v)⁻¹ from rfl,
    Equiv.Perm.iterate_eq_pow, he, hy']

omit hc in
/-- The handles on a component are those at which its colour is under, in the order of the
strand from any of its places. -/
theorem componentBridges_isRotated {x : Place v} {l : Fin m} (hx : colourAt v c x = l) :
    componentBridges v c l ~r ((flow v).toList x).filterMap (bridge? v) := by
  rw [componentBridges]
  split
  · rename_i y hy
    have hy' : colourAt v c y = l := by simpa using List.find?_some hy
    obtain ⟨j, hj⟩ := (hcyc y x (hy'.trans hx.symm)).toList_isRotated
    obtain ⟨A, B, hA, hB⟩ : ∃ A B, (flow v).toList y = A ++ B ∧ (flow v).toList x = B ++ A :=
      ⟨_, _, (List.take_append_drop (j % ((flow v).toList y).length) _).symm,
        hj.symm.trans List.rotate_eq_drop_append_take_mod⟩
    rw [hA, hB, List.filterMap_append, List.filterMap_append]
    exact List.isRotated_append
  · rename_i hnone
    rw [List.find?_eq_none] at hnone
    exact absurd (hnone x (List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩))
      (by simp [hx])

theorem mem_componentBridges_iff {l : Fin m} {s : Fin v.length} :
    s ∈ componentBridges v c l ↔ colourAt v c (s, underPos v s) = l := by
  constructor
  · intro h
    rw [componentBridges] at h
    split at h
    · rename_i y hy
      obtain ⟨z, hz, hz'⟩ := List.mem_filterMap.1 h
      rw [← (bridge?_eq_some.1 hz' : z = _),
        ← colourAt_eq_of_sameCycle hc (Equiv.Perm.mem_toList_iff.1 hz).1]
      simpa using List.find?_some hy
    · simp at h
  · intro h
    refine (componentBridges_isRotated hcyc h).mem_iff.2 (List.mem_filterMap.2
      ⟨_, Equiv.Perm.mem_toList_iff.2 ⟨Equiv.Perm.SameCycle.refl _ _, ?_⟩,
        bridge?_eq_some.2 rfl⟩)
    exact Equiv.Perm.mem_support.2 (flow_underPos_ne s)

omit hc hcyc in
theorem nodup_componentBridges (l : Fin m) : (componentBridges v c l).Nodup := by
  rw [componentBridges]
  split
  · exact nodup_filterMap_bridge? (Equiv.Perm.nodup_toList _ _)
  · exact List.nodup_nil

omit hc hcyc

/-! ### The circles of a crossing -/

theorem point_inj {t t' : Fin v.length} {r r' : Role} :
    point v t r = point v t' r' ↔ t = t' ∧ r = r' := by
  have : Function.Injective Role.index := fun a b h => by
    cases a <;> cases b <;> first | rfl | simp [Role.index] at h
  simp [point, this.eq_iff]

/-- Every crossing is the crossing of a role at a letter. -/
theorem exists_point_eq (p : Fin (v.length * 5)) : ∃ t r, point v t r = p := by
  obtain ⟨⟨t, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  refine ⟨t, ![Role.old, .new, .right, .centre, .left] i, ?_⟩
  rw [point]
  congr
  fin_cases i <;> rfl

theorem isPositive_point (c : Fin (n + 1) → Fin m) (t : Fin v.length) (r : Role) :
    (code v c).isPositive (point v t r) = isPositiveRole (v.get t).2 r := by
  show isPositiveRole (v.get (finProdFinEquiv.symm (finProdFinEquiv (t, r.index))).1).2 _ = _
  rw [Equiv.symm_apply_apply]
  cases r <;> simp [point, Role.index]

theorem mem_lower_iff {c : Fin (n + 1) → Fin m} {t s : Fin v.length} {r : Role} :
    point v s r ∈ (code v c).lower t ↔ s = t := by
  show point v s r ∈ (meridianRoles (v.get t).2).map (point v t) ↔ _
  cases (v.get t).2 <;> cases r <;> simp [meridianRoles, point_inj (v := v), eq_comm]

variable (v) in
/-- The upper circle of a crossing: a component or the circle of a piece, named by its first
tunnel. -/
noncomputable def circleAt (c : Fin (n + 1) → Fin m) (t : Fin v.length) :
    Role → Fin (m + v.length)
  | .centre => Fin.castAdd v.length (colourAt v c (t, underPos v t))
  | .left | .right => Fin.natAdd m (pieceAt v (t, underPos v t))
  | .old => Fin.natAdd m (pieceAt v (t, overPos v t))
  | .new => Fin.natAdd m t

theorem upper_castAdd (l : Fin m) :
    (code v c).upper (Fin.castAdd v.length l) =
      (componentBridges v c l).map (point v · .centre) := by
  simp only [code, Fin.append_left]

theorem upper_natAdd (t : Fin v.length) :
    (code v c).upper (Fin.natAdd m t) = pieceCircle v t := by
  simp only [code, Fin.append_right]

theorem nodup_pieceCircle (t : Fin v.length) : (pieceCircle v t).Nodup := by
  have hnd := nodup_bridges t
  have hmap : ∀ r, ((bridges v t).map (point v · r)).Nodup := fun r =>
    hnd.map fun a b h => (point_inj.1 h).1
  rw [pieceCircle, List.nodup_append, List.nodup_cons, List.nodup_append]
  refine ⟨hmap _, ⟨?_, by rw [List.map_reverse, List.nodup_reverse]; exact hmap _, by simp, ?_⟩, ?_⟩
    <;> simp [point_inj (v := v)]
  intros
  rintro rfl
  simp_all [point_inj (v := v)]

include hT hc hcyc

theorem mem_upper_iff {i : Fin (m + v.length)} {s : Fin v.length} {r : Role} :
    point v s r ∈ (code v c).upper i ↔ circleAt v c s r = i := by
  induction i using Fin.addCases with
  | left l =>
    have hne : ∀ u : Fin v.length, Fin.natAdd m u ≠ Fin.castAdd v.length l := fun u h => by
      have := Fin.ext_iff.1 h
      have := l.isLt
      simp at *
      omega
    rw [upper_castAdd]
    cases r <;>
      simp [circleAt, point_inj (v := v), mem_componentBridges_iff hc hcyc, hne]
  | right t =>
    have hne : ∀ l : Fin m, Fin.castAdd v.length l ≠ Fin.natAdd m t := fun l h => by
      have := Fin.ext_iff.1 h
      have := l.isLt
      simp at *
      omega
    rw [upper_natAdd]
    have hstop : s = stop v t ↔ pieceAt v (s, overPos v s) = t :=
      eq_comm.trans (stop_eq_iff hT)
    cases r <;>
      simp [pieceCircle, circleAt, point_inj (v := v), mem_bridges_iff hT, hstop, hne]

/-- The code of surgery is simple. -/
theorem isSimple_code : (code v c).IsSimple where
  nodup_upper i := by
    induction i using Fin.addCases with
    | left l =>
      rw [upper_castAdd]
      exact (nodup_componentBridges l).map fun a b h => (point_inj.1 h).1
    | right t =>
      rw [upper_natAdd]
      exact nodup_pieceCircle t
  nodup_lower t := by
    show ((meridianRoles (v.get t).2).map (point v t)).Nodup
    cases (v.get t).2 <;> simp [meridianRoles, point_inj (v := v)]
  existsUnique_upper p := by
    obtain ⟨t, r, rfl⟩ := exists_point_eq p
    exact ⟨_, (mem_upper_iff hT hc hcyc).2 rfl, fun i hi => ((mem_upper_iff hT hc hcyc).1 hi).symm⟩
  existsUnique_lower p := by
    obtain ⟨t, r, rfl⟩ := exists_point_eq p
    exact ⟨t, mem_lower_iff.2 rfl, fun i hi => (mem_lower_iff.1 hi).symm⟩

/-- No circle is without crossings when every colour is under somewhere. -/
theorem upper_code_ne_nil (hunder : ∀ l, ∃ s, colourAt v c (s, underPos v s) = l)
    (i : Fin (m + v.length)) : (code v c).upper i ≠ [] := by
  induction i using Fin.addCases with
  | left l =>
    obtain ⟨s, rfl⟩ := hunder l
    exact List.ne_nil_of_mem ((mem_upper_iff hT hc hcyc (s := s) (r := .centre)).2 rfl)
  | right t => exact List.ne_nil_of_mem ((mem_upper_iff hT hc hcyc (s := t) (r := .new)).2 rfl)

omit hT hcyc in
/-- Every colour is under somewhere when each strand is under on its way from the bottom. -/
theorem exists_colourAt_underPos
    (hunder : ∀ x : Place v, (x.1 : ℕ) = 0 →
      ∃ t : Fin v.length, (flow v)^[(t : ℕ)] x = (t, underPos v t))
    (x : Place v) : ∃ s, colourAt v c (s, underPos v s) = colourAt v c x := by
  obtain ⟨y, hy, he⟩ := exists_bottom_sameCycle x
  obtain ⟨t, ht⟩ := hunder y hy
  refine ⟨t, Eq.trans ?_ (colourAt_eq_of_sameCycle hc he)⟩
  rw [← ht, Equiv.Perm.iterate_eq_pow]
  exact (colourAt_eq_of_sameCycle hc
    (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))).symm

omit hc hcyc

/-- The piece between two successive places at which a strand is over or under. -/
theorem exists_bridges_eq_append {x : Place v} {k : ℕ}
    (hx : x.2 = overPos v x.1 ∨ x.2 = underPos v x.1)
    (hbetween : ∀ i < k, ((flow v)^[i + 1] x).2 ≠ overPos v ((flow v)^[i + 1] x).1 ∧
      ((flow v)^[i + 1] x).2 ≠ underPos v ((flow v)^[i + 1] x).1)
    {y : Place v} (hy : (flow v)^[k + 1] x = y)
    (hy' : y.2 = overPos v y.1 ∨ y.2 = underPos v y.1) :
    ∃ t pre post, bridges v t = pre ++ post ∧
      (x.2 = overPos v x.1 ∧ t = x.1 ∧ pre = [] ∨
        x.2 = underPos v x.1 ∧ ∃ pre', pre = pre' ++ [x.1]) ∧
      (y.2 = overPos v y.1 ∧ stop v t = y.1 ∧ post = [] ∨
        y.2 = underPos v y.1 ∧ ∃ post', post = y.1 :: post') := by
  obtain ⟨t, b, hb, hle, hpre⟩ : ∃ t b, (∀ i, placeAfter v t (b + i) = (flow v)^[i + 1] x) ∧
      b ≤ pieceLength v t ∧
      (x.2 = overPos v x.1 ∧ t = x.1 ∧
          ((List.range b).map (placeAfter v t)).filterMap (bridge? v) = [] ∨
        x.2 = underPos v x.1 ∧
          ∃ pre', ((List.range b).map (placeAfter v t)).filterMap (bridge? v) = pre' ++ [x.1]) := by
    rcases hx with hx | hx
    · refine ⟨x.1, 0, fun i => ?_, Nat.zero_le _, .inl ⟨hx, rfl, rfl⟩⟩
      rw [placeAfter, ← hx, Nat.zero_add]
    · obtain ⟨a, ha, hax⟩ := exists_placeAfter_eq hT x
      have hlt : a < pieceLength v (pieceAt v x) := ha.lt_of_ne fun e =>
        underPos_ne_overPos x.1 (hx.symm.trans (isTunnel_iff.1
          (hax ▸ e ▸ isTunnel_placeAfter_pieceLength (pieceAt v x))))
      refine ⟨pieceAt v x, a + 1, fun i => ?_, hlt,
        .inr ⟨hx, ((List.range a).map (placeAfter v (pieceAt v x))).filterMap (bridge? v), ?_⟩⟩
      · conv_rhs => rw [← hax, placeAfter, ← Function.iterate_add_apply]
        rw [placeAfter]
        congr 1
        omega
      · rw [List.range_succ, List.map_append, List.filterMap_append, List.map_singleton, hax]
        have hb : bridge? v x = some x.1 := bridge?_eq_some.2 (Prod.ext rfl hx)
        rw [List.filterMap_cons_some hb, List.filterMap_nil]
  have hk : b + k ≤ pieceLength v t := by
    by_contra hlt
    have h := isTunnel_placeAfter_pieceLength t
    rw [← Nat.add_sub_of_le hle, hb] at h
    exact (hbetween _ (by omega)).1 (isTunnel_iff.1 h)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨t, _, ((List.range d).map fun i => placeAfter v t (b + k + i)).filterMap (bridge? v),
    ?_, hpre.imp (fun h => ⟨h.1, h.2.1, h.2.2⟩) id, ?_⟩
  · rw [(bridges_eq_and_stop_eq t).1, hd, List.range_add, List.range_add]
    simp only [List.map_append, List.filterMap_append, List.map_map, List.append_assoc]
    rw [show ((List.range k).map (placeAfter v t ∘ fun i => b + i)).filterMap (bridge? v) = []
      from List.filterMap_eq_nil_iff.2 fun z hz => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
        simpa [hb] using bridge?_eq_none.2 (hbetween i (List.mem_range.1 hi)).2]
    rfl
  · rcases hy' with hy' | hy'
    · have : d = 0 := by
        by_contra hd0
        exact not_isTunnel_placeAfter (show b + k < pieceLength v t by omega)
          (by rw [hb, hy]; exact isTunnel_iff.2 hy')
      subst this
      exact .inl ⟨hy', by rw [(bridges_eq_and_stop_eq t).2, hd, Nat.add_zero (b + k), hb, hy], rfl⟩
    · cases d with
      | zero =>
        have h := isTunnel_placeAfter_pieceLength t
        rw [hd, Nat.add_zero (b + k), hb, hy] at h
        exact absurd (hy'.symm.trans (isTunnel_iff.1 h)) (underPos_ne_overPos _)
      | succ d =>
        refine .inr ⟨hy',
          ((List.range d).map fun i => placeAfter v t (b + k + (i + 1))).filterMap (bridge? v), ?_⟩
        have hb' : bridge? v y = some y.1 := bridge?_eq_some.2 (Prod.ext rfl hy')
        rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero (b + k), hb, hy, List.map_map,
          List.filterMap_cons_some hb']
        rfl

include hc hcyc

/-- **The left sides follow the strand**: after the left side at a place at which a strand is
over or under comes that at the next such place. -/
theorem nextUpper_left {x : Place v} {k : ℕ}
    (hx : x.2 = overPos v x.1 ∨ x.2 = underPos v x.1)
    (hbetween : ∀ i < k, ((flow v)^[i + 1] x).2 ≠ overPos v ((flow v)^[i + 1] x).1 ∧
      ((flow v)^[i + 1] x).2 ≠ underPos v ((flow v)^[i + 1] x).1)
    {y : Place v} (hy : (flow v)^[k + 1] x = y)
    (hy' : y.2 = overPos v y.1 ∨ y.2 = underPos v y.1) :
    (code v c).nextUpper (point v x.1 (bif isTunnel v x then .new else .left)) =
      point v y.1 (bif isTunnel v y then .old else .left) := by
  obtain ⟨t, pre, post, hbr, hpre, hpost⟩ := exists_bridges_eq_append hT hx hbetween hy hy'
  have ht : ∀ {z : Place v}, z.2 = overPos v z.1 → isTunnel v z = true := isTunnel_iff.2
  have hu : ∀ {z : Place v}, z.2 = underPos v z.1 → isTunnel v z = false := fun h =>
    Bool.eq_false_iff.2 fun h' => underPos_ne_overPos _ (h.symm.trans (isTunnel_iff.1 h'))
  have hs := isSimple_code hT hc hcyc
  have hn := upper_natAdd (c := c) t
  rw [hs.nextUpper_apply (i := Fin.natAdd m t) ?_, hn]
  swap
  · rw [hn, pieceCircle, hbr]
    rcases hpre with ⟨hx, rfl, rfl⟩ | ⟨hx, pre', rfl⟩
    · simp [ht hx]
    · simp [hu hx]
  rcases hpre with ⟨hx, rfl, rfl⟩ | ⟨hx, pre', rfl⟩ <;>
    rcases hpost with ⟨hy, hstop, rfl⟩ | ⟨hy, post', rfl⟩
  · rw [ht hx, ht hy]
    exact List.formPerm_apply_of_eq_cons_concat (nodup_pieceCircle _) (A := [])
      (by simp [pieceCircle, hbr, hstop])
  · rw [ht hx, hu hy]
    exact List.formPerm_apply_of_eq_cons_concat (nodup_pieceCircle _)
      (A := post'.map (point v · .left) ++ point v (stop v x.1) .old ::
        (bridges v x.1).reverse.map (point v · .right))
      (by simp [pieceCircle, hbr])
  · rw [hu hx, ht hy]
    exact List.formPerm_apply_of_eq_append (nodup_pieceCircle _)
      (A := pre'.map (point v · .left)) (by simp [pieceCircle, hbr, hstop]; rfl)
  · rw [hu hx, hu hy]
    exact List.formPerm_apply_of_eq_append (nodup_pieceCircle _)
      (A := pre'.map (point v · .left)) (by simp [pieceCircle, hbr]; rfl)

/-- **The right sides go against the strand**: after the right side at a place at which a strand
is over or under comes that at the one before. -/
theorem nextUpper_right {x : Place v} {k : ℕ}
    (hx : x.2 = overPos v x.1 ∨ x.2 = underPos v x.1)
    (hbetween : ∀ i < k, ((flow v)^[i + 1] x).2 ≠ overPos v ((flow v)^[i + 1] x).1 ∧
      ((flow v)^[i + 1] x).2 ≠ underPos v ((flow v)^[i + 1] x).1)
    {y : Place v} (hy : (flow v)^[k + 1] x = y)
    (hy' : y.2 = overPos v y.1 ∨ y.2 = underPos v y.1) :
    (code v c).nextUpper (point v y.1 (bif isTunnel v y then .old else .right)) =
      point v x.1 (bif isTunnel v x then .new else .right) := by
  obtain ⟨t, pre, post, hbr, hpre, hpost⟩ := exists_bridges_eq_append hT hx hbetween hy hy'
  have ht : ∀ {z : Place v}, z.2 = overPos v z.1 → isTunnel v z = true := isTunnel_iff.2
  have hu : ∀ {z : Place v}, z.2 = underPos v z.1 → isTunnel v z = false := fun h =>
    Bool.eq_false_iff.2 fun h' => underPos_ne_overPos _ (h.symm.trans (isTunnel_iff.1 h'))
  have hs := isSimple_code hT hc hcyc
  have hn := upper_natAdd (c := c) t
  rw [hs.nextUpper_apply (i := Fin.natAdd m t) ?_, hn]
  swap
  · rw [hn, pieceCircle, hbr]
    rcases hpost with ⟨hy, hstop, rfl⟩ | ⟨hy, post', rfl⟩
    · simp [ht hy, hstop]
    · simp [hu hy]
  rcases hpre with ⟨hx, rfl, rfl⟩ | ⟨hx, pre', rfl⟩ <;>
    rcases hpost with ⟨hy, hstop, rfl⟩ | ⟨hy, post', rfl⟩
  · rw [ht hx, ht hy]
    exact List.formPerm_apply_of_eq_append (nodup_pieceCircle _) (A := []) (B := [])
      (by simp [pieceCircle, hbr, hstop])
  · rw [ht hx, hu hy]
    exact List.formPerm_apply_of_eq_append (nodup_pieceCircle _) (B := [])
      (A := (bridges v x.1).map (point v · .left) ++ point v (stop v x.1) .old ::
        post'.reverse.map (point v · .right))
      (by simp [pieceCircle, hbr])
  · rw [hu hx, ht hy]
    exact List.formPerm_apply_of_eq_append (nodup_pieceCircle _)
      (A := (bridges v t).map (point v · .left))
      (B := pre'.reverse.map (point v · .right) ++ [point v t .new])
      (by simp [pieceCircle, hbr, hstop])
  · rw [hu hx, hu hy]
    exact List.formPerm_apply_of_eq_append (nodup_pieceCircle _)
      (A := (bridges v t).map (point v · .left) ++ point v (stop v t) .old ::
        post'.reverse.map (point v · .right))
      (B := pre'.reverse.map (point v · .right) ++ [point v t .new])
      (by simp [pieceCircle, hbr])

/-- **A component follows its strand** from one handle to the next. -/
theorem nextUpper_centre {x : Place v} {k : ℕ} (hx : x.2 = underPos v x.1)
    (hbetween : ∀ i < k, ((flow v)^[i + 1] x).2 ≠ underPos v ((flow v)^[i + 1] x).1)
    {y : Place v} (hy : (flow v)^[k + 1] x = y) (hy' : y.2 = underPos v y.1) :
    (code v c).nextUpper (point v x.1 .centre) = point v y.1 .centre := by
  obtain ⟨s, q⟩ := x
  change q = underPos v s at hx
  subst hx
  set x : Place v := (s, underPos v s) with hxs
  have hs := isSimple_code hT hc hcyc
  have hxsupp : x ∈ (flow v).support := Equiv.Perm.mem_support.2 (flow_underPos_ne s)
  have hrot := componentBridges_isRotated hcyc (x := x) rfl
  rw [hs.nextUpper_apply (i := Fin.castAdd _ (colourAt v c x))
    ((mem_upper_iff hT hc hcyc).2 rfl), upper_castAdd,
    List.formPerm_eq_of_isRotated ((nodup_componentBridges _).map fun a b h => (point_inj.1 h).1)
      (hrot.map _)]
  have hnd := ((hrot.map (point v · .centre)).nodup_iff).1
    ((nodup_componentBridges _).map fun a b h => (point_inj.1 h).1)
  set N := ((flow v).cycleOf x).support.card with hN
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := Nat.exists_eq_succ_of_ne_zero (by
    have := (flow v).length_toList_pos_of_mem_support x hxsupp
    rw [Equiv.Perm.length_toList] at this
    omega)
  have hlist : (flow v).toList x = x :: (List.range M).map fun i => (flow v)^[i + 1] x := by
    refine List.ext_getElem (by simp [← hN, hM]) fun i h₁ h₂ => ?_
    cases i <;> simp [Equiv.Perm.getElem_toList, Equiv.Perm.iterate_eq_pow, pow_succ,
      Equiv.Perm.mul_apply]
  have hlast : (flow v)^[M + 1] x = x := by
    rw [← hM, Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.pow_mod_card_support_cycleOf_self_apply]
    simp [hN]
  have hkM : k ≤ M := not_lt.1 fun hlt => hbetween M hlt (by rw [hlast])
  have hsome : bridge? v x = some s := bridge?_eq_some.2 rfl
  rw [hlist, List.filterMap_cons_some hsome] at hnd ⊢
  rcases hkM.lt_or_eq with hlt | rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hmid : ((List.range k).map fun i => (flow v)^[i + 1] x).filterMap (bridge? v) = [] :=
      List.filterMap_eq_nil_iff.2 fun z hz => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
        exact bridge?_eq_none.2 (hbetween i (List.mem_range.1 hi))
    have hb' : bridge? v y = some y.1 := bridge?_eq_some.2 (Prod.ext rfl hy')
    rw [show k + d + 1 = k + (d + 1) by omega, List.range_add, List.map_append,
      List.filterMap_append, hmid, List.nil_append, List.range_succ_eq_map, List.map_cons,
      List.map_cons, Nat.add_zero k, List.map_cons, hy,
      List.filterMap_cons_some hb', List.map_cons] at hnd ⊢
    exact List.formPerm_apply_head _ _ _ hnd
  · have hmid : ((List.range k).map fun i => (flow v)^[i + 1] x).filterMap (bridge? v) = [] :=
      List.filterMap_eq_nil_iff.2 fun z hz => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
        exact bridge?_eq_none.2 (hbetween i (List.mem_range.1 hi))
    rw [hmid, List.map_singleton, List.formPerm_singleton, ← hy, hlast]
    rfl

end Canon.BraidSurgery
