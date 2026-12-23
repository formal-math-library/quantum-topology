import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.BoundaryMatch
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Moves
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Refining two polygons until their free sides match

A homeomorphism of the free rims of two separated polygons, which takes no start of a glued side
to one, becomes a matching of free sides once the free sides of each polygon are cut at the
points over the corners of the other and read by new parameters.

## Main results

* `Canon.PolygonScheme.exists_sideMatch`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.PolygonScheme

variable {α β : Type} {P : PolygonScheme Unit α PUnit.{1}} {T : PolygonScheme Unit β PUnit.{1}}

/-- The glued surface of a polygon, as a scheme without shifts. -/
private abbrev surf {γ G : Type} (Q : PolygonScheme Unit γ G) : PolygonScheme Unit γ PUnit.{1} :=
  Q.unshift

/-- A side that is in the word without its opposite. -/
private def FreeSide (P : PolygonScheme Unit α PUnit.{1}) (a : α × Bool) : Prop :=
  a ∈ P.word () ∧ flipSide a ∉ P.word ()

/-- The ends of the free sides. -/
private def sideEnds (P : PolygonScheme Unit α PUnit.{1}) : Set P.surf.Realisation :=
  {x | ∃ a, FreeSide P a ∧ (P.surf.sidePt 1 a 0 = x ∨ P.surf.sidePt 1 a 1 = x)}

private theorem exists_isSide {a : α × Bool} (ha : a ∈ P.word ()) : ∃ k, P.IsSide () k a :=
  List.getElem?_of_mem ha

private theorem sidePt_of_isSide (hP : P.IsSeparated) {k : ℕ} {a : α × Bool}
    (hk : P.IsSide () k a) (s : ℝ) :
    P.surf.sidePt 1 a s =
      P.surf.pt 1 () (polygonPoint (P.word ()).length (k + s)) := by
  classical
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  show P.surf.pt 1 () (polygonPoint (P.word ()).length
    (((P.word ()).idxOf (P.word ())[k] : ℕ) + s)) = _
  rw [hP.nodup.idxOf_getElem]

private theorem continuous_sidePt (a : α × Bool) : Continuous (P.surf.sidePt 1 a) :=
  (P.surf.continuous_pt 1 ()).comp ((continuous_polygonPoint _).comp (by fun_prop))

private theorem mem_freeRim_iff (hP : P.IsSeparated) {x : P.surf.Realisation} :
    x ∈ P.freeRim ↔ ∃ a, FreeSide P a ∧ ∃ s ∈ Icc (0 : ℝ) 1, P.surf.sidePt 1 a s = x := by
  constructor
  · rintro ⟨k, hk, t, ht, rfl⟩
    set n := (P.word ()).length
    have hlt : k % n < n := Nat.mod_lt _ hP.length_pos
    have hside : P.IsSide () (k % n) (P.word ())[k % n] := List.getElem?_eq_getElem hlt
    refine ⟨_, ⟨List.getElem_mem hlt, fun h => hk ⟨_, hside, h⟩⟩, t - k,
      ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [sidePt_of_isSide hP hside, ← polygonPoint_add_mul n _ (k / n)]
    congr 2
    have := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div k n)
    push_cast at this
    linarith
  · rintro ⟨a, ⟨ha, ha'⟩, s, hs, rfl⟩
    obtain ⟨k, hk⟩ := exists_isSide ha
    refine ⟨k, fun ⟨a', hk', h⟩ => ha' ?_, k + s,
      ⟨by linarith [hs.1], by linarith [hs.2]⟩, (sidePt_of_isSide hP hk s).symm⟩
    rw [Nat.mod_eq_of_lt hk.lt_length] at hk'
    rwa [Option.some.inj (hk.symm.trans hk')]

private theorem polygonPoint_interior {n k k' : ℕ} (hk : k < n) (hk' : k' < n) {s s' : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : polygonPoint n (k + s) = polygonPoint n (k' + s')) : k = k' ∧ s = s' := by
  obtain ⟨m, hm⟩ := (polygonPoint_eq_polygonPoint_iff (by omega)).1 h
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (k : ℤ) - k' - m * n := ⟨_, rfl⟩
  have hcs : (c : ℝ) = s' - s := by
    rw [hc]
    push_cast
    linarith
  have h1 : c < 1 := by exact_mod_cast (show (c : ℝ) < ((1 : ℤ) : ℝ) by
    push_cast; linarith [hs.1, hs'.2])
  have h2 : -1 < c := by exact_mod_cast (show ((-1 : ℤ) : ℝ) < (c : ℝ) by
    push_cast; linarith [hs.2, hs'.1])
  obtain rfl : c = 0 := by omega
  have hm0 : m = 0 := by
    have h1 : m * n < 1 * n := by omega
    have h2 : -1 * (n : ℤ) < m * n := by omega
    have := lt_of_mul_lt_mul_right h1 (Int.natCast_nonneg n)
    have := lt_of_mul_lt_mul_right h2 (Int.natCast_nonneg n)
    omega
  subst hm0
  refine ⟨by omega, ?_⟩
  simp only [Int.cast_zero] at hcs
  linarith

/-- A point inside a free side is on no other side and at one parameter only. -/
private theorem sidePt_interior (hP : P.IsSeparated) {a c : α × Bool} (ha : FreeSide P a)
    (hc : c ∈ P.word ()) {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : P.surf.sidePt 1 a s = P.surf.sidePt 1 c s') : a = c ∧ s = s' := by
  obtain ⟨k, hk⟩ := exists_isSide ha.1
  obtain ⟨k', hk'⟩ := exists_isSide hc
  rw [sidePt_of_isSide hP hk, sidePt_of_isSide hP hk'] at h
  rcases hP.unshift.pt_eq_pt_iff.1 h with
    ⟨-, e⟩ | ⟨g, ⟨⟩, ⟨⟩, l, l', d, r, hl, hl', hr, hx, -⟩
  · obtain ⟨rfl, rfl⟩ := polygonPoint_interior hk.lt_length hk'.lt_length hs hs' e
    exact ⟨Option.some.inj (hk.symm.trans hk'), rfl⟩
  · obtain ⟨rfl, rfl⟩ := polygonPoint_interior hk.lt_length hl.lt_length hs hr
      (congrArg (fun p => p.2) hx :)
    obtain rfl : a = d := Option.some.inj (hk.symm.trans hl)
    exact absurd hl'.mem ha.2

private theorem sidePt_mem_freeRim (hP : P.IsSeparated) {a : α × Bool} (ha : FreeSide P a) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : P.surf.sidePt 1 a s ∈ P.freeRim :=
  (mem_freeRim_iff hP).2 ⟨a, ha, s, hs, rfl⟩

/-- New parameters on the free sides give a homeomorphism of the surface keeping the free rim. -/
private theorem exists_reparametrise (hP : P.IsSeparated) (u : α × Bool → ℝ → ℝ)
    (hu : ∀ a, ContinuousOn (u a) (Icc 0 1) ∧ StrictMonoOn (u a) (Icc 0 1) ∧
      u a 0 = 0 ∧ u a 1 = 1)
    (hglued : ∀ a, a ∈ P.word () → flipSide a ∈ P.word () → ∀ s, u a s = s) :
    ∃ h : P.surf.Realisation ≃ₜ P.surf.Realisation,
      (∀ a ∈ P.word (), ∀ s ∈ Icc (0 : ℝ) 1,
        h (P.surf.sidePt 1 a s) = P.surf.sidePt 1 a (u a s)) ∧
      ∀ x, h x ∈ P.freeRim ↔ x ∈ P.freeRim := by
  obtain ⟨E, hE⟩ := exists_iso_of_sides (P := P.surf) (Q := P.surf) (Equiv.refl Unit) id
    (fun _ => rfl) injective_id (fun _ => 1) (fun _ => 0) u
    (fun _ => List.length_pos_iff.1 hP.length_pos) (fun _ => by simp) hu
    (fun _ _ _ _ a hk hl s _ => by
      have ha : a ∈ P.word () := List.mem_of_getElem? hk
      have ha' : flipSide a ∈ P.word () := List.mem_of_getElem? hl
      rw [hglued a ha ha', hglued _ ha' (by rwa [flipSide_flipSide])])
    fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
  have hside : ∀ a ∈ P.word (), ∀ s ∈ Icc (0 : ℝ) 1,
      E.toHomeomorph (P.surf.sidePt 1 a s) = P.surf.sidePt 1 a (u a s) := fun a ha s hs => by
    obtain ⟨k, hk⟩ := exists_isSide ha
    obtain ⟨k', hk', hc⟩ := hE () k a hk
    obtain rfl : k = k' := hP.eq_of_isSide hk hk'
    rw [sidePt_of_isSide hP hk, sidePt_of_isSide hP hk]
    exact hc s hs
  refine ⟨E.toHomeomorph, hside, fun x => ?_⟩
  simp only [mem_freeRim_iff hP]
  constructor
  · rintro ⟨a, ha, t, ht, he⟩
    obtain ⟨hc, hm, h0, h1⟩ := hu a
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one hc (h0.symm ▸ h1.symm ▸ ht)
    exact ⟨a, ha, s, hs, E.toHomeomorph.injective ((hside a ha.1 s hs).trans he)⟩
  · rintro ⟨a, ha, s, hs, rfl⟩
    obtain ⟨hc, hm, h0, h1⟩ := hu a
    exact ⟨a, ha, u a s, ⟨h0 ▸ hm.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1,
      h1 ▸ hm.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2⟩, (hside a ha.1 s hs).symm⟩

private def clampUnit (t : ℝ) : ℝ :=
  max 0 (min 1 t)

private theorem clampUnit_mono {x y : ℝ} (h : x ≤ y) : clampUnit x ≤ clampUnit y :=
  max_le_max le_rfl (min_le_min le_rfl h)

/-- An increasing map of the interval with equally spaced values at given points. -/
private theorem exists_knots {L : ℕ} (hL : 0 < L) (s : ℕ → ℝ) (hs : ∀ j < L, s j < s (j + 1))
    (h0 : s 0 = 0) (h1 : s L = 1) :
    ∃ u : ℝ → ℝ, (ContinuousOn u (Icc 0 1) ∧ StrictMonoOn u (Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 1) ∧
      ∀ j ≤ L, u (s j) = (j : ℝ) / L := by
  classical
  have hLR : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hmono : ∀ i j, i ≤ j → j ≤ L → s i ≤ s j := fun i j hij hj => by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hs j (by omega)).le
  let f : ℕ → ℝ → ℝ := fun j x => clampUnit ((x - s j) / (s (j + 1) - s j))
  let u : ℝ → ℝ := fun x => (∑ j ∈ Finset.range L, f j x) / L
  have hknot : ∀ k ≤ L, u (s k) = (k : ℝ) / L := fun k hk => by
    have hone : ∀ j ∈ Finset.range L, f j (s k) = if j < k then 1 else 0 := fun j hj => by
      have hd : 0 < s (j + 1) - s j := sub_pos.2 (hs j (Finset.mem_range.1 hj))
      simp only [f, clampUnit]
      split_ifs with hjk
      · rw [min_eq_left ((one_le_div hd).2 (by linarith [hmono (j + 1) k hjk hk])),
          max_eq_right zero_le_one]
      · exact max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg
          (by linarith [hmono k j (not_lt.1 hjk) (Finset.mem_range.1 hj).le]) hd.le))
    show (∑ j ∈ Finset.range L, f j (s k)) / L = (k : ℝ) / L
    rw [Finset.sum_congr rfl hone, Finset.sum_boole]
    congr 2
    rw [show {x ∈ Finset.range L | x < k} = Finset.range k by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
  refine ⟨u, ⟨?_, ?_, by simpa [h0] using hknot 0 hL.le,
    by simpa [h1, div_self hLR.ne'] using hknot L le_rfl⟩, hknot⟩
  · refine Continuous.continuousOn ?_
    simp only [u, f, clampUnit]
    fun_prop
  · intro x hx y hy hxy
    refine div_lt_div_of_pos_right (Finset.sum_lt_sum (fun j hj => clampUnit_mono
      (div_le_div_of_nonneg_right (by linarith) (sub_pos.2 (hs j (Finset.mem_range.1 hj))).le))
      ?_) hLR
    have hex : ∃ j, j < L ∧ x < s (j + 1) :=
      ⟨L - 1, by omega, by rw [Nat.sub_add_cancel hL, h1]; exact hxy.trans_le hy.2⟩
    obtain ⟨hj, hjx⟩ := Nat.find_spec hex
    set j := Nat.find hex with hjd
    have hjlow : s j ≤ x := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, h0]
        exact hx.1
      · have := Nat.find_min hex (m := j - 1) (by omega)
        rw [Nat.sub_add_cancel h] at this
        exact not_lt.1 fun h' => this ⟨by omega, h'⟩
    refine ⟨j, Finset.mem_range.2 hj, ?_⟩
    have hd : 0 < s (j + 1) - s j := sub_pos.2 (hs j hj)
    have e1 : f j x = (x - s j) / (s (j + 1) - s j) := by
      simp only [f, clampUnit]
      rw [min_eq_right ((div_le_one hd).2 (by linarith)),
        max_eq_right (div_nonneg (by linarith) hd.le)]
    rw [e1]
    simp only [f, clampUnit]
    exact lt_max_of_lt_right (lt_min ((div_lt_one hd).2 (by linarith))
      (div_lt_div_of_pos_right (by linarith) hd))

/-- Finitely many points of the free rim become the ends of the free sides of a separated
polygon. -/
private theorem exists_refine [Finite α] (hP : P.IsSeparated) {W : Set P.surf.Realisation}
    (hWfin : W.Finite) (hW : W ⊆ P.freeRim) (hends : sideEnds P ⊆ W) :
    ∃ (α' : Type) (_ : Finite α') (Q : PolygonScheme Unit α' PUnit.{1})
      (h : P.surf.Realisation ≃ₜ Q.surf.Realisation),
      Q.IsSeparated ∧ (∀ x, h x ∈ Q.freeRim ↔ x ∈ P.freeRim) ∧ sideEnds Q = h '' W ∧
      ∀ c ∈ Q.word (), flipSide c ∈ Q.word () → ∃ a ∈ P.word (), flipSide a ∈ P.word () ∧
        Q.surf.sidePt 1 c 0 = h (P.surf.sidePt 1 a 0) := by
  classical
  -- the points of a free side over the given ones
  have hK : ∀ a, ∃ (L : ℕ) (s : ℕ → ℝ), 0 < L ∧ (∀ j < L, s j < s (j + 1)) ∧ s 0 = 0 ∧ s L = 1 ∧
      (¬ FreeSide P a → L = 1) ∧ (FreeSide P a →
        (∀ j ≤ L, P.surf.sidePt 1 a (s j) ∈ W) ∧
        ∀ x ∈ Icc (0 : ℝ) 1, P.surf.sidePt 1 a x ∈ W → ∃ j ≤ L, s j = x) := by
    intro a
    by_cases ha : FreeSide P a
    swap
    · exact ⟨1, fun j => j, one_pos, fun j _ => by simp, Nat.cast_zero, Nat.cast_one,
        fun _ => rfl, fun h => absurd h ha⟩
    let K : Set ℝ := {0, 1} ∪ {x | x ∈ Ioo (0 : ℝ) 1 ∧ P.surf.sidePt 1 a x ∈ W}
    have hKfin : K.Finite := (toFinite ({0, 1} : Set ℝ)).union <| Finite.of_finite_image
      (hWfin.subset (image_subset_iff.2 fun x hx => hx.2)) fun x hx y hy e =>
        (sidePt_interior hP ha ha.1 hx.1 (Ioo_subset_Icc_self hy.1) e).2
    let F := hKfin.toFinset
    have hmem : ∀ x ∈ F, x ∈ Icc (0 : ℝ) 1 ∧ P.surf.sidePt 1 a x ∈ W := fun x hx => by
      rcases hKfin.mem_toFinset.1 hx with (rfl | rfl) | ⟨h, hw⟩
      · exact ⟨left_mem_Icc.2 zero_le_one, hends ⟨a, ha, .inl rfl⟩⟩
      · exact ⟨right_mem_Icc.2 zero_le_one, hends ⟨a, ha, .inr rfl⟩⟩
      · exact ⟨Ioo_subset_Icc_self h, hw⟩
    have h0F : (0 : ℝ) ∈ F := hKfin.mem_toFinset.2 (.inl (.inl rfl))
    have h1F : (1 : ℝ) ∈ F := hKfin.mem_toFinset.2 (.inl (.inr rfl))
    have hcard : 2 ≤ F.card := Finset.one_lt_card.2 ⟨0, h0F, 1, h1F, zero_ne_one⟩
    let e := F.orderEmbOfFin rfl
    let s : ℕ → ℝ := fun j => if h : j < F.card then e ⟨j, h⟩ else 1
    have hs : ∀ j (h : j < F.card), s j = e ⟨j, h⟩ := fun j h => dif_pos h
    have hsF : ∀ j < F.card, s j ∈ F := fun j h => hs j h ▸ F.orderEmbOfFin_mem rfl _
    refine ⟨F.card - 1, s, by omega, fun j hj => ?_, ?_, ?_, fun h => absurd ha h, fun _ =>
      ⟨fun j hj => (hmem _ (hsF j (by omega))).2, fun x hx hxW => ?_⟩⟩
    · rw [hs j (by omega), hs (j + 1) (by omega)]
      exact e.strictMono (Fin.mk_lt_mk.2 j.lt_succ_self)
    · rw [hs 0 (by omega), Finset.orderEmbOfFin_zero rfl (by omega)]
      exact le_antisymm (F.min'_le _ h0F) (hmem _ (F.min'_mem _)).1.1
    · rw [hs _ (by omega), Finset.orderEmbOfFin_last rfl (by omega)]
      exact le_antisymm (hmem _ (F.max'_mem _)).1.2 (F.le_max' _ h1F)
    · have hxF : x ∈ F := hKfin.mem_toFinset.2 <| by
        rcases eq_or_lt_of_le hx.1 with rfl | h0
        · exact .inl (.inl rfl)
        rcases eq_or_lt_of_le hx.2 with rfl | h1
        · exact .inl (.inr rfl)
        exact .inr ⟨⟨h0, h1⟩, hxW⟩
      obtain ⟨⟨j, hj⟩, hje⟩ : x ∈ range e := by rwa [Finset.range_orderEmbOfFin]
      exact ⟨j, by omega, (hs j hj).trans hje⟩
  choose L s hL hs hs0 hs1 hL1 hsW using hK
  choose v hv hvs using fun a => exists_knots (hL a) (s a) (hs a) (hs0 a) (hs1 a)
  let u : α × Bool → ℝ → ℝ := fun a => if FreeSide P a then v a else id
  obtain ⟨h₀, hh₀, hh₀rim⟩ := exists_reparametrise hP u (fun a => by
      by_cases ha : FreeSide P a
      · rw [show u a = v a from if_pos ha]; exact hv a
      · rw [show u a = id from if_neg ha]
        exact ⟨continuous_id.continuousOn, strictMono_id.strictMonoOn _, rfl, rfl⟩)
    fun a _ ha' x => by rw [show u a = id from if_neg fun h => h.2 ha']; rfl
  -- as many new labels as parts
  let N : α → ℕ := fun x =>
    if FreeSide P (x, true) then L (x, true) else L (x, false)
  have hNL : ∀ a, a ∈ P.word () → N a.1 = L a := fun a ha => by
    obtain ⟨x, _ | _⟩ := a
    · by_cases ht : FreeSide P (x, true)
      · exact absurd ha ht.2
      · exact if_neg ht
    · by_cases ht : FreeSide P (x, true)
      · exact if_pos ht
      · refine (if_neg ht).trans ((hL1 _ ?_).trans (hL1 _ ht).symm)
        exact fun hf => hf.2 ha
  have hN0 : ∀ x, 0 < N x := fun x => by
    simp only [N]
    split_ifs <;> exact hL _
  let part : ∀ x : α, Bool → Fin (N x) → (Σ x : α, Fin (N x)) × Bool := fun x b j => (⟨x, j⟩, b)
  let F : α × Bool → List ((Σ x : α, Fin (N x)) × Bool) := fun a =>
    if a.2 then (List.finRange (N a.1)).map (part a.1 true)
    else ((List.finRange (N a.1)).map (part a.1 false)).reverse
  have hFlen : ∀ a, (F a).length = N a.1 := fun a => by
    obtain ⟨x, _ | _⟩ := a <;> simp [F]
  have hFmem : ∀ a c, c ∈ F a ↔ (c.1.1, c.2) = a := by
    rintro ⟨x, b⟩ ⟨⟨y, j⟩, b'⟩
    constructor
    · intro hc
      cases b <;> simp only [F, Bool.false_eq_true, if_false, if_true, List.mem_reverse,
        List.mem_map, part, Prod.mk.injEq] at hc <;>
        · obtain ⟨i, -, e, rfl⟩ := hc
          cases e
          rfl
    · intro e
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
      cases b' <;> simp [F, part]
  let Q : PolygonScheme Unit (Σ x : α, Fin (N x)) PUnit.{1} :=
    ⟨fun _ => (P.word ()).flatMap F, fun _ => 1⟩
  have hQmem : ∀ c, c ∈ Q.word () ↔ (c.1.1, c.2) ∈ P.word () := fun c => by
    show c ∈ (P.word ()).flatMap F ↔ _
    simp only [List.mem_flatMap, hFmem, exists_eq_right']
  have hQfree : ∀ c, FreeSide Q c ↔ FreeSide P (c.1.1, c.2) := fun c =>
    and_congr (hQmem c) (not_congr (hQmem (flipSide c)))
  have hFne : ∀ a, F a ≠ [] := fun a e => by
    have := congrArg List.length e
    rw [hFlen, List.length_nil] at this
    exact (hN0 a.1).ne' this
  have hFnd : ∀ a, (F a).Nodup := fun a => by
    have hinj : ∀ x b, Injective (part x b) := fun x b i j e => by simpa [part] using e
    obtain ⟨x, _ | _⟩ := a <;>
      simp only [F, Bool.false_eq_true, if_false, if_true, List.nodup_reverse] <;>
      exact (List.nodup_finRange _).map (hinj _ _)
  have hFflip : ∀ a, F (flipSide a) = (F a).reverse.map flipSide := fun a => by
    obtain ⟨x, _ | _⟩ := a <;>
      simp [F, flipSide, part, List.map_reverse, Function.comp_def]
  have hQ : Q.IsSeparated := by
    refine ⟨List.nodup_flatMap.2 ⟨fun a _ => hFnd a, ?_⟩, ?_, ?_⟩
    · refine hP.nodup.imp_of_mem fun {a a'} _ _ hne => List.disjoint_left.2 fun c hc hc' => ?_
      exact hne (((hFmem a c).1 hc).symm.trans ((hFmem a' c).1 hc'))
    · refine hP.two_le.trans ?_
      show (P.word ()).length ≤ ((P.word ()).flatMap F).length
      rw [List.length_flatMap]
      refine le_trans ?_ (List.card_nsmul_le_sum _ 1 fun n hn => ?_)
      · simp
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hn
        exact (hN0 a.1).trans_eq (hFlen a).symm
    · set w := P.word ()
      have hch : List.IsChain (fun a b => flipSide a ∈ w → flipSide b ∉ w) (w ++ w) := by
        refine List.isChain_iff_getElem.2 fun i hi => ?_
        have hlt : ∀ i, i % w.length < w.length := fun i => Nat.mod_lt _ hP.length_pos
        have hget : ∀ i (h : i < (w ++ w).length), (w ++ w)[i] = w[i % w.length]'(hlt i) :=
          fun i h => by
            rw [List.length_append] at h
            rw [List.getElem_append]
            split_ifs with h'
            · simp only [Nat.mod_eq_of_lt h']
            · have : i % w.length = i - w.length := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              simp only [this]
        rw [hget i, hget (i + 1)]
        refine hP.separated (k := i % w.length) (List.getElem?_eq_getElem _) ?_
        rw [Nat.mod_add_mod]
        exact List.getElem?_eq_getElem _
      have hch' : List.IsChain (fun c d => flipSide c ∈ Q.word () → flipSide d ∉ Q.word ())
          ((w ++ w).flatMap F) := by
        have hempty : [] ∉ (w ++ w).map F := fun h => by
          obtain ⟨a, -, e⟩ := List.mem_map.1 h
          exact hFne a e
        rw [List.flatMap_def, List.isChain_flatten hempty]
        refine ⟨fun l hl => ?_, ?_⟩
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
          refine List.isChain_iff_getElem.2 fun i hi hfl => ?_
          by_cases hf : flipSide a ∈ w
          · have ha' : a ∈ w := by simpa using ha
            have := hNL a ha'
            rw [hL1 a fun h => h.2 hf] at this
            rw [hFlen] at hi
            omega
          · have := (hFmem a _).1 (List.getElem_mem (show i < (F a).length by omega))
            exact absurd ((hQmem _).1 hfl) (by rw [← this] at hf; exact hf)
        · rw [List.isChain_map]
          refine hch.imp fun a b hab c hc d hd hfl => ?_
          have ea := (hFmem a c).1 (List.mem_of_mem_getLast? hc)
          have eb := (hFmem b d).1 (List.mem_of_mem_head? hd)
          subst ea eb
          exact fun hfd => hab ((hQmem _).1 hfl) ((hQmem _).1 hfd)
      rw [List.flatMap_append] at hch'
      intro k c d hk hk' hfl
      have hk0 := hk.lt_length
      set n := (Q.word ()).length with hn
      have hlen : k + 1 < (Q.word () ++ Q.word ()).length := by rw [List.length_append]; omega
      have hc : (Q.word () ++ Q.word ())[k]'(by omega) = c := by
        rw [List.getElem_append_left hk0]
        exact (List.getElem?_eq_some_iff.1 hk).2
      have hd : (Q.word () ++ Q.word ())[k + 1] = d := by
        rw [List.getElem_append]
        obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 hk'
        split_ifs with h'
        · have h₁ : (k + 1) % n = k + 1 := Nat.mod_eq_of_lt h'
          refine Eq.trans ?_ e
          congr 1
          exact h₁.symm
        · have h'' : (k + 1) % n = k + 1 - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          refine Eq.trans ?_ e
          congr 1
          exact h''.symm
      have := List.isChain_iff_getElem.1 hch' k hlen
      erw [hc, hd] at this
      exact this hfl
  obtain ⟨E, hE⟩ := exists_iso_subdivide (P := P.surf) (Q := Q) F hFne hFflip hFnd
    (fun a a' c hc hc' => ((hFmem a c).1 hc).symm.trans ((hFmem a' c).1 hc'))
    (fun _ => List.length_pos_iff.1 hP.length_pos) (fun _ => rfl)
    fun _ _ _ => Subsingleton.elim _ _
  let Φ : P.surf.Realisation ≃ₜ Q.surf.Realisation := E.toHomeomorph
  let h : P.surf.Realisation ≃ₜ Q.surf.Realisation := h₀.trans Φ
  -- a new side is the image of a part of an old one
  have hpiece : ∀ a ∈ P.word (), ∀ (j : ℕ) c, (F a)[j]? = some c → ∀ t ∈ Icc (0 : ℝ) 1,
      Φ (P.surf.sidePt 1 a ((j + t) / (F a).length)) = Q.surf.sidePt 1 c t := by
    intro a ha j c hj t ht
    obtain ⟨k, hk⟩ := exists_isSide ha
    obtain ⟨k', hk', e⟩ := hE () k a hk j c hj
    rw [sidePt_of_isSide hP hk, sidePt_of_isSide hQ (k := k') hk']
    exact e t ht
  have hknot : ∀ a, FreeSide P a → ∀ i ≤ L a,
      h (P.surf.sidePt 1 a (s a i)) =
        Φ (P.surf.sidePt 1 a ((i : ℝ) / (F a).length)) := fun a ha i hi => by
    have hsI : s a i ∈ Icc (0 : ℝ) 1 := by
      have hmono : ∀ i j, i ≤ j → j ≤ L a → s a i ≤ s a j := fun i j hij hj => by
        induction j, hij using Nat.le_induction with
        | base => exact le_rfl
        | succ j _ ih => exact (ih (by omega)).trans (hs a j (by omega)).le
      exact ⟨(hs0 a).symm.trans_le (hmono 0 i (Nat.zero_le _) hi),
        (hmono i _ hi le_rfl).trans_eq (hs1 a)⟩
    show Φ (h₀ _) = _
    rw [hh₀ a ha.1 _ hsI, show u a = v a from if_pos ha, hvs a i hi, hFlen, hNL a ha.1]
  refine ⟨_, inferInstance, Q, h, hQ, fun x => ?_, Subset.antisymm ?_ ?_, fun c hc hc' => ?_⟩
  · rw [← hh₀rim x]
    show Φ (h₀ x) ∈ Q.freeRim ↔ _
    generalize h₀ x = y
    simp only [mem_freeRim_iff hP, mem_freeRim_iff hQ]
    constructor
    · rintro ⟨c, hc, t, ht, he⟩
      obtain ⟨j, hj⟩ := List.getElem?_of_mem ((hFmem (c.1.1, c.2) c).2 rfl)
      have hfree := (hQfree c).1 hc
      have hjlt := (List.getElem?_eq_some_iff.1 hj).1
      refine ⟨_, hfree, (j + t) / (F (c.1.1, c.2)).length, ⟨?_, ?_⟩, Φ.injective
        ((hpiece _ hfree.1 j c hj t ht).trans he)⟩
      · exact div_nonneg (add_nonneg j.cast_nonneg ht.1) (Nat.cast_nonneg _)
      · rw [div_le_one (Nat.cast_pos.2 (by omega))]
        have : (j : ℝ) + 1 ≤ (F (c.1.1, c.2)).length := by exact_mod_cast hjlt
        linarith [ht.2]
    · rintro ⟨a, ha, r, hr, rfl⟩
      set l := (F a).length
      have hl : 0 < l := List.length_pos_iff.2 (hFne a)
      obtain ⟨j, hj, t, ht, rfl⟩ : ∃ j < l, ∃ t ∈ Icc (0 : ℝ) 1, r = ((j : ℝ) + t) / l := by
        have hlR : (0 : ℝ) < l := Nat.cast_pos.2 hl
        rcases eq_or_lt_of_le hr.2 with rfl | h1
        · exact ⟨l - 1, by omega, 1, by simp, by
            rw [Nat.cast_sub hl, Nat.cast_one, sub_add_cancel, div_self hlR.ne']⟩
        · refine ⟨⌊r * l⌋₊, (Nat.floor_lt (mul_nonneg hr.1 hlR.le)).2 (by nlinarith),
            r * l - ⌊r * l⌋₊, ⟨?_, ?_⟩, by field_simp; ring⟩
          · linarith [Nat.floor_le (mul_nonneg hr.1 hlR.le)]
          · linarith [Nat.lt_floor_add_one (r * l)]
      have hje := List.getElem?_eq_getElem hj
      refine ⟨(F a)[j], (hQfree _).2 ?_, t, ht, (hpiece a ha.1 j _ hje t ht).symm⟩
      rwa [(hFmem a _).1 (List.getElem_mem hj)]
  · rintro x ⟨c, hc, hx⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ((hFmem (c.1.1, c.2) c).2 rfl)
    have hfree := (hQfree c).1 hc
    set a := (c.1.1, c.2)
    have hjlt : j < L a := by
      have := (List.getElem?_eq_some_iff.1 hj).1
      rwa [hFlen, hNL a hfree.1] at this
    rcases hx with rfl | rfl
    · refine ⟨_, (hsW a hfree).1 j hjlt.le, ?_⟩
      rw [← hpiece a hfree.1 j c hj 0 (by simp), add_zero, hknot a hfree j hjlt.le]
    · refine ⟨_, (hsW a hfree).1 (j + 1) hjlt, ?_⟩
      rw [← hpiece a hfree.1 j c hj 1 (by simp), hknot a hfree (j + 1) hjlt]
      push_cast
      rfl
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, r, hr, rfl⟩ := (mem_freeRim_iff hP).1 (hW hx)
    obtain ⟨i, hi, rfl⟩ := (hsW a ha).2 r hr hx
    rw [hknot a ha i hi]
    have hlen : (F a).length = L a := (hFlen a).trans (hNL a ha.1)
    rcases hi.lt_or_eq with hi' | rfl
    · have hlt : i < (F a).length := by omega
      have hje := List.getElem?_eq_getElem hlt
      refine ⟨(F a)[i]'hlt, (hQfree _).2 ?_, .inl ?_⟩
      · rwa [(hFmem a _).1 (List.mem_of_getElem? hje)]
      · rw [← hpiece a ha.1 i _ hje 0 (by simp), add_zero]
    · have hlt : L a - 1 < (F a).length := by have := hL a; omega
      have hje := List.getElem?_eq_getElem hlt
      refine ⟨(F a)[L a - 1]'hlt, (hQfree _).2 ?_, .inr ?_⟩
      · rwa [(hFmem a _).1 (List.mem_of_getElem? hje)]
      · rw [← hpiece a ha.1 _ _ hje 1 (by simp), Nat.cast_sub (hL a), Nat.cast_one,
          sub_add_cancel]
  · set a := (c.1.1, c.2)
    have ha : a ∈ P.word () := (hQmem c).1 hc
    have ha' : flipSide a ∈ P.word () := (hQmem (flipSide c)).1 hc'
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ((hFmem a c).2 rfl)
    obtain rfl : j = 0 := by
      have := (List.getElem?_eq_some_iff.1 hj).1
      rw [hFlen, hNL a ha, hL1 a fun h => h.2 ha'] at this
      omega
    refine ⟨a, ha, ha', ?_⟩
    show _ = Φ (h₀ _)
    rw [hh₀ a ha 0 (by simp), show u a = id from if_neg fun h => h.2 ha',
      ← hpiece a ha 0 c hj 0 (by simp)]
    simp

/-- The open side goes into one open side. -/
private theorem exists_openSide (hP : P.IsSeparated) (hT : T.IsSeparated) [Finite β]
    (b : P.freeRim ≃ₜ T.freeRim)
    (hends : ∀ x : P.freeRim, (b x : T.surf.Realisation) ∈ sideEnds T →
      (x : P.surf.Realisation) ∈ sideEnds P)
    {a : α × Bool} (ha : FreeSide P a) :
    ∃ c, FreeSide T c ∧ ∀ (x : P.freeRim), ∀ s ∈ Ioo (0 : ℝ) 1,
      P.surf.sidePt 1 a s = x → ∃ t ∈ Ioo (0 : ℝ) 1, T.surf.sidePt 1 c t = b x := by
  have := hT.unshift.t2Space
  let f : ℝ → T.surf.Realisation := fun s =>
    b ⟨P.surf.sidePt 1 a (projIcc 0 1 zero_le_one s),
      sidePt_mem_freeRim hP ha (projIcc 0 1 zero_le_one s).2⟩
  have hf : Continuous f := continuous_subtype_val.comp (b.continuous.comp
    (((continuous_sidePt a).comp (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _))
  have hfs : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x : P.freeRim, P.surf.sidePt 1 a s = x → f s = b x :=
    fun s hs x hx => by
      refine congrArg (fun y => (b y : T.surf.Realisation)) (Subtype.ext ?_)
      show P.surf.sidePt 1 a _ = _
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self hs), hx]
  have hout : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ c, FreeSide T c ∧ ∃ t ∈ Ioo (0 : ℝ) 1,
      T.surf.sidePt 1 c t = f s := fun s hs => by
    let x : P.freeRim := ⟨_, sidePt_mem_freeRim hP ha (Ioo_subset_Icc_self hs)⟩
    have hne : f s ∉ sideEnds T := fun h => by
      rw [hfs s hs x rfl] at h
      obtain ⟨a', ha', h0 | h1⟩ := hends x h
      · exact hs.1.ne' (sidePt_interior hP ha ha'.1 hs (by simp) h0.symm).2
      · exact hs.2.ne (sidePt_interior hP ha ha'.1 hs (by simp) h1.symm).2
    obtain ⟨c, hc, t, ht, he⟩ := (mem_freeRim_iff hT).1 (Subtype.coe_prop _ : f s ∈ T.freeRim)
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact absurd ⟨c, hc, .inl he⟩ hne
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact absurd ⟨c, hc, .inr he⟩ hne
    exact ⟨c, hc, t, ⟨h0, h1⟩, he⟩
  obtain ⟨c, hc, t₀, ht₀, he₀⟩ := hout (1 / 2) (by norm_num)
  refine ⟨c, hc, fun x s hs hx => ?_⟩
  let A : Set T.surf.Realisation := T.surf.sidePt 1 c '' Icc 0 1
  let B : Set T.surf.Realisation :=
    ⋃ d ∈ {d | FreeSide T d ∧ d ≠ c}, T.surf.sidePt 1 d '' Icc 0 1
  have hA : IsClosed A := (isCompact_Icc.image (continuous_sidePt c)).isClosed
  have hB : IsClosed B := (toFinite _).isClosed_biUnion fun d _ =>
    (isCompact_Icc.image (continuous_sidePt d)).isClosed
  have hcov : ∀ r ∈ Ioo (0 : ℝ) 1, f r ∈ A ∪ B := fun r hr => by
    obtain ⟨d, hd, t, ht, he⟩ := hout r hr
    by_cases hdc : d = c
    · exact .inl ⟨t, Ioo_subset_Icc_self ht, hdc ▸ he⟩
    · exact .inr (mem_iUnion₂.2 ⟨d, ⟨hd, hdc⟩, t, Ioo_subset_Icc_self ht, he⟩)
  by_contra hno
  have hsB : f s ∈ B := by
    obtain ⟨d, hd, t, ht, he⟩ := hout s hs
    refine mem_iUnion₂.2 ⟨d, ⟨hd, fun hdc => hno ⟨t, ht, ?_⟩⟩, t, Ioo_subset_Icc_self ht, he⟩
    rw [← hdc, he, hfs s hs x hx]
  obtain ⟨_, ⟨r, hr, rfl⟩, ⟨t₁, ht₁, e₁⟩, hrB⟩ :=
    isPreconnected_closed_iff.1 (isPreconnected_Ioo.image f hf.continuousOn) A B hA hB
      (image_subset_iff.2 hcov)
      ⟨_, ⟨1 / 2, by norm_num, rfl⟩, t₀, Ioo_subset_Icc_self ht₀, he₀⟩ ⟨_, ⟨s, hs, rfl⟩, hsB⟩
  obtain ⟨d, ⟨hd, hdc⟩, t₂, ht₂, e₂⟩ := mem_iUnion₂.1 hrB
  obtain ⟨d', hd', t, ht, e⟩ := hout r hr
  obtain ⟨rfl, -⟩ := sidePt_interior hT hd' hc.1 ht ht₁ (e.trans e₁.symm)
  exact hdc (sidePt_interior hT hd' hd.1 ht ht₂ (e.trans e₂.symm)).1.symm

/-- An open free side as an interval. -/
private theorem exists_openSideHomeomorph (hP : P.IsSeparated) {a : α × Bool} (ha : FreeSide P a) :
    ∃ e : Ioo (0 : ℝ) 1 ≃ₜ ↥(P.surf.sidePt 1 a '' Ioo 0 1),
      ∀ s, (e s : P.surf.Realisation) = P.surf.sidePt 1 a s := by
  have := hP.unshift.t2Space
  let m : Ioo (0 : ℝ) 1 → ↥(P.surf.sidePt 1 a '' Ioo 0 1) := fun s =>
    ⟨_, mem_image_of_mem _ s.2⟩
  have hm : Continuous m := ((continuous_sidePt a).comp continuous_subtype_val).subtype_mk _
  have hinj : Injective m := fun s s' h => Subtype.ext
    (sidePt_interior hP ha ha.1 s.2 (Ioo_subset_Icc_self s'.2) (congrArg Subtype.val h)).2
  have hclosed : IsClosedMap m := fun C hC => by
    obtain ⟨C₀, hC₀, rfl⟩ := isClosed_induced_iff.1 hC
    have : m '' (Subtype.val ⁻¹' C₀) =
        Subtype.val ⁻¹' (P.surf.sidePt 1 a '' (Icc 0 1 ∩ C₀)) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨s, hs, rfl⟩
        exact ⟨s, ⟨Ioo_subset_Icc_self s.2, hs⟩, rfl⟩
      · rintro ⟨_, s, hs, rfl⟩ ⟨s', ⟨hs', hC'⟩, e⟩
        obtain ⟨-, rfl⟩ := sidePt_interior hP ha ha.1 hs hs' e.symm
        exact ⟨⟨s, hs⟩, hC', rfl⟩
    rw [this]
    exact ((isCompact_Icc.inter_right hC₀).image (continuous_sidePt a)).isClosed.preimage
      continuous_subtype_val
  have hsurj : Surjective m := fun ⟨_, s, hs, e⟩ => ⟨⟨s, hs⟩, Subtype.ext e⟩
  exact ⟨(Equiv.ofBijective m ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hm hclosed,
    fun _ => rfl⟩

/-- A map of free rims that matches the ends carries a free side onto one, monotonely. -/
private theorem exists_sideMap (hP : P.IsSeparated) (hT : T.IsSeparated) [Finite α] [Finite β]
    (b : P.freeRim ≃ₜ T.freeRim)
    (hends : ∀ x : P.freeRim,
      (b x : T.surf.Realisation) ∈ sideEnds T ↔ (x : P.surf.Realisation) ∈ sideEnds P)
    {a : α × Bool} (ha : FreeSide P a) :
    ∃ (c : β × Bool) (turned : Bool) (φ : ℝ → ℝ), FreeSide T c ∧
      (ContinuousOn φ (Icc 0 1) ∧ StrictMonoOn φ (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1) ∧
      ∀ (x : P.freeRim), ∀ s ∈ Icc (0 : ℝ) 1, P.surf.sidePt 1 a s = x →
        (b x : T.surf.Realisation) =
          T.surf.sidePt 1 c (if turned then 1 - φ s else φ s) := by
  classical
  have := hT.unshift.t2Space
  obtain ⟨c, hc, hto⟩ := exists_openSide hP hT b (fun x h => (hends x).1 h) ha
  obtain ⟨a', ha', hback⟩ := exists_openSide hT hP b.symm (fun y h => by
    have := (hends (b.symm y)).2 h
    rwa [b.apply_symm_apply] at this) hc
  have hmid : a' = a := by
    let x : P.freeRim :=
      ⟨_, sidePt_mem_freeRim hP ha (Ioo_subset_Icc_self (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1))⟩
    obtain ⟨t, ht, e⟩ := hto x (1 / 2) (by norm_num) rfl
    obtain ⟨s, hs, e'⟩ := hback (b x) t ht e
    rw [b.symm_apply_apply] at e'
    exact (sidePt_interior hP ha' ha.1 hs (by norm_num) e').1
  subst hmid
  obtain ⟨ea, hea⟩ := exists_openSideHomeomorph hP ha
  obtain ⟨ec, hec⟩ := exists_openSideHomeomorph hT hc
  let pa : Ioo (0 : ℝ) 1 → P.freeRim := fun s =>
    ⟨_, sidePt_mem_freeRim hP ha (Ioo_subset_Icc_self s.2)⟩
  let θ : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1 := fun s => ec.symm ⟨b (pa s), by
    obtain ⟨t, ht, e⟩ := hto (pa s) s s.2 rfl
    exact ⟨t, ht, e⟩⟩
  have hθ : Continuous θ := ec.symm.continuous.comp (Continuous.subtype_mk
    (continuous_subtype_val.comp (b.continuous.comp
      (((continuous_sidePt a').comp continuous_subtype_val).subtype_mk _))) _)
  have hθe : ∀ s, (b (pa s) : T.surf.Realisation) = T.surf.sidePt 1 c (θ s) := fun s => by
    rw [← hec, ec.apply_symm_apply]
  have hinj : Injective θ := fun s s' h => by
    have h1 : (b (pa s) : T.surf.Realisation) = b (pa s') := by rw [hθe, hθe, h]
    have h2 := congrArg Subtype.val (b.injective (Subtype.ext h1))
    exact Subtype.ext (sidePt_interior hP ha ha.1 s.2 (Ioo_subset_Icc_self s'.2) h2).2
  have hsurj : Surjective θ := fun t => by
    let y : T.freeRim := ⟨_, sidePt_mem_freeRim hT hc (Ioo_subset_Icc_self t.2)⟩
    obtain ⟨s, hs, e⟩ := hback y t t.2 rfl
    refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
    have : pa ⟨s, hs⟩ = b.symm y := Subtype.ext e
    have h2 := hθe ⟨s, hs⟩
    rw [this, b.apply_symm_apply] at h2
    exact (sidePt_interior hT hc hc.1 t.2 (Ioo_subset_Icc_self (θ _).2) h2).2.symm
  let g : ℝ → ℝ := fun s => if h : s ∈ Ioo (0 : ℝ) 1 then (θ ⟨s, h⟩ : ℝ) else s
  have hg : ∀ s (h : s ∈ Ioo (0 : ℝ) 1), g s = θ ⟨s, h⟩ := fun s h => dif_pos h
  have hgc : ContinuousOn g (Ioo 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp hθ).congr fun s => (hg s s.2).symm
  have hgi : InjOn g (Ioo 0 1) := fun s hs s' hs' e => by
    rw [hg s hs, hg s' hs'] at e
    exact congrArg Subtype.val (hinj (Subtype.ext e))
  -- increasing, after turning if need be
  obtain ⟨turned, hmono⟩ : ∃ turned : Bool,
      StrictMonoOn (fun s => if turned then 1 - g s else g s) (Ioo 0 1) := by
    rcases hgc.strictMonoOn_of_injOn_Ioo zero_lt_one hgi with h | h
    · exact ⟨false, by simpa using h⟩
    · exact ⟨true, fun s hs s' hs' hss => by simp [h hs hs' hss]⟩
  let φ : ℝ → ℝ := fun s =>
    if s ∈ Ioo (0 : ℝ) 1 then (if turned then 1 - g s else g s) else s
  have hφin : ∀ s ∈ Ioo (0 : ℝ) 1, φ s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    have := (θ ⟨s, hs⟩).2
    simp only [φ, if_pos hs, hg s hs]
    split_ifs
    exacts [⟨by linarith [this.2], by linarith [this.1]⟩, this]
  have hφ0 : φ 0 = 0 := if_neg (by simp)
  have hφ1 : φ 1 = 1 := if_neg (by simp)
  have hout : ∀ s ∈ Icc (0 : ℝ) 1, s = 0 ∨ s = 1 ∨ s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with h | h
    · exact .inl h.symm
    rcases eq_or_lt_of_le hs.2 with h' | h'
    exacts [.inr (.inl h'), .inr (.inr ⟨h, h'⟩)]
  have hφm : StrictMonoOn φ (Icc 0 1) := fun s hs s' hs' hss => by
    rcases hout s hs with rfl | rfl | h
    · rcases hout s' hs' with rfl | rfl | h'
      exacts [(lt_irrefl _ hss).elim, hφ0.trans_lt (zero_lt_one.trans_eq hφ1.symm),
        hφ0.trans_lt (hφin _ h').1]
    · exact absurd hs'.2 (not_le.2 hss)
    · rcases hout s' hs' with rfl | rfl | h'
      · exact absurd hs.1 (not_le.2 hss)
      · exact (hφin _ h).2.trans_eq hφ1.symm
      · simp only [φ, if_pos h, if_pos h']
        exact hmono h h' hss
  have hφs : SurjOn φ (Icc 0 1) (Icc 0 1) := fun t ht => by
    rcases hout t ht with rfl | rfl | h
    · exact ⟨0, left_mem_Icc.2 zero_le_one, hφ0⟩
    · exact ⟨1, right_mem_Icc.2 zero_le_one, hφ1⟩
    obtain ⟨s, hs⟩ := hsurj (if turned then ⟨1 - t, by linarith [h.2], by linarith [h.1]⟩
      else ⟨t, h⟩)
    refine ⟨s, Ioo_subset_Icc_self s.2, ?_⟩
    simp only [φ, if_pos s.2, hg _ s.2, hs]
    cases turned <;> simp
  have hφc : ContinuousOn φ (Icc 0 1) := by
    let m : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun s => ⟨φ s,
      hφ0.symm.trans_le (hφm.monotoneOn (left_mem_Icc.2 zero_le_one) s.2 s.2.1),
      (hφm.monotoneOn s.2 (right_mem_Icc.2 zero_le_one) s.2.2).trans_eq hφ1⟩
    have hm : StrictMono m := fun s s' h => hφm s.2 s'.2 h
    have hsm : Surjective m := fun t => by
      obtain ⟨s, hs, e⟩ := hφs t.2
      exact ⟨⟨s, hs⟩, Subtype.ext e⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (hm.orderIsoOfSurjective m hsm).continuous).congr
      fun s => rfl
  refine ⟨c, turned, φ, hc, ⟨hφc, hφm, hφ0, hφ1⟩, fun x s hs hx => ?_⟩
  let lhs : ℝ → T.surf.Realisation := fun r => b ⟨P.surf.sidePt 1 a' (projIcc 0 1 zero_le_one r),
    sidePt_mem_freeRim hP ha (projIcc 0 1 zero_le_one r).2⟩
  let rhs : ℝ → T.surf.Realisation := fun r =>
    T.surf.sidePt 1 c (if turned then 1 - φ r else φ r)
  have heq : EqOn lhs rhs (Ioo 0 1) := fun r hr => by
    have : (⟨P.surf.sidePt 1 a' (projIcc 0 1 zero_le_one r),
        sidePt_mem_freeRim hP ha (projIcc 0 1 zero_le_one r).2⟩ : P.freeRim) = pa ⟨r, hr⟩ :=
      Subtype.ext (by simp only [pa, projIcc_of_mem _ (Ioo_subset_Icc_self hr)])
    show (b _ : T.surf.Realisation) = _
    rw [this, hθe]
    congr 1
    simp only [φ, if_pos hr, hg r hr]
    cases turned <;> simp
  have hl : Continuous lhs := continuous_subtype_val.comp (b.continuous.comp
    (((continuous_sidePt a').comp (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _))
  have hr : ContinuousOn rhs (Icc 0 1) := by
    refine (continuous_sidePt c).comp_continuousOn ?_
    cases turned <;> simp only [Bool.false_eq_true, if_false, if_true]
    exacts [hφc, continuousOn_const.sub hφc]
  have hall := heq.of_subset_closure hl.continuousOn hr Ioo_subset_Icc_self
    (closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)).ge hs
  refine Eq.trans (congrArg (fun y => (b y : T.surf.Realisation)) (Subtype.ext ?_)) hall
  simp only [projIcc_of_mem _ hs]
  exact hx.symm

/-- Two distinct free sides. -/
private theorem exists_ne_freeSide (hP : P.IsSeparated) :
    ∃ a a', a ≠ a' ∧ FreeSide P a ∧ FreeSide P a' := by
  set n := (P.word ()).length
  have hn := hP.two_le
  by_cases h : ∃ k d, P.IsSide () k d ∧ flipSide d ∈ P.word ()
  · obtain ⟨k, d, hk, hd⟩ := h
    obtain ⟨k', hk'⟩ := exists_isSide hd
    have hlt : ∀ k, (k + 1) % n < n := fun k => Nat.mod_lt _ (by omega)
    refine ⟨(P.word ())[(k + 1) % n]'(hlt k), (P.word ())[(k' + 1) % n]'(hlt k'), fun e => ?_,
      ⟨List.getElem_mem _, hP.separated hk (List.getElem?_eq_getElem _) hd⟩,
      ⟨List.getElem_mem _, hP.separated hk' (List.getElem?_eq_getElem _)
        (by rw [flipSide_flipSide]; exact hk.mem)⟩⟩
    have e' := hP.nodup.getElem_inj_iff.1 e
    have hkk : k = k' := by
      have h1 := hk.lt_length
      have h2 := hk'.lt_length
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt h1) with h | h <;>
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt h2) with h' | h' <;>
        simp [Nat.succ_eq_add_one] at h h' <;> simp [Nat.mod_eq_of_lt, h, h', n] at e' <;> omega
    subst hkk
    have := Option.some.inj (hk.symm.trans hk')
    simp [flipSide, Prod.ext_iff] at this
  · push Not at h
    refine ⟨(P.word ())[0], (P.word ())[1], fun e => ?_,
      ⟨List.getElem_mem _, h 0 _ (List.getElem?_eq_getElem _)⟩,
      ⟨List.getElem_mem _, h 1 _ (List.getElem?_eq_getElem _)⟩⟩
    simpa using hP.nodup.getElem_inj_iff.1 e

/-- A homeomorphism of free rims that takes no start of a glued side to one matches free sides of
two finer polygons of the same surfaces. -/
theorem exists_sideMatch [Finite α] [Finite β] (hP : P.IsSeparated) (hT : T.IsSeparated)
    (b : P.freeRim ≃ₜ T.freeRim)
    (hb : ∀ a c, a ∈ P.word () → flipSide a ∈ P.word () → c ∈ T.word () →
      flipSide c ∈ T.word () → ∀ u : P.freeRim,
        P.rimIncl u = (unshift.{0, 0, 0, 0} P).sidePt 1 a 0 →
        T.rimIncl (b u) ≠ (unshift.{0, 0, 0, 0} T).sidePt 1 c 0) :
    ∃ (α' : Type) (_ : Finite α') (β' : Type) (_ : Finite β') (P' : PolygonScheme Unit α' PUnit.{1})
      (T' : PolygonScheme Unit β' PUnit.{1}) (_ : P'.IsSeparated) (_ : T'.IsSeparated)
      (hp : (unshift.{0, 0, 0, 0} P).Realisation ≃ₜ (unshift.{0, 0, 0, 0} P').Realisation)
      (ht : (unshift.{0, 0, 0, 0} T).Realisation ≃ₜ (unshift.{0, 0, 0, 0} T').Realisation)
      (hpmem : ∀ x, hp x ∈ P'.freeRim ↔ x ∈ P.freeRim)
      (htmem : ∀ y, ht y ∈ T'.freeRim ↔ y ∈ T.freeRim)
      (b' : P'.freeRim ≃ₜ T'.freeRim) (B : Type) (_ : Finite B),
      (∀ x : P.freeRim, b' ⟨hp x, (hpmem x).2 x.2⟩ = ⟨ht (b x), (htmem (b x)).2 (b x).2⟩) ∧
      Nontrivial B ∧ Nonempty (SideMatch P' T' b' B) := by
  classical
  have hfinEnds : ∀ {γ : Type} [Finite γ] (Q : PolygonScheme Unit γ PUnit.{1}),
      (sideEnds Q).Finite := fun {γ} _ Q =>
    ((toFinite {a | FreeSide Q a}).biUnion fun a _ =>
      toFinite ({Q.surf.sidePt 1 a 0, Q.surf.sidePt 1 a 1} : Set _)).subset
        fun x ⟨a, ha, hx⟩ => mem_iUnion₂.2 ⟨a, ha, hx.imp Eq.symm Eq.symm⟩
  have hsub : ∀ {γ : Type} {Q : PolygonScheme Unit γ PUnit.{1}}, Q.IsSeparated →
      sideEnds Q ⊆ Q.freeRim := fun {γ Q} hQ x ⟨a, ha, hx⟩ => by
    rcases hx with rfl | rfl <;> exact sidePt_mem_freeRim hQ ha (by simp)
  -- the corners of the one together with those over the corners of the other
  let K : Set P.freeRim := Subtype.val ⁻¹' sideEnds P ∪ b ⁻¹' (Subtype.val ⁻¹' sideEnds T)
  have hK : K.Finite := ((hfinEnds P).preimage Subtype.val_injective.injOn).union
    (((hfinEnds T).preimage Subtype.val_injective.injOn).preimage b.injective.injOn)
  obtain ⟨α', hα', P₁, p₁, hP₁, hp₁, hp₁e, hp₁g⟩ := exists_refine hP (W := Subtype.val '' K)
    (hK.image _) (image_subset_iff.2 fun x _ => x.2)
    fun x hx => ⟨⟨x, hsub hP hx⟩, .inl hx, rfl⟩
  obtain ⟨β', hβ', T₁, t₁, hT₁, ht₁, ht₁e, ht₁g⟩ := exists_refine hT
    (W := Subtype.val '' (b '' K)) ((hK.image _).image _) (image_subset_iff.2 fun x _ => x.2)
    fun x hx => ⟨⟨x, hsub hT hx⟩, ⟨b.symm ⟨x, hsub hT hx⟩,
      .inr (by simp only [mem_preimage, b.apply_symm_apply]; exact hx), b.apply_symm_apply _⟩, rfl⟩
  let b₁ : P₁.freeRim ≃ₜ T₁.freeRim :=
    (p₁.subtype fun x => (hp₁ x).symm).symm.trans (b.trans (t₁.subtype fun y => (ht₁ y).symm))
  have hb₁ : ∀ x : P.freeRim, b₁ ⟨p₁ x, (hp₁ x).2 x.2⟩ = ⟨t₁ (b x), (ht₁ _).2 (b x).2⟩ :=
    fun x => by
      refine Subtype.ext ?_
      show t₁ (b _) = _
      exact congrArg (fun z => t₁ (b z)) (Subtype.ext (p₁.symm_apply_apply _))
  have hends₁ : ∀ z : P₁.freeRim, (b₁ z : T₁.surf.Realisation) ∈ sideEnds T₁ ↔
      (z : P₁.surf.Realisation) ∈ sideEnds P₁ := fun z => by
    obtain ⟨x, rfl⟩ : ∃ x : P.freeRim, ⟨p₁ x, (hp₁ x).2 x.2⟩ = z :=
      ⟨⟨p₁.symm z, (hp₁ _).1 (by rw [p₁.apply_symm_apply]; exact z.2)⟩,
        Subtype.ext (p₁.apply_symm_apply _)⟩
    rw [hb₁, hp₁e, ht₁e, t₁.injective.mem_set_image, p₁.injective.mem_set_image,
      Subtype.val_injective.mem_set_image, Subtype.val_injective.mem_set_image,
      b.injective.mem_set_image]
  obtain ⟨c₀, -, -, -, -⟩ := exists_ne_freeSide hT₁
  choose c turned φ hspec using fun a =>
    show ∃ (c : β' × Bool) (turned : Bool) (φ : ℝ → ℝ), FreeSide P₁ a → FreeSide T₁ c ∧
        (ContinuousOn φ (Icc 0 1) ∧ StrictMonoOn φ (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1) ∧
        ∀ (x : P₁.freeRim), ∀ s ∈ Icc (0 : ℝ) 1, P₁.surf.sidePt 1 a s = x →
          (b₁ x : T₁.surf.Realisation) = T₁.surf.sidePt 1 c (if turned then 1 - φ s else φ s) by
      by_cases ha : FreeSide P₁ a
      · obtain ⟨c, turned, φ, h⟩ := exists_sideMap hP₁ hT₁ b₁ hends₁ ha
        exact ⟨c, turned, φ, fun _ => h⟩
      · exact ⟨c₀, false, id, fun h => absurd h ha⟩
  have hc := fun a ha => (hspec a ha).1
  have hφ := fun a ha => (hspec a ha).2.1
  have hmap := fun a ha => (hspec a ha).2.2
  let u : α' × Bool → ℝ → ℝ := fun a => if FreeSide P₁ a then φ a else id
  obtain ⟨h₀, hh₀, hh₀rim⟩ := exists_reparametrise hP₁ u (fun a => by
      by_cases ha : FreeSide P₁ a
      · rw [show u a = φ a from if_pos ha]; exact hφ a ha
      · rw [show u a = id from if_neg ha]
        exact ⟨continuous_id.continuousOn, strictMono_id.strictMonoOn _, rfl, rfl⟩)
    fun a _ ha' x => by rw [show u a = id from if_neg fun h => h.2 ha']; rfl
  let b₂ : P₁.freeRim ≃ₜ T₁.freeRim := (h₀.subtype fun x => (hh₀rim x).symm).symm.trans b₁
  have hb₂ : ∀ z : P₁.freeRim, b₂ ⟨h₀ z, (hh₀rim z).2 z.2⟩ = b₁ z := fun z =>
    congrArg b₁ (Subtype.ext (h₀.symm_apply_apply _))
  have hbase : ∀ x : P.freeRim, b₂ ⟨h₀ (p₁ x), (hh₀rim _).2 ((hp₁ x).2 x.2)⟩ =
      ⟨t₁ (b x), (ht₁ _).2 (b x).2⟩ := fun x => (hb₂ ⟨p₁ x, (hp₁ x).2 x.2⟩).trans (hb₁ x)
  -- the side of the second polygon under the one of the first
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hinj : ∀ a a', FreeSide P₁ a → FreeSide P₁ a' → c a = c a' → a = a' :=
    fun a a' ha ha' e => by
      let z : P₁.freeRim := ⟨_, sidePt_mem_freeRim hP₁ ha (Ioo_subset_Icc_self hmid)⟩
      obtain ⟨d, hd, hback⟩ := exists_openSide hT₁ hP₁ b₁.symm (fun y h => by
        have := (hends₁ (b₁.symm y)).2 h
        rwa [b₁.apply_symm_apply] at this) (hc a ha)
      have key : ∀ a'', FreeSide P₁ a'' → c a'' = c a → a'' = d := fun a'' ha'' e' => by
        let w : P₁.freeRim := ⟨_, sidePt_mem_freeRim hP₁ ha'' (Ioo_subset_Icc_self hmid)⟩
        have h1 := hmap a'' ha'' w _ (Ioo_subset_Icc_self hmid) rfl
        have hφm := hφ a'' ha''
        have h0 : (0 : ℝ) < φ a'' (1 / 2) :=
          hφm.2.2.1.symm.trans_lt
            (hφm.2.1 (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hmid) hmid.1)
        have h2 : φ a'' (1 / 2) < 1 :=
          (hφm.2.1 (Ioo_subset_Icc_self hmid) (right_mem_Icc.2 zero_le_one) hmid.2).trans_eq
            hφm.2.2.2
        obtain ⟨s, hs, e''⟩ := hback (b₁ w) _
          (show (if turned a'' then 1 - φ a'' (1 / 2) else φ a'' (1 / 2)) ∈ Ioo (0 : ℝ) 1 by
            split_ifs <;> constructor <;> linarith) (e' ▸ h1.symm)
        rw [b₁.symm_apply_apply] at e''
        exact (sidePt_interior hP₁ ha'' hd.1 hmid (Ioo_subset_Icc_self hs) e''.symm).1
      exact (key a ha rfl).trans (key a' ha' e.symm).symm
  have hsurj : ∀ d, FreeSide T₁ d → ∃ a, FreeSide P₁ a ∧ c a = d := fun d hd => by
    let y : T₁.freeRim := ⟨_, sidePt_mem_freeRim hT₁ hd (Ioo_subset_Icc_self hmid)⟩
    obtain ⟨a, ha, s, hs, e⟩ := (mem_freeRim_iff hP₁).1 (b₁.symm y).2
    have h1 := hmap a ha (b₁.symm y) s hs e
    rw [b₁.apply_symm_apply] at h1
    have hmem : (if turned a then 1 - φ a s else φ a s) ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨-, hm, h0, h1'⟩ := hφ a ha
      have hl := h0 ▸ hm.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
      have hr := h1' ▸ hm.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2
      split_ifs <;> constructor <;> linarith
    exact ⟨a, ha, (sidePt_interior hT₁ hd (hc a ha).1 hmid hmem h1).1.symm⟩
  obtain ⟨a₁, a₂, hne, hfa₁, hfa₂⟩ := exists_ne_freeSide hP₁
  refine ⟨α', hα', β', hβ', P₁, T₁, hP₁, hT₁, p₁.trans h₀, t₁,
    fun x => (hh₀rim _).trans (hp₁ x), ht₁, b₂, {a // FreeSide P₁ a}, inferInstance,
    hbase, ⟨⟨⟨a₁, hfa₁⟩, ⟨a₂, hfa₂⟩, fun e => hne (congrArg Subtype.val e)⟩⟩, ⟨?_⟩⟩
  exact
  { fstSide := fun x => x.1
    sndSide := fun x => c x.1
    turned := fun x => turned x.1
    fst_injective := Subtype.val_injective
    snd_injective := fun x y e => Subtype.ext (hinj x.1 y.1 x.2 y.2 e)
    range_fst := Subtype.range_coe
    range_snd := Subset.antisymm (range_subset_iff.2 fun x => hc x.1 x.2) fun d hd => by
      obtain ⟨a, ha, e⟩ := hsurj d hd
      exact ⟨⟨a, ha⟩, e⟩
    apply_side := fun ⟨a, ha⟩ t ht v hv => by
      obtain ⟨hφc, hφm, h0, h1⟩ := hφ a ha
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one hφc (h0.symm ▸ h1.symm ▸ ht)
      let z : P₁.freeRim := ⟨_, sidePt_mem_freeRim hP₁ ha hs⟩
      have : v = ⟨h₀ z, (hh₀rim z).2 z.2⟩ := Subtype.ext <| hv.trans <| by
        show _ = h₀ (P₁.surf.sidePt 1 a s)
        rw [hh₀ a ha.1 s hs, show u a = φ a from if_pos ha]
      rw [this, hb₂]
      exact hmap a ha z s hs rfl
    apply_end_ne := fun a d ha ha' hd hd' v hv hbv => by
      obtain ⟨a₀, ha₀, ha₀', ea⟩ := hp₁g a ha ha'
      obtain ⟨d₀, hd₀, hd₀', ed⟩ := ht₁g d hd hd'
      have h1 : h₀ (P₁.surf.sidePt 1 a 0) = P₁.surf.sidePt 1 a 0 := by
        rw [hh₀ a ha 0 (by simp), show u a = id from if_neg fun h => h.2 ha']
        rfl
      have hv' : (v : P₁.surf.Realisation) = P₁.surf.sidePt 1 a 0 := hv
      have hx : P.surf.sidePt 1 a₀ 0 ∈ P.freeRim := by
        rw [← hp₁, ← ea, ← hv']
        exact v.2
      refine hb a₀ d₀ ha₀ ha₀' hd₀ hd₀' ⟨_, hx⟩ rfl (t₁.injective ?_)
      have : v = ⟨h₀ (p₁ (P.surf.sidePt 1 a₀ 0)), (hh₀rim _).2 ((hp₁ _).2 hx)⟩ :=
        Subtype.ext (hv'.trans (h1.symm.trans (congrArg h₀ ea)))
      rw [this, hbase ⟨_, hx⟩] at hbv
      exact hbv.trans ed }

end Canon.PolygonScheme
