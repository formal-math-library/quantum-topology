/-
The word of a sweep as a diagram numbered by the components.
-/
import Canon.Bridge.Proofs.Hennings.HeightTraced
import Canon.Bridge.Proofs.Hennings.SweepValue
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram

/-!
# The word of a sweep is numbered by the components

The word of the sweep of the events of the height of a link in general position, its strands
coloured by the numbers of their components, is a numbered diagram of the link with the framing
of the plane.

## Main results

* `HandleCalculus.exists_traced_labels`: the crossings of a sweep with the labels of their strands.
* `HandleCalculus.isNumberedDiagram_of_steps`: the word is a numbered diagram.
-/

noncomputable section

open Finset

namespace HandleCalculus

open Canon Canon.SlicedTangle Canon.BeadCalculus.Sweep

variable {n : ℕ} {N : Fin n → ℕ} {C : Type} [DecidableEq C] {P : Picture N C}
  {w : List (Slice (Fin n) (NoCoupon (Fin n)))} {L : List (Ev N)} {B : Finset (Ev N)}
  {D : Finset C} {K : Canon.Link} {mid pt : Ev N → EuclideanSpace ℝ (Fin 3)}

/-- The word of a sweep is traced along a link through the middles of the edges, its crossings
being, in the order of the word, pairs of events of the picture on the curves that label the
crossing, the upper one first. -/
theorem exists_traced_labels (h : Steps P w L B D)
    (hmid : ∀ e, K.IsSimplePoint (mid e))
    (hinj : Function.Injective mid)
    (hlead0 : ∀ e, P.kind (succEv e) = none → K.Leads (mid e) (mid (succEv e)))
    (hlead1 : ∀ e, P.kind (succEv e) ≠ none →
      K.Leads (mid e) (pt (succEv e)) ∧ K.Leads (pt (succEv e)) (mid (succEv e)))
    (hX : ∀ p q c, P.kind p = some (c, P.leftOver c) → P.kind q = some (c, !P.leftOver c) →
      groundPoint (pt p) = groundPoint (pt q) ∧
      (if P.leftOver c then pt q 2 < pt p 2 else pt p 2 < pt q 2) ∧
      K.TurnsLeft (P.up p) (P.up q) (pt p) (pt q)) :
    ∃ ps : List ((Ev N × Ev N) × C),
      Traced K w [] (L.map mid) (ps.map fun x => (pt x.1.1, pt x.1.2)) ∧
        w.filterMap Slice.crossingLabels = ps.map (fun x => (x.1.1.1, x.1.2.1)) ∧
        (ps.map Prod.snd).Nodup ∧
        (∀ x ∈ ps, x.2 ∈ D ∧ P.kind x.1.1 = some (x.2, true)) ∧
        ∀ p ∈ B, P.kind p ≠ none → ∃ x ∈ ps, p = x.1.1 ∨ p = x.1.2 := by
  have simplePQ : ∀ l : List (Ev N), ∀ y ∈ l.map mid, K.IsSimplePoint y := fun l y hy => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
    exact hmid e
  have stay : ∀ l : List (Ev N), TracedStrands K (l.map P.ty) (l.map mid) (l.map mid) := fun l =>
    TracedStrands.refl (by simp)
  have hdir : ∀ e e', P.up e = (!P.up e') → P.lower e = P.lower e' →
      P.kind (P.lower e') = none → K.DirLeads (P.up e') (mid e) (mid e') := by
    intro e e' hu hl hk
    cases hua : P.up e' <;> rw [hua] at hu <;>
      simp [Picture.lower, hu, hua] at hl hk <;>
      simp only [Canon.Link.DirLeads, if_true, if_false, Bool.false_eq_true]
    · rw [hl]; exact hlead0 e' hk
    · rw [← hl] at hk ⊢; exact hlead0 e hk
  induction h with
  | nil => exact ⟨[], .nil _, by simp, by simp, by simp, by simp⟩
  | @cross w A R B D a b a' b' c h hpB hqB hpq hc hka hkb hla hlb hua hub _ _ ih =>
    obtain ⟨ps, hT, hlab, hnd, hfrom, hto⟩ := ih
    obtain ⟨hg, hz, hturn⟩ := hX _ _ c hka hkb
    have strand : ∀ e e', P.lower e' = P.upper e → P.up e' = P.up e →
        P.kind (P.upper e) ≠ none →
        K.DirLeads (P.up e) (mid e) (pt (P.upper e)) ∧
          K.DirLeads (P.up e) (pt (P.upper e)) (mid e') := by
      intro e e' hl hu hk
      cases hue : P.up e
      · have h' := hu.trans hue
        simp only [Picture.lower, Picture.upper, h', hue, if_false, Bool.false_eq_true] at hl hk ⊢
        have := hlead1 e' (hl ▸ hk)
        rw [hl] at this
        exact ⟨this.2, this.1⟩
      · have h' := hu.trans hue
        simp only [Picture.lower, Picture.upper, h', hue, if_true] at hl hk ⊢
        subst hl
        exact hlead1 e hk
    rw [Picture.up_upper hla hua, Picture.up_upper hlb hub] at hturn
    refine ⟨ps ++ [((if P.leftOver c then P.upper a else P.upper b,
      if P.leftOver c then P.upper b else P.upper a), c)], ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      refine hT.append (Traced.cons (X := [_]) (Y := []) ⟨?_, A.map mid, [mid a, mid b],
        R.map mid, A.map mid, [mid b', mid a'], R.map mid, by simp, rfl, stay A, stay R,
        mid a, mid b, mid a', mid b', pt (P.upper a), pt (P.upper b), rfl, rfl,
        by cases P.leftOver c <;> rfl, strand a a' hla hua (by simp [hka]),
        strand b b' hlb hub (by simp [hkb]), hg, hz, hturn⟩ (by simpa using Traced.nil _))
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact simplePQ _ y hy
      · exact simplePQ (A ++ b' :: a' :: R) y (by simpa using hy)
    · cases ho : P.leftOver c <;>
        simp [List.filterMap_append, hlab, Slice.crossingLabels, Picture.ty, Picture.upper_fst]
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hnd, by simp, fun y hy y' hy' e => ?_⟩
      obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hy
      simp only [List.mem_singleton] at hy'
      exact hc (by rw [← hy', ← e]; exact (hfrom z hz').1)
    · intro z hz'
      rcases List.mem_append.1 hz' with hz' | hz'
      · exact ⟨mem_insert_of_mem (hfrom z hz').1, (hfrom z hz').2⟩
      · simp only [List.mem_singleton] at hz'
        subst hz'
        refine ⟨mem_insert_self _ _, ?_⟩
        cases ho : P.leftOver c <;> simp [hka, hkb, ho]
    · intro p hp hk
      simp only [mem_insert] at hp
      rcases hp with rfl | rfl | hp
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
          by cases P.leftOver c <;> simp⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
          by cases P.leftOver c <;> simp⟩
      · obtain ⟨z, hz', h'⟩ := hto p hp hk
        exact ⟨z, by simp [hz'], h'⟩
  | @cup w A R B D a b h hpB hb hu hk _ _ _ ih =>
    obtain ⟨ps, hT, hlab, hnd, hfrom, hto⟩ := ih
    have hab : mid a ≠ mid b := fun e => by
      rw [hinj e] at hu
      cases hq : P.up b <;> simp [hq] at hu
    refine ⟨ps, ?_, ?_, hnd, hfrom, fun p hp hk' => ?_⟩
    · have := hT.append (Traced.cons (x := ⟨A.map P.ty, .cup (P.ty a), R.map P.ty⟩) (X := [])
        (Q := (A ++ a :: b :: R).map mid) ⟨?_, A.map mid, [], R.map mid, A.map mid,
          [mid a, mid b], R.map mid, by simp, by simp, stay A, stay R, mid a, mid b, rfl, rfl,
          rfl, hab, hdir b a hu hb hk⟩ (Traced.nil _))
      · simpa using this
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy <;> exact simplePQ _ y hy
    · simp [List.filterMap_append, hlab, Slice.crossingLabels]
    · rcases mem_insert.1 hp with rfl | hp
      · exact absurd hk hk'
      · exact hto p hp hk'
  | @cap w A R B D a b h hpB hb hu hk _ ih =>
    obtain ⟨ps, hT, hlab, hnd, hfrom, hto⟩ := ih
    have hab : mid a ≠ mid b := fun e => by
      rw [hinj e] at hu
      cases hq : P.up b <;> simp [hq] at hu
    have hlead : K.DirLeads (P.up a) (mid a) (mid b) := by
      cases hua : P.up a <;> rw [hua] at hu <;>
        simp [Picture.upper, hu, hua] at hb hk <;>
        simp only [Canon.Link.DirLeads, if_true, if_false, Bool.false_eq_true]
      · rw [← hb] at hk ⊢; exact hlead0 b hk
      · rw [hb]; exact hlead0 a hk
    refine ⟨ps, ?_, ?_, hnd, hfrom, fun p hp hk' => ?_⟩
    · have := hT.append (Traced.cons (x := ⟨A.map P.ty, .cap (P.ty a), R.map P.ty⟩) (X := [])
        (Q := (A ++ R).map mid) ⟨?_, A.map mid, [mid a, mid b], R.map mid, A.map mid, [],
          R.map mid, by simp, by simp, stay A, stay R, mid a, mid b, rfl, rfl, rfl, hab, hlead⟩
        (Traced.nil _))
      · simpa using this
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy <;> exact simplePQ _ y hy
    · simp [List.filterMap_append, hlab, Slice.crossingLabels]
    · rcases mem_insert.1 hp with rfl | hp
      · exact absurd hk hk'
      · exact hto p hp hk'

section Height

open Canon.Link.HeightEvents

variable {M : Canon.Link} {N : Fin M.numComponents → ℕ} (E : M.HeightEvents N) {m : ℕ}
  {cr : Fin m → ℝ × ℝ}

/-- The word of the sweep of the events of a link in general position, coloured by the numbers
of the components, is a numbered diagram of the link with the framing of the plane. -/
theorem isNumberedDiagram_of_steps (hK : M.IsHeightGeneric) (hinj : Function.Injective cr)
    (hcr : ∀ p, (∃ c, cr c = p) ↔ ∃ e, E.point e = p ∧ M.IsDoublePoint (e.1, E.time e))
    (hN : ∀ i, 0 < N i)
    {w : List (Slice (Fin M.numComponents) (NoCoupon (Fin M.numComponents)))}
    (h : Steps (E.picture cr) w [] Finset.univ Finset.univ) :
    IsNumberedDiagram (F := M.blackboard hK.isGeneric.immersed) ⟨w, h.isPath⟩ := by
  let mid : Ev N → EuclideanSpace ℝ (Fin 3) := fun e => M.curve e.1 (E.middle e)
  let pt : Ev N → EuclideanSpace ℝ (Fin 3) := fun e => M.curve e.1 (E.time e)
  have hfree : ∀ e : Ev N, ∀ u ∈ Set.Ioo (E.time e) (E.next e), ¬ M.IsDoublePoint (e.1, u) :=
    fun e u hu hd => E.not_isEvent e u hu (.inl hd)
  have hfirst : ∀ e : Ev N, ∃ z : ℤ, M.curve e.1 (E.next e) = pt (succEv e) ∧
      E.next e = E.time (succEv e) + z ∧
      M.curve e.1 (E.middle (succEv e) + z) = mid (succEv e) := fun e => by
    obtain ⟨z, hz⟩ := E.next_eq e
    exact ⟨z, by rw [hz, M.curve_add_int]; rfl, hz, by rw [M.curve_add_int]; rfl⟩
  have hbefore : ∀ e : Ev N, ∀ u ∈ Set.Ioo (E.middle e) (E.next e),
      ¬ M.IsDoublePoint (e.1, u) :=
    fun e u hu => hfree e u ⟨(E.middle_mem e).1.trans hu.1, hu.2⟩
  have hafter : ∀ (e : Ev N) (z : ℤ), ∀ u ∈ Set.Ioo (E.time (succEv e) + z)
      (E.middle (succEv e) + z), ¬ M.IsDoublePoint (e.1, u) := fun e z u hu => by
    rw [show u = (u - z) + (z : ℤ) by ring, M.isDoublePoint_iff_of_eq_add_int]
    exact hfree (succEv e) _
      ⟨by linarith [hu.1], by linarith [hu.2, (E.middle_mem (succEv e)).2]⟩
  obtain ⟨ps, hT, hlab, hnd, hfrom, hto⟩ := exists_traced_labels (mid := mid) (pt := pt) h
    (fun e i u hu hd => hfree e _ (E.middle_mem e) (isDoublePoint_congr hu hd))
    (fun e e' he => by
      obtain ⟨hi, z, hz⟩ := M.eq_imp _ _ _ _ he
      exact E.eq_of_congr hi.symm (E.middle_mem e) (E.middle_mem e')
        (z := -z) (by push_cast; linarith))
    (fun e hk => by
      have hnd := (E.kind_eq_none_iff hcr _).1 hk
      obtain ⟨z, h1, h2, h3⟩ := hfirst e
      refine ⟨e.1, E.middle e, E.middle (succEv e) + z, ?_, rfl, h3, fun u hu => ?_⟩
      · linarith [(E.middle_mem e).2, (E.middle_mem (succEv e)).1]
      rcases lt_trichotomy u (E.next e) with h' | h' | h'
      · exact hbefore e u ⟨hu.1, h'⟩
      · rw [h', h2, M.isDoublePoint_iff_of_eq_add_int]
        exact hnd
      · exact hafter e z u ⟨by rw [← h2]; exact h', hu.2⟩)
    (fun e _ => by
      obtain ⟨z, h1, h2, h3⟩ := hfirst e
      refine ⟨⟨e.1, E.middle e, E.next e, (E.middle_mem e).2, rfl, h1, hbefore e⟩,
        e.1, E.next e, E.middle (succEv e) + z, ?_, h1, h3, fun u hu => ?_⟩
      · linarith [(E.middle_mem (succEv e)).1]
      · exact hafter e z u ⟨by rw [← h2]; exact hu.1, hu.2⟩)
    (fun p q c hp hq => by
      obtain ⟨hcp, hop⟩ := E.point_of_kind hp
      obtain ⟨hcq, hoq⟩ := E.point_of_kind hq
      have hne : q ≠ p := fun e => by
        rw [e, hp] at hq
        simp at hq
      have hqp : E.point q = E.point p := hcq.symm.trans hcp
      obtain ⟨hov, hov'⟩ := E.over_eq hK hne hqp
      refine ⟨hqp.symm, ?_, ?_⟩
      · cases hl : (E.picture cr).leftOver c
        · rw [hl] at hoq
          exact ((E.over_eq hK hne.symm hqp.symm).1).1 hoq.symm
        · rw [hl] at hop
          exact hov.1 hop.symm
      · rcases lt_or_gt_of_ne (E.slope_ne hK hne hqp) with hlt | hlt
        · exact E.turnsLeft_of_slope_lt hK hne hqp hlt
        · have := E.leftOver_eq hK hcq.symm.symm hne.symm hqp.symm hlt
          rw [← hoq] at this
          exact absurd this (by cases (E.picture cr).leftOver c <;> simp))
  set X := ps.map fun x => (pt x.1.1, pt x.1.2)
  have hground : (X.map fun x => groundPoint x.1) = (ps.map Prod.snd).map cr := by
    simp only [X, List.map_map]
    exact List.map_congr_left fun x hx => (E.point_of_kind (hfrom x hx).2).1.symm
  obtain ⟨hgen, strand, hV, hpts⟩ := Traced.exists_isProjectionVia
    (⟨w, h.isPath⟩ : SlicedTangle (Fin M.numComponents) (NoCoupon (Fin M.numComponents)) [] [])
    hT hK.isGeneric.immersed (by rw [hground]; exact hnd.map hinj)
    (fun i u hd => by
      obtain ⟨e, rfl, z, rfl⟩ := E.exists_time i u (.inl hd)
      rw [M.isDoublePoint_iff_of_eq_add_int] at hd
      obtain ⟨x, hx, hx'⟩ := hto e (mem_univ _) fun hk => (E.kind_eq_none_iff hcr e).1 hk hd
      refine ⟨_, List.mem_map_of_mem hx, ?_⟩
      rcases hx' with rfl | rfl
      · exact .inl (M.curve_add_int _ _ _)
      · exact .inr (M.curve_add_int _ _ _))
    (.inr (h.numComponents_eq hN))
  refine ⟨M, hgen, strand, Equiv.refl _, hV, SpatialFramedLink.isIsotopicVia_refl _, fun c => ?_,
    fun i => ?_⟩
  · have hlen := length_crossingLabels
      (⟨w, h.isPath⟩ : SlicedTangle (Fin M.numComponents) (NoCoupon (Fin M.numComponents)) [] [])
    simp only [SlicedTangle.crossingLabels, hlab, List.length_map] at hlen
    have hc : c.1 < ps.length := lt_of_lt_of_eq c.2 hlen.symm
    have hval : ∀ b, (strand (c, b)).1 = if b then (ps[c.1]).1.1.1 else (ps[c.1]).1.2.1 := by
      intro b
      have hp := hpts c b
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc] at hp
      cases b <;> exact (M.eq_imp _ _ _ _ hp).1
    show (w.filterMap Slice.crossingLabels)[c.1]? =
      some ((strand (c, true)).1, (strand (c, false)).1)
    rw [hlab, List.getElem?_map, List.getElem?_eq_getElem hc, hval true, hval false]
    rfl
  · obtain ⟨x, hx, a, ha, ha'⟩ := h.exists_colour (p := ⟨i, ⟨0, hN i⟩⟩) (mem_univ _)
    exact ⟨x, hx, a, ha, ha'⟩

end Height

end HandleCalculus

end
