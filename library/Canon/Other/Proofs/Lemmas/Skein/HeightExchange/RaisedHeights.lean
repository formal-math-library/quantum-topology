import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndReorder

/-!
# Raising some arcs of an embedded diagram

Over the shadow of an embedded diagram the heights are changed so that chosen arcs run one above
the other and above everything else, each with increasing or decreasing height; the other
components keep their heights, scaled into the lower half. The exchanges this needs all move an
end of a raised arc upwards.

## Main declarations

* `Canon.Skein.Tangle.IsEmbeddedDiagram.raisedTangle`
* `Canon.Skein.StatedTangle.rel_raisedTangle`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace Tangle

variable {T : Tangle F} (raised : Fin T.numArcs → Bool)

/-- An end is late if it is higher than the other end of its arc, or as high and the final one. -/
def IsLateEnd (T : Tangle F) (p : T.End) : Prop :=
  (T.endPoint (p.1, !p.2)).height < (T.endPoint p).height ∨
    (T.endPoint (p.1, !p.2)).height = (T.endPoint p).height ∧ p.2 = true

/-- Of the two ends of an arc exactly one is late. -/
lemma isLateEnd_iff_not (T : Tangle F) (i : Fin T.numArcs) :
    T.IsLateEnd (i, true) ↔ ¬T.IsLateEnd (i, false) := by
  rcases lt_trichotomy (T.endPoint (i, false)).height (T.endPoint (i, true)).height with h | h | h
  · simp [IsLateEnd, h, h.ne', h.asymm]
  · simp [IsLateEnd, h]
  · simp [IsLateEnd, h, h.ne', h.asymm]

open scoped Classical in
/-- The heights of the ends when the chosen arcs are raised: an interval of its own in the upper
half for each of them, half the old height for the others. -/
def raisedHeight (p : T.End) : Ioo (0 : ℝ) 1 :=
  if raised p.1 then
    ⟨((T.numArcs : ℝ) + p.1 + if T.IsLateEnd p then 2 / 3 else 1 / 3) / (2 * T.numArcs), by
      have hn : 0 < T.numArcs := (Nat.zero_le _).trans_lt p.1.isLt
      split_ifs <;> positivity, by
      have hn : (p.1 : ℝ) + 1 ≤ T.numArcs := by exact_mod_cast p.1.isLt
      rw [div_lt_one (by linarith [(p.1 : ℕ).cast_nonneg (α := ℝ)])]
      split_ifs <;> linarith⟩
  else ⟨(T.endPoint p).height / 2, by
    have h := T.isTangleBand.arc_height p.1 _ (endTime_mem p.2)
    exact ⟨half_pos h.1, (half_lt_self h.1).trans h.2⟩⟩

lemma raisedHeight_of_false {p : T.End} (h : raised p.1 = false) :
    (T.raisedHeight raised p : ℝ) = (T.endPoint p).height / 2 := by
  simp [raisedHeight, h]

open scoped Classical in
lemma raisedHeight_of_true {p : T.End} (h : raised p.1 = true) :
    (T.raisedHeight raised p : ℝ) =
      ((T.numArcs : ℝ) + p.1 + if T.IsLateEnd p then 2 / 3 else 1 / 3) / (2 * T.numArcs) := by
  simp [raisedHeight, h]

/-- The interval of a raised arc. -/
lemma raisedHeight_mem {p : T.End} (h : raised p.1 = true) :
    (T.raisedHeight raised p : ℝ) ∈
      Ioo (((T.numArcs : ℝ) + p.1) / (2 * T.numArcs))
        (((T.numArcs : ℝ) + (p.1 + 1)) / (2 * T.numArcs)) := by
  have hn : (0 : ℝ) < T.numArcs := Nat.cast_pos.2 ((Nat.zero_le _).trans_lt p.1.isLt)
  rw [raisedHeight_of_true raised h]
  constructor <;> refine div_lt_div_of_pos_right ?_ (by positivity) <;> split_ifs <;> linarith

/-- The ends of the raised arcs are in the upper half, the others in the lower half. -/
lemma raisedHeight_lt_half_iff (p : T.End) :
    (T.raisedHeight raised p : ℝ) < 1 / 2 ↔ raised p.1 = false := by
  have hn : (0 : ℝ) < T.numArcs := Nat.cast_pos.2 ((Nat.zero_le _).trans_lt p.1.isLt)
  rcases Bool.eq_false_or_eq_true (raised p.1) with h | h
  · simp only [h, Bool.true_eq_false, iff_false, not_lt]
    refine le_trans ?_ (raisedHeight_mem raised h).1.le
    rw [div_le_div_iff₀ two_pos (by positivity)]
    nlinarith [(p.1 : ℕ).cast_nonneg (α := ℝ)]
  · simp only [h, iff_true, raisedHeight_of_false raised h]
    have : (T.endPoint p).height < 1 := (T.isTangleBand.arc_height p.1 _ (endTime_mem p.2)).2
    linarith

/-- The intervals of different raised arcs are disjoint. -/
lemma eq_of_mem_raisedInterval {i j : Fin T.numArcs} {x : ℝ}
    (hi : x ∈ Ioo (((T.numArcs : ℝ) + i) / (2 * T.numArcs))
      (((T.numArcs : ℝ) + (i + 1)) / (2 * T.numArcs)))
    (hj : x ∈ Ioo (((T.numArcs : ℝ) + j) / (2 * T.numArcs))
      (((T.numArcs : ℝ) + (j + 1)) / (2 * T.numArcs))) : i = j := by
  have hn : (0 : ℝ) < 2 * T.numArcs :=
    mul_pos two_pos (Nat.cast_pos.2 ((Nat.zero_le _).trans_lt i.isLt))
  have a := (div_lt_div_iff_of_pos_right hn).1 (hi.1.trans hj.2)
  have a' := (div_lt_div_iff_of_pos_right hn).1 (hj.1.trans hi.2)
  simp only [add_lt_add_iff_left, ← Nat.cast_add_one, Nat.cast_lt] at a a'
  exact Fin.ext (by omega)

/-- The two ends of a raised arc get different heights. -/
lemma raisedHeight_ne {i : Fin T.numArcs} (h : raised i = true) :
    T.raisedHeight raised (i, false) ≠ T.raisedHeight raised (i, true) := fun e => by
  have hn : (0 : ℝ) < T.numArcs := Nat.cast_pos.2 ((Nat.zero_le _).trans_lt i.isLt)
  have e' := congrArg Subtype.val e
  rw [raisedHeight_of_true raised (p := (i, false)) h,
    raisedHeight_of_true raised (p := (i, true)) h, div_left_inj' (by positivity)] at e'
  by_cases hl : T.IsLateEnd (i, false) <;> simp [isLateEnd_iff_not, hl] at e' <;> linarith

/-- The raised heights tell the ends over one boundary edge apart. -/
lemma injective_endComponent_raisedHeight :
    Function.Injective fun p => (T.endComponent p, T.raisedHeight raised p) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ e
  have hc := congrArg Prod.fst e
  have hv : T.raisedHeight raised (i, b) = T.raisedHeight raised (j, c) := congrArg Prod.snd e
  rcases Bool.eq_false_or_eq_true (raised i) with hi | hi
  · have hj : raised j = true := by
      by_contra hj
      have := (raisedHeight_lt_half_iff raised (j, c)).2 (eq_false_of_ne_true hj)
      rw [← hv, raisedHeight_lt_half_iff] at this
      simp [hi] at this
    obtain rfl : i = j := eq_of_mem_raisedInterval (raisedHeight_mem raised (p := (i, b)) hi)
      (hv ▸ raisedHeight_mem raised (p := (j, c)) hj)
    cases b <;> cases c <;>
      first | rfl | exact absurd hv (raisedHeight_ne raised hi) |
        exact absurd hv.symm (raisedHeight_ne raised hi)
  · have hj : raised j = false := by
      rw [← raisedHeight_lt_half_iff raised (j, c), ← hv, raisedHeight_lt_half_iff]
      exact hi
    have hh := congrArg Subtype.val hv
    rw [raisedHeight_of_false raised (p := (i, b)) hi,
      raisedHeight_of_false raised (p := (j, c)) hj] at hh
    by_contra hne
    exact T.isTangleBand.heights_ne (i, b) (j, c) hne
      ((sameBoundaryEdge_iff_endComponent_eq (i, b) (j, c)).2 hc)
      ((div_left_inj' two_ne_zero).1 hh)

namespace IsEmbeddedDiagram

variable (hT : T.IsEmbeddedDiagram)

/-- Heights that raise the chosen arcs evenly and halve those of the other components. -/
def raisedHeights :
    (hT.withEndHeights (T.raisedHeight raised)
      (injective_endComponent_raisedHeight raised)).Heights where
  loopHeight i t := (T.loop i t).height / 2
  loopLength i t := (T.loop i t).vector.2
  arcHeight i t := if raised i then T.affineHeight (T.raisedHeight raised) i t
    else (T.arc i t).height / 2
  arcLength _ _ := 1
  contDiff_loopHeight i :=
    (contMDiff_iff_contDiff.1 (contMDiff_height.comp (T.isTangleBand.loops.smooth i))).div_const 2
  contDiff_loopLength i :=
    contMDiff_iff_contDiff.1 (contMDiff_vectorSnd.comp (T.isTangleBand.loops.smooth i))
  contDiffOn_arcHeight i := by
    split_ifs
    · exact (contDiff_affineHeight _ i).contDiffOn
    · exact (contMDiffOn_iff_contDiffOn.1
        (contMDiff_height.comp_contMDiffOn (T.isTangleBand.smooth i))).div_const 2
  contDiffOn_arcLength _ := contDiffOn_const
  periodic_loopHeight i t := by simp only [T.isTangleBand.loops.periodic i t]
  periodic_loopLength i t := by simp only [T.isTangleBand.loops.periodic i t]
  loopHeight_mem i t :=
    have h := T.isTangleBand.loop_height i t
    ⟨half_pos h.1, (half_lt_self h.1).trans h.2⟩
  arcHeight_mem i t ht := by
    split_ifs
    · exact affineHeight_mem _ i ht
    · have h := T.isTangleBand.arc_height i t ht
      exact ⟨half_pos h.1, (half_lt_self h.1).trans h.2⟩
  loopLength_pos i t := by obtain ⟨c, hc, e⟩ := hT.1 i t; simp [e, hc]
  arcLength_pos _ _ _ := one_pos
  mul_pos := (hT.isEmbeddedDiagram_withEndHeights _).mul_pos_of_ends _ fun p q _ hlt => by
    have key : ∀ e : T.End, (if raised e.1 then
        T.affineHeight (T.raisedHeight raised) e.1 (endTime e.2)
        else (T.arc e.1 (endTime e.2)).height / 2) = (T.raisedHeight raised e : ℝ) := fun e => by
      rcases Bool.eq_false_or_eq_true (raised e.1) with h | h
      · simp [h, affineHeight_endTime]
      · simp [h, raisedHeight_of_false raised h, endPoint]
    simp only [height_vertPoint, endPoint, affineHeight_endTime] at hlt
    simp only [endParam, Sum.elim_inr, key]
    exact hlt

/-- The diagram with the chosen arcs raised. -/
def raisedTangle : Tangle F :=
  (hT.raisedHeights raised).tangle
    (hT.isEmbeddedDiagram_withEndHeights (injective_endComponent_raisedHeight raised)).isVertical

lemma proj_loop_raisedTangle (i : Fin T.numLoops) (t : ℝ) :
    ((hT.raisedTangle raised).loop i t).proj = ((T.loop i t).proj.1, (T.loop i t).height / 2) := by
  refine Prod.ext rfl ?_
  show (1 - 1 : ℝ) * _ + 1 * ((T.loop i t).height / 2) = _
  ring

lemma proj_arc_raisedTangle (i : Fin T.numArcs) (t : ℝ) :
    ((hT.raisedTangle raised).arc i t).proj = ((T.arc i t).proj.1,
      if raised i then T.affineHeight (T.raisedHeight raised) i t
      else (T.arc i t).height / 2) := by
  refine Prod.ext rfl ?_
  show (1 - 1 : ℝ) * _ + 1 * (if raised i then _ else _) = _
  ring

/-- Raising keeps a diagram embedded. -/
lemma isEmbeddedDiagram_raisedTangle : (hT.raisedTangle raised).IsEmbeddedDiagram :=
  ⟨(Heights.isVertical_tangle _ _).loop, (Heights.isVertical_tangle _ _).arc, hT.2.2⟩

/-- Along a raised arc the height changes evenly between different heights, so it takes each
height once. -/
lemma injOn_height_raisedTangle {i : Fin T.numArcs} (h : raised i = true) :
    InjOn (fun t => ((hT.raisedTangle raised).arc i t).proj.2) (Icc 0 1) := fun s _ t _ e => by
  simp only [proj_arc_raisedTangle, if_pos h, affineHeight] at e
  have hne := fun e' : (T.raisedHeight raised (i, false) : ℝ) = T.raisedHeight raised (i, true) =>
    raisedHeight_ne raised h (Subtype.ext e')
  have hm : (s - t) * ((T.raisedHeight raised (i, true) : ℝ) - T.raisedHeight raised (i, false))
      = 0 := by linear_combination e
  exact sub_eq_zero.1 ((mul_eq_zero.1 hm).resolve_right fun h' => hne (sub_eq_zero.1 h').symm)

/-- The height interval of a raised arc lies above one half and those of different raised arcs
are in the order of their numbers. -/
lemma height_raisedTangle_mem {i : Fin T.numArcs} (h : raised i = true) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ((hT.raisedTangle raised).arc i t).proj.2 ∈
      Ioo (((T.numArcs : ℝ) + i) / (2 * T.numArcs))
        (((T.numArcs : ℝ) + (i + 1)) / (2 * T.numArcs)) := by
  rw [proj_arc_raisedTangle]
  simp only [if_pos h]
  exact convex_Ioo _ _ (raisedHeight_mem raised (p := (i, false)) h)
    (raisedHeight_mem raised (p := (i, true)) h) (by linarith [ht.2]) ht.1 (by ring)

/-- The raised arcs run in the upper half. -/
lemma half_lt_height_raisedTangle {i : Fin T.numArcs} (h : raised i = true) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 1 / 2 < ((hT.raisedTangle raised).arc i t).proj.2 := by
  have hn : (0 : ℝ) < T.numArcs := Nat.cast_pos.2 ((Nat.zero_le _).trans_lt i.isLt)
  refine lt_of_le_of_lt ?_ (hT.height_raisedTangle_mem raised h ht).1
  rw [div_le_div_iff₀ two_pos (by positivity)]
  nlinarith [(i : ℕ).cast_nonneg (α := ℝ)]

end IsEmbeddedDiagram

end Tangle

namespace StatedTangle

open Tangle

/-- A diagram is related to the one with chosen arcs raised by any transitive relation that
contains isotopy and the exchanges of ends consecutive on an edge that move an end of a chosen arc
upwards. -/
theorem rel_raisedTangle (α : StatedTangle F) (hT : α.toTangle.IsEmbeddedDiagram)
    (raised : Fin α.numArcs → Bool) {r : StatedTangle F → StatedTangle F → Prop}
    (hiso : ∀ {β γ}, β.IsIsotopic γ → r β γ) (htrans : ∀ {β γ δ}, r β γ → r γ δ → r β δ)
    (hex : ∀ u hu, ∀ p q, α.toTangle.endComponent p = α.toTangle.endComponent q → u p < u q →
      (∀ e, α.toTangle.endComponent e = α.toTangle.endComponent p → ¬(u p < u e ∧ u e < u q)) →
      (α.endPoint p).height < (α.endPoint q).height → raised p.1 = true → ∀ hu',
      r ⟨hT.withEndHeights u hu, α.state⟩
        ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩) :
    r α ⟨hT.raisedTangle raised, α.state⟩ := by
  refine htrans (hiso (α.isIsotopic_withEndHeights hT
    (injective_endComponent_height (T := α.toTangle)) fun p q _ => Iff.rfl)) ?_
  refine htrans (α.rel_withEndHeights_of_forall_exchange hT hiso htrans
    (v := α.toTangle.raisedHeight raised) _ (injective_endComponent_raisedHeight raised)
    fun u hu p q hc hlt hgap hv hlt₀ hu' => hex u hu p q hc hlt hgap hlt₀ ?_ hu') ?_
  · -- inverted pairs begin with an end of a raised arc
    by_contra hp
    rcases Bool.eq_false_or_eq_true (raised q.1) with hq | hq
    · have h₁ := (raisedHeight_lt_half_iff raised p).2 (eq_false_of_ne_true hp)
      have h₂ := (raisedHeight_lt_half_iff raised q).not.2 (by simp [hq])
      exact h₂ (lt_trans (show (α.toTangle.raisedHeight raised q : ℝ) < _ from hv) h₁)
    · have hv' : (α.toTangle.raisedHeight raised q : ℝ) < α.toTangle.raisedHeight raised p := hv
      rw [raisedHeight_of_false raised hq,
        raisedHeight_of_false raised (eq_false_of_ne_true hp)] at hv'
      have : (α.endPoint p).height < (α.endPoint q).height := hlt₀
      linarith
  · exact hiso (Heights.isIsotopic
      (⟨hT.withEndHeights _ (injective_endComponent_raisedHeight raised), α.state⟩ : StatedTangle F)
      (hT.raisedHeights raised) _)

end StatedTangle

end Canon.Skein
