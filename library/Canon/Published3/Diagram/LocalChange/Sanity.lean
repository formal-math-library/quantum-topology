/-
Tests for local changes of marked diagrams.
-/
import Canon.Lemmas.Diagram.MarkedWitness
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Published3.Diagram.LocalChange

/-!
# Tests for local changes of marked diagrams

* The three Reidemeister moves of marked diagrams are local changes.
* Examples in the plane: adding a kink to the round circle, and changing the crossing of the
  figure-eight curve, inside a disc that contains the kink or the crossing.
* What fails: changing the crossing of the figure-eight curve inside a disc that misses the
  crossing, and moving the round circle out of the disc.
* For a fixed disc the relation is an equivalence relation; the disc is a closed disc; outside it
  the two diagrams consist of the same points; and a change inside a disc that neither diagram
  meets changes nothing.
-/

namespace Published3.MarkedDiagram

open scoped Manifold ContDiff
open Diagram Diagram.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {D D' D'' : MarkedDiagram J F n}

/-! ### First properties -/

/-- Every diagram is identical with itself except in any disc. -/
theorem isLocalChange_refl (he : IsDiscChart J e) (D : MarkedDiagram J F n) :
    IsLocalChange D D e :=
  ⟨he, fun _ _ _ => ⟨rfl, Iff.rfl⟩⟩

/-- A local change can be undone inside the same disc. -/
theorem isLocalChange_symm (h : IsLocalChange D D' e) : IsLocalChange D' D e :=
  ⟨h.1, fun i t ht => ⟨(h.2 i t ht.symm).1.symm, (h.2 i t ht.symm).2.symm⟩⟩

/-- Two changes inside one disc make up one change inside this disc. -/
theorem isLocalChange_trans (h : IsLocalChange D D' e) (h' : IsLocalChange D' D'' e) :
    IsLocalChange D D'' e := by
  refine ⟨h.1, fun i t ht => ?_⟩
  have h1 : D' i t ∉ disc e := by
    rcases ht with ht | ht
    · rw [(h.2 i t (.inl ht)).1]
      exact ht
    · rw [← (h'.2 i t (.inr ht)).1]
      exact ht
  exact ⟨(h'.2 i t (.inl h1)).1.trans (h.2 i t (.inr h1)).1,
    (h'.2 i t (.inl h1)).2.trans (h.2 i t (.inr h1)).2⟩

/-- Outside the disc the two diagrams consist of the same points of the surface. -/
theorem range_diff_disc_eq (h : IsLocalChange D D' e) :
    (⋃ i, Set.range (D i)) \ disc e = (⋃ i, Set.range (D' i)) \ disc e := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨⟨i, t, rfl⟩, hx⟩
    exact ⟨⟨i, t, (h.2 i t (.inl hx)).1⟩, hx⟩
  · rintro ⟨⟨i, t, rfl⟩, hx⟩
    exact ⟨⟨i, t, (h.2 i t (.inr hx)).1.symm⟩, hx⟩

/-- A change inside a disc that the diagram does not meet is no change. -/
theorem eq_of_forall_notMem_disc (h : IsLocalChange D D' e) (hD : ∀ i t, D i t ∉ disc e) :
    D' = D :=
  Diagram.MarkedDiagram.ext (fun i t => (h.2 i t (.inl (hD i t))).1)
    fun i t => (h.2 i t (.inl (hD i t))).2

/-- The region in which the diagrams may differ is a closed disc: it is homeomorphic to the closed
unit disc of the plane. -/
theorem nonempty_homeomorph_disc (h : IsLocalChange D D' e) :
    Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ disc e) :=
  ⟨e.symm.homeomorphOfImageSubsetSource h.1.2.2 rfl⟩

/-! ### The Reidemeister moves -/

/-- A first Reidemeister move is a local change: the diagrams are identical except in a disc. -/
theorem exists_isLocalChange_of_isMove1 (h : D.IsMove1 D') : ∃ e, IsLocalChange D D' e := by
  have key : ∀ {D D' : MarkedDiagram J F n} {e i a b s t}, D.AddsKink D' e i a b s t →
      IsLocalChange D D' e := by
    rintro D D' e i a b s t ⟨he, hout, hD, hD', -⟩
    refine ⟨he, fun j u hu => hout j u fun harc => ?_⟩
    exact hu.elim (· ((hD j u).2 harc.onArc)) (· ((hD' j u).2 harc.onArc))
  rcases h with ⟨e, _, _, _, _, _, h⟩ | ⟨e, _, _, _, _, _, h⟩
  · exact ⟨e, key h⟩
  · exact ⟨e, isLocalChange_symm (key h)⟩

/-- A second Reidemeister move is a local change. -/
theorem exists_isLocalChange_of_isMove2 (h : D.IsMove2 D') : ∃ e, IsLocalChange D D' e := by
  have key : ∀ {D D' : MarkedDiagram J F n} {e i j a b a' b' p q},
      D.AddsBigon D' e i j a b a' b' p q → IsLocalChange D D' e := by
    rintro D D' e i j a b a' b' p q ⟨he, hout, hD, hD', -⟩
    refine ⟨he, fun k u hu => hout k u (fun harc => ?_) fun harc => ?_⟩
    · exact hu.elim (· ((hD k u).2 (.inl harc.onArc))) (· ((hD' k u).2 (.inl harc.onArc)))
    · exact hu.elim (· ((hD k u).2 (.inr harc.onArc))) (· ((hD' k u).2 (.inr harc.onArc)))
  rcases h with ⟨e, _, _, _, _, _, _, _, _, h⟩ | ⟨e, _, _, _, _, _, _, _, _, h⟩
  · exact ⟨e, key h⟩
  · exact ⟨e, isLocalChange_symm (key h)⟩

/-- A third Reidemeister move is a local change. -/
theorem exists_isLocalChange_of_isMove3 (h : D.IsMove3 D') : ∃ e, IsLocalChange D D' e := by
  obtain ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', he, hout, hD, hD', -⟩ := h
  refine ⟨e, he, fun l u hu => hout l u (fun harc => ?_) (fun harc => ?_) fun harc => ?_⟩
  · exact hu.elim (· ((hD.1 l u).2 (.inl harc.onArc))) (· ((hD'.1 l u).2 (.inl harc.onArc)))
  · exact hu.elim (· ((hD.1 l u).2 (.inr (.inl harc.onArc))))
      (· ((hD'.1 l u).2 (.inr (.inl harc.onArc))))
  · exact hu.elim (· ((hD.1 l u).2 (.inr (.inr harc.onArc))))
      (· ((hD'.1 l u).2 (.inr (.inr harc.onArc))))

/-! ### Examples in the plane -/

/-- The round disc with centre `c` and radius `r` is the disc of the chart `discChart c r`. -/
private theorem disc_discChart (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    disc (discChart c r hr.ne') = Metric.closedBall c r :=
  discChart_symm_image c hr

/-- Adding a kink at the top of the round circle, with any of its four corners marked, is a local
change in the closed disc with centre `(99 / 100, 0)` and radius `197 / 100`. -/
theorem isLocalChange_markedRound_markedKink (m₁ m₂ : Bool) :
    IsLocalChange markedRound (markedKink m₁ m₂)
      (discChart Witness.kinkCentre (197 / 100) (by norm_num)) := by
  refine ⟨discChart_smooth _ _ _, fun j u hu => markedKink_off_arc m₁ m₂ j u fun harc => ?_⟩
  rw [disc_discChart _ (by norm_num)] at hu
  have hon := PlaneDiagram.InArc.onArc harc
  exact hu.elim (· ((markedRound_mem_closedBall_iff j u).2 hon))
    (· ((markedKink_mem_closedBall_iff m₁ m₂ j u).2 hon))

/-- Changing the crossing of the figure-eight curve, from any marked corner to any other, is a
local change in the closed disc with centre the crossing and radius `1 / 2`. -/
theorem isLocalChange_markedEight (a b a' b' : Bool) :
    IsLocalChange (markedEight a b) (markedEight a' b') (discChart 0 (1 / 2) (by norm_num)) := by
  refine ⟨discChart_smooth _ _ _, fun j u hu => ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [disc_discChart _ (by norm_num)] at hu
  have hu0 : markedEight a b 0 u ≠ 0 := fun h0 => by
    rcases hu with hu | hu
    · exact hu (by rw [h0]; simp)
    · exact hu (by rw [markedEight_apply, ← markedEight_apply a b, h0]; simp)
  have hA : ∀ a b : Bool, ¬ (markedEight a b).IsAhead 0 u := fun a b h => hu0 (by
    have hs : Real.sin u = 0 := h.1
    rw [markedEight_apply, Real.sin_two_mul, hs]
    ext i
    fin_cases i <;> simp)
  exact ⟨rfl, iff_of_false (hA _ _) (hA _ _)⟩

/-- The crossing of the figure-eight curve cannot be changed inside a disc that misses it: for
two different marked corners the diagrams are not identical except in the closed disc with centre
`(2, 0)` and radius `1`. -/
theorem not_isLocalChange_markedEight {a b a' b' : Bool} (h : (a, b) ≠ (a', b')) :
    ¬ IsLocalChange (markedEight a b) (markedEight a' b')
      (discChart !₂[2, 0] 1 one_ne_zero) := by
  rintro ⟨-, H⟩
  have hmem : ∀ t, Real.sin t = 0 →
      markedEight a b 0 t ∉ disc (discChart !₂[2, 0] 1 one_ne_zero) := by
    intro t ht
    rw [disc_discChart _ one_pos, markedEight_apply, Real.sin_two_mul, ht, mem_closedBall_iff_norm,
      EuclideanSpace.norm_eq, not_le]
    refine (Real.lt_sqrt zero_le_one).2 ?_
    norm_num [Fin.sum_univ_two]
  have h0 := (H 0 0 (.inl (hmem 0 Real.sin_zero))).2
  have hpi := (H 0 Real.pi (.inl (hmem Real.pi Real.sin_pi))).2
  rw [markedEight_isAhead_zero, markedEight_isAhead_zero] at h0
  rw [markedEight_isAhead_pi, markedEight_isAhead_pi] at hpi
  exact h (Prod.ext (Bool.eq_iff_iff.2 h0.symm) (Bool.eq_iff_iff.2 hpi.symm))

/-- Moving the round circle, which lies inside the closed disc with centre the origin and radius
`2`, out of this disc is no local change in it. -/
theorem not_isLocalChange_translate :
    ¬ IsLocalChange markedRound (markedRound.translate !₂[4, 0])
      (discChart 0 2 two_ne_zero) := by
  rintro ⟨-, H⟩
  have hmem : markedRound.translate !₂[4, 0] 0 0 ∉ disc (discChart 0 2 two_ne_zero) := by
    rw [disc_discChart _ two_pos, translate_apply, markedRound_apply, mem_closedBall_zero_iff,
      EuclideanSpace.norm_eq, not_le]
    refine (Real.lt_sqrt zero_le_two).2 ?_
    norm_num [Fin.sum_univ_two]
  have h0 := congrFun (congrArg WithLp.ofLp (H 0 0 (.inr hmem)).1) 0
  simp [translate_apply] at h0

end Published3.MarkedDiagram
