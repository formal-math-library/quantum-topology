/-
Tests for the stacking of two graphs.
-/
import Canon.Published.Skein.StackGraph
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the stacking of two graphs

The stacking has two vertices less than the two graphs together, one edge less, and all the loops.
It has an edge from the beginning of the last edge of the first graph to the end of the first edge
of the second.  The graph with a single edge is a unit on both sides.
-/

namespace Published.Skein.StackGraphSanity

open _root_.Skein _root_.Skein.SikoraGraph

variable {D D' : SikoraGraph} {t : D.V} {s : D'.V} (ht : D.IsSink 1 t) (hs : D'.IsSource 1 s)

/-- A finite type has one element more than the part of it without a given element. -/
theorem card_ne_add_one {α : Type*} [Finite α] (a : α) :
    Nat.card {b // b ≠ a} + 1 = Nat.card α := by
  classical
  rw [← Nat.card_congr (Equiv.optionSubtypeNe a), Finite.card_option]

/-- Two vertices are removed. -/
theorem card_V_stackGraph :
    Nat.card (stackGraph ht hs).V + 2 = Nat.card D.V + Nat.card D'.V := by
  have h : Nat.card (stackGraph ht hs).V = Nat.card {w // w ≠ t} + Nat.card {w // w ≠ s} :=
    Nat.card_sum
  rw [h, ← card_ne_add_one t, ← card_ne_add_one s]
  ring

/-- Two edges are joined to one. -/
theorem card_E_stackGraph :
    Nat.card (stackGraph ht hs).E + 1 = Nat.card D.E + Nat.card D'.E := by
  have h : Nat.card (stackGraph ht hs).E =
      Nat.card {e // e ≠ lastEdge ht} + Nat.card {e // e ≠ firstEdge hs} + 1 := by
    rw [← Nat.card_sum, ← Finite.card_option]
    exact Nat.card_congr (Equiv.optionCongr (Equiv.sumCongr
      (Equiv.subtypeEquivRight fun e ↦ not_congr (tgt_eq_iff ht e))
      (Equiv.subtypeEquivRight fun e ↦ not_congr (src_eq_iff hs e))))
  rw [h, ← card_ne_add_one (lastEdge ht), ← card_ne_add_one (firstEdge hs)]
  ring

/-- The loops are kept. -/
theorem card_L_stackGraph : Nat.card (stackGraph ht hs).L = Nat.card D.L + Nat.card D'.L :=
  Nat.card_sum

/-- An edge runs from the beginning of the last edge of `D` to the end of the first edge of
`D'`. -/
theorem exists_joined_edge : ∃ e : (stackGraph ht hs).E,
    (∃ h, (stackGraph ht hs).src e = .inl ⟨D.src (lastEdge ht), h⟩) ∧
      ∃ h, (stackGraph ht hs).tgt e = .inr ⟨D'.tgt (firstEdge hs), h⟩ :=
  ⟨none, ⟨ht.2 _, rfl⟩, hs.2 _, rfl⟩

/-- At a `1`-valent source the end of the edge has the number `1`. -/
theorem incidenceIndex_firstEdge : D'.incidenceIndex (firstEdge hs, false) = 1 := by
  have h := D'.incidenceIndex_bijOn s
  have hS : {h : D'.E × Bool | (bif h.2 then D'.tgt h.1 else D'.src h.1) = s} =
      {(firstEdge hs, false)} := by
    ext ⟨e, _ | _⟩
    · simpa using src_eq_iff hs e
    · simpa using hs.2 e
  rw [hS, Set.ncard_singleton, Set.Icc_self] at h
  exact h.mapsTo rfl

/-- At a `1`-valent sink the end of the edge has the number `1`. -/
theorem incidenceIndex_lastEdge : D.incidenceIndex (lastEdge ht, true) = 1 := by
  have h := D.incidenceIndex_bijOn t
  have hS : {h : D.E × Bool | (bif h.2 then D.tgt h.1 else D.src h.1) = t} =
      {(lastEdge ht, true)} := by
    ext ⟨e, _ | _⟩
    · simpa using ht.2 e
    · simpa using tgt_eq_iff ht e
  rw [hS, Set.ncard_singleton, Set.Icc_self] at h
  exact h.mapsTo rfl

/-- The graph with a single edge is a left unit for the stacking. -/
theorem nonempty_iso_interval_stackGraph {t : interval.V} (ht : interval.IsSink 1 t) :
    Nonempty (Iso (stackGraph ht hs) D') := by
  have h1 (e : interval.E) : interval.tgt e = t := by
    rw [tgt_eq_iff ht]
    exact Subsingleton.elim (α := Unit) _ _
  have h2 (v : {v // v ≠ t}) : v.1 = false := by
    obtain ⟨v, hv⟩ := v
    cases v
    · rfl
    · exact absurd (h1 ()) hv
  have hV : Function.Bijective (Sum.elim (fun _ ↦ s) Subtype.val : StackVertex t s → D'.V) := by
    refine ⟨?_, fun v ↦ ?_⟩
    · rintro (v | v) (w | w) h
      · exact congrArg Sum.inl (Subtype.ext ((h2 v).trans (h2 w).symm))
      · exact absurd h.symm w.2
      · exact absurd h v.2
      · exact congrArg Sum.inr (Subtype.ext h)
    · by_cases hv : v = s
      · exact ⟨.inl ⟨false, fun h ↦ Bool.false_ne_true (h.trans (h1 ()).symm)⟩, hv.symm⟩
      · exact ⟨.inr ⟨v, hv⟩, rfl⟩
  have hE : Function.Bijective (upperEdge hs (t := t)) := by
    refine ⟨?_, fun e ↦ ?_⟩
    · rintro (_ | e | e) (_ | e' | e') h
      · rfl
      · exact absurd (h1 _) e'.2
      · exact absurd ((src_eq_iff hs _).2 h.symm) e'.2
      · exact absurd (h1 _) e.2
      · exact absurd (h1 _) e.2
      · exact absurd (h1 _) e.2
      · exact absurd ((src_eq_iff hs _).2 h) e.2
      · exact absurd (h1 _) e'.2
      · exact congrArg (some ∘ Sum.inr) (Subtype.ext h)
    · by_cases he : D'.src e = s
      · exact ⟨none, ((src_eq_iff hs e).1 he).symm⟩
      · exact ⟨some (.inr ⟨e, he⟩), rfl⟩
  refine ⟨⟨.ofBijective _ hV, .ofBijective _ hE, Equiv.emptySum Empty D'.L, ?_, ?_, ?_⟩⟩
  · rintro (_ | e | e)
    · exact (src_eq_iff hs _).2 rfl
    · exact absurd (h1 _) e.2
    · rfl
  · rintro (_ | e | e)
    · rfl
    · exact absurd (h1 _) e.2
    · rfl
  · rintro ⟨_ | e | e, b⟩
    · cases b
      · exact incidenceIndex_firstEdge hs
      · rfl
    · exact absurd (h1 _) e.2
    · rfl

/-- The graph with a single edge is a right unit for the stacking. -/
theorem nonempty_iso_stackGraph_interval {s : interval.V} (hs : interval.IsSource 1 s) :
    Nonempty (Iso (stackGraph ht hs) D) := by
  have h1 (e : interval.E) : interval.src e = s := by
    rw [src_eq_iff hs]
    exact Subsingleton.elim (α := Unit) _ _
  have h2 (v : {v // v ≠ s}) : v.1 = true := by
    obtain ⟨v, hv⟩ := v
    cases v
    · exact absurd (h1 ()) hv
    · rfl
  have hV : Function.Bijective (Sum.elim Subtype.val (fun _ ↦ t) : StackVertex t s → D.V) := by
    refine ⟨?_, fun v ↦ ?_⟩
    · rintro (v | v) (w | w) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd h v.2
      · exact absurd h.symm w.2
      · exact congrArg Sum.inr (Subtype.ext ((h2 v).trans (h2 w).symm))
    · by_cases hv : v = t
      · exact ⟨.inr ⟨true, fun h ↦ Bool.false_ne_true ((h1 ()).trans h.symm)⟩, hv.symm⟩
      · exact ⟨.inl ⟨v, hv⟩, rfl⟩
  have hE : Function.Bijective (lowerEdge ht (s := s)) := by
    refine ⟨?_, fun e ↦ ?_⟩
    · rintro (_ | e | e) (_ | e' | e') h
      · rfl
      · exact absurd ((tgt_eq_iff ht _).2 h.symm) e'.2
      · exact absurd (h1 _) e'.2
      · exact absurd ((tgt_eq_iff ht _).2 h) e.2
      · exact congrArg (some ∘ Sum.inl) (Subtype.ext h)
      · exact absurd (h1 _) e'.2
      · exact absurd (h1 _) e.2
      · exact absurd (h1 _) e.2
      · exact absurd (h1 _) e.2
    · by_cases he : D.tgt e = t
      · exact ⟨none, ((tgt_eq_iff ht e).1 he).symm⟩
      · exact ⟨some (.inl ⟨e, he⟩), rfl⟩
  refine ⟨⟨.ofBijective _ hV, .ofBijective _ hE, Equiv.sumEmpty D.L Empty, ?_, ?_, ?_⟩⟩
  · rintro (_ | e | e)
    · rfl
    · rfl
    · exact absurd (h1 _) e.2
  · rintro (_ | e | e)
    · exact (tgt_eq_iff ht _).2 rfl
    · rfl
    · exact absurd (h1 _) e.2
  · rintro ⟨_ | e | e, b⟩
    · cases b
      · rfl
      · exact incidenceIndex_lastEdge ht
    · rfl
    · exact absurd (h1 _) e.2

end Published.Skein.StackGraphSanity
