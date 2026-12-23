/-
Tests for noncrossing matchings of coloured points.
-/
import Canon.Published.Combinatorics.ColouredMatching
import Canon.Skein.Spider.TemperleyLieb
import Mathlib.Data.Set.Card
import Mathlib.Data.Setoid.Partition
import Mathlib.Tactic

namespace Published.Combinatorics.ColouredMatchingSanity

variable {n : ℕ} {κ : Type*} {c : Fin n → κ} {p : NoncrossingPartition n}

local instance decidableExistsUnique (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∃! i, P i) := by
  unfold ExistsUnique
  infer_instance

instance decidableIsColouredMatching [DecidableEq κ] (c : Fin n → κ) (p : NoncrossingPartition n)
    [DecidableRel p.1] : Decidable (IsColouredMatching c p) := by
  unfold IsColouredMatching
  infer_instance

/-- The noncrossing partition of four points into `0, 3` and `1, 2`. -/
def nested : NoncrossingPartition 4 :=
  ⟨Setoid.ker ![0, 1, 1, 0], by simp only [Setoid.IsNoncrossing, Setoid.ker_def]; decide⟩

instance decidableNested : DecidableRel nested.1 :=
  fun i j => inferInstanceAs (Decidable (![0, 1, 1, 0] i = ![0, 1, 1, 0] j))

/-- The nested pairs match the colours `a, b, b, a`. -/
theorem isColouredMatching_nested :
    IsColouredMatching ![true, false, false, true] nested := by
  decide

/-- The nested pairs match four points of one colour. -/
theorem isColouredMatching_nested_const :
    IsColouredMatching ![true, true, true, true] nested := by
  decide

/-- The nested pairs do not match the colours `a, a, b, b`. -/
theorem not_isColouredMatching_nested :
    ¬ IsColouredMatching ![true, true, false, false] nested := by
  decide

/-- Two points are matched when they lie in one block and have the same colour. -/
theorem isColouredMatching_two_iff (p : NoncrossingPartition 2) (c : Fin 2 → Bool) :
    IsColouredMatching c p ↔ p.1 0 1 ∧ c 0 = c 1 := by
  constructor
  · rintro ⟨hp, hc⟩
    obtain ⟨j, ⟨hj, h⟩, -⟩ := hp 0
    obtain rfl : j = 1 := by omega
    exact ⟨h, hc 0 1 h⟩
  · rintro ⟨h, hc⟩
    have hp : ∀ i j, p.1 i j := Fin.forall_fin_two.2
      ⟨Fin.forall_fin_two.2 ⟨p.1.refl 0, h⟩, Fin.forall_fin_two.2 ⟨p.1.symm h, p.1.refl 1⟩⟩
    refine ⟨Fin.forall_fin_two.2 ⟨⟨1, ⟨by decide, h⟩, fun j hj => ?_⟩,
      ⟨0, ⟨by decide, hp 1 0⟩, fun j hj => ?_⟩⟩, fun i j _ => ?_⟩
    · have := hj.1
      omega
    · have := hj.1
      omega
    · fin_cases i <;> fin_cases j <;> simp [hc]

/-- Three points in one block are not matched. -/
theorem not_isColouredMatching_three (p : NoncrossingPartition 3) (c : Fin 3 → Bool)
    (h : ∀ i j, p.1 i j) : ¬ IsColouredMatching c p := fun hp =>
  absurd ((hp.1 0).unique ⟨(by decide : (1 : Fin 3) ≠ 0), h 0 1⟩
    ⟨(by decide : (2 : Fin 3) ≠ 0), h 0 2⟩) (by decide)

/-- Points of alternating colours `a, b, a, b` cannot be matched without a crossing. -/
theorem not_alternating (p : NoncrossingPartition 4) :
    ¬ IsColouredMatching ![true, false, true, false] p := by
  rintro ⟨hp, hc⟩
  obtain ⟨a, ⟨ha, h0⟩, -⟩ := hp 0
  obtain ⟨b, ⟨hb, h1⟩, -⟩ := hp 1
  have ha' := hc _ _ h0
  have hb' := hc _ _ h1
  fin_cases a <;> simp at ha ha'
  fin_cases b <;> simp at hb hb'
  simpa using hc _ _ (p.2 0 1 2 3 (by decide) (by decide) (by decide) h0 h1)

/-- A coloured matching is a noncrossing partition whose blocks have two elements and which refines
the partition of the points by their colours. -/
theorem isColouredMatching_iff :
    IsColouredMatching c p ↔ (∀ b ∈ p.1.classes, b.ncard = 2) ∧ p.1 ≤ Setoid.ker c := by
  refine and_congr ⟨?_, fun h i => ?_⟩ Iff.rfl
  · rintro h _ ⟨i, rfl⟩
    obtain ⟨j, ⟨hj, hij⟩, hu⟩ := h i
    refine Set.ncard_eq_two.2 ⟨i, j, hj.symm, Set.ext fun k => ?_⟩
    constructor
    · intro hk
      by_cases hki : k = i
      · exact Or.inl hki
      · exact Or.inr (hu k ⟨hki, p.1.symm hk⟩)
    · rintro (rfl | rfl)
      exacts [p.1.refl _, p.1.symm hij]
  · obtain ⟨x, y, hxy, hb⟩ := Set.ncard_eq_two.1 (h _ (p.1.mem_classes i))
    have key (k : Fin n) : p.1 k i ↔ k = x ∨ k = y := Set.ext_iff.1 hb k
    rcases (key i).1 (p.1.refl i) with rfl | rfl
    · exact ⟨y, ⟨hxy.symm, p.1.symm ((key y).2 (.inr rfl))⟩, fun k hk =>
        ((key k).1 (p.1.symm hk.2)).resolve_left hk.1⟩
    · exact ⟨x, ⟨hxy, p.1.symm ((key x).2 (.inl rfl))⟩, fun k hk =>
        ((key k).1 (p.1.symm hk.2)).resolve_right hk.1⟩

/-- Each coloured matching comes from a unique crossingless matching, which keeps the colours. -/
theorem existsUnique_crossinglessMatching (h : IsColouredMatching c p) :
    ∃! m : Spider.CrossinglessMatching n,
      ∀ i, p.1 i (m.partner i) ∧ c (m.partner i) = c i := by
  choose f hf hu using h.1
  have key {i j : Fin n} (hij : p.1 i j) (hne : j ≠ i) : f i = j := (hu i j ⟨hne, hij⟩).symm
  refine ⟨⟨f, fun i => key (p.1.symm (hf i).2) (hf i).1.symm, fun i => (hf i).1, ?_⟩,
    fun i => ⟨(hf i).2, (h.2 _ _ (hf i).2).symm⟩, fun m hm => ?_⟩
  · rintro i j ⟨hij, hji, hlt⟩
    have := key (p.2 i j (f i) (f j) hij hji hlt (hf i).2 (hf j).2) hij.ne'
    exact hji.ne this.symm
  · ext i : 2
    exact (key (hm i).1 (m.ne_self i)).symm

/-- Each crossingless matching that keeps the colours comes from a unique coloured matching. -/
theorem existsUnique_colouredMatching (m : Spider.CrossinglessMatching n)
    (hm : ∀ i, c (m.partner i) = c i) :
    ∃! p : NoncrossingPartition n, IsColouredMatching c p ∧ ∀ i, p.1 i (m.partner i) := by
  let r : Setoid (Fin n) :=
    { r := fun i j => j = i ∨ j = m.partner i
      iseqv :=
        { refl := fun i => .inl rfl
          symm := by
            rintro i j (rfl | rfl)
            exacts [.inl rfl, .inr (m.involutive i).symm]
          trans := by
            rintro i j k (rfl | rfl) (rfl | rfl)
            exacts [.inl rfl, .inr rfl, .inr rfl, .inl (m.involutive i)] } }
  have hr (i j : Fin n) : r i j ↔ j = i ∨ j = m.partner i := Iff.rfl
  refine ⟨⟨r, fun a b x d hab hbx hxd hax hbd => ?_⟩,
    ⟨⟨fun i => ⟨m.partner i, ⟨m.ne_self i, .inr rfl⟩, fun j hj => hj.2.resolve_left hj.1⟩, ?_⟩,
      fun i => .inr rfl⟩, fun p hp => ?_⟩
  · obtain rfl := ((hr _ _).1 hax).resolve_left (hab.trans hbx).ne'
    obtain rfl := ((hr _ _).1 hbd).resolve_left (hbx.trans hxd).ne'
    exact absurd ⟨hab, hbx, hxd⟩ (m.noncrossing a b)
  · rintro i j (rfl | rfl)
    exacts [rfl, (hm i).symm]
  · refine Subtype.ext (Setoid.ext fun i j => ⟨fun hij => ?_, ?_⟩)
    · by_cases h : j = i
      · exact .inl h
      · exact .inr ((hp.1.1 i).unique ⟨h, hij⟩ ⟨m.ne_self i, hp.2 i⟩)
    · rintro (rfl | rfl)
      exacts [p.1.refl _, hp.2 i]

end Published.Combinatorics.ColouredMatchingSanity
