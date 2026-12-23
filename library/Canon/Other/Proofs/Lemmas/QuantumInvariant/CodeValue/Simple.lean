import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Basic
import Mathlib.Data.List.Nodup

/-!
# The moves keep codes simple

Slides and new circles without crossings give simple codes from simple codes.

## Main results

* `Canon.CrossingCode.IsSlide.isSimple`;
* `Canon.CrossingCode.IsSimple.addEmptyLower`.
-/

namespace Canon.CrossingCode

open List

variable {g g' n n₁ : ℕ} {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁}

/-- A circle without crossings keeps the code simple. -/
theorem IsSimple.addEmptyLower (h : c.IsSimple) : c.addEmptyLower.IsSimple := by
  refine ⟨h.nodup_upper, fun j => ?_, h.existsUnique_upper, fun p => ?_⟩
  · cases j using Fin.cases with
    | zero => simp [CrossingCode.addEmptyLower]
    | succ j => simpa [CrossingCode.addEmptyLower] using h.nodup_lower j
  · obtain ⟨j, hj, hu⟩ := h.existsUnique_lower p
    refine ⟨j.succ, by simpa [CrossingCode.addEmptyLower] using hj, fun i hi => ?_⟩
    cases i using Fin.cases with
    | zero => simp [CrossingCode.addEmptyLower] at hi
    | succ i => rw [hu i (by simpa [CrossingCode.addEmptyLower] using hi)]

/-- A slide keeps the code simple. -/
theorem IsSlide.isSimple (h : c.IsSlide c₁) (hc : c.IsSimple) : c₁.IsSimple := by
  classical
  obtain ⟨r, j, left, rev, old, mate, u, v, hrj, hbij, hr, hu, hlr, hl, -, -⟩ := h
  have hold : ∀ p q, old p = old q → p = q := fun p q e =>
    Sum.inl_injective (hbij.1 (a₁ := .inl p) (a₂ := .inl q) e)
  have hmate : ∀ p q, p ∈ c.lower j → q ∈ c.lower j → mate p = mate q → p = q :=
    fun p q hp hq e =>
      congrArg Subtype.val
        (Sum.inr_injective (hbij.1 (a₁ := .inr ⟨p, hp⟩) (a₂ := .inr ⟨q, hq⟩) e))
  have hne : ∀ p q, q ∈ c.lower j → old p ≠ mate q := fun p q hq e =>
    Sum.inl_ne_inr (hbij.1 (a₁ := .inl p) (a₂ := .inr ⟨q, hq⟩) e)
  have hcases : ∀ x, (∃ p, old p = x) ∨ ∃ p ∈ c.lower j, mate p = x := fun x => by
    obtain ⟨p | ⟨p, hp⟩, rfl⟩ := hbij.2 x
    exacts [.inl ⟨p, rfl⟩, .inr ⟨p, hp, rfl⟩]
  have hmem : ∀ {p x}, x ∈ withCopy old mate c.isPositive (c.lower j) left p ↔
      x = old p ∨ (p ∈ c.lower j ∧ x = mate p) := fun {p x} => by
    by_cases hp : p ∈ c.lower j <;> simp only [withCopy, hp, if_true, if_false, true_and,
      false_and, or_false]
    · cases left == c.isPositive p <;> simp [or_comm]
    · simp
  have hrev : ∀ {p}, p ∈ (bif rev then (c.lower j).reverse else c.lower j) ↔ p ∈ c.lower j :=
    fun {p} => by cases rev <;> simp
  refine ⟨fun i => ?_, fun i => ?_, fun x => ?_, fun x => ?_⟩
  · rw [hu, nodup_flatMap]
    refine ⟨fun p _ => ?_, (hc.nodup_upper i).imp fun {p q} hpq x hx hy => ?_⟩
    · by_cases hp : p ∈ c.lower j
      · cases hb : left == c.isPositive p <;>
          simp [withCopy, hp, hb, hne p p hp, (hne p p hp).symm]
      · simp [withCopy, hp]
    · rcases hmem.1 hx with rfl | ⟨hp, rfl⟩ <;> rcases hmem.1 hy with h | ⟨hq, h⟩
      exacts [hpq (hold _ _ h), hne _ _ hq h, hne _ _ hp h.symm, hpq (hmate _ _ hp hq h)]
  · rcases eq_or_ne i r with rfl | hi
    · rw [hlr]
      have huv := hc.nodup_lower i
      rw [hr, nodup_append] at huv
      simp only [nodup_append, List.mem_append, List.mem_map]
      refine ⟨huv.1.map hold, ⟨?_, huv.2.1.map hold, ?_⟩, ?_⟩
      · refine Nodup.map_on (fun p hp q hq => hmate p q (hrev.1 hp) (hrev.1 hq)) ?_
        cases rev <;> simp [hc.nodup_lower j]
      · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, -, rfl⟩ e
        exact hne q p (hrev.1 hp) e.symm
      · rintro _ ⟨p, hp, rfl⟩ _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) e
        exacts [hne p q (hrev.1 hq) e, huv.2.2 p hp q hq (hold _ _ e)]
    · rw [hl i hi]
      exact (hc.nodup_lower i).map hold
  · simp only [hu, List.mem_flatMap, hmem]
    rcases hcases x with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨i, hi, hiu⟩ := hc.existsUnique_upper p
      refine ⟨i, ⟨p, hi, .inl rfl⟩, ?_⟩
      rintro i' ⟨q, hq, h | ⟨hqj, h⟩⟩
      exacts [hiu i' (hold _ _ h ▸ hq), (hne p q hqj h).elim]
    · obtain ⟨i, hi, hiu⟩ := hc.existsUnique_upper p
      refine ⟨i, ⟨p, hi, .inr ⟨hp, rfl⟩⟩, ?_⟩
      rintro i' ⟨q, hq, h | ⟨hqj, h⟩⟩
      exacts [(hne q p hp h.symm).elim, hiu i' (hmate p q hp hqj h ▸ hq)]
  · have hother : ∀ p i, i ≠ r → (old p ∈ c₁.lower i ↔ p ∈ c.lower i) ∧
        (∀ q ∈ c.lower j, mate q ∉ c₁.lower i) := fun p i hi => by
      simp only [hl i hi, List.mem_map, not_exists, not_and]
      exact ⟨⟨fun ⟨q, hq, e⟩ => hold _ _ e ▸ hq, fun hp => ⟨p, hp, rfl⟩⟩,
        fun q hq q' _ e => hne q' q hq e⟩
    rcases hcases x with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩
    · have hp : ∀ i, old p ∈ c₁.lower i ↔ p ∈ c.lower i := fun i => by
        rcases eq_or_ne i r with rfl | hi
        · simp only [hlr, hr, List.mem_append, List.mem_map]
          refine ⟨?_, fun h => h.elim (fun h => .inl ⟨p, h, rfl⟩) fun h => .inr (.inr ⟨p, h, rfl⟩)⟩
          rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩ | ⟨q, hq, e⟩)
          exacts [.inl (hold _ _ e ▸ hq), (hne p q (hrev.1 hq) e.symm).elim,
            .inr (hold _ _ e ▸ hq)]
        · exact (hother p i hi).1
      simpa only [hp] using hc.existsUnique_lower p
    · refine ⟨r, ?_, fun i hi => ?_⟩
      · simp only [hlr, List.mem_append, List.mem_map]
        exact .inr (.inl ⟨p, hrev.2 hp, rfl⟩)
      · by_contra hne'
        exact (hother p i hne').2 p hp hi

end Canon.CrossingCode
