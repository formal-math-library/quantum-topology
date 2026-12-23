import Canon.Published.OrderedGroup.ReplaceCone
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Group

/-!
# Reordering a convex subgroup: first properties and examples
-/

namespace Published.OrderedGroup.Sanity

open Group

variable {G : Type*} [Group G] {P : Set G} {C : Subgroup G} {Q : Set C}

/-- An element outside `C` is positive when it was. -/
theorem mem_replaceCone_of_notMem {g : G} (hg : g ∉ C) : g ∈ replaceCone P C Q ↔ g ∈ P := by
  constructor
  · rintro (h | ⟨q, -, rfl⟩)
    · exact h.1
    · exact absurd q.2 hg
  · exact fun h => Or.inl ⟨h, hg⟩

/-- An element of `C` is positive when it lies in `Q`. -/
theorem coe_mem_replaceCone (g : C) : (g : G) ∈ replaceCone P C Q ↔ g ∈ Q := by
  constructor
  · rintro (h | ⟨q, hq, h⟩)
    · exact absurd g.2 h.2
    · rwa [← Subtype.ext h]
  · exact fun h => Or.inr ⟨g, h, rfl⟩

/-- Different left cosets of `C` are ordered as before. -/
theorem coneOrder_replaceCone_of_notMem {g h : G} (hgh : g⁻¹ * h ∉ C) :
    ConeOrder (replaceCone P C Q) g h ↔ ConeOrder P g h :=
  mem_replaceCone_of_notMem hgh

/-- On `C` the new ordering is the one of `Q`. -/
theorem coneOrder_replaceCone_coe (g h : C) :
    ConeOrder (replaceCone P C Q) (g : G) h ↔ ConeOrder Q g h :=
  coe_mem_replaceCone (g⁻¹ * h)

/-- When `C` is convex in the ordering of `P`, the result is again a positive cone. -/
theorem isPositiveCone_replaceCone (hP : IsPositiveCone P) (hQ : IsPositiveCone Q)
    (hC : ∀ g ∈ C, ∀ h ∈ C, ∀ f, ConeOrder P g f → ConeOrder P f h → f ∈ C) :
    IsPositiveCone (replaceCone P C Q) := by
  obtain ⟨hmul, h1, hinv, htri⟩ := hP
  obtain ⟨qmul, q1, qinv, qtri⟩ := hQ
  -- a positive element outside `C` exceeds all elements of `C`, on both sides
  have key : ∀ a ∈ P, a ∉ C → ∀ c ∈ C, a * c ∈ P ∧ c * a ∈ P := by
    intro a ha haC c hc
    constructor
    · rcases htri (a * c) with h | h | h
      · exact absurd (eq_inv_of_mul_eq_one_left h ▸ C.inv_mem hc) haC
      · exact h
      · refine absurd (C.inv_mem (hC c hc 1 C.one_mem a⁻¹ ?_ ?_)) (by rwa [inv_inv])
        · simpa [ConeOrder] using h
        · simpa [ConeOrder] using ha
    · rcases htri (c * a) with h | h | h
      · exact absurd (eq_inv_of_mul_eq_one_right h ▸ C.inv_mem hc) haC
      · exact h
      · refine absurd (hC 1 C.one_mem c⁻¹ (C.inv_mem hc) a ?_ ?_) haC
        · simpa [ConeOrder] using ha
        · simpa [ConeOrder] using h
  refine ⟨?_, ?_, ?_, fun g => ?_⟩
  · rintro a (⟨ha, haC⟩ | ⟨a, ha, rfl⟩) b (⟨hb, hbC⟩ | ⟨b, hb, rfl⟩)
    · refine Or.inl ⟨hmul a ha b hb, fun h => haC (hC 1 C.one_mem _ h a ?_ ?_)⟩
      · simpa [ConeOrder] using ha
      · simpa [ConeOrder] using hb
    · exact Or.inl ⟨(key a ha haC b b.2).1, fun h => haC ((C.mul_mem_cancel_right b.2).1 h)⟩
    · exact Or.inl ⟨(key b hb hbC a a.2).2, fun h => hbC ((C.mul_mem_cancel_left a.2).1 h)⟩
    · exact Or.inr ⟨a * b, qmul a ha b hb, rfl⟩
  · exact fun h => q1 ((coe_mem_replaceCone (1 : C)).1 h)
  · rintro g (⟨hg, hgC⟩ | ⟨g, hg, rfl⟩) h
    · exact hinv g hg ((mem_replaceCone_of_notMem fun h' => hgC (C.inv_mem_iff.1 h')).1 h)
    · exact qinv g hg ((coe_mem_replaceCone g⁻¹).1 h)
  · by_cases hg : g ∈ C
    · rcases qtri ⟨g, hg⟩ with h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl ((coe_mem_replaceCone ⟨g, hg⟩).2 h))
      · exact Or.inr (Or.inr ((coe_mem_replaceCone ⟨g, hg⟩⁻¹).2 h))
    · rcases htri g with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ((mem_replaceCone_of_notMem hg).2 h))
      · exact Or.inr (Or.inr ((mem_replaceCone_of_notMem fun h' => hg (C.inv_mem_iff.1 h')).2 h))

/-- Giving `C` the ordering that it inherits changes nothing. -/
theorem replaceCone_preimage : replaceCone P C (Subtype.val ⁻¹' P) = P := by
  ext g
  by_cases hg : g ∈ C
  · exact coe_mem_replaceCone ⟨g, hg⟩
  · exact mem_replaceCone_of_notMem hg

/-- Replacing the ordering of the whole group forgets the old one. -/
theorem replaceCone_top (Q : Set (⊤ : Subgroup G)) : replaceCone P ⊤ Q = Subtype.val '' Q := by
  ext g
  rw [← Subgroup.coe_mk ⊤ g (Subgroup.mem_top g), coe_mem_replaceCone]
  simp

/-- The lexicographic ordering of `ℤ × ℤ` has the second coordinate axis as a convex subgroup.
Reversing the ordering of the axis gives the ordering that compares the first coordinates, and
those second coordinates backwards. -/
theorem replaceCone_lex :
    replaceCone {g : Multiplicative (ℤ × ℤ) | 0 < g.toAdd.1 ∨ g.toAdd.1 = 0 ∧ 0 < g.toAdd.2}
        (AddMonoidHom.toMultiplicative (AddMonoidHom.fst ℤ ℤ)).ker
        {g | (g : Multiplicative (ℤ × ℤ)).toAdd.2 < 0} =
      {g | 0 < g.toAdd.1 ∨ g.toAdd.1 = 0 ∧ g.toAdd.2 < 0} := by
  ext g
  have hC : g ∈ (AddMonoidHom.toMultiplicative (AddMonoidHom.fst ℤ ℤ)).ker ↔ g.toAdd.1 = 0 :=
    Iff.rfl
  by_cases hg : g.toAdd.1 = 0
  · refine (coe_mem_replaceCone ⟨g, hC.2 hg⟩).trans ?_
    simp only [Set.mem_ofPred_eq, hg, lt_irrefl, true_and, false_or]
  · refine (mem_replaceCone_of_notMem fun h => hg (hC.1 h)).trans ?_
    simp [hg]

/-- Convexity is needed: in the integers with their usual ordering, reversing the ordering of the
even numbers does not give a positive cone. The sum `2` of `1` and `1` is no longer positive. -/
theorem not_isPositiveCone_replaceCone_int :
    ¬ IsPositiveCone (replaceCone {g : Multiplicative ℤ | 0 < g.toAdd}
      (Subgroup.zpowers (Multiplicative.ofAdd 2))
      {g | (g : Multiplicative ℤ).toAdd < 0}) := by
  intro h
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∉ Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) := by
    rintro ⟨k, hk⟩
    have h2 : k * 2 = 1 := by simpa using congrArg Multiplicative.toAdd hk
    omega
  have h2 := (mem_replaceCone_of_notMem (P := {g : Multiplicative ℤ | 0 < g.toAdd})
    (Q := {g | (g : Multiplicative ℤ).toAdd < 0}) h1).2 (by simp)
  have h3 := (coe_mem_replaceCone (P := {g : Multiplicative ℤ | 0 < g.toAdd})
    (Q := {g | (g : Multiplicative ℤ).toAdd < 0})
    ⟨_, Subgroup.mem_zpowers (Multiplicative.ofAdd (2 : ℤ))⟩).1 (h.1 _ h2 _ h2)
  exact absurd h3 (by simp)

end Published.OrderedGroup.Sanity
