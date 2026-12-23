/-
Tests for the pure braids of simple tree claspers.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.BrunnianClass
import Canon.Published2.Braid.TreeCommutator

/-!
# Tests for the pure braids of simple tree claspers

The braid of a tree with `k + 1` leaves lies in the `k`-th term of the lower central series, and it
becomes trivial when one of its strands is erased.  The Brunnian braids of the moves of Goussarov
and Habiro belong to linear trees.
-/

namespace Published2.Braid.TreeCommutatorSanity

open _root_.Braid
open scoped commutatorElement

variable {n : ℕ} {s : Finset (Fin n)} {b : BraidGroup n}

/-- Property. A tree has at least two leaves. -/
theorem two_le_card (h : IsTreeCommutator s b) : 2 ≤ s.card := by
  induction h with
  | clasp h e => rw [Finset.card_pair h]
  | grow _ _ hj _ ih => rw [Finset.card_insert_of_notMem hj]; omega

/-- Property. The braids of trees with two leaves are the clasps. -/
theorem eq_clasp (h : IsTreeCommutator s b) (hs : s.card = 2) :
    ∃ i j, i ≠ j ∧ s = {i, j} ∧ (b = PureBraidGroup.A i j ∨ b = (PureBraidGroup.A i j)⁻¹) := by
  cases h with
  | @clasp i j h e =>
    refine ⟨i, j, h, rfl, ?_⟩
    rcases Int.units_eq_one_or e with rfl | rfl
    · exact Or.inl (zpow_one _)
    · exact Or.inr (zpow_neg_one _)
  | grow h _ hj _ =>
    rw [Finset.card_insert_of_notMem hj] at hs
    have := two_le_card h
    omega

/-- Property. The braid of a tree with `k + 1` leaves lies in the term `k` of the lower central
series of the pure braid group, which starts with the term `1`. -/
theorem mem_lowerCentralSeries (h : IsTreeCommutator s b) :
    b ∈ (PureBraidGroup n).lowerCentralSeries (s.card - 2) := by
  induction h with
  | clasp h e =>
    rw [Finset.card_pair h]
    exact zpow_mem (PureBraidGroup.A_mem _ _) _
  | @grow s b i j h _ hj e ih =>
    have h2 := two_le_card h
    rw [Finset.card_insert_of_notMem hj, show s.card + 1 - 2 = s.card - 2 + 1 by omega,
      Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator ih (zpow_mem (PureBraidGroup.A_mem _ _) _)

/-- Property. The braid of a tree is pure. -/
theorem mem_pureBraidGroup (h : IsTreeCommutator s b) : b ∈ PureBraidGroup n :=
  Subgroup.lowerCentralSeries_antitone _ (Nat.zero_le _) (mem_lowerCentralSeries h)

/-- Property. If the last strand is one of the leaves, then the braid becomes trivial when this
strand is erased, that is, under every homomorphism to the pure braids on one strand less that
makes the clasps with the last strand trivial. -/
theorem erase_last {s : Finset (Fin (n + 1))} {b : BraidGroup (n + 1)}
    (f : PureBraidGroup (n + 1) →* PureBraidGroup n)
    (hf : ∀ i, i ≠ Fin.last n → f ⟨_, PureBraidGroup.A_mem i (Fin.last n)⟩ = 1)
    (h : IsTreeCommutator s b) (hs : Fin.last n ∈ s) : f ⟨b, mem_pureBraidGroup h⟩ = 1 := by
  have hA : ∀ (i j : Fin (n + 1)) (e : ℤ) (hm : PureBraidGroup.A i j ^ e ∈ PureBraidGroup (n + 1)),
      i ≠ j → Fin.last n = i ∨ Fin.last n = j → f ⟨PureBraidGroup.A i j ^ e, hm⟩ = 1 := by
    intro i j e hm hij hl
    have h1 : f ⟨_, PureBraidGroup.A_mem i j⟩ = 1 := by
      rcases hl with rfl | rfl
      · simp_rw [PureBraidGroup.A_symm (Fin.last n) j]
        exact hf j hij.symm
      · exact hf i hij
    have h2 : (⟨PureBraidGroup.A i j ^ e, hm⟩ : PureBraidGroup (n + 1)) =
        ⟨_, PureBraidGroup.A_mem i j⟩ ^ e := rfl
    rw [h2, map_zpow, h1, one_zpow]
  induction h with
  | clasp h e => exact hA _ _ _ _ h (by simpa using hs)
  | @grow s b i j h hi hj e ih =>
    have hm : PureBraidGroup.A i j ^ (e : ℤ) ∈ PureBraidGroup (n + 1) :=
      zpow_mem (PureBraidGroup.A_mem _ _) _
    have h2 : f ⟨b, mem_pureBraidGroup h⟩ = 1 ∨ f ⟨_, hm⟩ = 1 := by
      rcases Finset.mem_insert.1 hs with hl | hl
      · exact Or.inr (hA _ _ _ _ (ne_of_mem_of_not_mem hi hj) (Or.inr hl))
      · exact Or.inl (ih hl)
    have h3 : f ⟨_, mem_pureBraidGroup (h.grow hi hj e)⟩ =
        ⁅f ⟨b, mem_pureBraidGroup h⟩, f ⟨_, hm⟩⁆ := by
      rw [← map_commutatorElement]
      rfl
    rcases h2 with h2 | h2 <;> simp [h3, h2]

/-- A straight strand can be added after the last strand. -/
theorem inclSucc (h : IsTreeCommutator s b) :
    IsTreeCommutator (s.map Fin.castSuccEmb) (BraidGroup.inclSucc n b) := by
  induction h with
  | @clasp i j h e =>
    rw [map_zpow, Combing.inclSucc_A, Finset.map_insert, Finset.map_singleton]
    exact IsTreeCommutator.clasp (by simpa using h) e
  | @grow s b i j h hi hj e ih =>
    rw [map_commutatorElement, map_zpow, Combing.inclSucc_A, Finset.map_insert]
    exact ih.grow (by simpa using hi) (by simpa using hj) e

/-- Example. The braid of the Brunnian tangle with `k + 2` strands belongs to a tree whose leaves
are all strands. -/
theorem isTreeCommutator_brunnianWord (k : ℕ) :
    IsTreeCommutator Finset.univ
      (BraidGroup.mk (k + 2) (FreeGroup.mk (Knot.IsGoussarovMove.brunnianWord k))) := by
  induction k with
  | zero =>
    have h : PureBraidGroup.A (0 : Fin 2) 1 ^ ((1 : ℤˣ) : ℤ) = BraidGroup.σ 0 * BraidGroup.σ 0 :=
      (zpow_one _).trans ((PureBraidGroup.A_adjacent (0 : Fin (2 - 1))).trans (pow_two _))
    have h' := IsTreeCommutator.clasp (i := (0 : Fin 2)) (j := 1) (by decide) 1
    rw [h] at h'
    exact h'
  | succ k ih =>
    have h := (inclSucc ih).grow (i := (Fin.last (k + 1)).castSucc) (j := Fin.last (k + 2))
      (by simp) (by simp) 1
    have hA : PureBraidGroup.A (Fin.last (k + 1)).castSucc (Fin.last (k + 2)) ^ ((1 : ℤˣ) : ℤ) =
        BraidGroup.σ (⟨k + 1, by omega⟩ : Fin (k + 1 + 2 - 1)) ^ 2 :=
      (zpow_one _).trans (PureBraidGroup.A_adjacent (⟨k + 1, by omega⟩ : Fin (k + 1 + 2 - 1)))
    rw [hA, ← Finset.cons_eq_insert _ _ (by simp), ← Fin.univ_castSuccEmb] at h
    rw [FiniteTypeFoundations.DeepBraid.mk_brunnianWord_add_one]
    exact h

/-- The exponent sum of the braid of a tree is at most two. -/
theorem exponentSum_le (h : IsTreeCommutator s b) :
    (BraidGroup.exponentSum n b).toAdd ≤ 2 := by
  cases h with
  | clasp h e =>
    rw [map_zpow, PureBraidGroup.exponentSum_A h]
    rcases Int.units_eq_one_or e with rfl | rfl <;> decide
  | grow _ _ _ e =>
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)]
    decide

/-- Nonexample. The product of the clasps of the first two and of the last two of three strands. -/
theorem not_isTreeCommutator (s : Finset (Fin 3)) :
    ¬ IsTreeCommutator s (PureBraidGroup.A 0 1 * PureBraidGroup.A 1 2) := by
  intro h
  have h1 := exponentSum_le h
  rw [BraidGroup.toAdd_exponentSum_mul, PureBraidGroup.exponentSum_A (by decide),
    PureBraidGroup.exponentSum_A (by decide)] at h1
  exact absurd h1 (by decide)

end Published2.Braid.TreeCommutatorSanity
