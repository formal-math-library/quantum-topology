import Canon.FockGoncharov.HigherTeichmuller.Anosov
import Canon.Published2.WordLength
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for lengths in a group with generators

The word length is the distance from the unit element in the Cayley graph. In the infinite cyclic
group it is the absolute value. Conjugation does not change the length of a class, and in a
commutative group the unit element conjugates all conjugate elements.
-/

namespace Published2.WordLengthTests

open SimpleGraph

variable {G : Type*} [Group G] {S : Set G}

/-- An element has length at most `n` when a word of at most `n` letters represents it. -/
theorem wordLength_le_iff {x : G} {n : ℕ} : wordLength S x ≤ n ↔
    ∃ w : List G, w.length ≤ n ∧ (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.prod = x := by
  constructor
  · intro h
    obtain ⟨w, hw, hw', hx⟩ : wordLength S x ∈ {n : ℕ∞ | ∃ w : List G, (w.length : ℕ∞) = n ∧
        (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.prod = x} :=
      csInf_mem <| Set.nonempty_iff_ne_empty.2 fun he => ENat.natCast_ne_top n <| top_le_iff.1 <| by
        rwa [wordLength, he, sInf_empty] at h
    exact ⟨w, Nat.cast_le.1 (hw.trans_le h), hw', hx⟩
  · rintro ⟨w, hw, hw', hx⟩
    exact (show wordLength S x ≤ w.length from sInf_le ⟨w, rfl, hw', hx⟩).trans (Nat.cast_le.2 hw)

/-- The word length is the distance from the unit element in the Cayley graph. -/
theorem wordLength_eq_edist (x : G) : wordLength S x = (mulCayley S).edist 1 x := by
  have h₁ : ∀ (w : List G) (a : G), (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) →
      ∃ p : (mulCayley S).Walk a (a * w.prod), p.length ≤ w.length := fun w => by
    induction w with
    | nil => exact fun a _ => ⟨Walk.nil.copy rfl (mul_one a).symm, by simp⟩
    | cons s w ih =>
      intro a hw
      obtain ⟨p, hp⟩ := ih (a * s) fun t ht => hw t (List.mem_cons_of_mem s ht)
      by_cases hs : s = 1
      · subst hs
        exact ⟨p.copy (mul_one a) (by simp), (Walk.length_copy _ _ _).trans_le
          (hp.trans (Nat.le_succ _))⟩
      · have ha : (mulCayley S).Adj a (a * s) := (mulCayley_adj' S _ _).2
          ⟨fun h => hs (mul_eq_left.1 h.symm), (hw s List.mem_cons_self).elim
            (fun h => ⟨s, h, .inl rfl⟩) fun h => ⟨s⁻¹, h, .inr (by simp)⟩⟩
        exact ⟨(Walk.cons ha p).copy rfl (by simp [mul_assoc]), by simpa using hp⟩
  have h₂ : ∀ {a b : G} (p : (mulCayley S).Walk a b),
      ∃ w : List G, w.length = p.length ∧ (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ a * w.prod = b := by
    intro a b p
    induction p with
    | nil => exact ⟨[], rfl, by simp, by simp⟩
    | cons h p ih =>
      rename_i a c b
      obtain ⟨w, hwl, hw, hwb⟩ := ih
      obtain ⟨-, g, hg, h⟩ := (mulCayley_adj' S _ _).1 h
      refine ⟨a⁻¹ * c :: w, by simp [hwl], ?_, by simp [← mul_assoc, hwb]⟩
      rintro s (_ | ⟨_, hs⟩)
      · rcases h with rfl | rfl
        · exact .inl (by simpa using hg)
        · exact .inr (by simpa using hg)
      · exact hw s hs
  refine le_antisymm (le_iInf fun p => ?_) (le_sInf ?_)
  · obtain ⟨w, hwl, hw, hwx⟩ := h₂ p
    exact wordLength_le_iff.2 ⟨w, hwl.le, hw, (one_mul _).symm.trans hwx⟩
  · rintro _ ⟨w, rfl, hw, rfl⟩
    obtain ⟨p, hp⟩ := h₁ w 1 hw
    exact (edist_le (p.copy rfl (one_mul _))).trans
      (Nat.cast_le.2 ((Walk.length_copy _ _ _).trans_le hp))

/-- For elements that words represent this is the length with values in the natural numbers. -/
theorem wordLength_eq_coe {x : G} (hx : x ∈ Subgroup.closure S) :
    wordLength S x = FockGoncharov.wordLength S x := by
  rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hx
  obtain ⟨l, hl, hlx⟩ := Submonoid.exists_list_of_mem_closure hx
  have hne : {k | ∃ l : List G, l.length = k ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = x}.Nonempty :=
    ⟨_, l, rfl, hl, hlx⟩
  refine le_antisymm ?_ (le_sInf ?_)
  · obtain ⟨l, hl, hl', hlx⟩ := Nat.sInf_mem hne
    exact wordLength_le_iff.2 ⟨l, hl.le, hl', hlx⟩
  · rintro _ ⟨l, rfl, hl, hlx⟩
    exact Nat.cast_le.2 (Nat.sInf_le ⟨l, rfl, hl, hlx⟩)

/-- In the infinite cyclic group with one generator the length is the absolute value. -/
theorem wordLength_int (n : ℤ) :
    wordLength {Multiplicative.ofAdd (1 : ℤ)} (Multiplicative.ofAdd n) = n.natAbs := by
  have h : ∀ w : List (Multiplicative ℤ), (∀ s ∈ w, s ∈ ({Multiplicative.ofAdd 1} : Set _) ∨
      s⁻¹ ∈ ({Multiplicative.ofAdd 1} : Set _)) → w.prod.toAdd.natAbs ≤ w.length := fun w => by
    induction w with
    | nil => simp
    | cons s w ih =>
      intro hw
      have h₁ := ih fun t ht => hw t (List.mem_cons_of_mem s ht)
      have h₂ : s.toAdd = 1 ∨ s.toAdd = -1 := (hw s List.mem_cons_self).imp
        (congrArg Multiplicative.toAdd) fun h => by
          rw [← neg_neg s.toAdd, ← toAdd_inv, show s⁻¹ = Multiplicative.ofAdd 1 from h]
          rfl
      rw [List.prod_cons, toAdd_mul, List.length_cons]
      omega
  refine le_antisymm (wordLength_le_iff.2 ?_) (le_sInf ?_)
  · obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · refine ⟨List.replicate m (Multiplicative.ofAdd 1), by simp, fun s hs => .inl
        (List.eq_of_mem_replicate hs), ?_⟩
      rw [List.prod_replicate, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
    · refine ⟨List.replicate m (Multiplicative.ofAdd (-1)), by simp, fun s hs => .inr ?_, ?_⟩
      · rw [List.eq_of_mem_replicate hs]
        rfl
      · rw [List.prod_replicate, ← ofAdd_nsmul, nsmul_eq_mul, mul_neg_one]
  · rintro _ ⟨w, rfl, hw, hx⟩
    exact Nat.cast_le.2 (by simpa [hx] using h w hw)

/-- The length of a class is attained, and no element of the class is shorter. -/
theorem conjugacyLength_spec (x : G) :
    (∃ y, IsConj x y ∧ wordLength S y = conjugacyLength S (ConjClasses.mk x)) ∧
      ∀ y, IsConj x y → conjugacyLength S (ConjClasses.mk x) ≤ wordLength S y := by
  constructor
  · obtain ⟨y, hy, h⟩ : conjugacyLength S (ConjClasses.mk x) ∈
        wordLength S '' (ConjClasses.mk x).carrier :=
      csInf_mem ⟨_, x, ConjClasses.mem_carrier_mk, rfl⟩
    exact ⟨y, ConjClasses.mk_eq_mk_iff_isConj.1 (ConjClasses.mem_carrier_iff_mk_eq.1 hy).symm, h⟩
  · exact fun y hy => sInf_le ⟨y, ConjClasses.mem_carrier_iff_mk_eq.2
      (ConjClasses.mk_eq_mk_iff_isConj.2 hy).symm, rfl⟩

/-- Only the unit element has length zero. -/
theorem wordLength_eq_zero {x : G} : wordLength S x = 0 ↔ x = 1 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, wordLength_le_iff]
  exact ⟨fun ⟨w, hw, _, hx⟩ => by rw [← hx, List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]; rfl,
    fun h => ⟨[], le_rfl, by simp, h.symm⟩⟩

/-- A transposition of three letters that is not simple has length three, its class length one. -/
theorem conjugacyLength_swap :
    wordLength {Equiv.swap 0 1, Equiv.swap 1 2} (Equiv.swap (0 : Fin 3) 2) = 3 ∧
      conjugacyLength {Equiv.swap 0 1, Equiv.swap 1 2}
        (ConjClasses.mk (Equiv.swap (0 : Fin 3) 2)) = 1 := by
  have hs : ∀ s : Equiv.Perm (Fin 3), (s ∈ ({Equiv.swap 0 1, Equiv.swap 1 2} : Set _) ∨
      s⁻¹ ∈ ({Equiv.swap 0 1, Equiv.swap 1 2} : Set _)) → s = Equiv.swap 0 1 ∨ s = Equiv.swap 1 2 :=
    fun s h => h.elim id fun h => h.imp (fun h => inv_injective (h.trans (Equiv.swap_inv _ _).symm))
      fun h => inv_injective (h.trans (Equiv.swap_inv _ _).symm)
  constructor
  · refine le_antisymm (wordLength_le_iff.2
      ⟨[Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 1], le_rfl, by simp, by decide⟩) (le_sInf ?_)
    rintro _ ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩, rfl, hw, hw'⟩
    · exact absurd hw' (by decide)
    · rcases hs a (hw a (by simp)) with rfl | rfl <;> exact absurd hw' (by decide)
    · rcases hs a (hw a (by simp)) with rfl | rfl <;>
        rcases hs b (hw b (by simp)) with rfl | rfl <;> exact absurd hw' (by decide)
    · exact Nat.cast_le.2 (by simp)
  · refine le_antisymm ?_ (Order.one_le_iff_ne_zero.2 fun h => ?_)
    · exact ((conjugacyLength_spec _).2 (Equiv.swap 0 1) (isConj_iff.2
        ⟨Equiv.swap 1 2, by decide⟩)).trans (wordLength_le_iff.2
          ⟨[Equiv.swap 0 1], le_rfl, by simp, by simp⟩)
    · obtain ⟨y, hy, hy'⟩ := (conjugacyLength_spec (S := {Equiv.swap 0 1, Equiv.swap 1 2})
        (Equiv.swap (0 : Fin 3) 2)).1
      obtain rfl := wordLength_eq_zero.1 (hy'.trans h)
      exact absurd (isConj_one_right.1 hy.symm) (by decide)

/-- In a commutative group the unit element conjugates all conjugate elements. -/
theorem isConjugatorBound_zero {A : Type*} [CommGroup A] (S : Set A) (κ : Type*) :
    IsConjugatorBound S κ fun _ => 0 := fun N u v _ ⟨z, hz⟩ =>
  ⟨1, (wordLength_eq_zero.2 rfl).le, fun i => by rw [← hz i]; simp⟩

/-- Among the permutations of three letters this is no bound. -/
theorem not_isConjugatorBound_zero :
    ¬ IsConjugatorBound {Equiv.swap 0 1, Equiv.swap (1 : Fin 3) 2} Unit fun _ => 0 := fun h => by
  obtain ⟨z, hz, hz'⟩ := h 3 (fun _ => Equiv.swap 0 1) (fun _ => Equiv.swap 0 2)
    (fun _ => ⟨wordLength_le_iff.2 ⟨[Equiv.swap 0 1], by simp, by simp, by simp⟩,
      conjugacyLength_swap.1.le⟩) ⟨Equiv.swap 1 2, fun _ => by decide⟩
  obtain rfl := wordLength_eq_zero.1 (nonpos_iff_eq_zero.1 hz)
  exact absurd (hz' ()) (by decide)

/-- When every element is a generator, the bound still has to hold for large lengths. -/
theorem not_isConjugatorBound_univ :
    ¬ IsConjugatorBound (Set.univ : Set (Equiv.Perm (Fin 3))) Unit fun N => 2 - N := fun h => by
  have h₁ (x : Equiv.Perm (Fin 3)) : wordLength Set.univ x ≤ (2 : ℕ) :=
    wordLength_le_iff.2 ⟨[x], by simp, by simp, by simp⟩
  obtain ⟨z, hz, hz'⟩ := h 2 (fun _ => Equiv.swap 0 1) (fun _ => Equiv.swap 0 2)
    (fun _ => ⟨h₁ _, h₁ _⟩) ⟨Equiv.swap 1 2, fun _ => by decide⟩
  obtain rfl := wordLength_eq_zero.1 (nonpos_iff_eq_zero.1 hz)
  exact absurd (hz' ()) (by decide)

end Published2.WordLengthTests
