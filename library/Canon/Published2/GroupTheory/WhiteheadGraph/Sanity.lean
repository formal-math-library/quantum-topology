import Canon.Published2.GroupTheory.WhiteheadGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.FinCases

/-!
# Tests for the Whitehead graph

* For the commutator of two generators it is a square; for the square of a generator it has two
  edges between the generator and its inverse.
* There is no loop if and only if the words are cyclically reduced.
* Cyclic permutations and inversion of the words do not change the neighbours of a vertex.
-/

namespace Published2.WhiteheadGraph.Sanity

open FreeGroup

/-- The neighbours for the commutator `a b a⁻¹ b⁻¹`: the vertices `a`, `b`, `a⁻¹`, `b⁻¹` form a
square in this order. -/
theorem adj_commutator (u v : Fin 2 × Bool) :
    (whiteheadGraph fun _ : Unit => [(0, true), (1, true), (0, false), (1, false)]).Adj u v ↔
      u.1 ≠ v.1 := by
  have h : (whiteheadGraph fun _ : Unit => [(0, true), (1, true), (0, false), (1, false)]).Adj u v ↔
      ∃ k : Fin 4, s(u, v) = ![s((0, true), (1, false)), s((1, true), (0, true)),
        s((0, false), (1, true)), s((1, false), (0, false))] k := by
    constructor
    · rintro ⟨⟨⟨⟩, k⟩, h⟩
      refine ⟨k, h.trans ?_⟩
      clear h
      revert k
      decide
    · rintro ⟨k, h⟩
      refine ⟨⟨(), k⟩, h.trans ?_⟩
      clear h
      revert k
      decide
  rw [h]
  clear h
  revert u v
  decide

/-- For the square of a generator there are two edges, between the generator and its inverse. -/
theorem isLink_square (u v : Unit × Bool) (k : Fin 2) :
    (whiteheadGraph fun _ : Unit => [((), true), ((), true)]).IsLink ⟨(), k⟩ u v ↔ u ≠ v := by
  have h : (whiteheadGraph fun _ : Unit => [((), true), ((), true)]).IsLink ⟨(), k⟩ u v ↔
      s(u, v) = s(((), true), ((), false)) := by
    fin_cases k <;> rfl
  rw [h]
  clear h
  revert u v
  decide

/-- A word is cyclically reduced if and only if no letter is followed cyclically by its inverse. -/
theorem isCyclicallyReduced_iff_getElem {α : Type*} (l : List (α × Bool)) :
    IsCyclicallyReduced l ↔ ∀ (k : ℕ) (hk : k < l.length),
      l[k].1 = (l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega))).1 →
      l[k].2 = (l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega))).2 := by
  rw [isCyclicallyReduced_iff, FreeGroup.IsReduced, List.isChain_iff_getElem]
  constructor
  · rintro ⟨h1, h2⟩ k hk
    rcases (show k + 1 ≤ l.length from hk).lt_or_eq with h | h
    · simpa only [Nat.mod_eq_of_lt h] using h1 k h
    · have hl : l[k] ∈ l.getLast? := by
        rw [List.getLast?_eq_getElem?]
        simp [← h]
      have h0 : l[0] ∈ l.head? := by
        rw [List.head?_eq_getElem?]
        simp
      simpa only [h, Nat.mod_self] using h2 _ hl _ h0
  · intro h
    refine ⟨fun i hi => ?_, fun a ha b hb => ?_⟩
    · simpa only [Nat.mod_eq_of_lt hi] using h i (by omega)
    · rw [List.getLast?_eq_getElem?, Option.mem_def, List.getElem?_eq_some_iff] at ha
      rw [List.head?_eq_getElem?, Option.mem_def, List.getElem?_eq_some_iff] at hb
      obtain ⟨hl, rfl⟩ := ha
      obtain ⟨h0, rfl⟩ := hb
      have := h _ hl
      simpa only [Nat.sub_add_cancel (show 1 ≤ l.length by omega), Nat.mod_self] using this

variable {α ι : Type*} (w : ι → List (α × Bool))

/-- There is no loop if and only if the words are cyclically reduced. -/
theorem forall_not_isLoop_iff :
    (∀ e u, ¬ (whiteheadGraph w).IsLink e u u) ↔ ∀ i, IsCyclicallyReduced (w i) := by
  simp only [isCyclicallyReduced_iff_getElem]
  constructor
  · intro h i k hk h1
    by_contra h2
    refine h ⟨i, k, hk⟩ (w i)[k] (congrArg _ (Prod.ext h1 ?_))
    exact Bool.eq_not.2 h2
  · rintro h ⟨i, k, hk⟩ u he
    have h2 := (Sym2.eq_iff.1 he).elim (fun h1 => h1.1.symm.trans h1.2)
      fun h1 => h1.2.symm.trans h1.1
    have h3 := h i k hk (congrArg Prod.fst h2 :)
    exact (Bool.eq_not_self _).1 (h3.symm.trans (congrArg Prod.snd h2 :))

/-- A cyclic permutation of the words does not change the neighbours of a vertex. -/
theorem adj_rotate (u v : α × Bool) :
    (whiteheadGraph fun i => (w i).rotate 1).Adj u v ↔ (whiteheadGraph w).Adj u v := by
  constructor
  · rintro ⟨⟨i, k, hk⟩, h⟩
    have hk' : k < (w i).length := by simpa using hk
    refine ⟨⟨i, (k + 1) % (w i).length, Nat.mod_lt _ (by omega)⟩, h.trans ?_⟩
    simp [List.getElem_rotate]
  · rintro ⟨⟨i, k, hk⟩, h⟩
    have hn : 0 < (w i).length := by omega
    refine ⟨⟨i, (k + ((w i).length - 1)) % (w i).length, by simpa using Nat.mod_lt _ hn⟩,
      h.trans ?_⟩
    have h1 : k + ((w i).length - 1) + 1 = k + (w i).length := by omega
    simp [List.getElem_rotate, h1, Nat.mod_eq_of_lt hk]

/-- Reading the words backwards, with all letters inverted, does not change the neighbours of a
vertex. -/
theorem adj_invRev (u v : α × Bool) :
    (whiteheadGraph fun i => invRev (w i)).Adj u v ↔ (whiteheadGraph w).Adj u v := by
  have key (w : ι → List (α × Bool)) (h : (whiteheadGraph fun i => invRev (w i)).Adj u v) :
      (whiteheadGraph w).Adj u v := by
    obtain ⟨⟨i, k, hk⟩, h⟩ := h
    have hk' : k < (w i).length := by simpa using hk
    have hn := Nat.mod_lt (k + 1) (Nat.zero_lt_of_lt hk')
    refine ⟨⟨i, (w i).length - 1 - (k + 1) % (w i).length, by omega⟩, h.trans ?_⟩
    have h1 : ((w i).length - 1 - (k + 1) % (w i).length + 1) % (w i).length =
        (w i).length - 1 - k := by
      rcases (show k + 1 ≤ (w i).length from hk').lt_or_eq with h | h
      · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [h, Nat.mod_self, show (w i).length - 1 - 0 + 1 = (w i).length by omega, Nat.mod_self]
        omega
    refine .trans ?_ Sym2.eq_swap
    simp [invRev, h1]
  refine ⟨key w, fun h => key (fun i => invRev (w i)) ?_⟩
  exact (congrArg (fun w : ι → List (α × Bool) => (whiteheadGraph w).Adj u v)
    (funext fun i => invRev_invRev)).mpr h

end Published2.WhiteheadGraph.Sanity
