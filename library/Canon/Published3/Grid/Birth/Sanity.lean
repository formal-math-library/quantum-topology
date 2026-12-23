/-
Tests for the birth of an unknot in a grid diagram.
-/
import Canon.Published3.Grid.Birth
import Canon.Lemmas.Grid.ComponentSign
import Canon.Lemmas.Grid.Diagram
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for the birth of an unknot in a grid diagram

Births in the empty diagram and in a diagram of the trefoil; the decorations of the new and of the
old columns; the two new columns make a component of their own, two old columns lie on one component
when they did before, and the link has one component more.
-/

namespace Published3

namespace Grid

namespace BirthSanity

open Equiv

/-! ### Examples -/

/-- The birth in the empty diagram is the diagram of the unknot of grid number two. -/
theorem birth_empty : (birth (⟨1, 1, fun i => i.elim0⟩ : Grid.Diagram 0) 0 0).O = 1 ∧
    (birth (⟨1, 1, fun i => i.elim0⟩ : Grid.Diagram 0) 0 0).X = swap 0 1 := by decide

/-- A birth in the trefoil diagram with the `O`s on the diagonal and the `X`s two rows higher: the
new unknot has the columns `1` and `2` and the rows `4` and `5`. -/
theorem birth_trefoil :
    (List.finRange 7).map (birth ⟨1, finRotate 5 ^ 2, by decide⟩ 1 4).O = [0, 4, 5, 1, 2, 3, 6] ∧
      (List.finRange 7).map (birth ⟨1, finRotate 5 ^ 2, by decide⟩ 1 4).X =
        [2, 5, 4, 3, 6, 0, 1] := by decide

/-! ### The decorations -/

variable {n : ℕ} (G : Grid.Diagram n) (p q : Fin (n + 1)) (i j : Fin n)

/-- The number that the number `i` gets when two numbers `p` and `p + 1` are inserted. -/
def skipTwo (p : Fin (n + 1)) : Fin n ↪ Fin (n + 2) :=
  (Fin.succAboveEmb p).trans (Fin.succAboveEmb p.castSucc)

theorem skipTwo_val : (skipTwo p i : ℕ) = if (i : ℕ) < p then (i : ℕ) else i + 2 := by
  simp only [skipTwo, Function.Embedding.trans_apply, Fin.coe_succAboveEmb, Fin.succAbove,
    Fin.lt_def]
  split_ifs <;> simp_all
  omega

theorem removeTwo_skipTwo : removeTwo p (skipTwo p i) = some (some i) := by
  simp [removeTwo, skipTwo, finSuccEquiv'_succAbove]

theorem insertTwo_skipTwo (σ : Perm (Fin n)) : insertTwo p q σ (skipTwo p i) = skipTwo q (σ i) := by
  rw [insertTwo, trans_apply, trans_apply, removeTwo_skipTwo, symm_apply_eq, removeTwo_skipTwo]
  rfl

theorem insertTwo_castSucc (σ : Perm (Fin n)) : insertTwo p q σ p.castSucc = q.castSucc := by
  rw [insertTwo, trans_apply, trans_apply, removeTwo_castSucc, symm_apply_eq, removeTwo_castSucc]
  rfl

theorem insertTwo_succ (σ : Perm (Fin n)) : insertTwo p q σ p.succ = q.succ := by
  rw [insertTwo, trans_apply, trans_apply, removeTwo_succ, symm_apply_eq, removeTwo_succ]
  rfl

theorem skipTwo_ne : skipTwo p i ≠ p.castSucc ∧ skipTwo p i ≠ p.succ := by
  constructor <;> intro h <;> have := congrArg (removeTwo p) h <;>
    simp [removeTwo_skipTwo, removeTwo_castSucc, removeTwo_succ] at this

/-- The first new column has its `O` below its `X`. -/
theorem birth_castSucc :
    (birth G p q).O p.castSucc = q.castSucc ∧ (birth G p q).X p.castSucc = q.succ := by
  refine ⟨insertTwo_castSucc .., ?_⟩
  simp [birth, insertTwo_castSucc]

/-- The second new column has its `O` above its `X`. -/
theorem birth_succ : (birth G p q).O p.succ = q.succ ∧ (birth G p q).X p.succ = q.castSucc := by
  refine ⟨insertTwo_succ .., ?_⟩
  simp [birth, insertTwo_succ]

/-- The old columns keep their decorations. -/
theorem birth_skipTwo : (birth G p q).O (skipTwo p i) = skipTwo q (G.O i) ∧
    (birth G p q).X (skipTwo p i) = skipTwo q (G.X i) := by
  refine ⟨insertTwo_skipTwo .., ?_⟩
  rw [birth, Perm.mul_apply, insertTwo_skipTwo,
    swap_apply_of_ne_of_ne (skipTwo_ne q _).1 (skipTwo_ne q _).2]

/-! ### The components -/

/-- Every column is one of the two new ones or an old one. -/
theorem eq_or_eq_or_exists_skipTwo (k : Fin (n + 2)) :
    k = p.castSucc ∨ k = p.succ ∨ ∃ i, k = skipTwo p i := by
  rcases h : removeTwo p k with _ | _ | i
  · exact Or.inl ((removeTwo p).injective (h.trans (removeTwo_castSucc p).symm))
  · exact Or.inr (Or.inl ((removeTwo p).injective (h.trans (removeTwo_succ p).symm)))
  · exact Or.inr (Or.inr ⟨i, (removeTwo p).injective (h.trans (removeTwo_skipTwo p i).symm)⟩)

theorem next_castSucc : (birth G p q).next p.castSucc = p.succ := by
  rw [Grid.Diagram.next_apply, symm_apply_eq, (birth_castSucc G p q).1, (birth_succ G p q).2]

theorem next_succ : (birth G p q).next p.succ = p.castSucc := by
  rw [Grid.Diagram.next_apply, symm_apply_eq, (birth_succ G p q).1, (birth_castSucc G p q).2]

theorem next_skipTwo : (birth G p q).next (skipTwo p i) = skipTwo p (G.next i) := by
  rw [Grid.Diagram.next_apply, symm_apply_eq, (birth_skipTwo G p q _).1, (birth_skipTwo G p q _).2,
    Grid.Diagram.next_apply, apply_symm_apply]

theorem next_birth : (birth G p q).next =
    swap p.castSucc p.succ * G.next.viaFintypeEmbedding (skipTwo p) := by
  have h (k : Fin (n + 2)) (hk : k = p.castSucc ∨ k = p.succ) :
      G.next.viaFintypeEmbedding (skipTwo p) k = k := by
    refine Perm.viaFintypeEmbedding_apply_notMem_range _ _ ?_
    rintro ⟨i, rfl⟩
    rcases hk with hk | hk
    exacts [(skipTwo_ne p i).1 hk, (skipTwo_ne p i).2 hk]
  refine Equiv.ext fun k => ?_
  rw [Perm.mul_apply]
  rcases eq_or_eq_or_exists_skipTwo p k with rfl | rfl | ⟨i, rfl⟩
  · rw [next_castSucc, h _ (Or.inl rfl), swap_apply_left]
  · rw [next_succ, h _ (Or.inr rfl), swap_apply_right]
  · rw [next_skipTwo, Perm.viaFintypeEmbedding_apply_image,
      swap_apply_of_ne_of_ne (skipTwo_ne p _).1 (skipTwo_ne p _).2]

/-- **The link has one component more.** -/
theorem card_component_birth :
    Fintype.card (birth G p q).Component = Fintype.card G.Component + 1 := by
  have hp : p.castSucc ≠ p.succ := Fin.castSucc_lt_succ.ne
  have hd : (swap p.castSucc p.succ).Disjoint (G.next.viaFintypeEmbedding (skipTwo p)) := by
    intro k
    rcases eq_or_eq_or_exists_skipTwo p k with rfl | rfl | ⟨i, rfl⟩
    · refine Or.inr (Perm.viaFintypeEmbedding_apply_notMem_range _ _ ?_)
      rintro ⟨i, h⟩
      exact (skipTwo_ne p i).1 h
    · refine Or.inr (Perm.viaFintypeEmbedding_apply_notMem_range _ _ ?_)
      rintro ⟨i, h⟩
      exact (skipTwo_ne p i).2 h
    · exact Or.inl (swap_apply_of_ne_of_ne (skipTwo_ne p i).1 (skipTwo_ne p i).2)
  rw [Grid.Diagram.card_component, Grid.Diagram.card_component, next_birth, hd.cycleType_mul,
    (Perm.isCycle_swap hp).cycleType, Perm.viaFintypeEmbedding, Perm.cycleType_extendDomain,
    Multiset.card_add, Multiset.card_singleton, add_comm]

/-- The two new columns make a component of their own. -/
theorem comp_birth_eq_iff (k : Fin (n + 2)) :
    (birth G p q).comp p.castSucc = (birth G p q).comp k ↔ k = p.castSucc ∨ k = p.succ := by
  rw [Grid.Diagram.comp_eq_comp_iff]
  constructor
  · intro h
    obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with h | h <;> rw [h]
      exacts [Or.inr (next_castSucc G p q), Or.inl (next_succ G p q)]
  · rintro (rfl | rfl)
    exacts [Perm.SameCycle.refl _ _, ⟨1, next_castSucc G p q⟩]

/-- Two old columns lie on one component when they did before. -/
theorem comp_birth_skipTwo_eq_iff :
    (birth G p q).comp (skipTwo p i) = (birth G p q).comp (skipTwo p j) ↔ G.comp i = G.comp j := by
  rw [Grid.Diagram.comp_eq_comp_iff, Grid.Diagram.comp_eq_comp_iff]
  have h (m : ℕ) : ((birth G p q).next ^ m) (skipTwo p i) = skipTwo p ((G.next ^ m) i) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Perm.mul_apply, ih, next_skipTwo, pow_succ', Perm.mul_apply]
  constructor
  · intro h'
    obtain ⟨m, hm⟩ := h'.exists_nat_pow_eq
    exact ⟨m, (skipTwo p).injective ((h m).symm.trans hm)⟩
  · intro h'
    obtain ⟨m, hm⟩ := h'.exists_nat_pow_eq
    exact ⟨m, (h m).trans (congrArg _ hm)⟩

end BirthSanity

end Grid

end Published3
