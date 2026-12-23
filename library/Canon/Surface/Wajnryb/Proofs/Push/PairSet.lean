/-
The words that fix the first and the third curve of the chain.
-/
import Canon.Surface.Wajnryb.Proofs.Push.CutFamily
import Canon.Surface.Wajnryb.Proofs.Push.Groups
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Tactic.Group

/-!
# The group of the first and the third curve

The words fixing the classes of `c 1` and `c 3`, each with either direction, are to be generated
by the twists about curves disjoint from both, the turn of `c 3` inside the surface cut along
`c 1` and the product down and up the chain, which turns both curves round.

## Main definitions

* `Surface.Wajnryb.pairSet`: the generators.

## Main results

* `Surface.Wajnryb.pairGroup_le_curveGroup`: they fix the first curve.
-/

namespace Surface.Wajnryb

variable {G : Type*} [Group G] (g : ℕ) (x : ℕ → G)

/-- The generators of the words fixing the classes of `c 1` and `c 3`. -/
def pairSet : Set G :=
  {x 1, x 3, x 0, otherWord x, lanternWord x 0, lanternWord x 1, otherWord (cutFamily x),
    flipWord (cutFamily x), downWord g x * upWord g x} ∪ x '' Set.Icc 5 (2 * g) ∪
    {z | 4 ≤ g ∧ z = lanternWord (cutFamily x) 0}

/-- The subgroup of the words fixing the classes of the first and the third curve. -/
def pairGroup : Subgroup G := Subgroup.closure (pairSet g x)

variable {g x}

/-- The extra circle of the cut family. -/
@[simp] theorem cutFamily_zero : cutFamily x 0 = lanternWord x 0 := rfl

/-- The chain of the cut family. -/
theorem cutFamily_of_pos {i : ℕ} (hi : i ≠ 0) : cutFamily x i = x (i + 2) := if_neg hi

/-- The product down and up the chain is the turn of the first curve, carried along the rest. -/
theorem downWord_mul_upWord_eq (hg : 2 ≤ g) :
    downWord g x * upWord g x =
      ((List.range' 3 (2 * g - 2)).map x).reverse.prod * flipWord x *
        ((List.range' 3 (2 * g - 2)).map x).prod := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 2 := ⟨g - 2, by omega⟩
  have h : List.range' 1 (2 * (m + 2)) = 1 :: 2 :: List.range' 3 (2 * (m + 2) - 2) := by
    rw [show 2 * (m + 2) = (2 * m + 2) + 1 + 1 by omega, List.range'_succ, List.range'_succ]
    simp
  rw [downWord, upWord, h]
  simp only [List.map_cons, List.reverse_cons, List.prod_cons, List.prod_append, flipWord,
    List.prod_nil, mul_one, mul_assoc]

/-- The generators keep the first curve. -/
theorem pairGroup_le_curveGroup (hg : 3 ≤ g) : pairGroup g x ≤ curveGroup g x := by
  have hk : ∀ {z : G}, z ∈ keepGroup g x → z ∈ curveGroup g x := fun h => keepGroup_le_curveGroup h
  have hx : ∀ i, 3 ≤ i → i ≤ 2 * g → x i ∈ keepGroup g x := fun i h h' => mem_keepGroup h h'
  have hall : ∀ i, i ≤ 4 → cutFamily x i ∈ keepGroup g x := fun i hi => by
    rcases eq_or_ne i 0 with rfl | h0
    · exact lanternWord_zero_mem_keepGroup
    · rw [cutFamily_of_pos h0]; exact hx _ (by omega) (by omega)
  rw [pairGroup, Subgroup.closure_le]
  rintro z ((hz | ⟨i, ⟨hi, hi'⟩, rfl⟩) | ⟨h4, rfl⟩)
  · rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hk one_mem_keepGroup
    · exact hk (hx 3 le_rfl (by omega))
    · exact hk zero_mem_keepGroup
    · exact hk otherWord_mem_keepGroup
    · exact hk lanternWord_zero_mem_keepGroup
    · exact hk (lanternWord_one_mem_keepGroup hg)
    · refine hk ?_
      have hu : otherMover (cutFamily x) ∈ keepGroup g x := by
        simp only [otherMover]
        repeat' apply mul_mem
        all_goals exact hall _ (by omega)
      exact mul_mem (mul_mem hu (hall 0 (by omega))) (inv_mem hu)
    · refine hk ?_
      simp only [flipWord]
      repeat' apply mul_mem
      all_goals exact hall _ (by omega)
    · rw [SetLike.mem_coe, downWord_mul_upWord_eq (by omega)]
      refine mul_mem (mul_mem (_root_.list_prod_mem fun z hz => hk ?_) flipWord_mem_curveGroup)
        (_root_.list_prod_mem fun z hz => hk ?_)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz)
        obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi
        exact hx i h1 (by omega)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
        obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hi
        exact hx i h1 (by omega)
  · exact hk (hx i (by omega) hi')
  · refine hk ?_
    have h5 : cutFamily x 5 ∈ keepGroup g x := by
      rw [cutFamily_of_pos (by omega)]; exact hx _ (by omega) (by omega)
    have hu : shiftMover (cutFamily x) ∈ keepGroup g x := by
      simp only [shiftMover, skipMover]
      repeat' apply mul_mem
      all_goals first | exact h5 | exact hall _ (by omega)
    simpa [lanternWord] using mul_mem (mul_mem hu (hall 0 (by omega))) (inv_mem hu)

end Surface.Wajnryb
