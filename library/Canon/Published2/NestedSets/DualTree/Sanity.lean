/-
Tests for `Canon.Published2.NestedSets.DualTree`: Dunwoody's tree of a nested family of sets.
-/
import Canon.Lemmas.Links2.NestedSets.Basic
import Canon.Lemmas.Links2.NestedSets.DualTree
import Canon.Published2.NestedSets.DualTree
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for Dunwoody's tree

* To have the same head is an equivalence relation on a nested family, the tree of a non-empty
  nested family is a tree, and so is its subdivision.
* Every edge of the tree comes from one pair of complementary members, and has two ends.
* The tree of the half-lines of the integers is a line.
* The points of a set and their complements, as members, give a star: one edge for each point, all
  with a common end.
-/

namespace Published2.NestedSets.Sanity

open Set
open scoped Pointwise

variable {X G : Type*} [Group G] [MulAction G X] {E : Set (Set X)}

/-- To have the same head is an equivalence relation on the members of a nested family. -/
theorem equivalence_hasSameHead (hE : IsNestedFamily G E) : Equivalence (HasSameHead E) :=
  hE.equivalence_hasSameHead

/-- Two members of a nested family have the same head exactly if they define the same vertex. -/
theorem head_eq_head_iff (hE : IsNestedFamily G E) (A B : E) :
    head E A = head E B ↔ HasSameHead E A B :=
  hE.head_eq_iff

/-- **Dunwoody's theorem**: the tree of a non-empty nested family is a tree. -/
theorem isTree_tree (hE : IsNestedFamily G E) (h : E.Nonempty) : (tree E).IsTree :=
  hE.isTree_tree h

/-- The subdivision of the tree of a non-empty nested family is a tree. -/
theorem isTree_subdividedTree (hE : IsNestedFamily G E) (h : E.Nonempty) :
    (subdividedTree E).IsTree :=
  hE.isTree_subdividedTree h

/-- The heads of a member and of its complement are different, and adjacent. -/
theorem adj_head_compl (hE : IsNestedFamily G E) (A : E) :
    (tree E).Adj (head E A) (head E ⟨(A : Set X)ᶜ, hE.compl_mem A A.2⟩) :=
  hE.adj_head rfl

/-- An oriented edge of the tree comes from one member only: a member is determined by its head and
the head of its complement. -/
theorem eq_of_head_eq (hE : IsNestedFamily G E) {A B : E} (h₁ : head E A = head E B)
    (h₂ : head E ⟨(A : Set X)ᶜ, hE.compl_mem A A.2⟩ = head E ⟨(B : Set X)ᶜ, hE.compl_mem B B.2⟩) :
    A = B := by
  rcases hE.head_eq_iff.1 h₁ with h | ⟨h, -⟩
  · exact h
  rcases hE.head_eq_iff.1 h₂ with k | ⟨k, -⟩
  · exact Subtype.ext (compl_injective (congrArg Subtype.val k))
  · rw [compl_compl] at k
    exact absurd (subset_compl_comm.1 k.subset) h.2

/-- Every edge of the tree has exactly two ends. -/
theorem encard_ends (hE : IsNestedFamily G E) (e : Edge E) : {v | IsEnd E v e}.encard = 2 := by
  obtain ⟨e, A, hA, he⟩ := e
  have h : {v | IsEnd E v ⟨e, A, hA, he⟩} = {head E ⟨A, hA⟩, head E ⟨Aᶜ, hE.compl_mem A hA⟩} := by
    ext v
    exact isEnd_iff (A := ⟨A, hA⟩) (B := ⟨Aᶜ, hE.compl_mem A hA⟩) rfl he
  rw [h, encard_pair (hE.adj_head (A := ⟨A, hA⟩) (B := ⟨Aᶜ, hE.compl_mem A hA⟩) rfl).ne]

/-! ### Two points -/

/-- In the family of two complementary sets, only equal members have the same head. -/
theorem eq_of_hasSameHead_two {A B : ({{true}, {false}} : Set (Set Bool))}
    (h : HasSameHead {{true}, {false}} A B) : A = B := by
  rcases h with h | ⟨h, -⟩
  · exact h
  have key : ∀ C ∈ ({{true}, {false}} : Set (Set Bool)), ∃ c, C = {c} := by
    rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := key A A.2
  obtain ⟨b, hb⟩ := key B B.2
  rw [ha, hb, ssubset_singleton_iff] at h
  exact absurd (h.subset (show (!b) ∈ ({b} : Set Bool)ᶜ by simp)) id

/-- The tree of two complementary sets has two vertices. -/
theorem card_vertex_two : Nat.card (Vertex ({{true}, {false}} : Set (Set Bool))) = 2 := by
  have key : ∀ A B : ({{true}, {false}} : Set (Set Bool)),
      Relation.EqvGen (HasSameHead {{true}, {false}}) A B → A = B := fun A B h => by
    induction h with
    | rel _ _ h => exact eq_of_hasSameHead_two h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have e : ({{true}, {false}} : Set (Set Bool)) ≃ Vertex ({{true}, {false}} : Set (Set Bool)) :=
    Equiv.ofBijective (Quot.mk _) ⟨fun A B h => key A B (Quot.eqvGen_exact h), Quot.mk_surjective⟩
  rw [← Nat.card_congr e, Nat.card_coe_set_eq]
  exact ncard_pair fun h => by simpa using h.subset (mem_singleton true)

/-- The tree of two complementary sets has one edge. -/
theorem card_edge_two : Nat.card (Edge ({{true}, {false}} : Set (Set Bool))) = 1 := by
  have h : ({true}ᶜ : Set Bool) = {false} := by ext x; cases x <;> simp
  have k : ({false}ᶜ : Set Bool) = {true} := by rw [← h, compl_compl]
  have key : ∀ e : Edge ({{true}, {false}} : Set (Set Bool)), e.1 = s({true}, {false}) := by
    rintro ⟨_, _, rfl | rfl, rfl⟩
    · exact congrArg (Sym2.mk _) h
    · exact (congrArg (Sym2.mk _) k).trans Sym2.eq_swap
  exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun e f => Subtype.ext ((key e).trans (key f).symm)⟩,
    ⟨_, {true}, Or.inl rfl, rfl⟩⟩

/-- The two vertices of the tree of two complementary sets are adjacent. -/
theorem exists_adj_two : ∃ v w, (tree ({{true}, {false}} : Set (Set Bool))).Adj v w := by
  have h : ({false} : Set Bool) = {true}ᶜ := by ext x; cases x <;> simp
  refine ⟨Quot.mk _ ⟨{true}, Or.inl rfl⟩, Quot.mk _ ⟨{false}, Or.inr rfl⟩, fun e => ?_,
    ⟨{true}, Or.inl rfl⟩, ⟨{false}, Or.inr rfl⟩, h, rfl, rfl⟩
  have : Subsingleton (Vertex ({{true}, {false}} : Set (Set Bool))) := by
    refine ⟨fun v w => ?_⟩
    have key : ∀ v : Vertex ({{true}, {false}} : Set (Set Bool)),
        v = Quot.mk _ ⟨{true}, Or.inl rfl⟩ := by
      rintro ⟨_, rfl | rfl⟩
      · rfl
      · exact e.symm
    exact (key v).trans (key w).symm
  have h₂ := card_vertex_two
  rw [Nat.card_eq_one_iff_unique.2 ⟨this, ⟨Quot.mk _ ⟨{true}, Or.inl rfl⟩⟩⟩] at h₂
  exact absurd h₂ (by decide)

/-- In the subdivision, no two vertices of the tree are adjacent. -/
theorem not_adj_subdividedTree_two (v w : Vertex ({{true}, {false}} : Set (Set Bool))) :
    ¬(subdividedTree {{true}, {false}}).Adj (Sum.inl v) (Sum.inl w) :=
  id

/-! ### The half-lines of the integers -/

/-- The half-line of the integers up to `n`, as a member of the family of half-lines. -/
def lower (n : ℤ) : halfLines :=
  ⟨Iic n, n, Or.inl rfl⟩

/-- The complementary half-line. -/
def upper (n : ℤ) : halfLines :=
  ⟨Ioi n, n, Or.inr rfl⟩

/-- The half-lines that end at the vertex `n + 1` are those of the integers up to `n + 1` and from
`n + 1` on. -/
theorem head_upper (n : ℤ) : head halfLines (upper n) = head halfLines (lower (n + 1)) := by
  refine isNestedFamily_halfLines.head_eq_iff.2 (Or.inr ⟨⟨?_, ?_⟩, ?_⟩)
  · intro x hx
    simp only [lower, upper, mem_compl_iff, mem_Iic, mem_Ioi] at *
    omega
  · intro h
    have := h (show n + 1 ∈ (upper n : Set ℤ) from lt_add_one n)
    exact this (le_refl (n + 1))
  · rintro _ ⟨k, rfl | rfl⟩ h₁ h₂
    · exact absurd (h₂ (show min k n ∈ Iic k from min_le_left k n)) (not_lt.2 (min_le_right k n))
    · simp only [lower, upper, compl_Iic, Ioi_subset_Ioi_iff] at *
      rcases h₂.eq_or_lt with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [le_antisymm h₁ h])

/-- The tree of the half-lines of the integers is a line, whose vertex `n` is the head of the
half-line of the integers up to `n`. -/
theorem exists_iso_line :
    ∃ e : SimpleGraph.hasse ℤ ≃g tree halfLines, ∀ n, e n = head halfLines (lower n) := by
  have hi : ∀ n k, head halfLines (lower n) = head halfLines (lower k) → n = k := by
    intro n k h
    rcases isNestedFamily_halfLines.head_eq_iff.1 h with h | ⟨h, -⟩
    · exact Iic_inj.1 (congrArg Subtype.val h)
    · exact absurd (h.1 (show max n k + 1 ∈ (Iic k)ᶜ by simp)) (by simp [lower])
  have hs : ∀ v : Vertex halfLines, ∃ n, head halfLines (lower n) = v := by
    rintro ⟨⟨_, n, rfl | rfl⟩⟩
    · exact ⟨n, rfl⟩
    · exact ⟨n + 1, (head_upper n).symm⟩
  refine ⟨⟨Equiv.ofBijective (fun n => head halfLines (lower n)) ⟨fun n k => hi n k, hs⟩, ?_⟩,
    fun n => rfl⟩
  intro n k
  change (tree halfLines).Adj (head halfLines (lower n)) (head halfLines (lower k)) ↔ _
  rw [SimpleGraph.hasse_adj, Order.covBy_iff_add_one_eq, Order.covBy_iff_add_one_eq]
  constructor
  · rintro ⟨-, ⟨_, m, rfl | rfl⟩, ⟨_, hB⟩, h, h₁, h₂⟩
    · obtain rfl : m = n := hi _ _ h₁
      dsimp only at h
      subst h
      have := (congrArg (head halfLines) (Subtype.ext compl_Iic : _ = upper m)).symm.trans h₂
      exact Or.inl (hi _ _ ((head_upper m).symm.trans this))
    · obtain rfl : m + 1 = n := hi _ _ ((head_upper m).symm.trans h₁)
      dsimp only at h
      subst h
      have := (congrArg (head halfLines) (Subtype.ext compl_Ioi : _ = lower m)).symm.trans h₂
      exact Or.inr (congrArg (· + 1) (hi _ _ this).symm)
  · have key : ∀ n, (tree halfLines).Adj (head halfLines (lower n)) (head halfLines (lower (n + 1)))
        := fun n => by
      rw [← head_upper]
      exact isNestedFamily_halfLines.adj_head compl_Iic.symm
    rintro (rfl | rfl)
    · exact key n
    · exact (key k).symm

/-- The half-line up to `2` and the half-line after `0` do not have the same head, because the
half-line up to `1` lies between. -/
theorem not_hasSameHead_far (A B : {A : Set ℤ | ∃ n, A = Iic n ∨ A = Ioi n})
    (hA : (A : Set ℤ) = Iic 2) (hB : (B : Set ℤ) = Ioi 0) : ¬HasSameHead _ A B := by
  rintro (h | ⟨-, h⟩)
  · have := (hA.symm.trans ((congrArg Subtype.val h).trans hB)).subset (show (0 : ℤ) ∈ _ by simp)
    exact lt_irrefl (0 : ℤ) (mem_Ioi.1 this)
  · rw [hA, hB, compl_Ioi] at h
    rcases h (Iic 1) ⟨1, Or.inl rfl⟩ (Iic_subset_Iic.2 (by decide)) (Iic_subset_Iic.2 (by decide))
      with h | h
    · exact absurd (Iic_inj.1 h) (by decide)
    · exact absurd (Iic_inj.1 h) (by decide)

/-- Not every vertex of the line is an end of every edge. -/
theorem exists_not_isEnd : ∃ (v : Vertex {A : Set ℤ | ∃ n, A = Iic n ∨ A = Ioi n}) (e : Edge _),
    ¬IsEnd _ v e := by
  obtain ⟨e, he⟩ := exists_iso_line
  refine ⟨head halfLines (lower 5), ⟨s(Iic 0, (Iic 0)ᶜ), Iic 0, ⟨0, Or.inl rfl⟩, rfl⟩, fun h => ?_⟩
  have := (isEnd_iff (A := lower 0) (B := upper 0) compl_Iic.symm rfl).1 h
  rw [head_upper, ← he, ← he, ← he] at this
  rcases this with h | h
  · exact absurd (e.injective h) (by decide)
  · exact absurd (e.injective h) (by decide)

/-! ### The points of a set -/

/-- All edges of the star end at its centre. -/
theorem head_compl_singleton (h : ∀ x y : X, ∃ z, z ≠ x ∧ z ≠ y) (x y : X) :
    head (points X) ⟨{x}ᶜ, x, Or.inr rfl⟩ = head (points X) ⟨{y}ᶜ, y, Or.inr rfl⟩ := by
  by_cases e : x = y
  · subst e
    rfl
  obtain ⟨z, hx, hy⟩ := h x y
  refine Quot.sound (Or.inr ⟨⟨by simpa using e, fun k => hy ?_⟩, ?_⟩)
  · simpa using k (show z ∈ ({x} : Set X)ᶜ from hx)
  · rintro _ ⟨w, rfl | rfl⟩ h₁ h₂
    · left
      rw [compl_compl] at h₁ ⊢
      rw [mem_singleton_iff.1 (h₁ rfl)]
    · right
      rw [mem_singleton_iff.1 (compl_subset_compl.1 h₂ rfl)]

/-- The other ends of the edges of the star are different. -/
theorem head_singleton_injective (h : ∀ x y : X, ∃ z, z ≠ x ∧ z ≠ y) :
    Function.Injective fun x : X => head (points X) ⟨{x}, x, Or.inl rfl⟩ := fun x y e => by
  have : Nontrivial X := ⟨x, (h x x).choose, (h x x).choose_spec.1.symm⟩
  rcases (isNestedFamily_points (G := Unit)).head_eq_iff.1 e with e | ⟨e, -⟩
  · exact singleton_injective (congrArg Subtype.val e)
  · obtain ⟨z, hx, hy⟩ := h x y
    exact absurd (e.1 (show z ∈ ({y} : Set X)ᶜ from hy)) hx

end Published2.NestedSets.Sanity
