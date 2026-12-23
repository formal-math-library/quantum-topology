import Canon.Other.Proofs.Lemmas.Subfactor.IndexGap.WeightSequence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

/-!
# Weighted graphs sorted by levels

The principal graph of a row, seen level by level: finitely many vertices at each level, edges
between neighbouring levels, every vertex reached from below, and weights at least one forming an
eigenvector with eigenvalue `δ`. The square sums of the numbers of ascending walks and the
weighted sums of these numbers obey simple recursions along the initial chain.
-/

open Finset

namespace Canon.Subfactor.IndexGap

universe u

/-- A connected graph sorted by the distance from a root, with an eigenvector of weights at least
one and eigenvalue `δ`. -/
structure LevelGraph (δ : ℝ) : Type (u + 1) where
  /-- The vertices of a level. -/
  V : ℕ → Type u
  [fintype : ∀ k, Fintype (V k)]
  /-- The root. -/
  root : V 0
  eq_root : ∀ x, x = root
  /-- The edges between a level and the next. -/
  edge : ∀ k, V k → V (k + 1) → ℕ
  exists_lower : ∀ k (y : V (k + 1)), ∃ x, edge k x y ≠ 0
  /-- The weights. -/
  weight : ∀ k, V k → ℝ
  one_le_weight : ∀ k x, 1 ≤ weight k x
  weight_root : weight 0 root = 1
  eigen_root : δ = ∑ y, (edge 0 root y : ℝ) * weight 1 y
  eigen_succ : ∀ k y, δ * weight (k + 1) y =
    (∑ x, (edge k x y : ℝ) * weight k x) + ∑ z, (edge (k + 1) y z : ℝ) * weight (k + 2) z

namespace LevelGraph

variable {δ : ℝ} (G : LevelGraph.{u} δ)

instance (k : ℕ) : Fintype (G.V k) := G.fintype k

/-- The number of walks of length `k` from the root to a vertex at level `j`. -/
def walk : ℕ → ∀ j, G.V j → ℕ
  | 0, 0, _ => 1
  | 0, _ + 1, _ => 0
  | k + 1, 0, x => ∑ z, G.edge 0 x z * walk k 1 z
  | k + 1, j + 1, y => (∑ x, G.edge j x y * walk k j x) + ∑ z, G.edge (j + 1) y z * walk k (j + 2) z

/-- The number of ascending walks from the root. -/
def first (j : ℕ) (x : G.V j) : ℕ := G.walk j j x

/-- The sum of the squares of the ascending walk numbers of a level. -/
def rank (j : ℕ) : ℕ := ∑ x, G.first j x ^ 2

/-- The weights of a level counted with ascending walks. -/
def mass (j : ℕ) : ℝ := ∑ x, (G.first j x : ℝ) * G.weight j x

/-- The walks of length `k` to a level counted with ascending walks. -/
def levelWalk (k j : ℕ) : ℕ := ∑ x, G.first j x * G.walk k j x

/-- The dimension predicted by the walks of length `2 k`. -/
def dim (k : ℕ) : ℕ := ∑ j ∈ range (k + 1), ∑ x, G.walk k j x ^ 2

/-- No walk climbs more levels than it has steps. -/
theorem walk_eq_zero : ∀ (k j : ℕ) (x : G.V j), k < j → G.walk k j x = 0
  | 0, j + 1, x, _ => rfl
  | k + 1, j + 1, y, hj => by
    simp [walk, walk_eq_zero k j _ (show k < j by omega),
      walk_eq_zero k (j + 2) _ (show k < j + 2 by omega)]

/-- One ascending walk ends at the root. -/
theorem first_zero (x : G.V 0) : G.first 0 x = 1 := rfl

/-- A walk to a level above the root arrives from below or from above. -/
theorem walk_succ_succ (k j : ℕ) (y : G.V (j + 1)) :
    G.walk (k + 1) (j + 1) y =
      (∑ x, G.edge j x y * G.walk k j x) + ∑ z, G.edge (j + 1) y z * G.walk k (j + 2) z := rfl

/-- The recursion for the ascending walks. -/
theorem first_succ (j : ℕ) (y : G.V (j + 1)) :
    G.first (j + 1) y = ∑ x, G.edge j x y * G.first j x := by
  simp [first, walk, G.walk_eq_zero j (j + 2) _ (by omega)]

/-- Every vertex is reached by an ascending walk. -/
theorem one_le_first : ∀ (j : ℕ) (x : G.V j), 1 ≤ G.first j x
  | 0, x => le_of_eq rfl
  | j + 1, y => by
    obtain ⟨x, hx⟩ := G.exists_lower j y
    rw [G.first_succ]
    exact (Nat.one_le_iff_ne_zero.2 (mul_ne_zero hx (by have := one_le_first j x; omega))).trans
      (single_le_sum (f := fun x => G.edge j x y * G.first j x) (fun _ _ => Nat.zero_le _)
        (mem_univ x))

/-- The square of an ascending walk number is at most the rank of its level. -/
theorem first_sq_le (j : ℕ) (x : G.V j) : G.first j x ^ 2 ≤ G.rank j :=
  single_le_sum (f := fun x => G.first j x ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ x)

/-- A level has at most as many vertices as its rank. -/
theorem card_le_rank (j : ℕ) : Fintype.card (G.V j) ≤ G.rank j := by
  rw [rank, ← Finset.card_univ, Finset.card_eq_sum_ones]
  exact sum_le_sum fun x _ => Nat.one_le_pow _ _ (G.one_le_first j x)

/-- The rank of the bottom level is one. -/
theorem rank_zero : G.rank 0 = 1 := by
  rw [rank, show (univ : Finset (G.V 0)) = {G.root} from
    eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun x _ => G.eq_root x⟩, sum_singleton]
  rfl

/-- Weighted sizes are non-negative. -/
theorem mass_nonneg (j : ℕ) : 0 ≤ G.mass j :=
  sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (G.one_le_weight j x))

/-- The weighted size of a level bounds its ascending walks. -/
theorem sum_first_le_mass (j : ℕ) : ((∑ x, G.first j x : ℕ) : ℝ) ≤ G.mass j := by
  rw [Nat.cast_sum]
  exact sum_le_sum fun x _ => le_mul_of_one_le_right (Nat.cast_nonneg _) (G.one_le_weight j x)

/-- A level of weighted size less than one is empty. -/
theorem isEmpty_of_mass_lt_one {j : ℕ} (h : G.mass j < 1) : IsEmpty (G.V j) := by
  refine ⟨fun x => absurd ((G.sum_first_le_mass j).trans_lt h) (not_lt.2 ?_)⟩
  exact_mod_cast (G.one_le_first j x).trans
    (single_le_sum (f := G.first j) (fun _ _ => Nat.zero_le _) (mem_univ x))

/-- A weighted size less than one is zero. -/
theorem mass_eq_zero_of_lt_one {j : ℕ} (h : G.mass j < 1) : G.mass j = 0 := by
  have := G.isEmpty_of_mass_lt_one h
  simp [mass]

/-- An empty level has rank zero. -/
theorem rank_eq_zero_of_isEmpty (j : ℕ) [IsEmpty (G.V j)] : G.rank j = 0 := by simp [rank]

/-- A level of rank one is a single simple vertex. -/
theorem exists_unique_of_rank_eq_one {j : ℕ} (h : G.rank j = 1) :
    ∃ x, (∀ y, y = x) ∧ G.first j x = 1 := by
  have hle := h ▸ G.card_le_rank j
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero (show G.rank j ≠ 0 by omega)
  have := Fintype.card_le_one_iff.1 hle
  refine ⟨x, fun y => this y x, ?_⟩
  have h1 := h ▸ G.first_sq_le j x
  nlinarith [G.one_le_first j x]

/-- A level of rank two is a pair of simple vertices. -/
theorem exists_pair_of_rank_eq_two {j : ℕ} (h : G.rank j = 2) :
    ∃ x y : G.V j, x ≠ y ∧ (∀ z, z = x ∨ z = y) ∧ ∀ z, G.first j z = 1 := by
  classical
  have h1 : ∀ z, G.first j z = 1 := fun z => by
    nlinarith [h ▸ G.first_sq_le j z, G.one_le_first j z]
  have hc : Fintype.card (G.V j) = 2 := by
    rw [← h, rank, sum_congr rfl fun z _ => by rw [h1, one_pow], card_univ.symm,
      card_eq_sum_ones]
  obtain ⟨x, y, hxy, huniv⟩ := card_eq_two.1 (card_univ.trans hc)
  exact ⟨x, y, hxy, fun z => by simpa [huniv] using mem_univ z, h1⟩

/-- The ascending walks to level one are the edges at the root. -/
theorem first_one (y : G.V 1) : G.first 1 y = G.edge 0 G.root y := by
  rw [G.first_succ, show (univ : Finset (G.V 0)) = {G.root} from
    eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun x _ => G.eq_root x⟩, sum_singleton,
    G.first_zero, mul_one]

/-- The weighted size of the bottom level is one. -/
theorem mass_zero : G.mass 0 = 1 := by
  rw [mass, show (univ : Finset (G.V 0)) = {G.root} from
    eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun x _ => G.eq_root x⟩, sum_singleton,
    G.first_zero, Nat.cast_one, one_mul, G.weight_root]

/-- The weighted size of level one is the eigenvalue. -/
theorem mass_one : G.mass 1 = δ := by
  simp only [mass, G.first_one]
  exact G.eigen_root.symm

/-- The eigenvector equations of a level, added up along the ascending walks. -/
theorem delta_mul_mass (j : ℕ) : δ * G.mass (j + 1) =
    (∑ y, (G.first (j + 1) y : ℝ) * ∑ x, (G.edge j x y : ℝ) * G.weight j x) + G.mass (j + 2) := by
  have h : G.mass (j + 2) =
      ∑ y, (G.first (j + 1) y : ℝ) * ∑ z, (G.edge (j + 1) y z : ℝ) * G.weight (j + 2) z := by
    simp only [mass, G.first_succ (j + 1), Nat.cast_sum, Nat.cast_mul, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  rw [h, mass, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by rw [← mul_add, ← G.eigen_succ]; ring

/-- Above a level with a single simple vertex the weighted sizes follow the chain recursion. -/
theorem delta_mul_mass_of_rank_eq_one {j : ℕ} (h : G.rank j = 1) :
    δ * G.mass (j + 1) = G.rank (j + 1) * G.mass j + G.mass (j + 2) := by
  obtain ⟨x, hx, hx1⟩ := G.exists_unique_of_rank_eq_one h
  have hu : (univ : Finset (G.V j)) = {x} :=
    eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun y _ => hx y⟩
  have hf : ∀ y, G.first (j + 1) y = G.edge j x y := fun y => by
    simp [G.first_succ, hu, hx1]
  have hm : G.mass j = G.weight j x := by simp [mass, hu, hx1]
  rw [G.delta_mul_mass, hm, hu, rank, Nat.cast_sum, sum_mul]
  refine congrArg (· + G.mass (j + 2)) (sum_congr rfl fun y _ => ?_)
  rw [sum_singleton, hf, Nat.cast_pow]
  ring

/-- No counted walk climbs more levels than it has steps. -/
theorem levelWalk_eq_zero {k j : ℕ} (h : k < j) : G.levelWalk k j = 0 := by
  simp [levelWalk, G.walk_eq_zero k j _ h]

/-- The walks straight up to a level count its rank. -/
theorem levelWalk_self (j : ℕ) : G.levelWalk j j = G.rank j :=
  sum_congr rfl fun _ _ => (sq _).symm

/-- A walk returns to the root from level one. -/
theorem levelWalk_succ_zero (k : ℕ) : G.levelWalk (k + 1) 0 = G.levelWalk k 1 := by
  simp only [levelWalk, walk, G.first_one, G.first_zero, one_mul]
  rw [show (univ : Finset (G.V 0)) = {G.root} from
    eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun x _ => G.eq_root x⟩, sum_singleton]

/-- Above a level with a single simple vertex the walks follow the chain recursion. -/
theorem levelWalk_succ {j : ℕ} (h : G.rank j = 1) (k : ℕ) :
    G.levelWalk (k + 1) (j + 1) = G.rank (j + 1) * G.levelWalk k j + G.levelWalk k (j + 2) := by
  obtain ⟨x, hx, hx1⟩ := G.exists_unique_of_rank_eq_one h
  have hu : (univ : Finset (G.V j)) = {x} :=
    eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun y _ => hx y⟩
  have hf : ∀ y, G.first (j + 1) y = G.edge j x y := fun y => by
    simp [G.first_succ, hu, hx1]
  have h2 : G.levelWalk k (j + 2) =
      ∑ y, G.first (j + 1) y * ∑ z, G.edge (j + 1) y z * G.walk k (j + 2) z := by
    simp only [levelWalk, G.first_succ (j + 1), sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  rw [h2, levelWalk, rank, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [walk, levelWalk, hu, sum_singleton, hx1, hf]
  ring

/-- On a single simple vertex the walk numbers are the counted walks. -/
theorem sum_sq_walk_of_rank_eq_one {j : ℕ} (h : G.rank j = 1) (k : ℕ) :
    ∑ x, G.walk k j x ^ 2 = G.levelWalk k j ^ 2 := by
  obtain ⟨x, hx, hx1⟩ := G.exists_unique_of_rank_eq_one h
  have hu : (univ : Finset (G.V j)) = {x} :=
    eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun y _ => hx y⟩
  simp [levelWalk, hu, hx1]

/-- The chain weights up to one level beyond the chain. -/
theorem mass_eq_of_chain {c : ℕ → ℝ} (hc : IsChainWeight c δ) {n : ℕ}
    (hG : ∀ j ≤ n, G.rank j = 1) : ∀ j ≤ n + 1, G.mass j = c j
  | 0, _ => by rw [G.mass_zero, hc.zero]
  | 1, _ => by rw [G.mass_one, hc.one]
  | j + 2, hj => by
    have h := G.delta_mul_mass_of_rank_eq_one (hG j (by omega))
    rw [hG (j + 1) (by omega), Nat.cast_one, one_mul, mass_eq_of_chain hc hG j (by omega),
      mass_eq_of_chain hc hG (j + 1) (by omega)] at h
    linarith [hc.succ_succ j]

/-- The top of a chain has the chain weight. -/
theorem weight_eq_of_chain {c : ℕ → ℝ} (hc : IsChainWeight c δ) {n : ℕ}
    (hG : ∀ j ≤ n, G.rank j = 1) (x : G.V n) : G.weight n x = c n := by
  obtain ⟨y, hy, hy1⟩ := G.exists_unique_of_rank_eq_one (hG n le_rfl)
  have h := G.mass_eq_of_chain hc hG n (by omega)
  rw [mass, show (univ : Finset (G.V n)) = {y} from
    eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun z _ => hy z⟩, sum_singleton, hy1,
    Nat.cast_one, one_mul] at h
  rw [hy x, h]

/-- Two graphs with the same chain have the same walks to it. -/
theorem levelWalk_eq_of_rank_eq (H : LevelGraph.{u} δ) {m : ℕ} (hG : ∀ j < m, G.rank j = 1)
    (hGH : ∀ j ≤ m, H.rank j = G.rank j) :
    ∀ k ≤ m + 1, ∀ j ≤ m, G.levelWalk k j = H.levelWalk k j
  | 0, _, 0, _ => by rw [G.levelWalk_self, H.levelWalk_self, G.rank_zero, H.rank_zero]
  | 0, _, j + 1, _ => by rw [G.levelWalk_eq_zero (by omega), H.levelWalk_eq_zero (by omega)]
  | k + 1, hk, j, hj => by
    have ih : ∀ i, G.levelWalk k i = H.levelWalk k i := fun i => by
      rcases le_or_gt i m with hi | hi
      · exact levelWalk_eq_of_rank_eq H hG hGH k (by omega) i hi
      · rw [G.levelWalk_eq_zero (by omega), H.levelWalk_eq_zero (by omega)]
    cases j with
    | zero => rw [G.levelWalk_succ_zero, H.levelWalk_succ_zero, ih]
    | succ j =>
      rw [G.levelWalk_succ (hG j (by omega)),
        H.levelWalk_succ ((hGH j (by omega)).trans (hG j (by omega))), ih, ih,
        hGH (j + 1) hj]

end LevelGraph

end Canon.Subfactor.IndexGap
