/-
Tests for domains between grid states.
-/
import Canon.Grid.Rect
import Canon.Lemmas.Grid.GradingRect
import Canon.Published3.Grid.StateDomain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for domains between grid states

* An empty rectangle from `x` to `y` is a domain from `x` to `y`, and none from `y` to `x`.
* Domains are composed by addition, the columns and rows of the torus are domains from a state to
  itself, a single square is not, and the final state is determined by the domain and the initial
  state.
* There is a domain between any two states, and two domains between the same states differ by
  columns and rows of the torus.
* The Alexander function changes across a domain by the decorations that it contains.
-/

namespace Published3.Grid.StateDomainSanity

open Finset

variable {n : ℕ}

/-- The circle before the circle `i`. -/
theorem val_symm (i : Fin n) : (((finRotate n).symm i : Fin n) : ℕ) + 1 = i ∨
    (i : ℕ) = 0 ∧ (((finRotate n).symm i : Fin n) : ℕ) + 1 = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  obtain ⟨j, rfl⟩ := (finRotate (m + 1)).surjective i
  rw [Equiv.symm_apply_apply, coe_finRotate]
  split_ifs with h
  · simp [h]
  · simp

/-- Whether the circle `i` and the one before it are on an arc. -/
theorem ite_symm_sub_ite {a b : Fin n} (hab : a ≠ b) (i : Fin n) :
    (if Grid.InArc a b ((finRotate n).symm i) then 1 else 0) - (if Grid.InArc a b i then 1 else 0) =
      (if i = b then 1 else 0) - (if i = a then 1 else 0 : ℤ) := by
  have h := val_symm i
  have h1 := Fin.val_ne_of_ne hab
  simp only [Grid.InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff]
  split_ifs <;> omega

/-- The chain of a rectangle is a product of two functions, of the column and of the row. -/
theorem chain_eq (r : Grid.RectB n) (i j : Fin n) :
    r.chain (i, j) = (if Grid.InArc r.left r.right i then 1 else 0) *
      if Grid.InArc r.bottom r.top j then 1 else 0 := by
  simp only [Grid.RectB.chain, ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

/-- An empty rectangle is a domain from its initial to its final state. -/
theorem isDomain_rect (r : Grid.EmptyRectB n) : IsDomain r.src r.tgt r.rect.chain := by
  intro i j
  have h1 := ite_symm_sub_ite r.rect.left_ne_right i
  have h2 := ite_symm_sub_ite r.rect.bottom_ne_top j
  have h3 : horizontalBoundary r.rect.chain ((finRotate n).symm i) j -
      horizontalBoundary r.rect.chain i j =
        ((if i = r.rect.left then 1 else 0) - (if i = r.rect.right then 1 else 0)) *
          ((if j = r.rect.top then 1 else 0) - (if j = r.rect.bottom then 1 else 0)) := by
    simp only [horizontalBoundary, chain_eq]
    linear_combination (-((if j = r.rect.top then 1 else 0) - if j = r.rect.bottom then 1 else 0)) *
      h1 - ((if Grid.InArc r.rect.left r.rect.right ((finRotate n).symm i) then 1 else 0) -
        if Grid.InArc r.rect.left r.rect.right i then 1 else 0) * h2
  rw [h3]
  have hlr := r.rect.left_ne_right
  by_cases hl : i = r.rect.left
  · simp [hl, hlr, r.tgt_left, r.src_left, eq_comm]
  · by_cases hr : i = r.rect.right
    · simp [hr, hlr.symm, r.tgt_right, r.src_right, eq_comm]
    · simp [hl, hr, r.agree i hl hr]

/-- The final state of a domain is determined by the domain and its initial state. -/
theorem eq_of_isDomain {x y z : Grid.State n} {p : Fin n × Fin n → ℤ} (hy : IsDomain x y p)
    (hz : IsDomain x z p) : y = z := by
  ext1 i
  have h := (hy i (y i)).symm.trans (hz i (y i))
  by_contra hne
  simp [Ne.symm hne] at h

/-- An empty rectangle is not a domain from its final to its initial state. -/
theorem not_isDomain_rect (r : Grid.EmptyRectB n) : ¬ IsDomain r.tgt r.src r.rect.chain := by
  intro h
  have h1 := (h r.rect.left r.rect.bottom).symm.trans (isDomain_rect r r.rect.left r.rect.bottom)
  simp [r.src_left, r.tgt_left, r.rect.bottom_ne_top.symm] at h1

/-- Domains are composed by addition. -/
theorem isDomain_add {x y z : Grid.State n} {p q : Fin n × Fin n → ℤ} (hp : IsDomain x y p)
    (hq : IsDomain y z q) : IsDomain x z (p + q) := by
  intro i j
  have h1 := hp i j
  have h2 := hq i j
  simp only [horizontalBoundary, Pi.add_apply] at h1 h2 ⊢
  linarith

/-- The column `c` of the torus is a domain from every state to itself. -/
theorem isDomain_column (x : Grid.State n) (c : Fin n) :
    IsDomain x x fun p => if p.1 = c then 1 else 0 := by
  intro i j
  simp [horizontalBoundary]

/-- The row `c` of the torus is a domain from every state to itself. -/
theorem isDomain_row (x : Grid.State n) (c : Fin n) :
    IsDomain x x fun p => if p.2 = c then 1 else 0 := by
  intro i j
  simp [horizontalBoundary]

/-- There is a domain between any two states. -/
theorem exists_isDomain (x y : Grid.State n) : ∃ p, IsDomain x y p := by
  refine ⟨fun p => ∑ k with k ≤ p.1, ((if x k ≤ p.2 then 1 else 0) - if y k ≤ p.2 then 1 else 0),
    fun i j => ?_⟩
  have h1 : ∀ i, horizontalBoundary (fun p => ∑ k with k ≤ p.1,
      ((if x k ≤ p.2 then 1 else 0) - if y k ≤ p.2 then 1 else 0)) i j =
        ∑ k with k ≤ i, ((if x k = j then 1 else 0) - if y k = j then 1 else 0) := fun i => by
    rw [horizontalBoundary, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have h := val_symm j
    have hx := (x k).isLt
    have hy := (y k).isLt
    simp only [Fin.le_def, Fin.ext_iff]
    split_ifs <;> omega
  rw [h1, h1]
  rcases val_symm i with h | ⟨h0, h⟩
  · have h2 : univ.filter (· ≤ i) = insert i (univ.filter (· ≤ (finRotate n).symm i)) := by
      ext k
      simp only [mem_filter_univ, mem_insert, Fin.le_def, Fin.ext_iff]
      omega
    have h3 : i ∉ univ.filter (· ≤ (finRotate n).symm i) := by
      simp only [mem_filter_univ, Fin.le_def]
      omega
    rw [h2, sum_insert h3]
    ring
  · have h2 : univ.filter (· ≤ i) = {i} := by
      ext k
      simp only [mem_filter_univ, mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    have h3 : univ.filter (· ≤ (finRotate n).symm i) = univ := by
      ext k
      have hk := k.isLt
      simp only [mem_filter_univ, mem_univ, iff_true, Fin.le_def]
      omega
    have h4 : ∀ z : Grid.State n, ∑ k, (if z k = j then 1 else 0 : ℤ) = 1 := fun z => by
      simp_rw [← Equiv.eq_symm_apply]
      simp
    rw [h2, h3, sum_singleton, sum_sub_distrib, h4, h4]
    ring

/-- A function that takes the same value at every circle and at the one before it is constant. -/
theorem eq_of_symm {α : Type*} {f : Fin n → α} (h : ∀ i, f ((finRotate n).symm i) = f i)
    (i j : Fin n) : f i = f j := by
  have h0 : ∀ (m : ℕ) (i j : Fin n), (i : ℕ) = m → (j : ℕ) = 0 → f i = f j := by
    intro m
    induction m with
    | zero => exact fun i j hi hj => congrArg f (Fin.ext (hi.trans hj.symm))
    | succ m ih =>
      intro i j hi hj
      rw [← h i]
      refine ih _ j ?_ hj
      rcases val_symm i with h' | h' <;> omega
  exact (h0 _ i ⟨0, i.pos⟩ rfl rfl).trans (h0 _ j ⟨0, i.pos⟩ rfl rfl).symm

/-- Two domains from `x` to `y` differ by a combination of columns and rows of the torus. -/
theorem exists_sub_eq {x y : Grid.State n} {p q : Fin n × Fin n → ℤ} (hp : IsDomain x y p)
    (hq : IsDomain x y q) : ∃ a b : Fin n → ℤ, ∀ i j, p (i, j) - q (i, j) = a i + b j := by
  cases n with
  | zero => exact ⟨0, 0, fun i => i.elim0⟩
  | succ m =>
    have h : ∀ i j, p (i, j) - q (i, j) -
        (p (i, (finRotate _).symm j) - q (i, (finRotate _).symm j)) =
          p (0, j) - q (0, j) - (p (0, (finRotate _).symm j) - q (0, (finRotate _).symm j)) :=
      fun i j => eq_of_symm (f := fun i => p (i, j) - q (i, j) -
        (p (i, (finRotate _).symm j) - q (i, (finRotate _).symm j))) (fun i => by
          have := (hp i j).trans (hq i j).symm
          simp only [horizontalBoundary] at this
          linarith) i 0
    refine ⟨fun i => p (i, 0) - q (i, 0) - (p (0, 0) - q (0, 0)), fun j => p (0, j) - q (0, j),
      fun i j => ?_⟩
    have h3 := eq_of_symm (f := fun j => p (i, j) - q (i, j) - (p (0, j) - q (0, j)))
      (fun j => by linarith [h i j]) j 0
    linarith

/-- A single square is no domain from a grid state to itself, on a grid with at least two
circles. -/
theorem not_isDomain_single (hn : 2 ≤ n) (x : Grid.State n) (s : Fin n × Fin n) :
    ¬ IsDomain x x (Pi.single s 1) := by
  intro h
  obtain ⟨i, j⟩ := s
  have h1 := h i j
  have hi := val_symm i
  have hj := val_symm j
  have hi' := i.isLt
  have hj' := j.isLt
  simp only [horizontalBoundary] at h1
  generalize (finRotate n).symm i = i' at h1 hi
  generalize (finRotate n).symm j = j' at h1 hj
  have hii : i' ≠ i := fun h => by rw [h] at hi; omega
  have hjj : j' ≠ j := fun h => by rw [h] at hj; omega
  simp [hii, hjj] at h1

/-- Two neighbouring vertical circles carry the sides of an empty rectangle that starts at a given
grid state. -/
theorem exists_emptyRect {m : ℕ} (x : Grid.State (m + 1)) (i : Fin m) :
    ∃ r : Grid.EmptyRectB (m + 1), r.src = x ∧ r.tgt = x * Equiv.swap i.castSucc i.succ := by
  have h : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  refine ⟨⟨x, x * Equiv.swap i.castSucc i.succ, ⟨i.castSucc, i.succ, x i.castSucc, x i.succ, h,
    x.injective.ne h⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · simp
  · simp
  · exact fun j h1 h2 => congrArg x (Equiv.swap_apply_of_ne_of_ne h1 h2)
  · intro j hj
    simp only [Grid.InOpenArc, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hj
    omega

/-- **The Alexander function across a domain.**  For every domain from `x` to `y` and every
component of the link, the Alexander function drops by the number of the `X`s of the component less
that of its `O`s, each counted with the coefficient of its square. -/
theorem alexander_sub_alexander (G : Grid.Diagram n) {x y : Grid.State n} {p : Fin n × Fin n → ℤ}
    (hp : IsDomain x y p) (c : G.Component) : G.alexander x c - G.alexander y c =
      ((∑ i ∈ G.columns c, (p (i, G.X i) - p (i, G.O i)) : ℤ) : ℚ) := by
  obtain ⟨q, hq, hc⟩ : ∃ q, IsDomain x y q ∧ G.alexander x c - G.alexander y c =
      ((∑ i ∈ G.columns c, (q (i, G.X i) - q (i, G.O i)) : ℤ) : ℚ) := by
    cases n with
    | zero =>
      rw [Subsingleton.elim x y]
      exact ⟨0, fun i => i.elim0, by simp⟩
    | succ m =>
      obtain ⟨w, rfl⟩ : ∃ w, y = x * w := ⟨x⁻¹ * y, by simp⟩
      have hw : w ∈ Submonoid.closure
          (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        exact Submonoid.mem_top w
      clear hp
      induction hw using Submonoid.closure_induction_right with
      | one => exact ⟨0, fun i j => by simp [horizontalBoundary], by simp⟩
      | mul_right w hw s hs ih =>
        obtain ⟨i, rfl⟩ := hs
        obtain ⟨q, hq, hc⟩ := ih
        obtain ⟨r, h1, h2⟩ := exists_emptyRect (x * w) i
        have h3 := G.alexander_src_sub_tgt r c
        have h4 := isDomain_rect r
        rw [h1, h2, mul_assoc] at h3 h4
        refine ⟨q + r.rect.chain, isDomain_add hq h4, ?_⟩
        rw [← sub_add_sub_cancel _ (G.alexander (x * w) c), hc, h3, ← Int.cast_add,
          ← sum_add_distrib]
        exact congrArg _ (sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring)
  obtain ⟨a, b, hab⟩ := exists_sub_eq hp hq
  rw [hc]
  have h : ∑ i ∈ G.columns c, (b (G.X i) - b (G.O i)) = 0 := by
    rw [sum_sub_distrib, G.sum_columns_O_eq_sum_columns_X c b, sub_self]
  congr 1
  rw [← add_zero (∑ i ∈ G.columns c, (q (i, G.X i) - q (i, G.O i))), ← h, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by linarith [hab i (G.X i), hab i (G.O i)]

end Published3.Grid.StateDomainSanity
