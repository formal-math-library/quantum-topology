import Canon.Surface.GluingPattern
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for gluing patterns

* The two patterns that the source names: `Ann = (1, 2)` and `T² ∖ D² = (1, 3, 2, 4)`.
* Rank `0` has exactly one pattern, rank `1` has only `Ann`; `(2, 1)` is not a pattern.
* Two distinct handles of a pattern are in exactly the six relative positions that the source
  lists (linked, nested, unlinked, each with a sign).
* There are `(2 n)! / 2 ^ n` patterns of rank `n`.
-/

namespace Surface.GluingPattern.Sanity

/-- The pattern `Ann = (1, 2)` of rank `1`. -/
def ann : GluingPattern 1 where
  toEquiv :=
    { toFun := Sum.elim (fun _ => 0) (fun _ => 1)
      invFun := ![Sum.inl 0, Sum.inr 0]
      left_inv := by decide
      right_inv := by decide }
  lt' := by decide

/-- The pattern `T² ∖ D² = (1, 3, 2, 4)` of rank `2`. -/
def puncturedTorus : GluingPattern 2 where
  toEquiv :=
    { toFun := Sum.elim ![0, 1] ![2, 3]
      invFun := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]
      left_inv := by decide
      right_inv := by decide }
  lt' := by decide

/-- `Ann` is the tuple `(1, 2)`. -/
theorem ann_apply :
    ann.toEquiv (Sum.inl 0) = 0 ∧ ann.toEquiv (Sum.inr 0) = 1 :=
  ⟨rfl, rfl⟩

/-- `T² ∖ D²` is the tuple `(1, 3, 2, 4)`: the two handles are linked. -/
theorem puncturedTorus_apply :
    puncturedTorus.toEquiv (Sum.inl 0) = 0 ∧ puncturedTorus.toEquiv (Sum.inr 0) = 2 ∧
      puncturedTorus.toEquiv (Sum.inl 1) = 1 ∧ puncturedTorus.toEquiv (Sum.inr 1) = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A pattern with the tuple `(1, 3, 2, 4)` exists. -/
theorem exists_linked :
    ∃ P : GluingPattern 2, P.toEquiv (Sum.inl 0) = 0 ∧ P.toEquiv (Sum.inr 0) = 2 ∧
      P.toEquiv (Sum.inl 1) = 1 ∧ P.toEquiv (Sum.inr 1) = 3 :=
  ⟨puncturedTorus, puncturedTorus_apply⟩

/-- The null pattern: rank `0` has a pattern. -/
theorem nonempty_rank_zero : Nonempty (GluingPattern 0) :=
  ⟨⟨⟨fun x => x.elim Fin.elim0 Fin.elim0, fun x => x.elim0, fun x => x.elim Fin.elim0 Fin.elim0,
    fun x => x.elim0⟩, fun i => i.elim0⟩⟩

/-- The null pattern is the only pattern of rank `0`. -/
theorem subsingleton_rank_zero : Subsingleton (GluingPattern 0) :=
  ⟨fun _ _ => GluingPattern.ext (Equiv.ext fun x => x.elim Fin.elim0 Fin.elim0)⟩

/-- Every pattern of rank `1` is the tuple `(1, 2)`. -/
theorem apply_of_rank_one (P : GluingPattern 1) :
    P.toEquiv (Sum.inl 0) = 0 ∧ P.toEquiv (Sum.inr 0) = 1 := by
  have h := P.lt' 0
  generalize P.toEquiv (Sum.inl 0) = a at h ⊢
  generalize P.toEquiv (Sum.inr 0) = b at h ⊢
  revert a b
  decide

/-- `Ann` is the only pattern of rank `1`. -/
theorem eq_ann (P : GluingPattern 1) : P = ann := by
  refine GluingPattern.ext (Equiv.ext fun x => ?_)
  obtain ⟨h₀, h₁⟩ := apply_of_rank_one P
  rcases x with i | i
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h₀
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h₁

/-- The tuple `(2, 1)` is not a gluing pattern. -/
theorem not_exists_reversed : ¬ ∃ P : GluingPattern 1, P.toEquiv (Sum.inl 0) = 1 := by
  rintro ⟨P, h⟩
  have := (apply_of_rank_one P).1
  rw [h] at this
  exact absurd this (by decide)

/-- Distinct symbols have distinct labels: here, the first ends of two handles. -/
theorem apply_inl_ne (P : GluingPattern 2) :
    P.toEquiv (Sum.inl 0) ≠ P.toEquiv (Sum.inl 1) := by
  intro h
  exact absurd (Sum.inl.inj (P.toEquiv.injective h)) (by decide)

/-- Every label is used: the labels of the four ends of a pattern of rank `2` are all of
`{1, 2, 3, 4}`. -/
theorem exists_apply_eq (P : GluingPattern 2) (k : Fin (2 * 2)) :
    ∃ i : Fin 2, P.toEquiv (Sum.inl i) = k ∨ P.toEquiv (Sum.inr i) = k := by
  obtain ⟨x, rfl⟩ := P.toEquiv.surjective k
  rcases x with i | i
  · exact ⟨i, Or.inl rfl⟩
  · exact ⟨i, Or.inr rfl⟩

/-- Two distinct handles `i`, `j` of a gluing pattern are in exactly one of six relative
positions: linked (`i j i' j'` or `j i j' i'`), nested (`i j j' i'` or `j i i' j'`) or unlinked
(`i i' j j'` or `j j' i i'`). -/
theorem six_positions {n : ℕ} (P : GluingPattern n) {i j : Fin n} (hij : i ≠ j) :
    (P.toEquiv (Sum.inl i) < P.toEquiv (Sum.inl j) ∧
        P.toEquiv (Sum.inl j) < P.toEquiv (Sum.inr i) ∧
        P.toEquiv (Sum.inr i) < P.toEquiv (Sum.inr j)) ∨
      (P.toEquiv (Sum.inl j) < P.toEquiv (Sum.inl i) ∧
        P.toEquiv (Sum.inl i) < P.toEquiv (Sum.inr j) ∧
        P.toEquiv (Sum.inr j) < P.toEquiv (Sum.inr i)) ∨
      (P.toEquiv (Sum.inl i) < P.toEquiv (Sum.inl j) ∧
        P.toEquiv (Sum.inl j) < P.toEquiv (Sum.inr j) ∧
        P.toEquiv (Sum.inr j) < P.toEquiv (Sum.inr i)) ∨
      (P.toEquiv (Sum.inl j) < P.toEquiv (Sum.inl i) ∧
        P.toEquiv (Sum.inl i) < P.toEquiv (Sum.inr i) ∧
        P.toEquiv (Sum.inr i) < P.toEquiv (Sum.inr j)) ∨
      (P.toEquiv (Sum.inl i) < P.toEquiv (Sum.inr i) ∧
        P.toEquiv (Sum.inr i) < P.toEquiv (Sum.inl j) ∧
        P.toEquiv (Sum.inl j) < P.toEquiv (Sum.inr j)) ∨
      (P.toEquiv (Sum.inl j) < P.toEquiv (Sum.inr j) ∧
        P.toEquiv (Sum.inr j) < P.toEquiv (Sum.inl i) ∧
        P.toEquiv (Sum.inl i) < P.toEquiv (Sum.inr i)) := by
  have hi := P.lt' i
  have hj := P.lt' j
  have h₁ : P.toEquiv (Sum.inl i) ≠ P.toEquiv (Sum.inl j) := fun h =>
    hij (Sum.inl.inj (P.toEquiv.injective h))
  have h₂ : P.toEquiv (Sum.inr i) ≠ P.toEquiv (Sum.inr j) := fun h =>
    hij (Sum.inr.inj (P.toEquiv.injective h))
  have h₃ : P.toEquiv (Sum.inl i) ≠ P.toEquiv (Sum.inr j) := fun h =>
    Sum.inl_ne_inr (P.toEquiv.injective h)
  have h₄ : P.toEquiv (Sum.inr i) ≠ P.toEquiv (Sum.inl j) := fun h =>
    Sum.inr_ne_inl (P.toEquiv.injective h)
  generalize P.toEquiv (Sum.inl i) = a at *
  generalize P.toEquiv (Sum.inr i) = a' at *
  generalize P.toEquiv (Sum.inl j) = b at *
  generalize P.toEquiv (Sum.inr j) = b' at *
  rw [Fin.lt_def] at *
  rw [Ne, Fin.ext_iff] at h₁ h₂ h₃ h₄
  omega

/-- The six positions exclude one another: for instance, linked handles are not nested. -/
theorem not_linked_and_nested {n : ℕ} (P : GluingPattern n) (i j : Fin n)
    (h : P.toEquiv (Sum.inl i) < P.toEquiv (Sum.inl j) ∧
      P.toEquiv (Sum.inl j) < P.toEquiv (Sum.inr i) ∧
      P.toEquiv (Sum.inr i) < P.toEquiv (Sum.inr j)) :
    ¬ (P.toEquiv (Sum.inl i) < P.toEquiv (Sum.inl j) ∧
      P.toEquiv (Sum.inl j) < P.toEquiv (Sum.inr j) ∧
      P.toEquiv (Sum.inr j) < P.toEquiv (Sum.inr i)) :=
  fun h' => lt_asymm h.2.2 h'.2.2

/-- Exchange of the two ends of the handles `i` with `b i = true`. -/
def flip {n : ℕ} (b : Fin n → Bool) : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n where
  toFun := Sum.elim (fun i => if b i then Sum.inr i else Sum.inl i)
    (fun i => if b i then Sum.inl i else Sum.inr i)
  invFun := Sum.elim (fun i => if b i then Sum.inr i else Sum.inl i)
    (fun i => if b i then Sum.inl i else Sum.inr i)
  left_inv := by
    rintro (i | i) <;> by_cases h : b i <;> simp [h]
  right_inv := by
    rintro (i | i) <;> by_cases h : b i <;> simp [h]

theorem flip_inl {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    flip b (Sum.inl i) = if b i then Sum.inr i else Sum.inl i :=
  rfl

theorem flip_inr {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    flip b (Sum.inr i) = if b i then Sum.inl i else Sum.inr i :=
  rfl

theorem flip_flip {n : ℕ} (b : Fin n → Bool) (x : Fin n ⊕ Fin n) : flip b (flip b x) = x :=
  (flip b).left_inv x

/-- The handles whose two ends a bijection `e` puts in the wrong order. -/
def reversed {n : ℕ} (e : Fin n ⊕ Fin n ≃ Fin (2 * n)) (i : Fin n) : Bool :=
  decide (e (Sum.inr i) < e (Sum.inl i))

theorem reversed_flip_trans {n : ℕ} (P : GluingPattern n) (b : Fin n → Bool) :
    reversed ((flip b).trans P.toEquiv) = b := by
  funext i
  have h := P.lt' i
  by_cases hb : b i
  · simp [reversed, flip_inl, flip_inr, hb, h]
  · simp [reversed, flip_inl, flip_inr, hb, h.le]

theorem flip_reversed_lt {n : ℕ} (e : Fin n ⊕ Fin n ≃ Fin (2 * n)) (i : Fin n) :
    e (flip (reversed e) (Sum.inl i)) < e (flip (reversed e) (Sum.inr i)) := by
  have hne : e (Sum.inl i) ≠ e (Sum.inr i) := fun h => Sum.inl_ne_inr (e.injective h)
  by_cases h : e (Sum.inr i) < e (Sum.inl i)
  · simp [flip_inl, flip_inr, reversed, h]
  · simp [flip_inl, flip_inr, reversed, h, lt_of_le_of_ne (not_lt.mp h) hne]

/-- A bijection from the symbols to the labels is a gluing pattern preceded by the exchange of
the two ends of some handles, in one way only. -/
def equivProd (n : ℕ) :
    GluingPattern n × (Fin n → Bool) ≃ (Fin n ⊕ Fin n ≃ Fin (2 * n)) where
  toFun x := (flip x.2).trans x.1.toEquiv
  invFun e := (⟨(flip (reversed e)).trans e, flip_reversed_lt e⟩, reversed e)
  left_inv := by
    rintro ⟨P, b⟩
    refine Prod.ext (GluingPattern.ext (Equiv.ext fun x => ?_)) (reversed_flip_trans P b)
    change P.toEquiv (flip b (flip (reversed ((flip b).trans P.toEquiv)) x)) = P.toEquiv x
    rw [reversed_flip_trans, flip_flip]
  right_inv e := by
    refine Equiv.ext fun x => ?_
    change e (flip (reversed e) (flip (reversed e) x)) = e x
    rw [flip_flip]

/-- There are `(2 n)! / 2 ^ n` gluing patterns of rank `n`. -/
theorem card_mul_two_pow (n : ℕ) : Nat.card (GluingPattern n) * 2 ^ n = (2 * n).factorial := by
  have h := Nat.card_congr (equivProd n)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin n → Bool),
    Nat.card_eq_fintype_card (α := Fin n ⊕ Fin n ≃ Fin (2 * n)), Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin,
    Fintype.card_equiv (finSumFinEquiv.trans (finCongr (two_mul n).symm)), Fintype.card_sum,
    Fintype.card_fin, ← two_mul] at h
  exact h

/-- There are six gluing patterns of rank `2`, one for each relative position of two handles. -/
theorem card_rank_two : Nat.card (GluingPattern 2) = 6 := by
  have h : Nat.card (GluingPattern 2) * 4 = 24 := card_mul_two_pow 2
  omega

end Surface.GluingPattern.Sanity
