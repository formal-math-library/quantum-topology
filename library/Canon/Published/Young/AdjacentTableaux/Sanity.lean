import Canon.Published.Young.AdjacentTableaux
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Fin.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith

/-!
# Tests for adjacent standard tableaux

* Adjacency is symmetric, and no tableau is adjacent to itself.
* The three standard tableaux of the diagram `(3, 1)` form a path, the two of the diagram `(2, 2)` are
  adjacent, and the six of a shape with three cells in different rows and columns form a cycle.
* Two consecutive numbers of a standard tableau can be exchanged exactly when they lie in different
  rows and in different columns.
* Any two standard tableaux of one shape are joined by a chain of adjacent ones.
-/

namespace Published.Young.AdjacentTableauxSanity

variable {D : Finset (ℕ × ℕ)} {m : ℕ}

/-- Adjacency is symmetric. -/
theorem isAdjacent_comm (t u : StandardTableau D m) : IsAdjacent t u ↔ IsAdjacent u t := by
  have h (t u : StandardTableau D m) : IsAdjacent t u → IsAdjacent u t := by
    rintro ⟨i, j, hij, h⟩
    refine ⟨i, j, hij, ?_⟩
    rw [h]
    ext c
    simp
  exact ⟨h t u, h u t⟩

/-- No standard tableau is adjacent to itself. -/
theorem not_isAdjacent_self (t : StandardTableau D m) : ¬ IsAdjacent t t := by
  rintro ⟨i, j, hij, h⟩
  have h1 := congrArg (fun e => e (t.1.symm i)) h
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] at h1
  omega

/-- The diagram `(3, 1)` has the standard tableaux with the rows `0 1 2 / 3`, `0 1 3 / 2` and
`0 2 3 / 1`. The second is adjacent to the other two, which are not adjacent. -/
theorem exists_hook :
    ∃ t u v : StandardTableau {(0, 0), (0, 1), (0, 2), (1, 0)} 4,
      (t.1.symm 3 : ℕ × ℕ) = (1, 0) ∧ (u.1.symm 2 : ℕ × ℕ) = (1, 0) ∧
        (v.1.symm 1 : ℕ × ℕ) = (1, 0) ∧
          IsAdjacent t u ∧ IsAdjacent u v ∧ ¬ IsAdjacent t v := by
  decide +kernel

/-- The two standard tableaux of the diagram `(2, 2)` are adjacent. -/
theorem isAdjacent_square (t u : StandardTableau {(0, 0), (0, 1), (1, 0), (1, 1)} 4) (h : t ≠ u) :
    IsAdjacent t u := by
  revert t u
  decide +kernel

/-- A single row has only one standard tableau, which is not adjacent to itself. -/
theorem not_isAdjacent_row (t u : StandardTableau {(0, 0), (0, 1)} 2) : ¬ IsAdjacent t u := by
  revert t u
  decide +kernel

/-- Only consecutive numbers are exchanged: of the six standard tableaux of a shape whose three cells
lie in different rows and columns, each is adjacent to two others. -/
theorem card_isAdjacent_antidiagonal (t : StandardTableau {(0, 2), (1, 1), (2, 0)} 3) :
    Fintype.card {u : StandardTableau {(0, 2), (1, 1), (2, 0)} 3 // IsAdjacent t u} = 2 := by
  revert t
  decide +kernel

/-- Exchanging two consecutive numbers keeps the order of all other pairs. -/
theorem swap_lt_swap {i j x y : Fin m} (hij : (j : ℕ) = i + 1) (hxy : x < y)
    (h : ¬ (x = i ∧ y = j)) : Equiv.swap i j x < Equiv.swap i j y := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> omega

/-- Two consecutive numbers of a standard tableau can be exchanged, to give an adjacent tableau,
exactly when they lie in different rows and in different columns. -/
theorem exists_isAdjacent_iff (t : StandardTableau D m) {i j : Fin m} (hij : (j : ℕ) = i + 1) :
    (∃ u : StandardTableau D m, IsAdjacent t u ∧ u.1 (t.1.symm i) = j) ↔
      (t.1.symm i).1.1 ≠ (t.1.symm j).1.1 ∧ (t.1.symm i).1.2 ≠ (t.1.symm j).1.2 := by
  have hlt : t.1 (t.1.symm i) < t.1 (t.1.symm j) := by simp only [Equiv.apply_symm_apply]; omega
  constructor
  · rintro ⟨u, ⟨i', j', hij', hu⟩, h⟩
    have h1 : u.1 (t.1.symm j) < u.1 (t.1.symm i) := by
      rw [hu, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.swap_apply_def] at h
      rw [hu, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Equiv.swap_apply_def, Equiv.swap_apply_def]
      split_ifs at h ⊢ <;> omega
    constructor <;> intro hrow
    · rcases lt_trichotomy (t.1.symm i).1.2 (t.1.symm j).1.2 with hc | hc | hc
      · exact lt_asymm h1 (u.2.1 _ _ hrow hc)
      · exact hlt.ne (congrArg t.1 (Subtype.ext (Prod.ext hrow hc)))
      · exact lt_asymm hlt (t.2.1 _ _ hrow.symm hc)
    · rcases lt_trichotomy (t.1.symm i).1.1 (t.1.symm j).1.1 with hc | hc | hc
      · exact lt_asymm h1 (u.2.2 _ _ hrow hc)
      · exact hlt.ne (congrArg t.1 (Subtype.ext (Prod.ext hc hrow)))
      · exact lt_asymm hlt (t.2.2 _ _ hrow.symm hc)
  · rintro ⟨hr, hc⟩
    have key (c d : D) (h1 : t.1 c < t.1 d) (h2 : c.1.1 = d.1.1 ∨ c.1.2 = d.1.2) :
        t.1.trans (Equiv.swap i j) c < t.1.trans (Equiv.swap i j) d := by
      refine swap_lt_swap hij h1 fun ⟨h3, h4⟩ => ?_
      rw [← h3, ← h4, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hr hc
      exact h2.elim hr hc
    exact ⟨⟨_, fun c d h1 h2 => key c d (t.2.1 c d h1 h2) (.inl h1),
      fun c d h1 h2 => key c d (t.2.2 c d h1 h2) (.inr h1)⟩, ⟨i, j, hij, rfl⟩, by simp⟩

/-- A standard tableau stays standard when two consecutive numbers are exchanged that are in the
opposite order in another standard tableau of the same shape. -/
theorem isStandard_trans_swap (t u : StandardTableau D m) {i j : Fin m} (hij : (j : ℕ) = i + 1)
    (h : u.1 (t.1.symm j) < u.1 (t.1.symm i)) : IsStandard (t.1.trans (Equiv.swap i j)) := by
  have key (c d : D) (h1 : t.1 c < t.1 d) (h2 : u.1 c < u.1 d) :
      t.1.trans (Equiv.swap i j) c < t.1.trans (Equiv.swap i j) d := by
    refine swap_lt_swap hij h1 fun ⟨hc, hd⟩ => ?_
    rw [← hc, ← hd, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    exact lt_asymm h h2
  exact ⟨fun c d h1 h2 => key c d (t.2.1 c d h1 h2) (u.2.1 c d h1 h2),
    fun c d h1 h2 => key c d (t.2.2 c d h1 h2) (u.2.2 c d h1 h2)⟩

/-- **Connectedness.** Any two standard tableaux of one shape are joined by a chain of standard
tableaux in which neighbours are adjacent. -/
theorem reflTransGen_isAdjacent (t u : StandardTableau D m) :
    Relation.ReflTransGen IsAdjacent t u := by
  classical
  let f (t : StandardTableau D m) : ℕ := ∑ c, (t.1 c : ℕ) * u.1 c
  have hf (t) : f t ≤ ∑ _c : D, m * m :=
    Finset.sum_le_sum fun c _ => Nat.mul_le_mul (t.1 c).2.le (u.1 c).2.le
  induction hn : (∑ _c : D, m * m) - f t using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    by_cases h : ∃ i j : Fin m, (j : ℕ) = i + 1 ∧ u.1 (t.1.symm j) < u.1 (t.1.symm i)
    · obtain ⟨i, j, hij, h⟩ := h
      let t' : StandardTableau D m := ⟨_, isStandard_trans_swap t u hij h⟩
      have hlt : f t < f t' := by
        have hne : t.1.symm j ≠ t.1.symm i := fun h => by
          have := t.1.symm.injective h
          omega
        have e (g : D → ℕ) : ∑ x, g x = g (t.1.symm i) + (g (t.1.symm j) +
            ∑ x ∈ (Finset.univ.erase (t.1.symm i)).erase (t.1.symm j), g x) := by
          rw [Finset.add_sum_erase _ g (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩),
            Finset.add_sum_erase _ g (Finset.mem_univ _)]
        simp only [f, e]
        have h0 : ∑ x ∈ (Finset.univ.erase (t.1.symm i)).erase (t.1.symm j), (t'.1 x : ℕ) * u.1 x =
            ∑ x ∈ (Finset.univ.erase (t.1.symm i)).erase (t.1.symm j), (t.1 x : ℕ) * u.1 x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
            Equiv.eq_symm_apply] at hx
          simp only [t', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hx.2 hx.1]
        have h1 : (t'.1 (t.1.symm i) : ℕ) = i + 1 := by simp [t', hij]
        have h2 : (t'.1 (t.1.symm j) : ℕ) = i := by simp [t']
        rw [h0, h1, h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hij]
        have h3 : (u.1 (t.1.symm j) : ℕ) < u.1 (t.1.symm i) := h
        nlinarith
      refine .head ⟨i, j, hij, rfl⟩ (ih _ ?_ t' rfl)
      have := hf t'
      omega
    · have hmono : StrictMono (t.1.symm.trans u.1) := by
        cases m with
        | zero => exact fun i => i.elim0
        | succ m =>
          refine Fin.strictMono_iff_lt_succ.2 fun i => lt_of_le_of_ne ?_ fun h' => ?_
          · exact not_lt.1 fun h' => h ⟨i.castSucc, i.succ, by simp, h'⟩
          · exact (Fin.castSucc_lt_succ).ne ((t.1.symm.trans u.1).injective h')
      have h1 : hmono.orderIsoOfSurjective _ (t.1.symm.trans u.1).surjective = OrderIso.refl _ :=
        Subsingleton.elim _ _
      have h2 : t = u := Subtype.ext <| Equiv.ext fun c => by
        have := congrArg (fun e => e (t.1 c)) h1
        simpa using this.symm
      rw [h2]

end Published.Young.AdjacentTableauxSanity
