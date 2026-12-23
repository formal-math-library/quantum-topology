/-
Tests for elementary homotopies of edge paths on a punctured torus.
-/
import Canon.Published2.ElementaryHomotopy
import Canon.Published2.TorusLattice.ElementaryHomotopy
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation

/-!
# Tests for elementary homotopies of edge paths on a punctured torus

An elementary homotopy keeps the end of a path. The path around a square shrinks to a point, and the
path around a removed square does not. Elementary homotopies in the square lattice are elementary
homotopies in a two-dimensional complex.
-/

namespace Published2.TorusLattice.ElementaryHomotopySanity

variable {m n : ℕ} {P : Set (ZMod m × ZMod n)} {v : ZMod m × ZMod n} {w w' : List (Fin 4)}

/-- Property. The reverse of a step leads back. -/
theorem step_add_two (k : Fin 4) : (step (k + 2) : ZMod m × ZMod n) = -step k := by
  match k with
  | 0 => simp [step]
  | 1 => simp [step]
  | 2 => simp [step]
  | 3 => simp [step]

/-- Value. The steps to the right, up, to the left and down run around a square counterclockwise,
from its lower left vertex. -/
theorem scanl_step : [0, 1, 2, 3].scanl (fun u k => u + step k) v =
    [v, v + (1, 0), v + (1, 1), v + (0, 1), v] := by
  simp [step, add_assoc]

/-- Property. An elementary homotopy keeps the end of the path, so that it takes closed paths to
closed paths. -/
theorem sum_eq (h : ElementaryHomotopy P v w w') :
    (w.map step).sum = ((w'.map step).sum : ZMod m × ZMod n) := by
  induction h with
  | backtrack v k w => simp [step_add_two]
  | corner v k w => simp [add_left_comm]
  | symm _ ih => exact ih.symm
  | cons k _ ih => simp [ih]

/-- Example. The path around a square that is not removed shrinks to a point in three steps. -/
theorem around_square (h : v ∉ P) : ∃ w w' : List (Fin 4),
    ElementaryHomotopy P v [0, 1, 2, 3] w ∧ ElementaryHomotopy P v w w' ∧
      ElementaryHomotopy P v w' [] :=
  ⟨[1, 0, 2, 3], [1, 3], .corner v 0 _ (by simpa using h), .cons 1 (.backtrack _ 0 _),
    .backtrack v 1 _⟩

private theorem notMem_of_corner {k : Fin 4} (h : ElementaryHomotopy P v w w')
    (e : w = [k, k + 1] ∧ w' = [k + 1, k] ∨ w = [k + 1, k] ∧ w' = [k, k + 1]) :
    v + ![0, (-1, 0), (-1, -1), (0, -1)] k ∉ P := by
  have one : ∀ k : Fin 4, k ≠ k + 1 := by decide
  have two : ∀ k : Fin 4, k + 1 + 1 ≠ k := by decide
  induction h with
  | backtrack v l w => obtain ⟨e, rfl⟩ | ⟨e, rfl⟩ := e <;> simp at e
  | corner v l w h =>
    obtain ⟨e, -⟩ | ⟨e, -⟩ := e
    · obtain rfl : l = k := by simpa using congrArg List.head? e
      exact h
    · simp only [List.cons.injEq] at e
      exact absurd (e.1 ▸ e.2.1) (two k)
  | symm _ ih => exact ih (e.symm.imp And.symm And.symm)
  | cons l _ _ =>
    obtain ⟨e, e'⟩ | ⟨e, e'⟩ := e <;> simp only [List.cons.injEq] at e e'
    · exact absurd (e.1.symm.trans e'.1) (one k)
    · exact absurd (e'.1.symm.trans e.1) (one k)

/-- Value. From each corner of a square, the path along two of its sides can be moved to the other
two sides exactly if the square is not removed. -/
theorem corner_iff : (ElementaryHomotopy P v [0, 1] [1, 0] ↔ v ∉ P) ∧
    (ElementaryHomotopy P (v + (1, 0)) [1, 2] [2, 1] ↔ v ∉ P) ∧
    (ElementaryHomotopy P (v + (1, 1)) [2, 3] [3, 2] ↔ v ∉ P) ∧
    (ElementaryHomotopy P (v + (0, 1)) [3, 0] [0, 3] ↔ v ∉ P) := by
  have key (u : ZMod m × ZMod n) (k : Fin 4) (h : u + ![0, (-1, 0), (-1, -1), (0, -1)] k = v) :
      ElementaryHomotopy P u [k, k + 1] [k + 1, k] ↔ v ∉ P := by
    rw [← h]
    exact ⟨fun h => notMem_of_corner h (Or.inl ⟨rfl, rfl⟩), fun h => .corner u k [] h⟩
  exact ⟨key _ 0 (by simp), key _ 1 (by simp [add_assoc]), key _ 2 (by simp [add_assoc]),
    key _ 3 (by simp [add_assoc])⟩

/-- How often a path runs upwards along the edge from `(1, 0)` to `(1, 1)`, less how often it runs
down there. -/
def crossing : ZMod m × ZMod n → List (Fin 4) → ℤ
  | _, [] => 0
  | v, k :: w => (if v = (1, 0) ∧ k = 1 then 1 else if v = (1, 1) ∧ k = 3 then -1 else 0) +
      crossing (v + step k) w

/-- Property. If the two squares beside the edge from `(1, 0)` to `(1, 1)` are removed, then an
elementary homotopy does not change how often a path runs along it. -/
theorem crossing_eq (h : ElementaryHomotopy P v w w') (h0 : (0, 0) ∈ P) (h1 : (1, 0) ∈ P) :
    crossing v w = crossing v w' := by
  induction h with
  | backtrack v k w =>
    obtain ⟨x, y⟩ := v
    match k with
    | 0 => simp [crossing, step]
    | 1 => simp [crossing, step]; split_ifs <;> simp_all
    | 2 => simp [crossing, step]
    | 3 => simp [crossing, step, ← sub_eq_add_neg, sub_eq_zero]; split_ifs <;> simp_all
  | corner v k w h =>
    obtain ⟨x, y⟩ := v
    match k with
    | 0 =>
      simp only [Matrix.cons_val_zero, add_zero] at h
      have a : ¬ (x = 0 ∧ y = 0) := fun e => h (e.1 ▸ e.2 ▸ h0)
      have b : ¬ (x = 1 ∧ y = 0) := fun e => h (e.1 ▸ e.2 ▸ h1)
      simp [crossing, step, a, b]
    | 1 =>
      have a : ¬ (x = 1 ∧ y = 0) := fun e => h (by simpa [e.1, e.2] using h0)
      have b : ¬ (x + -1 = 1 ∧ y = 0) := fun e => h (by simpa [e.1, e.2] using h1)
      simp [crossing, step, a, b]
    | 2 =>
      have a : ¬ (x = 1 ∧ y = 1) := fun e => h (by simpa [e.1, e.2] using h0)
      have b : ¬ (x + -1 = 1 ∧ y = 1) := fun e => h (by simpa [e.1, e.2] using h1)
      simp [crossing, step, a, b]
    | 3 =>
      have a : ¬ (x = 0 ∧ y = 1) := fun e => h (by simpa [e.1, e.2] using h0)
      have b : ¬ (x = 1 ∧ y = 1) := fun e => h (by simpa [e.1, e.2] using h1)
      simp [crossing, step, a, b]
  | symm _ ih => exact ih.symm
  | cons k _ ih => simp [crossing, ih]

/-- Property. The same holds for a sequence of elementary homotopies. -/
theorem crossing_eq_of_reflTransGen (h : Relation.ReflTransGen (ElementaryHomotopy P v) w w')
    (h0 : (0, 0) ∈ P) (h1 : (1, 0) ∈ P) : crossing v w = crossing v w' := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (crossing_eq h h0 h1)

/-- Non-example. If two neighbouring squares are removed from a torus with at least two columns,
then no sequence of elementary homotopies shrinks the path around one of them to a point. -/
theorem around_removed_square (hm : (1 : ZMod m) ≠ 0) (h0 : (0, 0) ∈ P) (h1 : (1, 0) ∈ P) :
    ¬ Relation.ReflTransGen (ElementaryHomotopy P (0, 0)) [0, 1, 2, 3] [] := fun h => by
  have := crossing_eq_of_reflTransGen h h0 h1
  simp [crossing, step, hm.symm] at this

section Complex

variable [Nontrivial (ZMod m)] [Nontrivial (ZMod n)]

/-- The graph of the square lattice. -/
def lattice : SimpleGraph (ZMod m × ZMod n) where
  Adj u v := ∃ k, u + step k = v
  symm := ⟨by
    rintro u _ ⟨k, rfl⟩
    exact ⟨k + 2, by rw [step_add_two, add_neg_cancel_right]⟩⟩
  loopless := ⟨by
    rintro u ⟨k, h⟩
    rw [add_eq_left] at h
    match k with
    | 0 => simp [step, Prod.ext_iff] at h
    | 1 => simp [step, Prod.ext_iff] at h
    | 2 => simp [step, Prod.ext_iff] at h
    | 3 => simp [step, Prod.ext_iff] at h⟩

/-- The walk along the given steps, with its end. -/
def walk : (v : ZMod m × ZMod n) → List (Fin 4) → Σ u, lattice.Walk v u
  | v, [] => ⟨v, .nil⟩
  | v, k :: w => ⟨(walk (v + step k) w).1, .cons ⟨k, rfl⟩ (walk (v + step k) w).2⟩

/-- The walk along the given steps begins with the first one. -/
theorem walk_cons {k : Fin 4} {a b u : ZMod m × ZMod n} {r : lattice.Walk b u}
    (h : a + step k = b) (hr : walk b w = ⟨u, r⟩) : walk a (k :: w) = ⟨u, .cons ⟨k, h⟩ r⟩ := by
  subst h
  rw [walk, hr]

/-- The square lattice without the squares in `P`, as a two-dimensional complex. -/
def complex (P : Set (ZMod m × ZMod n)) : Surface.TwoComplex (ZMod m × ZMod n) where
  toSimpleGraph := lattice
  cells v := {p | ∃ k, v + ![0, (-1, 0), (-1, -1), (0, -1)] k ∉ P ∧
    walk v [k, k + 1, k + 2, k + 3] = ⟨v, p⟩}

/-- Elementary homotopies in a two-dimensional complex can be reversed. -/
theorem isElementaryHomotopy_symm {V : Type*} {K : Surface.TwoComplex V} {u v : V}
    {p q : K.Walk u v} (h : IsElementaryHomotopy K p q) : IsElementaryHomotopy K q p := by
  obtain ⟨a, b, r, h, s, e⟩ | ⟨a, b, c, r, x, y, s, d, e, rfl, rfl, h, h'⟩ := h
  · exact Or.inl ⟨a, b, r, h, s, Sym2.eq_swap.trans e⟩
  · refine Or.inr ⟨a, b, c, r, y, x, s, e.reverse, d.reverse, rfl, rfl, ?_, ?_⟩
    · rw [← SimpleGraph.Walk.reverse_append, ← h]
      simp
    · rw [← SimpleGraph.Walk.reverse_append, SimpleGraph.Walk.reverse_reverse]
      exact h'.symm

/-- Link. In a torus with at least two rows and two columns, an elementary homotopy is one in the
sense of two-dimensional complexes: either an edge that is run there and back is left out or put in,
or a part of the path is replaced across a two-cell, here a square that is not removed. -/
theorem isElementaryHomotopy (h : ElementaryHomotopy P v w w') {u : ZMod m × ZMod n}
    {p q : (complex P).Walk v u} (hp : walk v w = ⟨u, p⟩) (hq : walk v w' = ⟨u, q⟩) :
    IsElementaryHomotopy (complex P) p q := by
  induction h with
  | backtrack v k w =>
    have back : v + step k + step (k + 2) = v := by rw [step_add_two, add_neg_cancel_right]
    rw [walk_cons rfl (walk_cons back hq)] at hp
    cases hp
    exact Or.inl ⟨v, v + step k, .nil, ⟨k, rfl⟩, q, rfl⟩
  | corner v k w h =>
    obtain ⟨u', r, hr⟩ : ∃ u' r, walk (v + step k + step (k + 1)) w = ⟨u', r⟩ := ⟨_, _, rfl⟩
    have across : v + step (k + 1) + step k = v + step k + step (k + 1) := add_right_comm _ _ _
    rw [walk_cons rfl (walk_cons rfl hr)] at hp
    rw [walk_cons rfl (walk_cons across hr)] at hq
    cases hp
    cases hq
    refine Or.inr ⟨v, _, v, .nil, .cons ⟨k, rfl⟩ (.cons ⟨k + 1, rfl⟩ .nil),
      .cons ⟨k + 1, rfl⟩ (.cons ⟨k, across⟩ .nil), r, _, .nil, rfl, rfl,
      (SimpleGraph.Walk.append_nil _).symm, Or.inl ⟨k, h, ?_⟩⟩
    have back : v + step k + step (k + 1) + step (k + 2) = v + step (k + 1) := by
      rw [step_add_two, add_right_comm, add_neg_cancel_right]
    have back' : v + step (k + 1) + step (k + 3) = v := by
      rw [show k + 3 = k + 1 + 2 by rw [add_assoc]; rfl, step_add_two, add_neg_cancel_right]
    exact walk_cons rfl (walk_cons rfl (walk_cons back (walk_cons back' rfl)))
  | symm _ ih => exact isElementaryHomotopy_symm (ih hq hp)
  | @cons v w w' k _ ih =>
    obtain ⟨a, r, hr⟩ : ∃ u' r, walk (v + step k) w = ⟨u', r⟩ := ⟨_, _, rfl⟩
    obtain ⟨b, r', hr'⟩ : ∃ u' r, walk (v + step k) w' = ⟨u', r⟩ := ⟨_, _, rfl⟩
    rw [walk_cons rfl hr] at hp
    rw [walk_cons rfl hr'] at hq
    cases hp
    cases hq
    obtain ⟨a, b, x, h, y, e⟩ | ⟨a, b, c, x, y, z, t, d, e, e₁, e₂, h⟩ := ih hr hr'
    · have step : lattice.Adj v (v + step k) := ⟨k, rfl⟩
      exact Or.inl ⟨a, b, .cons step x, h, y, congrArg (Sym2.map (SimpleGraph.Walk.cons step)) e⟩
    · exact Or.inr ⟨a, b, c, .cons ⟨k, rfl⟩ x, y, z, t, d, e, congrArg _ e₁, congrArg _ e₂, h⟩

end Complex

end Published2.TorusLattice.ElementaryHomotopySanity
