/-
Tests for walks in a multigraph.
-/
import Canon.Published2.GluingComponents
import Canon.Published2.Multigraph.Walk
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Tests for walks in a multigraph

Walks grow edge by edge, can be reversed and put together, and a vertex reaches those to which a
walk leads. In a simple graph they are Mathlib's walks.  In the face pairing graph of a gluing of
tetrahedra a walk is a chain of tetrahedra in which each is glued to the next.
-/

namespace Published2.Multigraph.WalkSanity

variable {α β : Type*} (G : Graph α β) {m n : ℕ} {x y z : α}

/-- Example. A walk of length zero is a vertex. -/
theorem hasWalk_zero : HasWalk G 0 x y ↔ x = y ∧ x ∈ G.vertexSet := by
  constructor
  · rintro ⟨v, -, h0, h1, hx, -⟩
    exact ⟨h0.symm.trans h1, hx⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨fun _ => x, Fin.elim0, rfl, rfl, hx, fun i => i.elim0⟩

/-- Property. A walk of length `n + 1` is a walk of length `n` and one more edge. -/
theorem hasWalk_succ : HasWalk G (n + 1) x y ↔ ∃ z, HasWalk G n x z ∧ G.Adj z y := by
  constructor
  · rintro ⟨v, e, h0, h1, hx, h⟩
    refine ⟨v (Fin.last n).castSucc, ⟨v ∘ Fin.castSucc, e ∘ Fin.castSucc, h0, rfl, hx, fun i => ?_⟩,
      e (Fin.last n), ?_⟩
    · exact h i.castSucc
    · rw [← h1]
      exact h (Fin.last n)
  · rintro ⟨z, ⟨v, e, h0, h1, hx, h⟩, e', h'⟩
    refine ⟨Fin.snoc v y, Fin.snoc e e', ?_, Fin.snoc_last _ _, hx, fun i => ?_⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0]
    · cases i using Fin.lastCases with
      | last => rwa [Fin.snoc_last, Fin.snoc_castSucc, h1, Fin.succ_last, Fin.snoc_last]
      | cast i =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        exact h i

/-- Property. The end of a walk is a vertex. -/
theorem end_mem (h : HasWalk G n x y) : y ∈ G.vertexSet := by
  cases n with
  | zero => exact ((hasWalk_zero G).1 h).1 ▸ ((hasWalk_zero G).1 h).2
  | succ n =>
    obtain ⟨z, -, h⟩ := (hasWalk_succ G).1 h
    exact h.right_mem

/-- Property. Walks can be put together. -/
theorem hasWalk_add : HasWalk G (m + n) x y ↔ ∃ z, HasWalk G m x z ∧ HasWalk G n z y := by
  induction n generalizing y with
  | zero =>
    refine ⟨fun h => ⟨y, h, (hasWalk_zero G).2 ⟨rfl, end_mem G h⟩⟩, ?_⟩
    rintro ⟨z, h, h'⟩
    obtain ⟨rfl, -⟩ := (hasWalk_zero G).1 h'
    exact h
  | succ n ih =>
    rw [← add_assoc, hasWalk_succ]
    simp only [ih, hasWalk_succ]
    exact ⟨fun ⟨w, ⟨z, h1, h2⟩, h3⟩ => ⟨z, h1, w, h2, h3⟩,
      fun ⟨z, h1, w, h2, h3⟩ => ⟨w, ⟨z, h1, h2⟩, h3⟩⟩

/-- Property. Walks can be reversed. -/
theorem hasWalk_comm : HasWalk G n x y ↔ HasWalk G n y x := by
  suffices h : ∀ x y, HasWalk G n x y → HasWalk G n y x from ⟨h x y, h y x⟩
  intro x y h
  obtain ⟨v, e, h0, h1, hx, h2⟩ := id h
  refine ⟨v ∘ Fin.rev, e ∘ Fin.rev, ?_, ?_, end_mem G h, fun i => ?_⟩
  · simpa using h1
  · simpa using h0
  · have := (h2 i.rev).symm
    simpa [Fin.rev_castSucc, Fin.rev_succ] using this

/-- Link. A vertex reaches another one in the sense of the library if and only if a walk leads
there. -/
theorem reachable_iff : G.Reachable x y ↔ ∃ n, HasWalk G n x y := by
  constructor
  · rintro ⟨hx, h⟩
    induction h with
    | refl => exact ⟨0, (hasWalk_zero G).2 ⟨rfl, hx⟩⟩
    | tail _ h ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, (hasWalk_succ G).2 ⟨_, hn, h⟩⟩
  · rintro ⟨n, h⟩
    induction n generalizing y with
    | zero =>
      obtain ⟨rfl, hx⟩ := (hasWalk_zero G).1 h
      exact ⟨hx, .refl⟩
    | succ n ih =>
      obtain ⟨z, hz, h⟩ := (hasWalk_succ G).1 h
      exact ⟨(ih hz).1, (ih hz).2.tail h⟩

/-- Link. In a simple graph these are the walks of Mathlib. -/
theorem hasWalk_ofSimpleGraph (H : SimpleGraph α) :
    HasWalk (Graph.ofSimpleGraph H) n x y ↔ ∃ p : H.Walk x y, p.length = n := by
  induction n generalizing y with
  | zero =>
    rw [hasWalk_zero, SimpleGraph.Walk.exists_length_eq_zero_iff]
    exact and_iff_left trivial
  | succ n ih =>
    rw [hasWalk_succ]
    simp only [ih, Graph.ofSimpleGraph_adj_iff]
    constructor
    · rintro ⟨z, ⟨p, rfl⟩, h⟩
      exact ⟨p.concat h, p.length_concat h⟩
    · rintro ⟨p, hp⟩
      obtain ⟨q, hq⟩ : ∃ q : H.Walk y x, q.length = n + 1 :=
        ⟨p.reverse, p.length_reverse.trans hp⟩
      obtain _ | ⟨h, q⟩ := q
      · simp at hq
      · exact ⟨_, ⟨q.reverse, by simpa using hq⟩, h.symm⟩

/-- Example. In the face pairing graph of a gluing of tetrahedra a walk of length one leads from a
tetrahedron to those to which it is glued along a face. -/
theorem hasWalk_one_facePairingGraph {τ : Type*} (g : TetrahedralGluing τ) (t t' : τ) :
    HasWalk (GluingComponents.facePairingGraph g) 1 t t' ↔ ∃ a, (g.partner (t, a)).1 = t' := by
  rw [hasWalk_succ]
  constructor
  · rintro ⟨z, h, e, ⟨f, rfl⟩, h'⟩
    obtain ⟨rfl, -⟩ := (hasWalk_zero _).1 h
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 h'
    · exact ⟨f.2, by rw [← h1]; exact h2⟩
    · refine ⟨(g.partner f).2, ?_⟩
      rw [← h2]
      exact (congrArg Prod.fst (g.partner_partner f)).trans h1
  · rintro ⟨a, rfl⟩
    exact ⟨t, (hasWalk_zero _).2 ⟨rfl, trivial⟩, _, ⟨(t, a), rfl⟩, rfl⟩

end Published2.Multigraph.WalkSanity
