import Canon.Topology.Knot.FiniteType.JacobiDiagram.EvenWheel
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open.Sanity

/-!
# Tests for the even wheels
-/

namespace JacobiDiagram.EvenWheelSanity

open JacobiDiagram

/-- `ω₂`: the two trivalent vertices are joined by a double edge, and each carries one leg. -/
theorem evenWheel_one_double_edge :
    (evenWheel 1).pair (.inner 0 1) = .inner 1 2 ∧
      (evenWheel 1).pair (.inner 0 2) = .inner 1 1 ∧
      (evenWheel 1).pair (.inner 0 0) = .leg () 0 ∧
      (evenWheel 1).pair (.inner 1 0) = .leg () 1 := by
  decide

/-- `ω₂` has two trivalent vertices (six half-edges at them) and two legs, and degree `2`: half
the number of its four vertices. -/
theorem evenWheel_one_degree_legs :
    (evenWheel 1).degree = 2 ∧ (evenWheel 1).legs.card = 2 ∧
      (evenWheel 1).ends.card = 2 * 3 + 2 := by
  decide

/-- `ω₄` has four trivalent vertices and four legs, and degree `4`. -/
theorem evenWheel_two_degree_legs :
    (evenWheel 2).degree = 4 ∧ (evenWheel 2).legs.card = 4 ∧
      (evenWheel 2).ends.card = 4 * 3 + 4 := by
  decide

/-- `ω₆` has degree `6` and six legs: it is not the wheel with three spokes. -/
theorem evenWheel_three_degree_legs :
    (evenWheel 3).degree = 6 ∧ (evenWheel 3).legs.card = 6 := by
  decide

/-- In `ω₄` no edge is a loop at a vertex, and the four vertices lie on one cycle `0, 1, 2, 3`:
the vertex `3` is joined back to the vertex `0`. -/
theorem evenWheel_two_cycle :
    (∀ v < 4, ∀ k k' : Fin 3, (evenWheel 2).pair (.inner v k) ≠ .inner v k') ∧
      (evenWheel 2).pair (.inner 3 1) = .inner 0 2 ∧
      (evenWheel 2).pair (.inner 0 2) = .inner 3 1 := by
  decide

/-- The vertices of `ω₂ₙ` form one cycle: at the vertex `v < 2n` the first half-edge is joined
to the leg `v`, and the second half-edge to the third half-edge at the next vertex, `v + 1`
modulo `2n`. -/
theorem evenWheel_pair_inner (n v : ℕ) (hv : v < 2 * n) :
    (evenWheel n).pair (.inner v 0) = .leg () v ∧
      (evenWheel n).pair (.inner v 1) = .inner ((v + 1) % (2 * n)) 2 ∧
      (evenWheel n).pair (.inner ((v + 1) % (2 * n)) 2) = .inner v 1 := by
  have h1 : (evenWheel n).pair (.inner v 1) = .inner ((v + 1) % (2 * n)) 2 := by
    by_cases h : v + 1 = 2 * n
    · simp [evenWheel, wheel, hv, h]
    · have : (v + 1) % (2 * n) = v + 1 := Nat.mod_eq_of_lt (by omega)
      simp [evenWheel, wheel, hv, h, this]
  refine ⟨by simp [evenWheel, wheel, hv], h1, ?_⟩
  rw [← h1, (evenWheel n).pair_pair]

/-- The half-edges of `ω₂ₙ` are the three half-edges at each of the `2n` trivalent vertices and
the `2n` legs. -/
theorem mem_evenWheel_ends (n : ℕ) (e : HalfEdge (.twist 0) Unit) :
    e ∈ (evenWheel n).ends ↔
      (∃ v < 2 * n, ∃ k, e = .inner v k) ∨ ∃ v < 2 * n, e = .leg () v := by
  simp only [evenWheel, wheel, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨v, hv, rfl | rfl | rfl | rfl⟩
    exacts [Or.inl ⟨v, hv, 0, rfl⟩, Or.inl ⟨v, hv, 1, rfl⟩, Or.inl ⟨v, hv, 2, rfl⟩,
      Or.inr ⟨v, hv, rfl⟩]
  · rintro (⟨v, hv, k, rfl⟩ | ⟨v, hv, rfl⟩)
    · refine ⟨v, hv, ?_⟩
      fin_cases k
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
    · exact ⟨v, hv, Or.inr (Or.inr (Or.inr rfl))⟩

/-- For every `n` the wheel `ω₂ₙ` has degree `2n` and `2n` legs, and its half-edges are the three
at each of its `2n` trivalent vertices and the `2n` legs. -/
theorem evenWheel_degree_legs (n : ℕ) :
    (evenWheel n).degree = 2 * n ∧ (evenWheel n).legs.card = 2 * n ∧
      (evenWheel n).ends.card = 2 * n * 3 + 2 * n :=
  OpenSanity.wheel_degree_legs (2 * n)

/-- `ω₂ₙ` has its rotation symmetry: an automorphism that keeps the cyclic order at every vertex
moves each of the `2n` vertices to the next one on the cycle. -/
theorem evenWheel_rotation (n : ℕ) :
    ∃ f : GraphIso (evenWheel n) (evenWheel n), (∀ v, f.KeepsOrder v) ∧
      ∀ v, (f.vertexEquiv v : ℕ) = (v + 1) % (2 * n) :=
  OpenSanity.wheel_rotation (2 * n)

/-- The even wheels are the wheels with an even number of spokes. -/
theorem evenWheel_eq_wheel (n : ℕ) : evenWheel n = wheel (2 * n) := rfl

/-- Outside the source's range: the wheel `ω₀` is the empty diagram. -/
theorem evenWheel_zero_ends : (evenWheel 0).ends = ∅ := by decide

end JacobiDiagram.EvenWheelSanity
