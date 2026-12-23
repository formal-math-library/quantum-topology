/-
Tests for the vertex degrees of plumbed knot complements.
-/
import Canon.Lemmas.GukovManolescu.AttachChain
import Canon.Published2.PlumbedKnot

/-!
# Tests for the vertex degrees of plumbed knot complements

The degrees add up to twice the number of edges, the labels of the spinᶜ structures are the vectors
`2 b + δ`, and a distinguished leaf at `v` adds one to the degree of `v`.
-/

namespace Published2.PlumbedKnot.Sanity

open Plumbing

variable {s : ℕ} (Γ : Graph s)

/-- The degrees of the vertices add up to twice the number of edges. -/
theorem sum_degreeVector : ∑ v, degreeVector Γ v = 2 * (Γ.graph.edgeSet.ncard : ℤ) := by
  classical
  have h : ∀ i, Γ.degree i = Γ.graph.degree i := fun i => by
    rw [Graph.degree, Set.ncard_eq_toFinset_card' (Γ.graph.neighborSet i)]
    rfl
  have h2 := Γ.graph.sum_degrees_eq_twice_card_edges
  simp only [degreeVector, h]
  rw [Set.ncard_eq_toFinset_card' Γ.graph.edgeSet]
  exact_mod_cast h2

/-- The labels of spinᶜ structures are the vectors `2 b + δ`. -/
theorem isSpinCLabel_iff (a : Fin s → ℤ) :
    Γ.IsSpinCLabel a ↔ ∃ b : Fin s → ℤ, a = 2 • b + degreeVector Γ := by
  constructor
  · intro h
    choose b hb using fun v => (h v).symm.dvd
    refine ⟨b, funext fun v => ?_⟩
    show a v = 2 • b v + (Γ.degree v : ℤ)
    rw [two_nsmul, ← two_mul, ← hb v, sub_add_cancel]
  · rintro ⟨b, rfl⟩ v
    show 2 • b v + (Γ.degree v : ℤ) ≡ Γ.degree v [ZMOD 2]
    rw [two_nsmul, ← two_mul]
    exact Int.modEq_iff_dvd.2 ⟨-b v, by ring⟩

/-- A distinguished leaf of weight `m` at the vertex `v` has degree one and adds one to the degree
of `v`. -/
theorem degreeVector_attachChain (v : Fin s) (m : ℤ) :
    degreeVector (Γ.attachChain v ![m]) =
      Fin.append (degreeVector Γ + Pi.single v 1) (fun _ : Fin 1 => 1) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.append_left, degreeVector, Graph.degree_attachChain_castAdd]
    simp [degreeVector, Pi.single_apply]
  · rw [Fin.append_right, degreeVector, Graph.degree_attachChain_natAdd,
      if_pos (Subsingleton.elim (α := Fin 1) _ _), Nat.cast_one]

end Published2.PlumbedKnot.Sanity
