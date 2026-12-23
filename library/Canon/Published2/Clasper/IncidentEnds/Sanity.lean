import Canon.Clasper.Graph
import Canon.Published2.Clasper.IncidentEnds

/-!
# Tests for the number of incident ends

The four values; the number of ends of edges at a constituent of a clasper, and at a constituent of
a graph clasper, is the one of its kind; and twice the number of edges is the sum of the numbers of
incident ends.
-/

namespace Published2.Clasper.IncidentEndsSanity

open scoped Manifold ContDiff
open _root_.Clasper (ConstituentKind)

/-- The four values. -/
theorem numIncidentEnds_values :
    numIncidentEnds .leaf = 1 ∧ numIncidentEnds .diskLeaf = 1 ∧ numIncidentEnds .node = 3 ∧
      numIncidentEnds .box = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

section Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M} {γ : P.Link}

/-- The ends of edges at a constituent of a clasper. -/
theorem card_ends (G : _root_.Clasper γ) (c : G.Constituent) :
    Nat.card {x // G.target x = c} = numIncidentEnds (G.kind c) :=
  G.card_ends c

/-- Each edge has two ends. -/
theorem sum_numIncidentEnds (G : _root_.Clasper γ) :
    ∑ c, numIncidentEnds (G.kind c) = 2 * Fintype.card G.Edge := by
  classical
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv G.target)
  rw [Nat.card_sigma, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool] at h
  rw [mul_comm, ← h]
  exact Finset.sum_congr rfl fun c _ => (card_ends G c).symm

end Clasper

/-- The places for ends of edges at a constituent of a graph clasper with `nl` leaves, `nd`
disk-leaves and `nn` nodes. -/
theorem card_endConstituent {nl nd nn : ℕ} (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    Nat.card {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 // _root_.Clasper.endConstituent x = c} =
      numIncidentEnds (Sum.elim (fun _ => ConstituentKind.leaf)
        (Sum.elim (fun _ => .diskLeaf) fun _ => .node) c) := by
  rcases c with l | d | v
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun x => x = .inl l) fun x => by
      rcases x with x | x | x <;> simp [_root_.Clasper.endConstituent])]
    exact Nat.card_unique
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun x => x = .inr (.inl d)) fun x => by
      rcases x with x | x | x <;> simp [_root_.Clasper.endConstituent])]
    exact Nat.card_unique
  · rw [Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun x => x ∈ Set.range fun j : Fin 3 => Sum.inr (Sum.inr (v, j))) fun x => by
        rcases x with x | x | ⟨x, j⟩ <;> simp [_root_.Clasper.endConstituent, eq_comm])]
    rw [Nat.card_congr (Equiv.ofInjective _ fun i j h => by simpa using h).symm]
    exact Nat.card_fin 3

end Published2.Clasper.IncidentEndsSanity
