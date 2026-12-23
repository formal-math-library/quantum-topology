/-
The numbers of boundary circles and of punctures of a surface of finite type are determined by
its topology.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.StandardModel

/-!
# Invariance of the numbers of boundary circles and of punctures

For a space `S` of type `(g, n, p)` in the sense of `Surface.IsOfType`:

* the points of `S` without a neighbourhood homeomorphic to an open subset of the plane form a
  subspace with exactly `n` connected components
  (`IsOfType.card_connectedComponents_not_isPlanarAt`), so `n` is determined by `S`
  (`IsOfType.boundaryCount_eq`);
* if `S` is a manifold modelled on a space of dimension two, its boundary in the sense of Mathlib
  has exactly `n` connected components (`IsOfType.card_connectedComponents_boundary`);
* `S` is planar at every point exactly when `n = 0` (`IsOfType.forall_isPlanarAt_iff`);
* `p` is determined by `S` (`IsOfType.punctureCount_eq`).
-/

open Topology Set

namespace Surface

/-- Every point of the standard surface has a neighbourhood homeomorphic to an open subset of the
plane. -/
theorem isPlanarAt_standard (g : ℕ) (x : standard g) : IsPlanarAt x :=
  StandardModel.exists_chart g x

/-- The standard surface is a compact space. -/
theorem compactSpace_standard (g : ℕ) : CompactSpace (standard g) :=
  isCompact_iff_compactSpace.1 (StandardModel.isCompact_carrier g)

variable {S : Type*} [TopologicalSpace S] {g n p g' n' p' : ℕ}

/-- In a surface with `n` boundary circles, the points without a neighbourhood homeomorphic to
an open subset of the plane form a subspace with exactly `n` connected components. -/
theorem IsOfType.card_connectedComponents_not_isPlanarAt (h : IsOfType S g n p) :
    Nat.card (ConnectedComponents {s : S // ¬ IsPlanarAt s}) = n := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  exact card_connectedComponents_not_isPlanarAt_of_homeomorph D P (isPlanarAt_standard g)
    (fun j => (hD j).continuous) (fun j => (hD j).injective) hdisj P.finite_toSet hDP e

/-- The number of boundary circles of a surface is determined by its topology. -/
theorem IsOfType.boundaryCount_eq (h : IsOfType S g n p) (h' : IsOfType S g' n' p') : n = n' :=
  h.card_connectedComponents_not_isPlanarAt.symm.trans h'.card_connectedComponents_not_isPlanarAt

/-- A surface has no boundary circle exactly when each of its points has a neighbourhood
homeomorphic to an open subset of the plane. -/
theorem IsOfType.forall_isPlanarAt_iff (h : IsOfType S g n p) :
    (∀ s : S, IsPlanarAt s) ↔ n = 0 := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  exact forall_isPlanarAt_iff_of_homeomorph D P (isPlanarAt_standard g)
    (fun j => (hD j).continuous) (fun j => (hD j).injective) hdisj P.finite_toSet hDP e

/-- The number of punctures of a surface is determined by its topology. -/
theorem IsOfType.punctureCount_eq (h : IsOfType S g n p) (h' : IsOfType S g' n' p') : p = p' := by
  obtain ⟨D, P, hD, -, hDP, hp, ⟨e⟩⟩ := h
  obtain ⟨D', P', hD', -, hDP', hp', ⟨e'⟩⟩ := h'
  have := compactSpace_standard g
  have := compactSpace_standard g'
  have hcard := ncard_eq_of_homeomorph_compl_discs D (P : Set (standard g)) D'
    (P' : Set (standard g')) hD hD' P.finite_toSet P'.finite_toSet hDP hDP'
    (fun x _ => isPlanarAt_standard g x) (fun x _ => isPlanarAt_standard g' x)
    (e.symm.trans e')
  rw [ncard_coe_finset, ncard_coe_finset] at hcard
  rw [← hp, ← hp', hcard]

/-- If a surface with `n` boundary circles is a manifold modelled on a space of dimension two,
its boundary has exactly `n` connected components. -/
theorem IsOfType.card_connectedComponents_boundary {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H S] (hE : Module.finrank ℝ E = 2) (h : IsOfType S g n p) :
    Nat.card (ConnectedComponents (I.boundary S)) = n := by
  rw [boundary_eq_setOf_not_isPlanarAt I hE]
  exact h.card_connectedComponents_not_isPlanarAt

/-- If a surface with `n` boundary circles is a manifold modelled on a space of dimension two,
it has empty boundary exactly when `n = 0`. -/
theorem IsOfType.boundary_eq_empty_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H S]
    (hE : Module.finrank ℝ E = 2) (h : IsOfType S g n p) : I.boundary S = ∅ ↔ n = 0 :=
  (Surface.boundary_eq_empty_iff I hE).trans h.forall_isPlanarAt_iff

/-- The numbers of boundary circles and of punctures of a surface are determined by its
topology. -/
theorem IsOfType.boundaryCount_punctureCount_eq (h : IsOfType S g n p)
    (h' : IsOfType S g' n' p') : n = n' ∧ p = p' :=
  ⟨h.boundaryCount_eq h', h.punctureCount_eq h'⟩

end Surface
