/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlanarAlgebra.GraphPlanarAlgebra.Statements
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphBridge
import Canon.Lemmas.PlanarAlgebra.Embedding.PerronFrobenius

/-!
# The graph planar algebra is a planar star algebra

Proof of the statement on the state sums of a weighted finite connected bipartite multigraph.
-/

universe u

open ShadedPlanar

/-- The state sums of a finite connected bipartite multigraph with the weights of a positive
eigenvector form a planar star algebra with the eigenvalue as loop value.

Route: the existence, uniqueness and maximality of the positive eigenpair are
`PlanarEmbedding.exists_pos_eigenvector_of_connected`,
`PlanarEmbedding.pos_eigenvector_unique_of_connected` and
`PlanarEmbedding.abs_eigenvalue_le_of_pos_eigenvector`.
Invariance, gluing and the mirror axiom are checked move by move on functions of loops,
`BipartiteMultigraph.isPlanarStarAlgebra_of_eigenvector`, as in the paper of Jones to which the
source refers.  Departure: the source checks some tangles and quotes its Theorem 14.11, that these
generate all; here every tangle is a word of slices, so that the theorem is not needed. -/
theorem BipartiteMultigraph.planarAlgebra_isPlanarStarAlgebra_proved {V : Type u} [Fintype V]
    (G : BipartiteMultigraph V) (hconn : G.simpleGraph.Connected)
    (hedge : ∃ v w, G.adj v w ≠ 0) :
    (∃ δ lam, G.IsPerronFrobenius δ lam) ∧
      (∀ δ δ' lam lam', G.IsPerronFrobenius δ lam → G.IsPerronFrobenius δ' lam' →
        δ' = δ ∧ ∃ c : ℝ, 0 < c ∧ lam' = c • lam) ∧
      ∀ δ lam (hpf : G.IsPerronFrobenius δ lam),
        (∀ (μ : ℝ) (f : V → ℝ), f ≠ 0 → (∀ v, ∑ w, (G.adj v w : ℝ) * f w = μ * f v) → |μ| ≤ δ) ∧
        (∀ {ι : Type} {X : ι → Colour} {Y : Colour} (T T' : Picture X Y), Isotopic T T' →
          (G.planarAlgebra lam hpf.2.1).act T = (G.planarAlgebra lam hpf.2.1).act T') ∧
        IsPlanarAlgebra (G.planarAlgebra lam hpf.2.1) ∧
        HasLoopValue (G.planarAlgebra lam hpf.2.1) (δ : ℂ) ∧
        IsPlanarStarAlgebra (G.planarAlgebra lam hpf.2.1) ∧
        ∀ (c : ℝ) (hc : 0 < c) {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y),
          (G.planarAlgebra (c • lam) fun v => mul_pos hc (hpf.2.1 v)).act T =
            (G.planarAlgebra lam hpf.2.1).act T := by
  have hnonneg : ∀ i j, 0 ≤ Matrix.of (fun v w => (G.adj v w : ℝ)) i j := fun i j =>
    Nat.cast_nonneg _
  have hadj : ∀ i j, G.simpleGraph.Adj i j →
      0 < Matrix.of (fun v w => (G.adj v w : ℝ)) i j := fun i j h => by
    simpa using Nat.pos_of_ne_zero h
  have : Nonempty V := hconn.nonempty
  have hreach : ∀ i j, Relation.ReflTransGen
      (fun a b => 0 < Matrix.of (fun v w => (G.adj v w : ℝ)) a b) i j := fun i j =>
    Relation.ReflTransGen.mono hadj i j
      ((G.simpleGraph.reachable_iff_reflTransGen i j).mp (hconn.preconnected i j))
  refine ⟨?_, fun δ δ' lam lam' h h' => ?_, fun δ lam h => ?_⟩
  · obtain ⟨δ, x, hx, he⟩ :=
      PlanarEmbedding.exists_pos_eigenvector_of_connected hnonneg hreach
    obtain ⟨v, w, hvw⟩ := hedge
    have h1 : 0 < δ * x v := by
      have h2 := congrFun he v
      rw [Pi.smul_apply, smul_eq_mul] at h2
      rw [← h2]
      exact Finset.sum_pos' (fun k _ => mul_nonneg (hnonneg v k) (hx k).le)
        ⟨w, Finset.mem_univ w, mul_pos (hadj v w hvw) (hx w)⟩
    exact ⟨δ, x, pos_of_mul_pos_left h1 (hx v).le, hx, fun u => congrFun he u⟩
  · exact PlanarEmbedding.pos_eigenvector_unique_of_connected hnonneg hreach h.2.1
      (funext h.2.2) h'.2.1 (funext h'.2.2)
  · obtain ⟨-, hpos, heig⟩ := h
    obtain ⟨hP, hloop⟩ := G.isPlanarStarAlgebra_of_eigenvector hpos heig
    refine ⟨fun μ f hf hμ => ?_, fun T T' hT => funext fun x => hP.isotopic hT x,
      hP.toIsPlanarAlgebra, hloop, hP, fun c hc _ _ _ T => planarAlgebra_smul_act hc.ne' T⟩
    exact PlanarEmbedding.abs_eigenvalue_le_of_pos_eigenvector hnonneg hpos (funext heig) hf
      (funext hμ)
