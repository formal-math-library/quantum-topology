import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryChain
import Mathlib.Order.WellFoundedSet

/-!
# Generators of the colourings without strands parallel to the boundary

A colouring below one without a strand parallel to the boundary has none either, so finitely many
of these colourings add up to all of them. The crossings with the edges are additive on such sums,
and a colouring with at most as many crossings on each edge as another one has a smaller total,
unless the two are equal.

## Main results

* `Canon.TriangleGluing.exists_finset_colouring_generators`
* `Canon.TriangleGluing.sum_lt_sum_of_edgeSum_le`
-/

namespace Canon.TriangleGluing

variable {E F : Type*} {G : TriangleGluing E F}

/-- **Finitely many generators.** Every non-zero colouring without a strand parallel to the
boundary has one of finitely many non-zero such colourings as a summand. -/
theorem exists_finset_colouring_generators [Finite F] (G : TriangleGluing E F) :
    ∃ P : Finset (F × Fin 3 → ℕ),
      (∀ g ∈ P, g ≠ 0 ∧ G.IsCornerData (fun k => (g k : ℤ)) ∧ ¬G.HasBoundaryChain g) ∧
      ∀ c : F × Fin 3 → ℕ, G.IsCornerData (fun k => (c k : ℤ)) → ¬G.HasBoundaryChain c →
        c ≠ 0 → ∃ g ∈ P, g ≤ c ∧ G.IsCornerData (fun k => ((c - g) k : ℤ)) := by
  set X := {g : F × Fin 3 → ℕ |
    g ≠ 0 ∧ G.IsCornerData (fun k => (g k : ℤ)) ∧ ¬G.HasBoundaryChain g}
  have hfin : {g | Minimal (· ∈ X) g}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  refine ⟨hfin.toFinset, fun g hg => (hfin.mem_toFinset.1 hg).1, fun c hc hch hne => ?_⟩
  obtain ⟨g, hgc, hg⟩ :=
    (Set.isPWO_of_wellQuasiOrderedLE X).exists_le_minimal (show c ∈ X from ⟨hne, hc, hch⟩)
  refine ⟨g, hfin.mem_toFinset.2 hg, hgc, fun h h' e => ?_⟩
  simp only [Pi.sub_apply, Nat.cast_sub (hgc _)]
  linear_combination hc h h' e - hg.1.2.1 h h' e

/-- Crossing numbers with the edges add up. -/
theorem edgeSum_add (t t' : F × Fin 3 → ℤ) :
    G.edgeSum (t + t') = G.edgeSum t + G.edgeSum t' := by
  funext e
  simp only [edgeSum, Pi.add_apply]
  ring

/-- Fewer crossings with the edges give a smaller colouring in total. -/
theorem sum_lt_sum_of_edgeSum_le [Fintype F] {c c' : F × Fin 3 → ℕ}
    (hc : G.IsCornerData fun k => (c k : ℤ)) (hc' : G.IsCornerData fun k => (c' k : ℤ))
    (h : G.edgeSum (fun k => (c k : ℤ)) ≤ G.edgeSum (fun k => (c' k : ℤ))) (hne : c ≠ c') :
    ∑ k, c k < ∑ k, c' k := by
  have hside : ∀ k, sideTotal c k ≤ sideTotal c' k := fun k => by
    simpa [edgeSum_side hc, edgeSum_side hc', sideTotal] using h (G.side k.1 k.2)
  have hsum : ∀ b : F × Fin 3 → ℕ, ∑ k, sideTotal b k = 2 * ((∑ k, b k : ℕ) : ℤ) := fun b => by
    simp only [sideTotal, Finset.sum_add_distrib, Nat.cast_sum, two_mul]
    congr 1
    exact Fintype.sum_equiv ⟨prevSide, nextSide, nextSide_prevSide, prevSide_nextSide⟩ _ _
      fun _ => rfl
  by_contra hle
  have heq : ∀ k, sideTotal c k = sideTotal c' k := fun k =>
    (Finset.sum_eq_sum_iff_of_le fun k _ => hside k).1 (le_antisymm
      (Finset.sum_le_sum fun k _ => hside k)
      (by rw [hsum, hsum]; have := not_lt.1 hle; omega)) k (Finset.mem_univ k)
  refine hne (funext fun k => ?_)
  have h₁ := heq k
  have h₂ := heq (nextSide k)
  have h₃ := heq (prevSide k)
  simp only [sideTotal, prevSide_nextSide, prevSide_prevSide] at h₁ h₂ h₃
  omega

end Canon.TriangleGluing
