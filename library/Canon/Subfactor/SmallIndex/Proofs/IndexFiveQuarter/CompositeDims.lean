import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.GraphsDims
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.GraphsWalk
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.Classes

/-!
# Box dimensions of the composites

A composite realisation of a lattice or of its dual gives the lattice the box dimensions of its
word data, as the box spaces `A 0 n` of a lattice and of its dual have the same dimensions. With a
first coincidence of words these are three lists.

## Main results

* `FarTopology.Subfactor.finrank_dual_alg_zero`: the boxes of the dual.
* `FarTopology.Subfactor.HasCompositeRealisation.exists_irreducible`: an irreducible realisation
  of the lattice or its dual.
* `FarTopology.Subfactor.dims_mem_compositeDims`: a first coincidence gives one of the lists.
-/

open LambdaLattice SmallIndexSubfactors Module
open VonNeumannAlgebra (jonesIndex)
open scoped ENNReal goldenRatio

universe u

namespace FarTopology.Subfactor

open _root_.Subfactor _root_.Subfactor.Gap

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The spaces `A 0 n` of a lattice and of its dual have the same dimension. -/
theorem finrank_dual_alg_zero (L : LambdaLattice 𝔄) (n : ℕ) :
    finrank ℂ (L.dual.alg 0 n) = finrank ℂ (L.alg 0 n) := by
  rw [L.finrank_alg_succ 0 n (Nat.zero_le n)]
  exact LambdaLattice.finrank_comap_subtype (L.alg_succ_le_dualCarrier 0 n)

/-- A composite realisation is irreducible, with indices `φ + 1` and `2`, and gives every box
dimension of the lattice. -/
theorem HasCompositeRealisation.exists_irreducible (h : HasCompositeRealisation.{u} L)
    (h01 : L.alg 0 1 = ⊥) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N P M : VonNeumannAlgebra K), N.IsIIOneFactor ∧ P.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        N ≤ P ∧ P ≤ M ∧ IsIrreducible N M ∧
        (IsStandardInvariant N M L.toCommutingSquareLattice ∨
          IsStandardInvariant N M L.dual.toCommutingSquareLattice) ∧
        jonesIndex N P = ENNReal.ofReal (φ + 1) ∧ jonesIndex P M = 2 := by
  obtain ⟨K, _, _, _, N, P, M, hN, hP, hM, hNP, hPM, hor, hp, hq⟩ := h
  refine ⟨K, _, _, _, N, P, M, hN, hP, hM, hNP, hPM, ?_, hor, ?_, hq⟩
  · rcases hor with hL | hL
    · exact (isIrreducible_iff hL).2 h01
    · exact (isIrreducible_iff hL).2 (alg_zero_one_dual_eq_bot h01)
  · rw [hp, Real.goldenRatio]
    ring_nf

/-- **The dimensions at a first coincidence.** When one lattice of the pair has the box dimensions
of word data with a first coincidence `k + 1 ≤ 3`, the lattice has one of the three lists. -/
theorem dims_mem_compositeDims {I : Type*} [Finite I] (W : WordData I) {L' : ℕ → ℕ}
    (hor : (∀ n, L' n = finrank ℂ (L.alg 0 n)) ∨ ∀ n, L' n = finrank ℂ (L.dual.alg 0 n))
    (hW : ∀ n, L' n = W.boxCount n) {k : ℕ} (hk3 : k + 1 ≤ 3) (hk : W.NoCoincidence (k + 1))
    (heq : W.a (2 * (k + 1)) = W.b (2 * (k + 1))) :
    (List.range 13).map (fun n => finrank ℂ (L.alg 0 n)) ∈ compositeDims := by
  have hL : (fun n => finrank ℂ (L.alg 0 n)) = W.boxCount := funext fun n => by
    rcases hor with h | h
    · rw [← hW, h]
    · rw [← hW, h, finrank_dual_alg_zero]
  have := Fintype.ofFinite I
  rw [hL]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact List.mem_cons.2 (Or.inl (W.map_boxCount_one hk heq))
  · exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl (W.map_boxCount_two hk heq))))
  · exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_cons.2
      (Or.inl (W.map_boxCount_three hk heq))))))

end FarTopology.Subfactor
