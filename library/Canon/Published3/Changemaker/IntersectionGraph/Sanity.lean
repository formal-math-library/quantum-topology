import Canon.Lemmas.Links3.Changemaker.ThreeChain
import Canon.Published3.Changemaker.IntersectionGraph
import Canon.Published3.Changemaker.Intervals.Sanity
import Canon.Published3.Changemaker.LinearModel.Sanity
import Canon.Published3.Changemaker.PairingGraph
import Canon.Published3.Changemaker.StandardBasis

/-!
# Tests for the intersection graph

* The edges for vectors `v_i = ±[T_i]`; the graph is a subgraph of the pairing graph and has no
  claw.
* Values in the linear lattice with the weights `2, 3, 2` and for the changemaker `(1, 1, 2)`.
-/

namespace Published3.IntersectionGraphSanity

open Matrix ThreeChain LinearLatticeSumSanity

section General

variable {ι κ : Type*} [Fintype κ] {L : Submodule ℤ (κ → ℤ)} {M : LinearModel L}

/-- The interval of the vector `±[T]` is `T`. -/
theorem interval_eq {x : L} {T : Finset (Σ k, Fin (M.rank k))} {ε : ℤˣ}
    (h : M.toLinearEquiv x = ε • vertexSum T) : M.interval x = T := by
  ext i
  simp [LinearModel.interval, h, vertexSum_apply, Units.smul_def]

variable {v : ι → L} {T : ι → Finset (Σ k, Fin (M.rank k))} {ε : ι → ℤˣ}
  (h : ∀ i, M.toLinearEquiv (v i) = ε i • vertexSum (T i))

include h

/-- The edges of the intersection graph of the vectors `v_i = ±[T_i]` join the indices of abutting
intervals. -/
theorem intersectionGraph_adj_iff {i j : ι} :
    (M.intersectionGraph v).Adj i j ↔ AbuttingIntervals (T i) (T j) := by
  simp only [LinearModel.intersectionGraph, abuttingGraph, SimpleGraph.fromRel_adj,
    interval_eq (h _)]
  constructor
  · rintro ⟨-, h | h⟩
    exacts [h, (IntervalsSanity.abutting_symm h).1]
  · exact fun h => ⟨fun e => (IntervalsSanity.abutting_symm h).2 (by rw [e]), Or.inl h⟩

/-- The intersection graph is a subgraph of the pairing graph. -/
theorem intersectionGraph_le_pairingGraph :
    M.intersectionGraph v ≤ pairingGraph (dotProductBilin ℤ ℤ) fun i => (v i : κ → ℤ) := by
  intro i j hij
  have hne := hij.ne
  rw [intersectionGraph_adj_iff h] at hij
  have key : vertexSum (T i) ⬝ᵥ linearLatticeSum M.weight *ᵥ vertexSum (T j) ≠ 0 := by
    rcases hij with hij | hij
    · rw [IntervalsSanity.form_of_consecutive _ hij]
      decide
    · rw [IntervalsSanity.form_of_shareEndpoint _ hij]
      have := Finset.sum_nonneg fun v (_ : v ∈ T i ∩ T j) =>
        sub_nonneg.2 (M.two_le_weight v.1 v.2)
      omega
  refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ?_⟩
  change (v i : κ → ℤ) ⬝ᵥ (v j : κ → ℤ) ≠ 0
  rw [← M.inner_eq, h, h, Units.smul_def, Units.smul_def, mulVec_smul, dotProduct_smul,
    smul_dotProduct]
  exact smul_ne_zero (ε j).ne_zero (smul_ne_zero (ε i).ne_zero key)

/-- The intersection graph has no claw if the intervals are different: of three vertices that are
joined to a fourth one, some two are joined. -/
theorem exists_adj (hT : Function.Injective T) {i j k l : ι}
    (hj : (M.intersectionGraph v).Adj i j) (hk : (M.intersectionGraph v).Adj i k)
    (hl : (M.intersectionGraph v).Adj i l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (M.intersectionGraph v).Adj j k ∨ (M.intersectionGraph v).Adj j l ∨
      (M.intersectionGraph v).Adj k l := by
  rw [intersectionGraph_adj_iff h] at hj hk hl
  simp only [intersectionGraph_adj_iff h]
  exact IntervalsSanity.exists_abutting hj hk hl (hT.ne hjk) (hT.ne hjl) (hT.ne hkl)

end General

/-- The graph of the intervals `{x₁}, …, {xₙ}` of a linear lattice is a path. -/
theorem abuttingGraph_single (n : ℕ) :
    (abuttingGraph fun i : Fin n => ({⟨0, i⟩} : Finset (Σ _ : Fin 1, Fin n))) =
      SimpleGraph.pathGraph n := by
  have h (i : Fin n) : ({⟨0, i⟩} : Finset (Σ _ : Fin 1, Fin n)) =
      IntervalsSanity.run (n := fun _ : Fin 1 => n) 0 i i := by
    rw [IntervalsSanity.run, Finset.Icc_self, Finset.map_singleton]
    rfl
  ext i j
  simp only [abuttingGraph, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj, h]
  rw [AbuttingIntervals, AbuttingIntervals, IntervalsSanity.consecutive_run_iff le_rfl le_rfl,
    IntervalsSanity.consecutive_run_iff le_rfl le_rfl,
    IntervalsSanity.shareEndpoint_run_iff le_rfl le_rfl,
    IntervalsSanity.shareEndpoint_run_iff le_rfl le_rfl]
  omega

/-- The intervals `{x₁, x₂}`, `{x₂, x₃}` and `{x₁}` form a path with `{x₁}` in the middle. -/
theorem abuttingGraph_three :
    (abuttingGraph (n := fun _ : Fin 1 => 3) ![{⟨0, 0⟩, ⟨0, 1⟩}, {⟨0, 1⟩, ⟨0, 2⟩}, {⟨0, 0⟩}]) =
      SimpleGraph.fromRel fun i _ => i = 2 := by
  ext i j
  simp only [abuttingGraph, SimpleGraph.fromRel_adj]
  revert i j
  decide +kernel

/-- In the linear lattice with the generators `x₁, x₂, x₃` and the weights `2, 3, 2`, the intervals
`{x₁, x₂}` and `{x₂, x₃}` do not abut. -/
theorem not_adj_overlap :
    ¬ (model.intersectionGraph ![vector 1 1 0, vector 0 1 1, vector 1 0 0]).Adj 0 1 := by
  simp only [LinearModel.intersectionGraph, abuttingGraph, SimpleGraph.fromRel_adj]
  decide

/-- The intervals `{x₁, x₂}` and `{x₁}` share an endpoint. -/
theorem adj_shareEndpoint :
    (model.intersectionGraph ![vector 1 1 0, vector 0 1 1, vector 1 0 0]).Adj 0 2 := by
  simp only [LinearModel.intersectionGraph, abuttingGraph, SimpleGraph.fromRel_adj]
  decide

/-- The intervals `{x₁}` and `{x₂, x₃}` are consecutive. -/
theorem adj_consecutive :
    (model.intersectionGraph ![vector 1 1 0, vector 0 1 1, vector 1 0 0]).Adj 1 2 := by
  simp only [LinearModel.intersectionGraph, abuttingGraph, SimpleGraph.fromRel_adj]
  decide

/-- The standard basis of the complement of the changemaker `(1, 1, 2)`. -/
def standardOneOneTwo : Fin 2 → LinearModelSanity.perp ![1, 1, 2] :=
  ![⟨![1, -1, 0], show ![1, -1, 0] ⬝ᵥ ![1, 1, 2] = 0 by decide⟩,
    ⟨![1, 1, -1], show ![1, 1, -1] ⬝ᵥ ![1, 1, 2] = 0 by decide⟩]

/-- These vectors are the standard basis. -/
theorem standardOneOneTwo_eq (j : Fin 2) :
    (standardOneOneTwo j).1 = Changemaker.standardBasis ![1, 1, 2] j := by
  revert j
  decide +kernel

/-- The intersection graph for the changemaker `(1, 1, 2)` has no edges: the lattice is the sum of
two linear lattices, each spanned by one of the two vectors. -/
theorem intersectionGraph_oneOneTwo :
    LinearModelSanity.oneOneTwo.intersectionGraph standardOneOneTwo = ⊥ := by
  ext i j
  simp only [LinearModel.intersectionGraph, abuttingGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.bot_adj, iff_false]
  revert i j
  decide +kernel

end Published3.IntersectionGraphSanity
