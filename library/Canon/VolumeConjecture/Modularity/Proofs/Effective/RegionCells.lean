import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.LatticeBall
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.RealBound

/-!
# The cubes inside a region

The cubes of level `N` inside a region of the unit cube: their outer facets and the centres of the
other cubes lie within `1 / N` of a point off the region, they cover every point whose ball of
radius `1 / N` lies in the region, there are at most `Nⁿ` times the volume of the region of them,
and their indices are indices of a q-Pochhammer sum whose symbols are in range over the region.

## Main definitions

* `VolumeConjecture.ModularityAux.innerCells N K`: the indices of the cubes inside `K`.

## Main results

* `VolumeConjecture.ModularityAux.exists_notMem_of_isOuterFacet`: the outer facets.
* `VolumeConjecture.ModularityAux.card_innerCells_le`: their number.
* `VolumeConjecture.ModularityAux.innerCells_subset_indices`: they are indices of the sum.
-/

noncomputable section

open MeasureTheory Metric Set VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {N : ℕ} {K : Set (Fin n → ℝ)}

/-- The indices of the cubes of level `N` in the unit cube that lie inside `K`. -/
def innerCells (N : ℕ) (K : Set (Fin n → ℝ)) : Finset (Fin n → ℤ) :=
  @Finset.filter _ (fun k => cell N k ⊆ K) (Classical.decPred _)
    (Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) N)

theorem mem_innerCells_iff {k : Fin n → ℤ} : k ∈ innerCells N K ↔
    k ∈ (Fintype.piFinset fun _ : Fin n => Finset.Ico (0 : ℤ) N) ∧ cell N k ⊆ K :=
  @Finset.mem_filter _ _ (Classical.decPred _) _ _

theorem cell_subset_of_mem_innerCells {k : Fin n → ℤ} (h : k ∈ innerCells N K) : cell N k ⊆ K :=
  (mem_innerCells_iff.1 h).2

/-- Inside the unit cube the indices are exactly those of the cubes inside the region. -/
theorem mem_innerCells (hN : 0 < N) (hK : K ⊆ Icc 0 1) {k : Fin n → ℤ} :
    k ∈ innerCells N K ↔ cell N k ⊆ K := by
  refine ⟨cell_subset_of_mem_innerCells, fun h => mem_innerCells_iff.2 ⟨?_, h⟩⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
  have hc := hK (h (cellCenter_mem_cell N k))
  have h0 : (0 : ℝ) ≤ cellCenter N k i := hc.1 i
  have h1 : cellCenter N k i ≤ 1 := hc.2 i
  rw [cellCenter, div_le_one (by positivity)] at h1
  rw [cellCenter, le_div_iff₀ (by positivity), zero_mul] at h0
  have h0' : (0 : ℤ) ≤ 2 * k i + 1 := by exact_mod_cast h0
  have h1' : 2 * k i + 1 ≤ 2 * (N : ℤ) := by exact_mod_cast h1
  omega

/-- Two points of one cube are within `1 / N`. -/
theorem dist_le_of_mem_cell {k : Fin n → ℤ} {x y : Fin n → ℝ} (hx : x ∈ cell N k)
    (hy : y ∈ cell N k) : dist y x ≤ (N : ℝ)⁻¹ := by
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  have h := Real.dist_le_of_mem_Icc (show y i ∈ Icc _ _ from ⟨hy.1 i, hy.2 i⟩)
    (show x i ∈ Icc _ _ from ⟨hx.1 i, hx.2 i⟩)
  rwa [← sub_div, add_sub_cancel_left, one_div] at h

/-- An outer facet lies in the region, within `1 / N` of a point off it. -/
theorem exists_notMem_of_isOuterFacet (hN : 0 < N) (hK : K ⊆ Icc 0 1) {j : Fin n} {x : Fin n → ℝ}
    (hx : IsOuterFacet N (innerCells N K) j x) : x ∈ K ∧ ∃ y ∉ K, dist y x ≤ (N : ℝ)⁻¹ := by
  obtain ⟨⟨k, hk, hxk⟩, k', hk', hxk'⟩ := hx.exists_notMem
  refine ⟨cell_subset_of_mem_innerCells hk hxk, ?_⟩
  rw [mem_innerCells hN hK, Set.not_subset] at hk'
  obtain ⟨y, hy, hyK⟩ := hk'
  exact ⟨y, hyK, dist_le_of_mem_cell hxk' hy⟩

/-- The centre of another cube is within `1 / N` of a point off the region. -/
theorem exists_notMem_cellCenter (hN : 0 < N) (hK : K ⊆ Icc 0 1) {k : Fin n → ℤ}
    (hk : k ∉ innerCells N K) : ∃ y ∉ K, dist y (cellCenter N k) ≤ (N : ℝ)⁻¹ := by
  rw [mem_innerCells hN hK, Set.not_subset] at hk
  obtain ⟨y, hy, hyK⟩ := hk
  exact ⟨y, hyK, dist_le_of_mem_cell (cellCenter_mem_cell N k) hy⟩

/-- A point whose ball of radius `1 / N` lies in the region is in one of the cubes. -/
theorem mem_biUnion_innerCells (hN : 0 < N) (hK : K ⊆ Icc 0 1) {x : Fin n → ℝ}
    (hx : closedBall x (N : ℝ)⁻¹ ⊆ K) : x ∈ ⋃ k ∈ innerCells N K, cell N k := by
  obtain ⟨k, hk⟩ := exists_mem_cell hN x
  exact mem_iUnion₂.2 ⟨k, (mem_innerCells hN hK).2 fun y hy =>
    hx (mem_closedBall.2 (dist_le_of_mem_cell hk hy)), hk⟩

/-- There are at most `Nⁿ` times the volume of the region of them. -/
theorem card_innerCells_le (hN : 0 < N) (hK : K ⊆ Icc 0 1) :
    ((innerCells N K).card : ℝ) ≤ (N : ℝ) ^ n * volume.real K := by
  have hfin : volume K ≠ ⊤ := ((measure_mono hK).trans_lt isCompact_Icc.measure_lt_top).ne
  have e : volume.real (⋃ k ∈ innerCells N K, cell N k) =
      (innerCells N K).card * ((N : ℝ) ^ n)⁻¹ := by
    rw [measureReal_biUnion_finset₀ (fun k _ l _ h => aedisjoint_cell N h)
      (fun k _ => (measurableSet_cell N k).nullMeasurableSet)
      fun k _ => (isCompact_cell N k).measure_lt_top.ne]
    simp [volume_real_cell]
  have h : volume.real (⋃ k ∈ innerCells N K, cell N k) ≤ volume.real K :=
    measureReal_mono (iUnion₂_subset fun _ => cell_subset_of_mem_innerCells) hfin
  rw [e, mul_inv_le_iff₀ (pow_pos (Nat.cast_pos.2 hN) n), mul_comm] at h
  exact h

/-- A sum of level `N` has at most `Nⁿ` terms. -/
theorem card_indices_le (D : DilogData n) (N : ℕ) : ((D.indices N).card : ℝ) ≤ (N : ℝ) ^ n := by
  have h : (D.indices N).card ≤ (Fintype.piFinset fun _ : Fin n => Finset.Ico (0 : ℤ) N).card :=
    Finset.card_filter_le _ _
  rw [Fintype.card_piFinset] at h
  simp only [Int.card_Ico, sub_zero, Int.toNat_natCast, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  exact_mod_cast h

/-- Where all symbols are in range over the region, the cubes inside are indices of the sum. -/
theorem innerCells_subset_indices (D : DilogData n) (hN : 0 < N)
    (hargs : ∀ x ∈ K, ∀ j,
      0 < (N : ℝ) * (D.term j).realArg x + ((D.term j).shift).re ∧
        (N : ℝ) * (D.term j).realArg x + ((D.term j).shift).re < N) :
    innerCells N K ⊆ D.indices N := by
  intro k hk
  refine Finset.mem_filter.2 ⟨(mem_innerCells_iff.1 hk).1, fun j => ?_⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨h0, h1⟩ := hargs _ (cell_subset_of_mem_innerCells hk (cellCenter_mem_cell N k)) j
  set a : ℝ := (D.term j).realArg (cellCenter N k)
  set s : ℝ := ((D.term j).shift).re
  set i : ℤ := (D.term j).index N k
  have h : a + s / N = (2 * (i : ℝ) + 1) / (2 * N) := by
    have h := congrArg Complex.re ((D.term j).arg_cellCenter hN k)
    rw [DilogTerm.arg_complexPoint, show (2 * ((i : ℤ) : ℂ) + 1) / (2 * N) =
      (((2 * (i : ℝ) + 1) / (2 * N) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re] at h
    simpa [Complex.div_natCast_re, a, s] using h
  field_simp at h
  have l0 : (0 : ℝ) < ((2 * i + 1 : ℤ) : ℝ) := by push_cast; linarith
  have l1 : ((2 * i + 1 : ℤ) : ℝ) < ((2 * N : ℤ) : ℝ) := by push_cast; linarith
  rw [Int.cast_pos] at l0
  rw [Int.cast_lt] at l1
  omega

end VolumeConjecture.ModularityAux

end
