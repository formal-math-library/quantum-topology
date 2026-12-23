import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.ExactSum
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SimplexSaddleAbove

/-!
# The cells of the lattice inside the simplex of a double twist knot

The cells of the lattice that lie in the shrunk simplex contain the part with a large rate, and the
other cells of the simplex are close to its boundary.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.innerCells`

## Main results

* `KashaevVolumeConjecture.DoubleTwist.eventually_mem_innerCells`: the part with a large rate.
* `KashaevVolumeConjecture.DoubleTwist.exists_re_corner_le`: the other cells.
-/

noncomputable section

open Complex Finset Filter Topology
open VolumeConjecture.Expansion Hyperbolic
open scoped Real

namespace KashaevVolumeConjecture.DoubleTwist

open TwistKnots LatticeSaddle

/-- The cells of the lattice in the shrunk simplex. -/
def innerCells (N : ℕ) (η : ℝ) : Finset (Fin 3 → ℤ) :=
  open scoped Classical in {κ ∈ simplexCells N | cell N κ ⊆ shrunkSimplex η}

/-- The corners of two points of a cell. -/
theorem abs_realCorner_sub_le {N : ℕ} {κ : Fin 3 → ℤ} {x x' : Fin 3 → ℝ} (hx : x ∈ cell N κ)
    (hx' : x' ∈ cell N κ) (i : Fin 4) : |realCorner x i - realCorner x' i| ≤ 3 / N := by
  have h : ∀ j, |x j - x' j| ≤ 1 / N := fun j => by
    have h1 := hx.1 j
    have h2 := hx.2 j
    have h3 := hx'.1 j
    have h4 := hx'.2 j
    simp only [add_div] at h2 h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  have h2 := abs_le.1 (h 2)
  have e : (3 : ℝ) / N = 1 / N + 1 / N + 1 / N := by ring
  rw [e]
  have hN : (0 : ℝ) ≤ 1 / N := by positivity
  fin_cases i <;> simp only [realCorner, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The cells that meet the part with a large rate lie in the shrunk simplex. -/
theorem eventually_mem_innerCells : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ N : ℕ in atTop, ∀ κ : Fin 3 → ℤ,
    (cell N κ ∩ highPart).Nonempty → κ ∈ innerCells N η := by
  obtain ⟨η₀, h₀, hη₀⟩ := (eventually_highPart_subset.and self_mem_nhdsWithin).exists
  have hη₀ : 0 < η₀ := hη₀
  filter_upwards [Ioo_mem_nhdsGT (half_pos hη₀)] with η hη
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat 3).eventually_le_const hη.1,
    eventually_gt_atTop 0] with N hN hN0 κ ⟨x, hx, hxD⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hsub : cell N κ ⊆ shrunkSimplex η := fun x' hx' i => by
    have h1 := (abs_le.1 (abs_realCorner_sub_le hx hx' i)).2
    have h2 := h₀ hxD i
    linarith [hη.2]
  have h1 : (fun i => (κ i : ℝ) / N) ∈ shrunkSimplex η := hsub ⟨fun i => le_rfl, fun i =>
    div_le_div_of_nonneg_right (by simp) hN'.le⟩
  have h2 : ∀ i, 0 < N * realCorner (fun i => (κ i : ℝ) / N) i := fun i =>
    mul_pos hN' (hη.1.trans_le (h1 i))
  have a0 := h2 0
  have a1 := h2 1
  have a2 := h2 2
  have a3 := h2 3
  simp only [realCorner, Matrix.cons_val, mul_sub, mul_add, mul_div_cancel₀ _ hN'.ne'] at a0 a1 a2
  simp only [realCorner, Matrix.cons_val, mul_sub, mul_div_cancel₀ _ hN'.ne', mul_one] at a3
  norm_cast at a0 a1 a2 a3
  classical
  refine mem_filter.2 ⟨mem_image.2 ⟨((κ 0).toNat, (κ 1).toNat, (κ 2).toNat), ?_, ?_⟩, hsub⟩
  · simp only [mem_filter, mem_product, mem_range]
    omega
  · ext i
    fin_cases i <;> simp <;> omega

/-- The other cells are close to the boundary of the simplex. -/
theorem exists_re_corner_le {N : ℕ} {η : ℝ} {κ : Fin 3 → ℤ} (hκ : κ ∈ simplexCells N)
    (h : κ ∉ innerCells N η) :
    ∃ i, (corner (complexPoint (cellCenter N κ) 0) i).re ≤ η + 3 / N := by
  classical
  have h1 : ¬cell N κ ⊆ shrunkSimplex η := fun h1 => h (mem_filter.2 ⟨hκ, h1⟩)
  obtain ⟨x, hx, hxη⟩ := Set.not_subset.1 h1
  obtain ⟨i, hi⟩ := not_forall.1 hxη
  refine ⟨i, ?_⟩
  rw [corner_complexPoint_zero, ofReal_re]
  linarith [(abs_le.1 (abs_realCorner_sub_le (cellCenter_mem_cell N κ) hx i)).2]

end KashaevVolumeConjecture.DoubleTwist

end
