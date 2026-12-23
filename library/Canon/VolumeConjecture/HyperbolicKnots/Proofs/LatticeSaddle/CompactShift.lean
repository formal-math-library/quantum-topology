import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.LatticeBall
import Mathlib.Data.Pi.Interval

/-!
# Moving a compact set in an imaginary direction

A holomorphic function of several variables is integrated over a compact set `D` of real points.
When `D` moves by a purely imaginary vector, the integral changes at most by the values of the
function near the frontier of `D`.  The set is cut into small cubes for this.

## Main results

* `KashaevVolumeConjecture.LatticeSaddle.exists_cells`: the cubes inside a compact set.
* `KashaevVolumeConjecture.LatticeSaddle.norm_setIntegral_shift_sub_le`: the change of the integral.
-/

open Set MeasureTheory Filter Topology Complex
open VolumeConjecture.Expansion

namespace KashaevVolumeConjecture.LatticeSaddle

variable {n m : ℕ}

/-- Two points of a cube are close. -/
theorem dist_le_of_mem_cell {k : Fin n → ℤ} {x y : Fin n → ℝ} (hx : x ∈ cell m k)
    (hy : y ∈ cell m k) : dist x y ≤ (m : ℝ)⁻¹ := by
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  have h1 := hx.1 i
  have h2 := hx.2 i
  have h3 := hy.1 i
  have h4 := hy.2 i
  simp only [add_div, one_div] at h1 h2 h3 h4
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- A cube that meets a set and its complement is close to the frontier. -/
theorem exists_mem_frontier {D : Set (Fin n → ℝ)} {k : Fin n → ℤ} {x y : Fin n → ℝ}
    (hx : x ∈ cell m k) (hxD : x ∈ D) (hy : y ∈ cell m k) (hyD : y ∉ D) :
    ∃ z ∈ frontier D, z ∈ cell m k := by
  by_contra! h
  have hin : ∀ z ∈ cell m k, z ∈ closure D → z ∈ interior D := fun z hz hzD =>
    not_not.1 fun hi => h z ⟨hzD, hi⟩ hz
  obtain ⟨z, -, hz1, hz2⟩ := (convex_Icc _ _ : Convex ℝ (cell m k)).isPreconnected (interior D)
    (closure D)ᶜ isOpen_interior isClosed_closure.isOpen_compl
    (fun z hz => or_iff_not_imp_right.2 fun hzD => hin z hz (not_not.1 hzD))
    ⟨x, hx, hin x hx (subset_closure hxD)⟩
    ⟨y, hy, fun hyc => hyD (interior_subset (hin y hy hyc))⟩
  exact hz2 (subset_closure (interior_subset hz1))

/-- **The cubes inside a compact set.**  They miss only points near the frontier. -/
theorem exists_cells {D : Set (Fin n → ℝ)} (hD : IsCompact D) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (m : ℕ) (S : Finset (Fin n → ℤ)), 0 < m ∧ (∀ k ∈ S, cell m k ⊆ D) ∧
      (∀ x ∈ D, x ∉ ⋃ k ∈ S, cell m k → x ∈ Metric.thickening ρ (frontier D)) ∧
      ∀ j x, IsOuterFacet m S j x → x ∈ D ∧ x ∈ Metric.thickening ρ (frontier D) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ρ⁻¹
  have hm0 : (0 : ℝ) < m := (inv_pos.2 hρ).trans hm
  have hmρ : (m : ℝ)⁻¹ < ρ := inv_lt_of_inv_lt₀ hρ hm
  have hfin : {k : Fin n → ℤ | cell m k ⊆ D}.Finite := by
    obtain ⟨R, hR⟩ := hD.isBounded.exists_norm_le
    refine (finite_Icc (fun _ : Fin n => -⌈R * m⌉) fun _ => ⌈R * m⌉).subset fun k hk => ?_
    have h1 : (fun i => (k i : ℝ) / m) ∈ cell m k := by
      refine ⟨le_rfl, fun i => ?_⟩
      simp only
      gcongr
      linarith
    have h2 : ∀ i, |(k i : ℝ)| ≤ R * m := fun i => by
      have := (norm_le_pi_norm _ i).trans (hR _ (hk h1))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hm0, div_le_iff₀ hm0] at this
      exact this
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := (abs_le.1 (h2 i)).1
      have h3 := Int.le_ceil (R * m)
      have : (-⌈R * m⌉ : ℝ) ≤ k i := by linarith
      exact_mod_cast this
    · have := (abs_le.1 (h2 i)).2
      have h3 := Int.le_ceil (R * m)
      have : (k i : ℝ) ≤ ⌈R * m⌉ := by linarith
      exact_mod_cast this
  have hclose : ∀ (x : Fin n → ℝ) (k : Fin n → ℤ), x ∈ D → x ∈ cell m k → k ∉ hfin.toFinset →
      x ∈ Metric.thickening ρ (frontier D) := fun x k hxD hx hk => by
    rw [Finite.mem_toFinset, mem_ofPred_eq, not_subset] at hk
    obtain ⟨y, hy, hyD⟩ := hk
    obtain ⟨z, hz, hzk⟩ := exists_mem_frontier hx hxD hy hyD
    exact Metric.mem_thickening_iff.2 ⟨z, hz, (dist_le_of_mem_cell hx hzk).trans_lt hmρ⟩
  refine ⟨m, hfin.toFinset, Nat.cast_pos.1 hm0, fun k hk => by simpa using hk, fun x hx hxS => ?_,
    fun j x hx => ?_⟩
  · obtain ⟨k, hk⟩ := exists_mem_cell (Nat.cast_pos.1 hm0) x
    exact hclose x k hx hk fun h => hxS (mem_biUnion h hk)
  · obtain ⟨⟨k, hk, hxk⟩, k', hk', hxk'⟩ := hx.exists_notMem
    have hxD : x ∈ D := (by simpa using hk : cell m k ⊆ D) hxk
    exact ⟨hxD, hclose x k' hxD hxk' hk'⟩

/-- The integrals over the cubes add up to the integral over their union. -/
theorem sum_setIntegral_cell {S : Finset (Fin n → ℤ)} {g : (Fin n → ℝ) → ℂ}
    (hg : ContinuousOn g (⋃ k ∈ S, cell m k)) :
    ∑ k ∈ S, ∫ x in cell m k, g x = ∫ x in ⋃ k ∈ S, cell m k, g x := by
  have hW : (⋃ k ∈ S, cell m k) = ⋃ k : S, cell m (k : Fin n → ℤ) := by ext; simp
  rw [hW, integral_iUnion_ae (fun k : S => (measurableSet_cell m _).nullMeasurableSet)
    (fun k l hkl => aedisjoint_cell m fun e => hkl (Subtype.ext e))
    (hW ▸ hg.integrableOn_compact (isCompact_biUnion_cell m S)), tsum_fintype,
    Finset.univ_eq_attach, Finset.sum_attach S fun k => ∫ x in cell m k, g x]

/-- **Moving cubes.**  The integral over a union of cubes at the height `y` changes, when the cubes
are moved by an imaginary vector, at most by a multiple of the bound on the outer facets. -/
theorem norm_setIntegral_shift_sub_le {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → ℂ}
    {S : Finset (Fin n → ℤ)} {y w : Fin n → ℝ} {B : ℝ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (hm : 0 < m)
    (hmem : ∀ k ∈ S, ∀ x ∈ cell m k, ∀ s ∈ Icc (0 : ℝ) 1, complexPoint x (y + s • w) ∈ U)
    (hside : ∀ j x, IsOuterFacet m S j x → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖F (complexPoint x (y + s • w))‖ ≤ B) :
    ‖(∫ x in ⋃ k ∈ S, cell m k, F (complexPoint x (y + w))) -
        ∫ x in ⋃ k ∈ S, cell m k, F (complexPoint x y)‖ ≤
      2 * (∑ j, |w j|) * S.card * (m / (m : ℝ) ^ n) * B := by
  have hcont : ∀ s ∈ Icc (0 : ℝ) 1,
      ContinuousOn (fun x => F (complexPoint x (y + s • w))) (⋃ k ∈ S, cell m k) := fun s hs =>
    hF.continuousOn.comp (continuous_complexPoint continuous_id continuous_const).continuousOn
      fun x hx => by
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
        exact hmem k hk x hxk s hs
  have h1 := sum_setIntegral_cell (hcont 1 ⟨zero_le_one, le_rfl⟩)
  have h0 := sum_setIntegral_cell (hcont 0 ⟨le_rfl, zero_le_one⟩)
  simp only [one_smul, zero_smul, add_zero] at h1 h0
  have hadd : ∀ x v : Fin n → ℝ, complexPoint x v + complexPoint 0 y = complexPoint x (y + v) :=
    fun x v => funext fun i => by
      simp only [Pi.add_apply, complexPoint_apply, Pi.zero_apply, ofReal_zero, ofReal_add]
      ring
  have h := norm_integral_affineShift_sub_le (F := fun z => F (z + complexPoint 0 y)) (B := B)
    (L := fun j => |w j|) (hU.preimage (continuous_add_const (complexPoint 0 y)))
    (hF.comp (differentiable_id.add_const _).differentiableOn fun z hz => hz) hm S w 0 0
    (by simpa [hadd] using hmem) (by simpa [hadd] using hside) (by simp)
  rw [← h1, ← h0]
  simpa [hadd] using h

end KashaevVolumeConjecture.LatticeSaddle
