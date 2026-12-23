import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Cell
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.ContourShift
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.LatticeSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Saddle

/-!
# Lattice sums against an integral over a ball

The sum of a holomorphic function over a finite part of a lattice is its integral over a ball in a
slanted plane, times the covolume, up to the suprema of the function on the parts left out.  The
lattice `(k + 1/2) / N` is the basic case; an affine change of variable carries it to the lattice
`(k + δ) / L` of any real level `L ≥ 1` and any shift `δ`.

## Main definitions

* `VolumeConjecture.Expansion.shiftedPoint L δ k`: the point `(k + δ) / L`.

## Main results

* `VolumeConjecture.Expansion.norm_sum_sub_setIntegral_biUnion_le`: the sum over cubes against
  the integral over the same cubes, shifted.
* `VolumeConjecture.Expansion.norm_sum_sub_setIntegral_le`: the cubes of natural level.
* `VolumeConjecture.Expansion.norm_shifted_sum_sub_setIntegral_le`: real levels and any shift.
* `VolumeConjecture.Expansion.exists_card_shiftedPoint_le`: the number of points in a bounded set.
-/

noncomputable section

open Filter Topology MeasureTheory Metric Finset Set Matrix
open scoped Pointwise

namespace VolumeConjecture.Expansion

variable {n : ℕ}

/-- A point of a cube is within `1 / N` of its centre. -/
theorem dist_cellCenter_le {N : ℕ} {k : Fin n → ℤ} {x : Fin n → ℝ} (hx : x ∈ cell N k) :
    dist x (cellCenter N k) ≤ (N : ℝ)⁻¹ := by
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  have h1 : (k i : ℝ) / N ≤ x i := hx.1 i
  have h2 : x i ≤ ((k i : ℝ) + 1) / N := hx.2 i
  have e : (cellCenter N k i : ℝ) = (k i : ℝ) / N + (N : ℝ)⁻¹ / 2 := by
    rcases N.eq_zero_or_pos with rfl | hN
    · simp [cellCenter]
    · simp only [cellCenter]; field_simp
  rw [add_div, one_div] at h2
  rw [Real.dist_eq, e, abs_le]
  constructor <;> linarith [inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) N)]

/-- Every point lies in a cube. -/
theorem exists_mem_cell {N : ℕ} (hN : 0 < N) (x : Fin n → ℝ) : ∃ k, x ∈ cell N k := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine ⟨fun i => ⌊x i * N⌋, fun i => ?_, fun i => ?_⟩ <;> simp only
  · rw [div_le_iff₀ hN']; exact Int.floor_le _
  · rw [le_div_iff₀ hN']; exact (Int.lt_floor_add_one _).le

/-- An outer facet lies also in a cube outside the set. -/
theorem IsOuterFacet.exists_notMem {N : ℕ} {S : Finset (Fin n → ℤ)} {j : Fin n} {x : Fin n → ℝ}
    (h : IsOuterFacet N S j x) :
    (∃ k ∈ S, x ∈ cell N k) ∧ ∃ k, k ∉ S ∧ x ∈ cell N k := by
  obtain ⟨k, hk, hx, h⟩ := h
  refine ⟨⟨k, hk, hx⟩, ?_⟩
  rcases h with ⟨hxj, hk'⟩ | ⟨hxj, hk'⟩
  all_goals
    refine ⟨_, hk', fun i => ?_, fun i => ?_⟩ <;> rcases eq_or_ne i j with rfl | hi
    all_goals
      first
      | (simp [hi]; exact hx.1 i)
      | (simp [hi]; exact hx.2 i)
      | (simp [hxj]; gcongr; linarith)
      | simp [hxj]

/-- Two cubes overlap in a null set. -/
theorem aedisjoint_cell (N : ℕ) :
    Pairwise (Function.onFun (AEDisjoint volume) (cell (n := n) N)) := by
  intro k l hkl
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hkl
  rw [Function.onFun, AEDisjoint, cell, cell, Icc_inter_Icc, Real.volume_Icc_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) (ENNReal.ofReal_eq_zero.2 ?_)
  simp only [Pi.sup_apply, Pi.inf_apply]
  have key : ∀ p q : ℤ, p < q → ((p : ℝ) + 1) / N ≤ (q : ℝ) / N := fun p q h =>
    div_le_div_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.2 h) (Nat.cast_nonneg N)
  rcases lt_or_gt_of_ne hi with h | h
  all_goals
    have := key _ _ h
    linarith [min_le_left (((k i : ℝ) + 1) / N) (((l i : ℝ) + 1) / N),
      min_le_right (((k i : ℝ) + 1) / N) (((l i : ℝ) + 1) / N),
      le_max_left ((k i : ℝ) / N) ((l i : ℝ) / N), le_max_right ((k i : ℝ) / N) ((l i : ℝ) / N)]

/-- The union of finitely many cubes is compact. -/
theorem isCompact_biUnion_cell (N : ℕ) (S : Finset (Fin n → ℤ)) :
    IsCompact (⋃ k ∈ S, cell N k) :=
  S.finite_toSet.isCompact_biUnion fun k _ => isCompact_cell N k

/-- The volume of a union of cubes is at most their number over `Nⁿ`. -/
theorem volume_real_biUnion_cell_le {N : ℕ} (S : Finset (Fin n → ℤ)) :
    volume.real (⋃ k ∈ S, cell N k) ≤ S.card / (N : ℝ) ^ n := by
  refine (measureReal_biUnion_finset_le S _).trans ?_
  simp [volume_real_cell, div_eq_mul_inv]

/-- A function holomorphic on a domain containing the shifted cubes is integrable there. -/
theorem integrableOn_affineShift {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F U) {N : ℕ} {S : Finset (Fin n → ℤ)} {x₀ v : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hmemv : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ s ∈ Icc (0 : ℝ) 1,
      complexPoint x (s • (v + A *ᵥ (x - x₀))) ∈ U) :
    IntegrableOn (fun x => F (complexPoint x (v + A *ᵥ (x - x₀)))) (⋃ k ∈ S, cell N k) :=
  (hF.continuousOn.comp
    (continuous_complexPoint continuous_id (continuous_const.add (Continuous.matrix_mulVec
      continuous_const (continuous_id.sub continuous_const)))).continuousOn fun x hx => by
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
      simpa using hmemv k hk x hxk 1 (by simp)).integrableOn_compact (isCompact_biUnion_cell N S)

/-- The sum over the centres of the cubes of `S` against the integral over the shifted cubes. -/
theorem norm_sum_sub_setIntegral_biUnion_le {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → ℂ} {N : ℕ}
    {Y : Fin n → ℝ} {Ym B L : ℝ} {x₀ v : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hN : 0 < N)
    (hY : ∀ j, 0 < Y j) (hYm : ∀ j, Y j ≤ Ym)
    (hexp : ∀ j, Real.exp (-(2 * Real.pi * N * Y j)) ≤ 1 / 2)
    {S : Finset (Fin n → ℤ)}
    (hmemY : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ j, ∀ y, |y| ≤ Y j → complexPoint x (Pi.single j y) ∈ U)
    (hmemv : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ s ∈ Icc (0 : ℝ) 1,
      complexPoint x (s • (v + A *ᵥ (x - x₀))) ∈ U)
    (hline : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ j, ∀ y, |y| = Y j →
      ‖F (complexPoint x (Pi.single j y))‖ * Real.exp (-(2 * Real.pi * N * Y j)) ≤ B)
    (hside : ∀ j x, IsOuterFacet N S j x → ∀ y, |y| ≤ Y j →
      ‖F (complexPoint x (Pi.single j y))‖ * Real.exp (-(2 * Real.pi * N * |y|)) ≤ B)
    (hseg : ∀ j x, IsOuterFacet N S j x → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖F (complexPoint x (s • (v + A *ᵥ (x - x₀))))‖ ≤ B)
    (hL : ∀ j x, IsOuterFacet N S j x → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖((1 + ((s : ℂ) * Complex.I) • A.map Complex.ofReal).adjugate *ᵥ
        fun i => Complex.I * ((v + A *ᵥ (x - x₀)) i : ℂ)) j‖ ≤ L) :
    ‖(∑ k ∈ S, F (complexPoint (cellCenter N k) 0)) -
        (N : ℂ) ^ n * ((1 + Complex.I • A.map Complex.ofReal).det *
          ∫ x in ⋃ k ∈ S, cell N k, F (complexPoint x (v + A *ᵥ (x - x₀))))‖ ≤
      S.card * (4 * n + N * (4 * n * Ym + 2 * n * L)) * B := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsum := norm_sum_sub_integral_le hU hF hN hY hYm hexp S hmemY hline hside
  set D := (1 + Complex.I • A.map Complex.ofReal).det
  set g : (Fin n → ℝ) → ℂ := fun x => F (complexPoint x (v + A *ᵥ (x - x₀))) with hgdef
  have hW : (⋃ k ∈ S, cell N k) = ⋃ k : S, cell N (k : Fin n → ℤ) := by ext; simp
  have hsumW : ∑ k ∈ S, ∫ x in cell N k, g x = ∫ x in ⋃ k ∈ S, cell N k, g x := by
    rw [hW, integral_iUnion_ae (fun k : S => (measurableSet_cell N _).nullMeasurableSet)
      (fun k l hkl => aedisjoint_cell N fun e => hkl (Subtype.ext e))
      (hW ▸ integrableOn_affineShift hF hmemv), tsum_fintype,
      Finset.univ_eq_attach, Finset.sum_attach S fun k => ∫ x in cell N k, g x]
  have step2 := norm_integral_affineShift_sub_le (B := B) (L := fun _ => L) hU hF hN S v x₀ A
    hmemv hseg hL
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc] at step2
  rw [norm_sub_rev] at step2
  have t2 := mul_le_mul_of_nonneg_left step2 (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ n)
  have hn : ‖(N : ℂ) ^ n‖ = (N : ℝ) ^ n := by simp
  rw [← hn, ← norm_mul, hn, mul_sub] at t2
  rw [← hsumW]
  refine ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hsum t2)).trans ?_
  field_simp
  linarith

/-- The sum over `T` against the integral over a ball of the shifted cubes of `S`, when the
function is at most `B` on all the parts left out. -/
theorem norm_sum_sub_setIntegral_le {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → ℂ} {N : ℕ}
    {Y : Fin n → ℝ} {Ym B L ρ : ℝ} {x₀ v : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hN : 0 < N)
    (hY : ∀ j, 0 < Y j) (hYm : ∀ j, Y j ≤ Ym) (hYm0 : 0 ≤ Ym)
    (hexp : ∀ j, Real.exp (-(2 * Real.pi * N * Y j)) ≤ 1 / 2) (hB : 0 ≤ B) (hL0 : 0 ≤ L)
    {S T : Finset (Fin n → ℤ)} (hST : S ⊆ T)
    (hmemY : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ j, ∀ y, |y| ≤ Y j → complexPoint x (Pi.single j y) ∈ U)
    (hmemv : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ s ∈ Icc (0 : ℝ) 1,
      complexPoint x (s • (v + A *ᵥ (x - x₀))) ∈ U)
    (hline : ∀ k ∈ S, ∀ x ∈ cell N k, ∀ j, ∀ y, |y| = Y j →
      ‖F (complexPoint x (Pi.single j y))‖ * Real.exp (-(2 * Real.pi * N * Y j)) ≤ B)
    (hside : ∀ j x, IsOuterFacet N S j x → ∀ y, |y| ≤ Y j →
      ‖F (complexPoint x (Pi.single j y))‖ * Real.exp (-(2 * Real.pi * N * |y|)) ≤ B)
    (hseg : ∀ j x, IsOuterFacet N S j x → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖F (complexPoint x (s • (v + A *ᵥ (x - x₀))))‖ ≤ B)
    (hL : ∀ j x, IsOuterFacet N S j x → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖((1 + ((s : ℂ) * Complex.I) • A.map Complex.ofReal).adjugate *ᵥ
        fun i => Complex.I * ((v + A *ᵥ (x - x₀)) i : ℂ)) j‖ ≤ L)
    (hrest : ∀ k ∈ T, k ∉ S → ‖F (complexPoint (cellCenter N k) 0)‖ ≤ B)
    (hfar : ∀ k ∈ S, ∀ x ∈ cell N k, x ∉ ball x₀ ρ → ‖F (complexPoint x (v + A *ᵥ (x - x₀)))‖ ≤ B)
    (hball : closedBall x₀ ρ ⊆ ⋃ k ∈ S, cell N k) :
    ‖(∑ k ∈ T, F (complexPoint (cellCenter N k) 0)) -
        (N : ℂ) ^ n * ((1 + Complex.I • A.map Complex.ofReal).det *
          ∫ x in closedBall x₀ ρ, F (complexPoint x (v + A *ᵥ (x - x₀))))‖ ≤
      T.card * N * (1 + 4 * n + 4 * n * Ym + 2 * n * L +
        ‖(1 + Complex.I • A.map Complex.ofReal).det‖) * B := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set D := (1 + Complex.I • A.map Complex.ofReal).det
  have hcard : (S.card : ℝ) ≤ T.card := Nat.cast_le.2 (Finset.card_le_card hST)
  set W := ⋃ k ∈ S, cell N k
  set g : (Fin n → ℝ) → ℂ := fun x => F (complexPoint x (v + A *ᵥ (x - x₀)))
  have step0 : ‖(∑ k ∈ T, F (complexPoint (cellCenter N k) 0)) -
      ∑ k ∈ S, F (complexPoint (cellCenter N k) 0)‖ ≤ T.card * B := by
    rw [← Finset.sum_sdiff hST, add_sub_cancel_right]
    refine (norm_sum_le_of_le _ (n := fun _ => B) fun k hk =>
      hrest k (Finset.mem_sdiff.1 hk).1 (Finset.mem_sdiff.1 hk).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Finset.card_le_card Finset.sdiff_subset)) hB
  have step1 := (norm_sum_sub_setIntegral_biUnion_le hU hF hN hY hYm hexp hmemY hmemv hline
    hside hseg hL).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 hN)) le_rfl)
      (Nat.cast_nonneg _)) hB)
  have step3 : ‖(∫ x in W, g x) - ∫ x in closedBall x₀ ρ, g x‖ ≤
      S.card / (N : ℝ) ^ n * B := by
    have hW := (isCompact_biUnion_cell N S).measure_lt_top (μ := volume)
    rw [← setIntegral_sdiff measurableSet_closedBall (integrableOn_affineShift hF hmemv) hball]
    refine (norm_setIntegral_le_of_norm_le_const (C := B)
      ((measure_mono Set.sdiff_subset).trans_lt hW) fun x hx => ?_).trans ?_
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx.1
      exact hfar k hk x hxk fun hx' => hx.2 (ball_subset_closedBall hx')
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((measureReal_mono (μ := volume) Set.sdiff_subset
        hW.ne).trans (volume_real_biUnion_cell_le S)) hB
  have hn : ‖(N : ℂ) ^ n‖ = (N : ℝ) ^ n := by simp
  have t3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left step3 (norm_nonneg D))
    (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ n)
  rw [← norm_mul, mul_sub, ← hn, ← norm_mul, hn, mul_sub] at t3
  calc _ ≤ T.card * B + S.card * N * (4 * n + 4 * n * Ym + 2 * n * L) * B +
        (N : ℝ) ^ n * (‖D‖ * (S.card / (N : ℝ) ^ n * B)) := by
        refine le_trans ?_ (add_le_add (add_le_add step0 (step1.trans_eq (by ring))) t3)
        refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ le_rfl)
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ((T.card : ℝ) + S.card * N * (4 * n + 4 * n * Ym + 2 * n * L) + ‖D‖ * S.card) * B := by
        field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        have h1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
        nlinarith [mul_le_mul_of_nonneg_left hcard
            (by positivity : 0 ≤ (N : ℝ) * (4 * n + 4 * n * Ym + 2 * n * L)),
          mul_le_mul_of_nonneg_left (mul_le_mul hcard h1 zero_le_one (Nat.cast_nonneg _))
            (norm_nonneg D),
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) T.card)]

/-- The point `(k + δ) / L`. -/
def shiftedPoint (L : ℝ) (δ : Fin n → ℝ) (k : Fin n → ℤ) : Fin n → ℝ :=
  fun i => ((k i : ℝ) + δ i) / L

/-- The centres of the cubes are the points shifted by one half. -/
theorem shiftedPoint_half (N : ℕ) (k : Fin n → ℤ) :
    shiftedPoint N (fun _ => 1 / 2) k = cellCenter N k := by
  ext i
  simp only [shiftedPoint, cellCenter]
  field_simp

/-- The indices of the points of a bounded set in a lattice of real level `L ≥ 1` and any shift
are at most `C Lⁿ` in number. -/
theorem exists_card_shiftedPoint_le {K : Set (Fin n → ℝ)} (hK : Bornology.IsBounded K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ (δ : Fin n → ℝ) (T : Finset (Fin n → ℤ)),
      (∀ k ∈ T, shiftedPoint L δ k ∈ K) → (T.card : ℝ) ≤ C * L ^ n := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  refine ⟨(2 * max R 0 + 1) ^ n, by positivity, fun L hL δ T hT => ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hsub : T ⊆ Fintype.piFinset fun i : Fin n =>
      Finset.Icc ⌈-(max R 0 * L) - δ i⌉ ⌊max R 0 * L - δ i⌋ := fun k hk => by
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h := ((norm_le_pi_norm _ i).trans (mem_closedBall_zero_iff.1 (hR (hT k hk)))).trans
      (le_max_left R 0)
    rw [shiftedPoint, Real.norm_eq_abs, abs_le, le_div_iff₀ hL0, div_le_iff₀ hL0] at h
    exact ⟨Int.ceil_le.2 (by linarith [h.1]), Int.le_floor.2 (by linarith [h.2])⟩
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_
  rw [Fintype.card_piFinset, Nat.cast_prod, ← mul_pow]
  refine (Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _)
    (g := fun _ => (2 * max R 0 + 1) * L) fun i _ => ?_).trans_eq (by simp)
  rw [Int.card_Icc]
  set m := ⌊max R 0 * L - δ i⌋ + 1 - ⌈-(max R 0 * L) - δ i⌉ with hm
  rcases le_total m 0 with h | h
  · rw [Int.toNat_of_nonpos h, Nat.cast_zero]
    positivity
  · rw [show ((m.toNat : ℕ) : ℝ) = (m : ℝ) from by exact_mod_cast Int.toNat_of_nonneg h, hm]
    push_cast
    nlinarith [Int.floor_le (max R 0 * L - δ i), Int.le_ceil (-(max R 0 * L) - δ i),
      le_max_right R 0]

/-- The sum over `T` of a lattice of real level `L ≥ 1` and shift `δ` against the integral over a
ball, when the function is at most `B` on all the parts left out. -/
theorem norm_shifted_sum_sub_setIntegral_le {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → ℂ}
    {L : ℝ} {δ Y : Fin n → ℝ} {Ym B C ρ : ℝ} {x₀ v : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hL : 1 ≤ L)
    (hY : ∀ j, 0 < Y j) (hYm : ∀ j, Y j ≤ Ym) (hYm0 : 0 ≤ Ym)
    (hexp : ∀ j, Real.exp (-(2 * Real.pi * L * Y j)) ≤ 1 / 2) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {S T : Finset (Fin n → ℤ)} (hST : S ⊆ T)
    (hmemY : ∀ k ∈ S, ∀ x ∈ closedBall (shiftedPoint L δ k) L⁻¹, ∀ j, ∀ y, |y| ≤ Y j →
      complexPoint x (Pi.single j y) ∈ U)
    (hmemv : ∀ k ∈ S, ∀ x ∈ closedBall (shiftedPoint L δ k) L⁻¹, ∀ s ∈ Icc (0 : ℝ) 1,
      complexPoint x (s • (v + A *ᵥ (x - x₀))) ∈ U)
    (hline : ∀ k ∈ S, ∀ x ∈ closedBall (shiftedPoint L δ k) L⁻¹, ∀ j, ∀ y, |y| = Y j →
      ‖F (complexPoint x (Pi.single j y))‖ * Real.exp (-(2 * Real.pi * L * Y j)) ≤ B)
    (hside : ∀ k ∈ S, ∀ k', k' ∉ S → ∀ x ∈ closedBall (shiftedPoint L δ k) L⁻¹,
      x ∈ closedBall (shiftedPoint L δ k') L⁻¹ → ∀ j, ∀ y, |y| ≤ Y j →
      ‖F (complexPoint x (Pi.single j y))‖ * Real.exp (-(2 * Real.pi * L * |y|)) ≤ B)
    (hseg : ∀ k ∈ S, ∀ k', k' ∉ S → ∀ x ∈ closedBall (shiftedPoint L δ k) L⁻¹,
      x ∈ closedBall (shiftedPoint L δ k') L⁻¹ → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖F (complexPoint x (s • (v + A *ᵥ (x - x₀))))‖ ≤ B ∧
        ‖(1 + ((s : ℂ) * Complex.I) • A.map Complex.ofReal).adjugate *ᵥ
          fun i => Complex.I * ((v + A *ᵥ (x - x₀)) i : ℂ)‖ ≤ C)
    (hrest : ∀ k ∈ T, k ∉ S → ‖F (complexPoint (shiftedPoint L δ k) 0)‖ ≤ B)
    (hfar : ∀ k ∈ S, ∀ x ∈ closedBall (shiftedPoint L δ k) L⁻¹, x ∉ ball x₀ ρ →
      ‖F (complexPoint x (v + A *ᵥ (x - x₀)))‖ ≤ B)
    (hball : ∀ x ∈ closedBall x₀ ρ, ∀ k, x ∈ closedBall (shiftedPoint L δ k) L⁻¹ → k ∈ S) :
    ‖(∑ k ∈ T, F (complexPoint (shiftedPoint L δ k) 0)) -
        (L : ℂ) ^ n * ((1 + Complex.I • A.map Complex.ofReal).det *
          ∫ x in closedBall x₀ ρ, F (complexPoint x (v + A *ᵥ (x - x₀))))‖ ≤
      T.card * (2 * L) * (1 + 4 * n + 4 * n * Ym + 2 * n * C +
        ‖(1 + Complex.I • A.map Complex.ofReal).det‖) * B := by
  have hL0 : 0 < L := one_pos.trans_le hL
  set N := ⌈L⌉₊ with hNdef
  have hN : 0 < N := Nat.ceil_pos.2 hL0
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hN2 : (N : ℝ) ≤ 2 * L := by linarith [Nat.ceil_lt_add_one hL0.le]
  set s : ℝ := N / L with hsdef
  have hs1 : 1 ≤ s := (one_le_div hL0).2 (Nat.le_ceil L)
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hsN : s * (N : ℝ)⁻¹ = L⁻¹ := by rw [hsdef]; field_simp
  set t : Fin n → ℝ := fun i => (δ i - 1 / 2) / L with htdef
  set p : (Fin n → ℂ) → Fin n → ℂ := fun z => (s : ℂ) • z + realVec t with hpdef
  have hp : ∀ x y : Fin n → ℝ, p (complexPoint x y) = complexPoint (s • x + t) (s • y) :=
    fun x y => by ext i; simp [hpdef, realVec]; ring
  have hpd : Differentiable ℂ p := by
    rw [hpdef]; fun_prop
  have hcenter : ∀ k, s • cellCenter N k + t = shiftedPoint L δ k := fun k => by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cellCenter, shiftedPoint, htdef, hsdef]
    field_simp
    ring
  have hcell : ∀ k, ∀ x ∈ cell N k, s • x + t ∈ closedBall (shiftedPoint L δ k) L⁻¹ :=
    fun k x hx => by
      rw [mem_closedBall, ← hcenter, dist_add_right, dist_smul₀, Real.norm_eq_abs,
        abs_of_pos hs0, ← hsN]
      exact mul_le_mul_of_nonneg_left (dist_cellCenter_le hx) hs0.le
  set x₁ := s⁻¹ • (x₀ - t) with hx₁
  set w := s⁻¹ • v with hw
  have hplane : ∀ x, s • (w + A *ᵥ (x - x₁)) = v + A *ᵥ (s • x + t - x₀) := fun x => by
    rw [smul_add, ← Matrix.mulVec_smul, hw, hx₁, smul_inv_smul₀ hs0.ne', smul_sub,
      smul_inv_smul₀ hs0.ne', sub_sub_eq_add_sub]
  have hweight : ∀ y : ℝ, (N : ℝ) * |y| = L * |s * y| := fun y => by
    rw [abs_mul, abs_of_pos hs0, hsdef]
    field_simp
  have habs : ∀ {y : ℝ} {j : Fin n}, |y| ≤ Y j / s → |s * y| ≤ Y j := fun {y j} hy => by
    rwa [abs_mul, abs_of_pos hs0, mul_comm, ← le_div_iff₀ hs0]
  have hYs : ∀ j, (N : ℝ) * (Y j / s) = L * Y j := fun j => by rw [hsdef]; field_simp
  have key := norm_sum_sub_setIntegral_le (U := p ⁻¹' U) (F := F ∘ p) (N := N)
    (Y := fun j => Y j / s) (Ym := Ym) (B := B) (L := C) (ρ := ρ / s) (x₀ := x₁) (v := w)
    (A := A) (hU.preimage hpd.continuous) (hF.comp hpd.differentiableOn fun z hz => hz) hN
    (fun j => div_pos (hY j) hs0) (fun j => (div_le_self (hY j).le hs1).trans (hYm j)) hYm0
    (fun j => by simpa only [mul_assoc, hYs] using hexp j) hB hC hST
    (fun k hk x hx j y hy => by
      rw [Set.mem_preimage, hp, ← Pi.single_smul, smul_eq_mul]
      exact hmemY k hk _ (hcell k x hx) j _ (habs hy))
    (fun k hk x hx r hr => by
      rw [Set.mem_preimage, hp, smul_comm, hplane]
      exact hmemv k hk _ (hcell k x hx) r hr)
    (fun k hk x hx j y hy => by
      rw [Function.comp_apply, hp, ← Pi.single_smul, smul_eq_mul]
      simpa only [mul_assoc, hYs] using hline k hk _ (hcell k x hx) j (s * y)
        (by rw [abs_mul, abs_of_pos hs0, hy]; field_simp))
    (fun j x hx y hy => by
      obtain ⟨⟨k, hk, hxk⟩, k', hk', hxk'⟩ := hx.exists_notMem
      rw [Function.comp_apply, hp, ← Pi.single_smul, smul_eq_mul]
      simpa only [mul_assoc, hweight] using
        hside k hk k' hk' _ (hcell k x hxk) (hcell k' x hxk') j (s * y) (habs hy))
    (fun j x hx r hr => by
      obtain ⟨⟨k, hk, hxk⟩, k', hk', hxk'⟩ := hx.exists_notMem
      rw [Function.comp_apply, hp, smul_comm, hplane]
      exact (hseg k hk k' hk' _ (hcell k x hxk) (hcell k' x hxk') r hr).1)
    (fun j x hx r hr => by
      obtain ⟨⟨k, hk, hxk⟩, k', hk', hxk'⟩ := hx.exists_notMem
      have h := (hseg k hk k' hk' _ (hcell k x hxk) (hcell k' x hxk') r hr).2
      rw [show (fun i => Complex.I * ((w + A *ᵥ (x - x₁)) i : ℂ)) =
        (s : ℂ)⁻¹ • fun i => Complex.I * ((v + A *ᵥ (s • x + t - x₀)) i : ℂ) from funext fun i => by
          rw [← hplane, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul,
            mul_left_comm Complex.I, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hs0.ne')],
        Matrix.mulVec_smul, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_of_nonneg hs0.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hs1)).trans
        ((norm_le_pi_norm _ j).trans h))
    (fun k hk hk' => by
      rw [Function.comp_apply, hp, smul_zero, hcenter]
      exact hrest k hk hk')
    (fun k hk x hx hxb => by
      rw [Function.comp_apply, hp, hplane]
      refine hfar k hk _ (hcell k x hx) fun h => hxb ?_
      rw [mem_ball, hx₁, ← mul_lt_mul_iff_right₀ hs0, mul_div_cancel₀ _ hs0.ne']
      calc s * dist x (s⁻¹ • (x₀ - t)) = dist (s • x + t) x₀ := by
            nth_rw 1 [← abs_of_pos hs0, ← Real.norm_eq_abs, ← dist_smul₀, smul_inv_smul₀ hs0.ne',
              ← dist_add_right _ _ t, sub_add_cancel]
        _ < ρ := mem_ball.1 h)
    (fun x hx => by
      obtain ⟨k, hk⟩ := exists_mem_cell hN x
      refine mem_iUnion₂.2 ⟨k, hball _ (mem_closedBall.2 ?_) k (hcell k x hk), hk⟩
      rw [mem_closedBall, hx₁, le_div_iff₀ hs0] at hx
      calc dist (s • x + t) x₀ = dist x (s⁻¹ • (x₀ - t)) * s := by
            rw [mul_comm, show x₀ = (x₀ - t) + t by simp, dist_add_right, add_sub_cancel_right]
            nth_rw 2 [← abs_of_pos hs0]
            rw [← Real.norm_eq_abs, ← dist_smul₀, smul_inv_smul₀ hs0.ne']
        _ ≤ ρ := hx)
  simp only [Function.comp_apply, hp, hcenter, smul_zero, hplane] at key
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun y => F (complexPoint (y + t)
      (v + A *ᵥ (y + t - x₀)))) _ hs0, smul_closedBall' hs0.ne', hx₁, smul_inv_smul₀ hs0.ne',
    Real.norm_eq_abs, abs_of_pos hs0, mul_div_cancel₀ _ hs0.ne', Module.finrank_fin_fun,
    show closedBall (x₀ - t) ρ = (· + t) ⁻¹' closedBall x₀ ρ from
      (preimage_add_right_closedBall t x₀ ρ).symm,
    (measurePreserving_add_right volume t).setIntegral_preimage_emb
      (measurableEmbedding_addRight t) (fun y => F (complexPoint y (v + A *ᵥ (y - x₀)))),
    Complex.real_smul, mul_left_comm _ ((((s ^ n)⁻¹ : ℝ)) : ℂ), ← mul_assoc] at key
  rw [show (L : ℂ) ^ n = (N : ℂ) ^ n * (((s ^ n)⁻¹ : ℝ) : ℂ) by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← inv_pow, ← mul_pow, hsdef]
    congr 2
    field_simp]
  refine key.trans ?_
  gcongr

end VolumeConjecture.Expansion

end
