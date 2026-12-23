import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Continuation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Bounds

/-!
# The expansion of the double twist sum of `7₂`

The coordinates `(n + t, s, -t)` are those of the lattice axes of the region.  In them the sum is
the continued sum over the lattice points of the region, up to summands outside it, where the real
value is below the saddle value; the bounds of the continued rate give the expansion.

## Main definitions

* `VolumeConjecture.Expansion.SevenTwo.axesCoord`: the change of coordinates, an involution.
* `VolumeConjecture.Expansion.SevenTwo.axesData`: the data in the new coordinates.

## Main results

* `VolumeConjecture.Expansion.SevenTwo.exists_hasExpansion_of_bounds`: the expansion from the
  bounds.
* `VolumeConjecture.Expansion.SevenTwo.exists_hasExpansion_sum`: the expansion at the saddle.
-/

noncomputable section

open Complex Finset Filter Topology Asymptotics
open Canon.QuantumDilog (root)
open scoped Real Matrix

namespace VolumeConjecture.Expansion.SevenTwo

/-- The coordinates along the axes; the same map leads back. -/
def axesCoord {α : Type*} [AddCommGroup α] (x : Fin 3 → α) : Fin 3 → α := ![x 0 + x 2, x 1, -x 2]

/-- The change of coordinates is an involution. -/
theorem axesCoord_axesCoord {α : Type*} [AddCommGroup α] (x : Fin 3 → α) :
    axesCoord (axesCoord x) = x := by
  funext i
  fin_cases i <;> simp [axesCoord]

/-- The change of coordinates is continuous. -/
@[fun_prop]
theorem continuous_axesCoord : Continuous (axesCoord : (Fin 3 → ℝ) → Fin 3 → ℝ) :=
  continuous_pi fun i => by fin_cases i <;> simp [axesCoord] <;> fun_prop

/-- The change of coordinates as a homeomorphism. -/
def axesHomeomorph : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun := axesCoord
  invFun := axesCoord
  left_inv := axesCoord_axesCoord
  right_inv := axesCoord_axesCoord

/-- The change of coordinates commutes with `x + i y`. -/
theorem axesCoord_complexPoint (x y : Fin 3 → ℝ) :
    axesCoord (complexPoint x y) = complexPoint (axesCoord x) (axesCoord y) := by
  funext i
  fin_cases i <;> simp [axesCoord] <;> ring

/-- The data in the coordinates along the axes. -/
def axesData : DilogData 3 where
  numTerms := 4
  term := ![⟨3, ![1, 0, 1], 0, 0⟩, ⟨-1, ![1, -1, 1], 0, 0⟩, ⟨-1, ![0, 0, -1], 0, 0⟩,
    ⟨-1, ![0, 1, 1], 0, 0⟩]
  quad := ![![0, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  linN := ![-1, -1, 0]
  lin := ![1, 1, 0]

/-- The arguments are those of the sum at the changed point. -/
theorem arg_axesData (z : Fin 3 → ℂ) (j : Fin 4) :
    (axesData.term j).arg z = (sumData.term j).arg (axesCoord z) := by
  fin_cases j <;>
    simp [DilogTerm.arg, axesData, sumData, axesCoord, Fin.sum_univ_three]; ring

/-- The indices are those of the sum. -/
theorem index_axesData (N : ℕ) (k : Fin 3 → ℤ) (j : Fin 4) :
    (axesData.term j).index N (axesCoord k) = (sumData.term j).index N k := by
  fin_cases j <;>
    simp [DilogTerm.index, axesData, sumData, axesCoord, Fin.sum_univ_three]; ring

/-- The exponents are those of the sum. -/
theorem sign_axesData (j : Fin 4) : (axesData.term j).sign = (sumData.term j).sign := by
  revert j; decide

/-- The summands are those of the sum. -/
theorem summand_axesData (N : ℕ) (k : Fin 3 → ℤ) :
    axesData.summand N (axesCoord k) = sumData.summand N k := by
  rw [DilogData.summand, DilogData.summand]
  refine congrArg₂ (· * ·) ?_ (congrArg Complex.exp (congrArg (2 * π * Complex.I / N * ·) ?_))
  · show ∏ j : Fin 4, _ = ∏ j : Fin 4, _
    exact Finset.prod_congr rfl fun j _ => by rw [index_axesData, sign_axesData]
  · simp [DilogData.phase, axesData, sumData, axesCoord, Fin.sum_univ_three]
    ring

/-- The potential is that of the sum at the changed point. -/
theorem potential_axesData (z : Fin 3 → ℂ) :
    axesData.potential z = sumData.potential (axesCoord z) := by
  rw [DilogData.potential, DilogData.potential]
  congr 1
  · refine congrArg Neg.neg ?_
    show ∑ j : Fin 4, _ = ∑ j : Fin 4, _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [arg_axesData, sign_axesData]
  · simp [axesData, sumData, axesCoord, Fin.sum_univ_three]
    ring

/-- The continued rate is that of the sum at the changed point. -/
theorem upperRate_axesData (z : Fin 3 → ℂ) :
    axesData.upperRate z = sumData.upperRate (axesCoord z) := by
  rw [DilogData.upperRate_eq, DilogData.upperRate_eq]
  congr 1
  · show ∑ j : Fin 4, _ = ∑ j : Fin 4, _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [arg_axesData, sign_axesData]
  · congr 1
    simp [axesData, sumData, axesCoord, Fin.sum_univ_three]
    ring

/-- The gradient in the new coordinates. -/
theorem gradient_axesData (z : Fin 3 → ℂ) :
    axesData.gradient z = ![sumData.gradient (axesCoord z) 0, sumData.gradient (axesCoord z) 1,
      sumData.gradient (axesCoord z) 0 - sumData.gradient (axesCoord z) 2] := by
  funext i
  have e : ∀ (D : DilogData 3) (w : Fin 3 → ℂ) (l : Fin 3), D.gradient w l =
      ∑ j, ((D.term j).sign : ℂ) * ((D.term j).coeff l : ℂ) *
        Canon.FiveTwo.logTerm ((D.term j).arg w) +
      2 * π * I * (∑ m, ((D.quad l m : ℂ) + (D.quad m l : ℂ)) * w m + D.linN l) :=
    fun _ _ _ => rfl
  have h4 : ∀ (w : Fin 3 → ℂ) (l : Fin 3), sumData.gradient w l =
      ∑ j : Fin 4, ((sumData.term j).sign : ℂ) * ((sumData.term j).coeff l : ℂ) *
        Canon.FiveTwo.logTerm ((sumData.term j).arg w) +
      2 * π * I * (∑ m, ((sumData.quad l m : ℂ) + (sumData.quad m l : ℂ)) * w m + sumData.linN l) :=
    fun _ _ => rfl
  simp only [h4, e axesData]
  show ∑ j : Fin 4, _ + _ = _
  simp only [Fin.sum_univ_four, arg_axesData, sign_axesData]
  fin_cases i <;>
    simp [axesData, sumData, axesCoord, Fin.sum_univ_three]; ring

/-- The real arguments are those of the sum at the changed point. -/
theorem realArg_axesData (x : Fin 3 → ℝ) (j : Fin 4) :
    (axesData.term j).realArg x = (sumData.term j).realArg (axesCoord x) := by
  fin_cases j <;>
    simp [DilogTerm.realArg, axesData, sumData, axesCoord, Fin.sum_univ_three]; ring

/-- The expansion, from the bounds of the continued rate and of the real value. -/
theorem exists_hasExpansion_of_bounds {x₀ v : Fin 3 → ℝ} {c : ℝ}
    (hz₀ : complexPoint x₀ v ∈ sumData.domain)
    (hgrad : ∀ i, sumData.gradient (complexPoint x₀ v) i = 0) (hint : x₀ ∈ interior region)
    (hfront : ∀ x ∈ frontier region,
      sumData.upperRate (complexPoint x 0) < (sumData.potential (complexPoint x₀ v)).re)
    (hout : ∀ x, (∀ j, (sumData.term j).realArg x ∈ Set.Icc (0 : ℝ) 1) → x ∉ interior region →
      sumData.realValue x < (sumData.potential (complexPoint x₀ v)).re)
    (hline : ∀ x ∈ region, ∀ j y, |y| = axisHeight j →
      sumData.upperRate (complexPoint x (y • axisDir j)) - 2 * π * axisHeight j <
        (sumData.potential (complexPoint x₀ v)).re)
    (hside : ∀ x ∈ frontier region, ∀ j y, |y| ≤ axisHeight j →
      sumData.upperRate (complexPoint x (y • axisDir j)) - 2 * π * |y| <
        (sumData.potential (complexPoint x₀ v)).re)
    (hseg : ∀ x ∈ frontier region, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      sumData.upperRate (complexPoint x (s • (v + (3 / 4 : ℝ) • (x - x₀)))) <
        (sumData.potential (complexPoint x₀ v)).re)
    (hlt : ∀ x ∈ region, x ≠ x₀ →
      sumData.upperRate (complexPoint x (v + (3 / 4 : ℝ) • (x - x₀))) <
        (sumData.potential (complexPoint x₀ v)).re)
    (hc : 0 < c) (hnear : ∀ᶠ x in 𝓝 x₀,
      sumData.upperRate (complexPoint x (v + (3 / 4 : ℝ) • (x - x₀))) ≤
        (sumData.potential (complexPoint x₀ v)).re - c * ‖x - x₀‖ ^ 2) :
    ∃ a : ℕ → ℂ, a 0 ≠ 0 ∧ HasExpansion (fun N : ℕ =>
      (∑ k ∈ sumData.indices N, sumData.summand N k) /
        (Complex.exp (N * sumData.potential (complexPoint x₀ v)) *
          ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) a := by
  classical
  set z₀ := complexPoint x₀ v with hz₀def
  set ς := (sumData.potential z₀).re
  set w₀ := axesCoord x₀ with hw₀
  set v' := axesCoord v with hv'
  set K : Set (Fin 3 → ℝ) := axesCoord ⁻¹' region with hKdef
  set A : Matrix (Fin 3) (Fin 3) ℝ := (3 / 4 : ℝ) • 1 with hA
  have hpt : axesCoord (complexPoint w₀ v') = z₀ := by
    rw [axesCoord_complexPoint, hw₀, hv', axesCoord_axesCoord, axesCoord_axesCoord]
  have hmove : ∀ x : Fin 3 → ℝ, axesCoord (v' + A *ᵥ (x - w₀)) =
      v + (3 / 4 : ℝ) • (axesCoord x - x₀) := fun x => by
    funext i
    fin_cases i <;>
      simp [hA, hv', hw₀, axesCoord, Matrix.smul_mulVec, Matrix.vecHead, Matrix.vecTail] <;> ring
  have haxis : ∀ (j : Fin 3) (y : ℝ), axesCoord (Pi.single j y) = y • axisDir j := fun j y => by
    funext i
    fin_cases j <;> fin_cases i <;> simp [axesCoord, axisDir]
  have hsmul : ∀ (s : ℝ) (y : Fin 3 → ℝ), axesCoord (s • y) = s • axesCoord y := fun s y => by
    funext i
    fin_cases i <;> simp [axesCoord, mul_add]
  have hup : ∀ x y : Fin 3 → ℝ, axesData.upperRate (complexPoint x y) =
      sumData.upperRate (complexPoint (axesCoord x) (axesCoord y)) := fun x y => by
    rw [upperRate_axesData, axesCoord_complexPoint]
  have hK : IsCompact K := (axesHomeomorph.isCompact_preimage.2 isCompact_region : _)
  have hfrontK : ∀ x ∈ frontier K, axesCoord x ∈ frontier region := fun x hx => by
    have h := axesHomeomorph.preimage_frontier region
    exact (h.symm ▸ hx : x ∈ axesHomeomorph ⁻¹' frontier region)
  have hint' : w₀ ∈ interior K := by
    show w₀ ∈ interior (axesHomeomorph ⁻¹' region)
    rw [← axesHomeomorph.preimage_interior]
    show axesCoord w₀ ∈ interior region
    rwa [hw₀, axesCoord_axesCoord]
  have hσ : axesData.signSum = 0 := by
    show ∑ j : Fin 4, _ = _
    simp [axesData, Fin.sum_univ_four]
  have hrate : axesData.rate (complexPoint w₀ v') = sumData.potential z₀ := by
    simp [DilogData.rate, hσ, potential_axesData, hpt]
  have hp : (axesData.potential (complexPoint w₀ v')).re = ς := by
    rw [potential_axesData, hpt]
  have hnorm : ∀ y : Fin 3 → ℝ, ‖axesCoord y‖ ≤ 2 * ‖y‖ := fun y => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h := fun m => norm_le_pi_norm y m
    simp only [Real.norm_eq_abs] at h ⊢
    fin_cases i <;> simp [axesCoord] <;>
      linarith [h 0, h 1, h 2, abs_add_le (y 0) (y 2), norm_nonneg y]
  set T : ℕ → Finset (Fin 3 → ℤ) := fun N =>
    (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(2 * (N : ℤ))) (2 * N)).filter
      fun k => cellCenter N k ∈ K with hTdef
  have hT : ∀ᶠ N in atTop, ∀ k, k ∈ T N ↔ cellCenter N k ∈ K := by
    filter_upwards [eventually_ge_atTop 5] with N hN k
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun hk => Finset.mem_filter.2 ⟨?_, hk⟩⟩
    obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, h3, h3'⟩ :=
      (hk : axesCoord (cellCenter N k) ∈ region)
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    simp [axesCoord] at h0 h0' h1 h1' h2 h2' h3 h3'
    have hN' : (5 : ℝ) ≤ N := by exact_mod_cast hN
    have hb : cellCenter N k i ∈ Set.Icc (-(19 / 10) : ℝ) (19 / 10) := by
      fin_cases i <;> constructor <;> simp <;> linarith
    obtain ⟨hb1, hb2⟩ := hb
    rw [cellCenter, le_div_iff₀ (by positivity)] at hb1
    rw [cellCenter, div_le_iff₀ (by positivity)] at hb2
    constructor <;> rw [← Int.cast_le (R := ℝ)] <;> push_cast <;> linarith
  -- the real value is below the saddle value away from the region
  obtain ⟨η, hη, hclose⟩ : ∃ η > 0, ∃ δ > 0, ∀ x y : Fin 3 → ℝ,
      (∀ j, (sumData.term j).realArg x ∈ Set.Icc (0 : ℝ) 1) → dist x y ≤ δ → y ∉ region →
        sumData.realValue x ≤ ς - η := by
    set P := {x : Fin 3 → ℝ | ∀ j, (sumData.term j).realArg x ∈ Set.Icc (0 : ℝ) 1}
    have hP : IsCompact P := by
      refine (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (-2 : ℝ)) (b := 2)
        ).of_isClosed_subset ?_ fun x hx i _ => ?_
      · simp only [P, Set.ofPred_forall]
        exact isClosed_iInter fun j => isClosed_Icc.preimage (sumData.term j).continuous_realArg
      · have h0 := hx (0 : Fin 4)
        have h1 := hx (1 : Fin 4)
        have h2 := hx (2 : Fin 4)
        simp [realArg_eq] at h0 h1 h2
        fin_cases i <;> constructor <;> simp <;> linarith
    obtain ⟨η, hη0, hη⟩ := (eventually_mem_nhdsWithin.and (eventually_forall_le_sub
      (hP.diff isOpen_interior) sumData.continuous_realValue.continuousOn
        fun x hx => hout x hx.1 hx.2)).exists
    have hη0' : (0 : ℝ) < η := hη0
    set C := {x ∈ P | ς - η / 2 ≤ sumData.realValue x}
    have hC : IsCompact C :=
      hP.inter_right (isClosed_le continuous_const sumData.continuous_realValue)
    have hCi : C ⊆ interior region := fun x hx => by
      by_contra h
      linarith [hη x ⟨hx.1, h⟩, hx.2]
    obtain ⟨δ, hδ, hδC⟩ := hC.exists_cthickening_subset_open isOpen_interior hCi
    refine ⟨η / 2, half_pos hη0', δ, hδ, fun x y hx hxy hy => ?_⟩
    by_contra h
    exact hy (interior_subset (hδC (Metric.mem_cthickening_of_dist_le y x δ C
      ⟨hx, (not_le.1 h).le⟩ (by rwa [dist_comm]))))
  obtain ⟨δ, hδ, hclose⟩ := hclose
  obtain ⟨δ', hδ', hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (-2 : ℝ)) (b := 2)
      ).uniformContinuousOn_of_continuous sumData.continuous_realValue.continuousOn)
    (η / 4) (by positivity)
  have hlim := fun x : ℝ => (tendsto_const_nhds (x := x)).div_atTop tendsto_natCast_atTop_atTop
  set B : ℕ → Finset (Fin 3 → ℤ) := fun N =>
    (sumData.indices N).filter fun k => axesCoord k ∉ T N with hB
  have hneg : IsNegligible fun N : ℕ => (∑ k ∈ B N, sumData.summand N k) /
      Complex.exp (N * sumData.potential z₀) := by
    refine isNegligible_sum_div_exp (half_pos hη) 1 1 3 0 (Eventually.of_forall fun N => ?_) ?_
    · have : (sumData.indices N).card ≤ N ^ 3 := (Finset.card_filter_le _ _).trans (by simp)
      simpa using (Nat.cast_le (α := ℝ)).2 ((Finset.card_filter_le _ _).trans this)
    · filter_upwards [hT, sumData.norm_summand_le (show 0 < η / 4 by positivity),
        (hlim 2).eventually_le_const hδ, (hlim 1).eventually_lt_const hδ',
        eventually_ge_atTop 1] with N hTN hNs hδN hδN' hN1 k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN1
      refine (hNs k hk1).trans ?_
      rw [pow_zero, mul_one, one_mul, Real.exp_le_exp]
      refine mul_le_mul_of_nonneg_left ?_ hN'.le
      set x : Fin 3 → ℝ := fun i => (k i : ℝ) / N
      have hx : ∀ j, (sumData.term j).realArg x ∈ Set.Icc (0 : ℝ) 1 := fun j => by
        obtain ⟨h0, h1⟩ := (Finset.mem_filter.1 hk1).2 j
        have e : (sumData.term j).realArg x = ((sumData.term j).index N k : ℝ) / N := by
          change Fin 4 at j
          fin_cases j <;> simp [DilogTerm.realArg, DilogTerm.index, sumData, x,
            Fin.sum_univ_three] <;> ring
        rw [e]
        exact ⟨div_nonneg (Int.cast_nonneg_iff.2 h0) hN'.le, (div_le_one hN').2 (by
          exact_mod_cast h1.le)⟩
      have hy : axesCoord (cellCenter N (axesCoord k)) ∉ region := fun h => hk2 ((hTN _).2 h)
      have hdist : dist x (axesCoord (cellCenter N (axesCoord k))) ≤ 2 / N := by
        refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
        rw [Real.dist_eq, abs_le]
        constructor <;> fin_cases i <;> simp [x, axesCoord, cellCenter] <;> field_simp <;>
          linarith
      have hr := hclose x _ hx (hdist.trans hδN) hy
      have hd : dist (cellCenter N k) x < δ' := by
        refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun i => ?_) hδN'
        rw [Real.dist_eq, abs_le]
        constructor <;> simp [x, cellCenter] <;> field_simp <;> linarith
      have hbox : ∀ i, (k i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := fun i => by
        obtain ⟨h0, h1⟩ := Finset.mem_Ico.1
          (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hk1).1 i)
        exact ⟨div_nonneg (Int.cast_nonneg_iff.2 h0) hN'.le,
          (div_le_one hN').2 (by exact_mod_cast h1.le)⟩
      have hh : (1 : ℝ) / N ≤ 1 := (div_le_one hN').2 (Nat.one_le_cast.2 hN1)
      have hu := hunif _ (fun i _ => ?_) x (fun i _ => ⟨by linarith [(hbox i).1],
        by linarith [(hbox i).2]⟩) hd
      · rw [Real.dist_eq] at hu
        linarith [(abs_lt.1 hu).2]
      · have e : cellCenter N k i = (k i : ℝ) / N + 1 / N / 2 := by
          simp only [cellCenter]
          field_simp
        rw [e]
        constructor <;> linarith [(hbox i).1, (hbox i).2, show (0 : ℝ) ≤ 1 / N by positivity]
  have hu : IsNegligible fun N => (∑ k ∈ sumData.indices N, sumData.summand N k -
      axesData.prefactor N *
        ∑ k ∈ T N, axesData.continuation N (complexPoint (cellCenter N k) 0)) /
        Complex.exp (N * axesData.rate (complexPoint w₀ v')) := by
    rw [hrate]
    refine fun m => (hneg m).congr' ?_ EventuallyEq.rfl
    filter_upwards [hT, (hlim 2).eventually_le_const (show (0 : ℝ) < 3 / 200 by norm_num),
      eventually_ge_atTop 2] with N hTN hN hN2
    have hN0 : 0 < N := by omega
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    -- a lattice point of the region, in either coordinates
    have hk : ∀ k' ∈ T N, axesData.prefactor N *
        axesData.continuation N (complexPoint (cellCenter N k') 0) =
          if axesCoord k' ∈ sumData.indices N then sumData.summand N (axesCoord k') else 0 := by
      intro k' hk'
      set k := axesCoord k' with hkdef
      have ek : k' = axesCoord k := (axesCoord_axesCoord k').symm
      obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, h3, h3'⟩ :=
        ((hTN k').1 hk' : axesCoord (cellCenter N k') ∈ region)
      have e : ∀ i, cellCenter N k' i = ((k' i : ℝ) + 1 / 2) / N := fun i => by
        simp only [cellCenter]
        field_simp
      have hN4 : (2 : ℝ) ≤ 3 / 200 * N := by rwa [div_le_iff₀ hN'] at hN
      simp [axesCoord, e] at h0 h0' h1 h1' h2 h2' h3 h3'
      field_simp at h0 h0' h1 h1' h2 h2' h3 h3'
      have hidx : ∀ j : Fin 4, (sumData.term j).index N k =
          ![k' 0 + k' 2, k' 0 + k' 2 - k' 1, -k' 2, k' 1 + k' 2] j := fun j => by
        fin_cases j <;>
          simp [DilogTerm.index, sumData, hkdef, axesCoord, Fin.sum_univ_three]; ring
      have r0 : 0 ≤ k' 0 + k' 2 ∧ k' 0 + k' 2 < N := by
        constructor
        · rw [← Int.cast_le (R := ℝ)]; push_cast; linarith
        · rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
      have r1 : k' 0 + k' 2 - k' 1 < N := by rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
      have r2 : -k' 2 < N := by rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
      have r3 : k' 1 + k' 2 < N := by rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
      have hhi : ∀ j : Fin 4, (sumData.term j).index N k < N := fun j => by
        rw [hidx]; fin_cases j <;> simp <;> omega
      split_ifs with hin
      · have hin' : ∀ j, 0 ≤ (axesData.term j).index N k' ∧ (axesData.term j).index N k' < N :=
          fun j => by
            change Fin 4 at j
            rw [ek, index_axesData]
            exact (Finset.mem_filter.1 hin).2 j
        rw [axesData.continuation_eq_exp hN0 fun j => ?_,
          ← axesData.summand_eq_of_index hN0.ne' hin', ek, summand_axesData]
        rw [(axesData.term j).arg_cellCenter hN0 k']
        obtain ⟨p, q⟩ := hin' j
        rw [show (2 * ((axesData.term j).index N k' : ℂ) + 1) / (2 * N) =
          (((2 * ((axesData.term j).index N k' : ℝ) + 1) / (2 * N) : ℝ) : ℂ) by push_cast; ring]
        have p' : (0 : ℝ) ≤ (axesData.term j).index N k' := Int.cast_nonneg_iff.2 p
        have q' : ((axesData.term j).index N k' : ℝ) + 1 ≤ N := by
          exact_mod_cast Int.add_one_le_iff.2 q
        exact ⟨by rw [Complex.ofReal_re]; positivity, by
          rw [Complex.ofReal_re, div_lt_one (by positivity)]; linarith⟩
      · obtain ⟨j, hj, hj0⟩ : ∃ j : Fin 4, (sumData.term j).index N k < 0 ∧ j ≠ 0 := by
          by_contra hno
          push Not at hno
          refine hin (mem_indices.2 ?_)
          have a1 := le_of_not_gt fun h => absurd (hno 1 h) (by decide)
          have a2 := le_of_not_gt fun h => absurd (hno 2 h) (by decide)
          have a3 := le_of_not_gt fun h => absurd (hno 3 h) (by decide)
          simp [hidx] at a1 a2 a3
          simp [hkdef, axesCoord]
          omega
        have hz : (axesData.term j).arg (complexPoint (cellCenter N k') 0) +
            (axesData.term j).shift / N =
            -(2 * ((-(sumData.term j).index N k - 1).toNat : ℂ) + 1) / (2 * N) := by
          rw [(axesData.term j).arg_cellCenter hN0 k', ek, index_axesData]
          obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le
            (show 0 ≤ -(sumData.term j).index N k - 1 by omega)
          rw [hm, Int.toNat_natCast, show (sumData.term j).index N k = -((m : ℤ) + 1) by omega]
          push_cast
          ring
        refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.prod_eq_zero
          (Finset.mem_univ j) ?_))
        rw [hz, contDilog_eq_zero hN0, zero_mul]
        fin_cases j <;> simp [axesData] at hj0 ⊢
    congr 1
    rw [Finset.mul_sum, Finset.sum_congr rfl hk, ← Finset.sum_filter]
    have e : ∑ k' ∈ (T N).filter (fun k' => axesCoord k' ∈ sumData.indices N),
        sumData.summand N (axesCoord k') =
        ∑ k ∈ (sumData.indices N).filter (fun k => axesCoord k ∈ T N), sumData.summand N k := by
      refine Finset.sum_bij' (i := fun k _ => axesCoord k) (j := fun k _ => axesCoord k)
        (fun k hk => ?_) (fun k hk => ?_) (fun k _ => axesCoord_axesCoord k)
        (fun k _ => axesCoord_axesCoord k) fun k _ => rfl
      all_goals
        obtain ⟨p, q⟩ := Finset.mem_filter.1 hk
        exact Finset.mem_filter.2 ⟨q, by rwa [axesCoord_axesCoord]⟩
    rw [e, hB, eq_sub_iff_add_eq, add_comm]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  obtain ⟨a, ha, hexp⟩ := axesData.exists_hasExpansion_continuation (x₀ := w₀) (v := v') (A := A)
    (K := K) (Y := axisHeight) (c := c / 4) (T := T)
    (u := fun N => ∑ k ∈ sumData.indices N, sumData.summand N k) hK
    (fun j => by fin_cases j <;> simp [axisHeight])
    (fun x hx j => by
      obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, h3, h3'⟩ := (hx : axesCoord x ∈ region)
      change Fin 4 at j
      show _ < _ ∧ _ < _
      rw [Complex.ofReal_re]
      rw [realArg_axesData, realArg_eq]
      fin_cases j <;> simp [axesData] <;> constructor <;> linarith)
    (fun j => by
      change Fin 4 at j
      rw [arg_axesData, hpt]
      exact hz₀ j)
    (fun i => by fin_cases i <;> simp [gradient_axesData, hpt, hgrad])
    hint'
    (fun x hx => by
      rw [hup, hp]
      rw [show axesCoord (0 : Fin 3 → ℝ) = 0 from
        funext fun i => by fin_cases i <;> simp [axesCoord]]
      exact hfront _ (hfrontK x hx))
    (fun x hx j y hy => by rw [hup, hp, haxis]; exact hline _ hx j y hy)
    (fun x hx j y hy => by rw [hup, hp, haxis]; exact hside _ (hfrontK x hx) j y hy)
    (fun x hx s hs => by
      rw [hup, hp, hsmul, hmove]
      exact hseg _ (hfrontK x hx) s hs)
    (fun x hx hne => by
      rw [hup, hp, hmove]
      refine hlt _ hx fun e => hne ?_
      rw [hw₀, ← e, axesCoord_axesCoord])
    (by positivity)
    (by
      filter_upwards [(continuous_axesCoord.tendsto' w₀ x₀ (by
        rw [hw₀, axesCoord_axesCoord])).eventually hnear] with x hx
      rw [hup, hp, hmove]
      refine hx.trans (sub_le_sub_left ?_ _)
      have h : ‖x - w₀‖ ≤ 2 * ‖axesCoord x - x₀‖ := by
        refine le_trans (le_of_eq (congrArg _ ?_)) (hnorm (axesCoord x - x₀))
        funext i
        fin_cases i <;> simp [hw₀, axesCoord] <;> ring
      nlinarith [mul_self_le_mul_self (norm_nonneg (x - w₀)) h, sq_nonneg ‖axesCoord x - x₀‖])
    (by
      rw [hA, show (1 : Matrix (Fin 3) (Fin 3) ℂ) +
        Complex.I • ((3 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofReal =
          ((1 + 3 / 4 * Complex.I : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) by
        ext i j
        by_cases h : i = j
        · subst h; simp; ring
        · simp [h], Matrix.det_smul, Matrix.det_one, mul_one]
      refine pow_ne_zero _ fun h => ?_
      simpa using congrArg Complex.re h)
    (by simp [hσ]) hT hu
  exact ⟨a, ha, by simpa only [hrate] using hexp⟩

/-- The expansion of the double twist sum at the saddle. -/
theorem exists_hasExpansion_sum {u : ℂ} (hu : saddleRoot.IsRoot u) :
    ∃ a : ℕ → ℂ, a 0 ≠ 0 ∧ HasExpansion (fun N : ℕ =>
      (∑ k ∈ sumData.indices N, sumData.summand N k) /
        (Complex.exp (N * sumData.potential (saddleData.point u)) *
          ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) a := by
  have e : complexPoint (fun i => (saddleData.point u i).re)
      (fun i => (saddleData.point u i).im) = saddleData.point u := by
    funext i
    simp [Complex.re_add_im]
  have hmem : saddleData.point u ∈ sumData.domain := SaddleData.mem_domain hu saddleData_check
  obtain ⟨c, hc, hnear⟩ := exists_eventually_upperRate_contour_le hu
  obtain ⟨a, ha, h⟩ := exists_hasExpansion_of_bounds (x₀ := fun i => (saddleData.point u i).re)
    (v := fun i => (saddleData.point u i).im) (c := c) (by rwa [e])
    (fun i => gradient_saddle_eq_zero hu i) (re_saddle_mem_interior hu)
    (fun x hx => by rw [e]; exact upperRate_frontier_lt hu hx)
    (fun x hj hx => by rw [e]; exact realValue_lt_of_notMem_interior hu hj hx)
    (fun x hx j y hy => by rw [e]; exact upperRate_line_lt hu hx hy)
    (fun x hx j y hy => by rw [e]; exact upperRate_side_lt hu hx hy)
    (fun x hx s hs => by rw [e]; exact upperRate_segment_lt hu hx hs)
    (fun x hx hne => by rw [e]; exact upperRate_contour_lt hu hx hne) hc (by rw [e]; exact hnear)
  exact ⟨a, ha, by simpa only [e] using h⟩


end VolumeConjecture.Expansion.SevenTwo

end
