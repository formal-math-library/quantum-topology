import Canon.Other.Proofs.Lemmas.Subfactor.FrameIndex
import Canon.Other.Proofs.Lemmas.Subfactor.TowerFiniteIndex

/-!
# The trace of an abstract basic construction

Let `(P, ι, e)` be a basic construction of a finite index subfactor `N ⊂ M` which is a II₁ factor
and whose trace extends that of `M`. Then `P e = M e`, the trace of `P` is the state of any right
frame, and `tr (x e) = [M : N]⁻¹ tr x`. For a right frame `R i` with elements `X i = R i V⋆` of `P`
the point is that `∑ X i (X i)⋆ = 1` in `L²(P)`: the partial sums converge there by
`tr (X i (X i)⋆ w) = c ⟪R i 1̂, w (R i 1̂)⟫`, and the limit fixes `M e`, so it is `1`.

## Main results

* `Canon.Subfactor.IsBasicConstruction.exists_mul_proj_eq_of_hasFiniteIndex`
* `Canon.Subfactor.IsBasicConstruction.tr_eq_state`
* `Canon.Subfactor.IsBasicConstruction.tr_mul_proj_eq_inv_index`
-/

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace ComplexOrder ENNReal

universe u

namespace Canon.Subfactor.IsBasicConstruction

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} {P : Type u} [CStarAlgebra P] [FiniteVonNeumannAlgebra P] [IIOneFactor P]
  {ι : M →⋆ₐ[ℂ] P} {e : P} (hP : N.IsBasicConstruction ι e)

include hP

omit [FiniteVonNeumannAlgebra P] [IIOneFactor P] in
/-- The push-down `P e = M e` for finite index. -/
theorem exists_mul_proj_eq_of_hasFiniteIndex (hN : N.HasFiniteIndex) (y : P) :
    ∃ m : M, y * e = ι m * e := by
  obtain ⟨φ, hinj, hrange, hι, he⟩ := hP
  obtain ⟨F, -⟩ := N.exists_rightFrame hN
  have hmem : φ y ∈ N.basicConstruction := by
    rw [← SetLike.mem_coe, ← hrange]; exact ⟨y, rfl⟩
  set z : F.Carrier := ⟨φ y, hmem⟩ with hz
  obtain ⟨m, hm⟩ := (F.range.condExp (z * F.proj)).2
  have h := congrArg Subtype.val (F.condExp_mul_proj_mul_proj z)
  rw [← hm] at h
  refine ⟨(F.dim : ℂ) • m, hinj ?_⟩
  change leftMul m * N.jonesProjection =
    ((F.dim⁻¹ : ℝ) : ℂ) • (φ y * N.jonesProjection) at h
  rw [map_mul, map_mul, hι, he, map_smul, smul_mul_assoc, h, smul_smul, Complex.ofReal_inv,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 F.dim_pos.ne'), one_smul]

omit [FiniteVonNeumannAlgebra P] [IIOneFactor P] in
/-- The push-down on the other side. -/
theorem exists_proj_mul_eq_of_hasFiniteIndex (hN : N.HasFiniteIndex) (y : P) :
    ∃ m : M, e * y = e * ι m := by
  obtain ⟨m, hm⟩ := hP.exists_mul_proj_eq_of_hasFiniteIndex hN (star y)
  refine ⟨star m, ?_⟩
  have := congrArg star hm
  rwa [star_mul, star_mul, star_star, hP.proj_star, ← map_star] at this

omit [IIOneFactor P] in
/-- On the corner of the Jones projection the trace is a multiple of the state of `1̂`. -/
theorem tr_proj_mul_mul_proj (hN : N.HasFiniteIndex) {c : ℂ}
    (hM : ∀ x, tr (ι x * e) = c * tr x) {φ : P →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M)}
    (hι : ∀ x, φ (ι x) = leftMul x) (he : φ e = N.jonesProjection) (w : P) :
    tr (e * w * e) = c * ⟪toL2 (1 : M), φ w (toL2 1)⟫_ℂ := by
  obtain ⟨m, hm⟩ := hP.exists_mul_proj_eq_of_hasFiniteIndex hN w
  have h := congrArg (fun S : L2 M →L[ℂ] L2 M => S (toL2 1)) (congrArg φ hm)
  simp only [map_mul, hι, he, mul_apply_eq_comp, jonesProjection_toL2_one, leftMul_toL2,
    mul_one] at h
  rw [h, mul_assoc, hm, ← mul_assoc, hP.proj_mul_ι_mul_proj, hM, trace_condExp, inner_toL2,
    star_one, one_mul]

variable (htr : ∀ x, tr (ι x) = tr x) {N' : Subfactor P} (hN' : (N' : Set P) = Set.range ι)

include htr hN'

/-- The trace of an abstract basic construction is the state of a right frame, and the constant of
the Markov property is the inverse of the dimension of the frame. -/
theorem tr_eq_state_and_tr_mul_proj (F : N.RightFrame) {φ : P →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M)}
    (hinj : Function.Injective φ) (hrange : Set.range φ = (N.basicConstruction : Set _))
    (hι : ∀ x, φ (ι x) = leftMul x) (he : φ e = N.jonesProjection) :
    (∀ w, tr w = F.state (φ w)) ∧ ∀ x, tr (ι x * e) = ((F.dim⁻¹ : ℝ) : ℂ) * tr x := by
  have hN : N.HasFiniteIndex := hP.hasFiniteIndex htr hN'
  obtain ⟨c, hc⟩ := hP.exists_tr_mul_proj htr hN'
  have hc0 : (0 : ℂ) ≤ c := by
    have h := tr_star_mul_self_nonneg e
    rwa [hP.proj_star, hP.proj_mul_self, show e = ι 1 * e by simp, hc, tr_one, mul_one] at h
  have hcim : c.im = 0 := (Complex.nonneg_iff.1 hc0).2.symm
  have hX : ∀ i, ∃ x : P, φ x = (F.col i : L2 M →L[ℂ] L2 M) := fun i => by
    refine (?_ : (F.col i : L2 M →L[ℂ] L2 M) ∈ Set.range φ)
    rw [hrange]
    exact (F.col i).2
  choose x hx using hX
  have hxe : ∀ i, x i * e = x i := fun i => hinj <| by
    rw [map_mul, hx, he]
    exact congrArg Subtype.val (F.col_mul_proj i)
  have hvec : ∀ i, φ (x i) (toL2 1) = F.vec i := fun i => by
    rw [hx]
    show F.map i (adjoint N.inclL2 (toL2 1)) = F.map i (toL2 1)
    rw [adjoint_inclL2_toL2, show N.condExp 1 = 1 from N.condExp_coe 1]
  have hterm : ∀ i w, tr (x i * star (x i) * w) = c * ⟪F.vec i, φ w (F.vec i)⟫_ℂ := fun i w => by
    have h : e * (star (x i) * w * x i) * e = star (x i) * w * x i := by
      conv_rhs => rw [← hxe i, star_mul, hP.proj_star]
      simp only [mul_assoc]
    rw [mul_assoc, tr_mul_comm, ← h, hP.tr_proj_mul_mul_proj hN hc hι he, map_mul, map_mul,
      map_star, mul_apply_eq_comp, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right, hvec]
  set q : F.ι → P := fun i => x i * star (x i)
  have hqstar : ∀ t : Finset F.ι, star (∑ i ∈ t, q i) = ∑ i ∈ t, q i := fun t => by
    simp [q, star_sum]
  have happly : ∀ (t : Finset F.ι) η,
      φ (∑ i ∈ t, q i) η = ∑ i ∈ t, F.map i (adjoint (F.map i) η) := fun t η => by
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_star, hx, ← F.col_mul_star i η]
    rfl
  have hnorm : ∀ t : Finset F.ι, ‖∑ i ∈ t, q i‖ ≤ 1 := fun t => by
    rw [← NonUnitalStarAlgHom.norm_map φ hinj]
    exact opNorm_le_bound _ zero_le_one fun η => by
      rw [one_mul, happly]; exact F.norm_sum_map_adjoint_le t η
  have hbound : ∀ t : Finset F.ι,
      ‖toL2 (∑ i ∈ t, q i)‖ ^ 2 ≤ c.re * ∑ i ∈ t, ‖F.vec i‖ ^ 2 := fun t => by
    rw [norm_toL2_sq, hqstar, Finset.sum_mul, map_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hterm, Complex.mul_re, hcim, zero_mul, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (Complex.nonneg_iff.1 hc0).1
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [happly]
    exact F.norm_sum_map_adjoint_le t _
  have hsummable : Summable fun i => toL2 (q i) := by
    refine summable_iff_vanishing_norm.2 fun ε hε => ?_
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 (F.summable.mul_left c.re) (ε ^ 2)
      (by positivity)
    refine ⟨s, fun t ht => ?_⟩
    rw [← map_sum, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero]
    refine (hbound t).trans_lt ?_
    rw [Finset.mul_sum]
    exact (Real.le_norm_self _).trans_lt (hs t ht)
  obtain ⟨ξ, hξ⟩ := hsummable
  -- a sequence of partial sums converging to `ξ` has a limit in the unit ball
  obtain ⟨t, ht⟩ : ∃ t : ℕ → Finset F.ι,
      Tendsto (fun n => toL2 (∑ i ∈ t n, q i)) atTop (𝓝 ξ) := by
    have h : ∀ n : ℕ, ∃ t : Finset F.ι, dist (∑ i ∈ t, toL2 (q i)) ξ < ((n : ℝ) + 1)⁻¹ :=
      fun n => (Filter.Eventually.exists (Metric.tendsto_nhds.1 hξ _ (by positivity)))
    choose t ht using h
    refine ⟨t, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (map_sum (toL2 (M := P)) q (t n)).symm ▸ (ht n).le) ?_)⟩
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨a, -, ha⟩ := complete_unitBall (fun n => ∑ i ∈ t n, q i) (fun n => hnorm _)
    fun ε hε => by
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 ht.cauchySeq (Real.sqrt ε) (Real.sqrt_pos.2 hε)
      refine ⟨K, fun m hm n hn => ?_⟩
      have h := hK m hm n hn
      rw [dist_eq_norm, ← map_sub, norm_toL2, twoNorm] at h
      exact (Real.sqrt_lt_sqrt_iff (tr_star_mul_self_re_nonneg _)).1 h
  have hξa : ξ = toL2 a := tendsto_nhds_unique ht <| tendsto_iff_norm_sub_tendsto_zero.2 <| by
    simp only [← map_sub, norm_toL2, twoNorm]
    simpa using ha.sqrt
  -- the limit fixes `M e`
  have hfix : ∀ m : M, a * (ι m * e) = ι m * e := fun m => by
    refine toL2_injective (tendsto_nhds_unique ?_ (tendsto_iff_norm_sub_tendsto_zero.2 ?_ :
      Tendsto (fun s : Finset F.ι => ∑ i ∈ s, toL2 (q i * (ι m * e))) atTop
        (𝓝 (toL2 (ι m * e)))))
    · have h := hξ.map (rightMul (ι m * e)) (rightMul (ι m * e)).continuous
      simp only [Function.comp_def, hξa, rightMul_toL2] at h
      exact h
    · have hs : ∀ s : Finset F.ι,
          ‖(∑ i ∈ s, toL2 (q i * (ι m * e))) - toL2 (ι m * e)‖ =
            Real.sqrt c.re * ‖(∑ i ∈ s, F.map i (adjoint (F.map i) (toL2 m))) - toL2 m‖ := by
        intro s
        have hst : star (∑ i ∈ s, q i * (ι m * e) - ι m * e) *
            (∑ i ∈ s, q i * (ι m * e) - ι m * e) =
            e * (star (ι m) * star ((∑ i ∈ s, q i) - 1) * (((∑ i ∈ s, q i) - 1) * ι m)) * e := by
          rw [← Finset.sum_mul, ← sub_one_mul, star_mul, star_mul, hP.proj_star]
          simp only [mul_assoc]
        rw [← map_sum, ← map_sub, norm_toL2, twoNorm, hst, hP.tr_proj_mul_mul_proj hN hc hι he]
        simp only [map_mul, map_star, hι, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right,
          leftMul_toL2, mul_one]
        rw [Complex.mul_re, hcim, zero_mul, sub_zero,
          show ∀ v : L2 M, (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 from fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v,
          Real.sqrt_mul (Complex.nonneg_iff.1 hc0).1,
          Real.sqrt_sq (norm_nonneg _)]
        simp [happly, -map_sum]
      simp only [hs]
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (F.hasSum (toL2 m))).const_mul
        (Real.sqrt c.re))
  have ha1 : a = 1 := hinj <| ext_toL2 fun m => by
    have h := congrArg (fun S : L2 M →L[ℂ] L2 M => S (toL2 1)) (congrArg φ (hfix m))
    simp only [map_mul, hι, he, mul_apply_eq_comp, jonesProjection_toL2_one, leftMul_toL2,
      mul_one] at h
    simp [h]
  rw [hξa, ha1] at hξ
  have hformula : ∀ w, tr w = c * (F.dim : ℂ) * F.state (φ w) := fun w => by
    have h1 := (innerSL ℂ (toL2 (star w))).hasSum hξ
    simp only [q, innerSL_apply_apply, inner_toL2, star_star, mul_one, tr_mul_comm w, hterm] at h1
    rw [← h1.tsum_eq, tsum_mul_left, mul_assoc]
    congr 1
    show _ = (F.dim : ℂ) * ((F.dim : ℂ)⁻¹ * _)
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 F.dim_pos.ne'), one_mul]
  have hcd : c * (F.dim : ℂ) = 1 := by
    have h := hformula 1
    rw [tr_one, map_one, F.state_one, mul_one] at h
    exact h.symm
  refine ⟨fun w => by rw [hformula, hcd, one_mul], fun y => ?_⟩
  rw [hc, Complex.ofReal_inv, eq_inv_of_mul_eq_one_left hcd]

/-- The trace of an abstract basic construction is the state of any right frame. -/
theorem tr_eq_state (F : N.RightFrame) {φ : P →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M)}
    (hinj : Function.Injective φ) (hrange : Set.range φ = (N.basicConstruction : Set _))
    (hι : ∀ x, φ (ι x) = leftMul x) (he : φ e = N.jonesProjection) (w : P) :
    tr w = F.state (φ w) :=
  (hP.tr_eq_state_and_tr_mul_proj htr hN' F hinj hrange hι he).1 w

/-- The Markov property with the inverse of the index as its constant. -/
theorem tr_mul_proj_eq_inv_index (x : M) :
    tr (ι x * e) = ((N.index.toReal⁻¹ : ℝ) : ℂ) * tr x := by
  obtain ⟨φ, hinj, hrange, hι, he⟩ := id hP
  obtain ⟨F, hF⟩ := N.exists_rightFrame (hP.hasFiniteIndex htr hN')
  rw [(hP.tr_eq_state_and_tr_mul_proj htr hN' F hinj hrange hι he).2, ← hF,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)]
  rfl

end Canon.Subfactor.IsBasicConstruction
