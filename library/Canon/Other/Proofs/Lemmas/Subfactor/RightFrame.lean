import Canon.Other.Proofs.Lemmas.Subfactor.StandardForm
import Canon.Other.Proofs.Subfactor.Index
import Canon.Other.Proofs.Subfactor.TracialVector

/-!
# The trace of the basic construction of a finite index subfactor

A right frame of a subfactor `N ⊂ M` is a family of maps `R i : L²(N) → L²(M)` commuting with the
right actions of `N` such that `∑ R i (R i)⋆ = 1` and `d = ∑ ‖R i 1̂‖²` is finite. It makes the
basic construction, the commutant of the right action of `N`, a II₁ factor with the trace
`T ↦ d⁻¹ ∑ ⟪R i 1̂, T (R i 1̂)⟫`, and this trace extends that of `M`.

## Main results

* `Canon.Subfactor.exists_rightFrame`: finite index gives a right frame with `d` the index.
* `Canon.Subfactor.RightFrame.finiteVonNeumannAlgebra`: the basic construction with its trace.
-/

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace ComplexConjugate ComplexOrder ENNReal

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- A family of right intertwiners resolving the identity of `L²(M)`, with finite `∑ ‖R i 1̂‖²`. -/
structure RightFrame (N : Subfactor M) : Type (u + 1) where
  /-- The index type. -/
  ι : Type u
  /-- The maps. -/
  map : ι → L2 N →L[ℂ] L2 M
  comm : ∀ i (a : N), map i ∘L rightMul a = rightMul (a : M) ∘L map i
  hasSum : ∀ η, HasSum (fun i => map i (adjoint (map i) η)) η
  summable : Summable fun i => ‖map i (toL2 1)‖ ^ 2

/-- A family of right intertwiners resolving the identity always exists, and it computes the
index. -/
theorem exists_rightFamily (N : Subfactor M) :
    ∃ (ι : Type u) (R : ι → L2 N →L[ℂ] L2 M),
      (∀ i (a : N), R i ∘L rightMul a = rightMul (a : M) ∘L R i) ∧
      (∀ η, HasSum (fun i => R i (adjoint (R i) η)) η) ∧
      ∑' i, ENNReal.ofReal (‖R i (toL2 1)‖ ^ 2) = N.index := by
  obtain ⟨s, hs⟩ := N.exists_isModuleBasis
  let R : s → L2 N →L[ℂ] L2 M := fun p =>
    (conjL2 (M := M)).comp ((p.1.2 : L2 N →L[ℂ] L2 M).comp (conjL2 (M := N)))
  have hone : ∀ p, ‖R p (toL2 1)‖ = ‖(p.1.2 : L2 N →L[ℂ] L2 M) (toL2 1)‖ := fun p => by
    show ‖conjL2 (p.1.2 (conjL2 (toL2 1)))‖ = _
    rw [norm_conjL2, conjL2_toL2, star_one]
  have hadj : ∀ p η, adjoint (R p) η =
      conjL2 (adjoint (p.1.2 : L2 N →L[ℂ] L2 M) (conjL2 η)) := fun p η => by
    refine ext_inner_left ℂ fun ζ => ?_
    rw [adjoint_inner_right]
    show ⟪conjL2 (p.1.2 (conjL2 ζ)), η⟫_ℂ = _
    conv_lhs => rw [← conjL2_conjL2 η, inner_conjL2, ← adjoint_inner_left]
    conv_rhs => rw [← conjL2_conjL2 ζ, inner_conjL2]
  refine ⟨s, R, fun p a => ContinuousLinearMap.ext fun ζ => ?_, fun η => ?_, ?_⟩
  · show conjL2 (p.1.2 (conjL2 (rightMul a ζ))) = rightMul (a : M) (conjL2 (p.1.2 (conjL2 ζ)))
    rw [conjL2_rightMul]
    have h := congrArg (fun S : L2 N →L[ℂ] L2 M => S (conjL2 ζ)) (hs.1 p (star a))
    simp only [ContinuousLinearMap.comp_apply, leftAction_apply] at h
    rw [h, conjL2_leftMul]
    simp
  · have h := (hs.2 (conjL2 η)).map (conjL2 (M := M)) conjL2.continuous
    rw [conjL2_conjL2] at h
    refine h.congr_fun fun p => ?_
    simp only [Function.comp_apply, hadj]
    show conjL2 (p.1.2 (conjL2 (conjL2 _))) = _
    rw [conjL2_conjL2]
  · rw [index, moduleDim_eq_tsum hs]
    simp only [hone]

/-- Finite index gives a right frame whose `d` is the index. -/
theorem exists_rightFrame (N : Subfactor M) (hN : N.HasFiniteIndex) :
    ∃ F : N.RightFrame, ENNReal.ofReal (∑' i, ‖F.map i (toL2 1)‖ ^ 2) = N.index := by
  obtain ⟨ι, R, hcomm, hsum, hindex⟩ := N.exists_rightFamily
  have h : ∑' i, ENNReal.ofReal (‖R i (toL2 1)‖ ^ 2) ≠ ⊤ := hindex ▸ hN
  have hs : Summable fun i => ‖R i (toL2 1)‖ ^ 2 :=
    (ENNReal.summable_toReal h).congr fun i => ENNReal.toReal_ofReal (sq_nonneg _)
  exact ⟨⟨ι, R, hcomm, hsum, hs⟩,
    (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs).trans hindex⟩

omit [IIOneFactor M] in
/-- The partial sums of `∑ R i (R i)⋆ = 1` are contractions. -/
theorem norm_sum_adjoint_le {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : ι → H →L[ℂ] L2 M)
    (hR : ∀ η, HasSum (fun i => R i (adjoint (R i) η)) η) (t : Finset ι) (η : L2 M) :
    ‖∑ i ∈ t, R i (adjoint (R i) η)‖ ≤ ‖η‖ := by
  set S := ∑ i ∈ t, R i (adjoint (R i) η)
  have hle : ∀ ζ, ∑ i ∈ t, ‖adjoint (R i) ζ‖ ^ 2 ≤ ‖ζ‖ ^ 2 := fun ζ =>
    sum_le_hasSum t (fun i _ => sq_nonneg _) (Intertwiner.hasSum_sq_norm_self R ζ (hR ζ))
  have h : ‖S‖ ^ 2 ≤ ‖S‖ * ‖η‖ := by
    calc ‖S‖ ^ 2 = (⟪S, S⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) S).symm
      _ = ∑ i ∈ t, (⟪adjoint (R i) S, adjoint (R i) η⟫_ℂ).re := by
          conv_lhs => arg 1; arg 3; simp only [S]
          simp [adjoint_inner_left]
      _ ≤ ∑ i ∈ t, ‖adjoint (R i) S‖ * ‖adjoint (R i) η‖ :=
          Finset.sum_le_sum fun i _ => (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ Real.sqrt (∑ i ∈ t, ‖adjoint (R i) S‖ ^ 2) *
            Real.sqrt (∑ i ∈ t, ‖adjoint (R i) η‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ Real.sqrt (‖S‖ ^ 2) * Real.sqrt (‖η‖ ^ 2) := by gcongr <;> exact hle _
      _ = ‖S‖ * ‖η‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  by_contra hne
  nlinarith [norm_nonneg η, not_le.1 hne]

namespace RightFrame

variable {N : Subfactor M} (F : N.RightFrame)

/-- The vectors of a right frame. -/
noncomputable def vec (i : F.ι) : L2 M := F.map i (toL2 1)

/-- The number `d = ∑ ‖R i 1̂‖²` of a right frame. -/
noncomputable def dim : ℝ := ∑' i, ‖F.vec i‖ ^ 2

theorem map_toL2 (i : F.ι) (a : N) : F.map i (toL2 a) = rightMul (a : M) (F.vec i) := by
  have := congrArg (fun S : L2 N →L[ℂ] L2 M => S (toL2 1)) (F.comm i a)
  simpa [vec] using this

/-- An operator commuting with the right action of `N` that kills the vectors of a frame is
zero. -/
theorem eq_zero_of_apply_vec {T : L2 M →L[ℂ] L2 M}
    (hT : ∀ n : N, T * rightMul (n : M) = rightMul (n : M) * T) (h : ∀ i, T (F.vec i) = 0) :
    T = 0 := by
  have hz : ∀ i ζ, T (F.map i ζ) = 0 := fun i =>
    congrFun (denseRange_toL2.equalizer (T.comp (F.map i)).continuous continuous_const
      (funext fun a => by
        show T (F.map i (toL2 a)) = 0
        rw [F.map_toL2]
        have := congrArg (fun S : L2 M →L[ℂ] L2 M => S (F.vec i)) (hT a)
        simp only [mul_apply_eq_comp, h, map_zero] at this
        exact this))
  refine ContinuousLinearMap.ext fun η => ?_
  refine ((F.hasSum η).map T T.continuous).unique ?_
  simp [Function.comp_def, hz]

theorem dim_pos : 0 < F.dim := by
  have h : ∀ i, 0 ≤ ‖F.vec i‖ ^ 2 := fun i => sq_nonneg _
  refine lt_of_le_of_ne (tsum_nonneg h) fun h0 => ?_
  have hz : ∀ i, F.vec i = 0 := fun i => by
    have hle := F.summable.le_tsum i fun j _ => h j
    change ‖F.vec i‖ ^ 2 ≤ ∑' j, ‖F.vec j‖ ^ 2 at hle
    rw [show ∑' j, ‖F.vec j‖ ^ 2 = 0 from h0.symm] at hle
    simpa using le_antisymm hle (h i)
  have h1 := F.eq_zero_of_apply_vec (T := 1) (fun n => by simp) fun i => by simp [hz]
  have h2 := congrArg (fun S : L2 M →L[ℂ] L2 M => S (toL2 1)) h1
  simp only [one_apply_eq_self, zero_apply] at h2
  have h3 := toL2_injective (h2.trans (map_zero (toL2 (M := M))).symm)
  have h4 := congrArg tr h3
  simp [tr_one] at h4

theorem summable_inner_apply (T : L2 M →L[ℂ] L2 M) :
    Summable fun i => ⟪F.vec i, T (F.vec i)⟫_ℂ := by
  refine Summable.of_norm_bounded (g := fun i => ‖T‖ * ‖F.vec i‖ ^ 2)
    (F.summable.mul_left _) fun i => ?_
  refine (norm_inner_le_norm _ _).trans ?_
  calc _ ≤ ‖F.vec i‖ * (‖T‖ * ‖F.vec i‖) := by gcongr; exact le_opNorm _ _
    _ = _ := by ring

/-- The functional `T ↦ d⁻¹ ∑ ⟪R i 1̂, T (R i 1̂)⟫`. -/
noncomputable def state : (L2 M →L[ℂ] L2 M) →ₗ[ℂ] ℂ where
  toFun T := (F.dim : ℂ)⁻¹ * ∑' i, ⟪F.vec i, T (F.vec i)⟫_ℂ
  map_add' S T := by
    simp only [add_apply, inner_add_right]
    rw [(F.summable_inner_apply S).tsum_add (F.summable_inner_apply T), mul_add]
  map_smul' c T := by
    simp only [smul_apply, inner_smul_right, tsum_mul_left, RingHom.id_apply, smul_eq_mul]
    ring

theorem state_one : F.state 1 = 1 := by
  show (F.dim : ℂ)⁻¹ * ∑' i, ⟪F.vec i, F.vec i⟫_ℂ = 1
  simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow]
  rw [← Complex.ofReal_tsum, ← dim, inv_mul_cancel₀]
  exact_mod_cast F.dim_pos.ne'

theorem summable_sq_norm_apply (T : L2 M →L[ℂ] L2 M) :
    Summable fun i => ‖T (F.vec i)‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
    (F.summable.mul_left (‖T‖ ^ 2))
  rw [← mul_pow]
  gcongr
  exact le_opNorm _ _

theorem state_star_mul_self (T : L2 M →L[ℂ] L2 M) :
    F.state (star T * T) = ((F.dim⁻¹ * ∑' i, ‖T (F.vec i)‖ ^ 2 : ℝ) : ℂ) := by
  show (F.dim : ℂ)⁻¹ * ∑' i, ⟪F.vec i, (star T) (T (F.vec i))⟫_ℂ = _
  simp only [star_eq_adjoint, adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    Complex.coe_algebraMap, ← Complex.ofReal_pow]
  push_cast
  rfl

/-- The matrix coefficients of an element of the basic construction are in `N`. -/
theorem exists_coeff {T : L2 M →L[ℂ] L2 M} (hT : T ∈ N.basicConstruction) (i j : F.ι) :
    ∃ t : N, leftMul t = adjoint (F.map j) ∘L T ∘L F.map i := by
  refine exists_leftMul_eq fun a => ?_
  have h1 : adjoint (F.map j) ∘L rightMul (a : M) = rightMul a ∘L adjoint (F.map j) := by
    have h := congrArg adjoint (F.comm j (star a))
    simp only [adjoint_comp, adjoint_rightMul, star_star, StarMemClass.coe_star] at h
    exact h.symm
  refine ContinuousLinearMap.ext fun ζ => ?_
  have h2 := congrArg (fun S : L2 N →L[ℂ] L2 M => S ζ) (F.comm i a)
  have h3 := congrArg (fun S : L2 M →L[ℂ] L2 M => S (F.map i ζ))
    (N.commute_rightMul_of_mem_basicConstruction hT a)
  have h4 := congrArg (fun S : L2 M →L[ℂ] L2 N => S (T (F.map i ζ))) h1
  simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp] at h2 h3 h4 ⊢
  rw [h2, h3, h4]

theorem norm_coeff_star {T : L2 M →L[ℂ] L2 M} (hT : T ∈ N.basicConstruction) (i j : F.ι) :
    ‖adjoint (F.map j) (T (F.vec i))‖ = ‖adjoint (F.map i) ((star T) (F.vec j))‖ := by
  obtain ⟨t, ht⟩ := F.exists_coeff hT i j
  have h1 : adjoint (F.map j) (T (F.vec i)) = toL2 t := by
    have := congrArg (fun S : L2 N →L[ℂ] L2 N => S (toL2 1)) ht
    simpa [vec] using this.symm
  have h2 : adjoint (F.map i) ((star T) (F.vec j)) = toL2 (star t) := by
    have h := congrArg adjoint ht
    rw [adjoint_comp, adjoint_comp, adjoint_adjoint, ← star_eq_adjoint (leftMul t), ← map_star] at h
    have := congrArg (fun S : L2 N →L[ℂ] L2 N => S (toL2 1)) h
    simpa [vec, star_eq_adjoint] using this.symm
  rw [h1, h2, norm_toL2_star]

theorem tsum_sq_norm_star {T : L2 M →L[ℂ] L2 M} (hT : T ∈ N.basicConstruction) :
    ∑' i, ‖(star T) (F.vec i)‖ ^ 2 = ∑' i, ‖T (F.vec i)‖ ^ 2 := by
  have key : ∀ S : L2 M →L[ℂ] L2 M, ENNReal.ofReal (∑' i, ‖S (F.vec i)‖ ^ 2) =
      ∑' (i) (j), ENNReal.ofReal (‖adjoint (F.map j) (S (F.vec i))‖ ^ 2) := fun S => by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (F.summable_sq_norm_apply S)]
    exact tsum_congr fun i => (Intertwiner.tsum_ofReal_sq_norm F.map _ (F.hasSum _)).symm
  refine (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
    (tsum_nonneg fun _ => sq_nonneg _)).1 ?_
  rw [key, key, ENNReal.tsum_comm]
  exact tsum_congr fun i => tsum_congr fun j => by rw [F.norm_coeff_star hT i j]

theorem state_star_mul_self_comm {T : L2 M →L[ℂ] L2 M} (hT : T ∈ N.basicConstruction) :
    F.state (star T * T) = F.state (T * star T) := by
  have h := F.state_star_mul_self (star T)
  rw [star_star] at h
  rw [F.state_star_mul_self, h, F.tsum_sq_norm_star hT]

theorem state_mul_comm {S T : L2 M →L[ℂ] L2 M} (hS : S ∈ N.basicConstruction)
    (hT : T ∈ N.basicConstruction) : F.state (S * T) = F.state (T * S) := by
  have key : ∀ X Y : L2 M →L[ℂ] L2 M, X ∈ N.basicConstruction → Y ∈ N.basicConstruction →
      F.state (star X * Y) + F.state (star Y * X) =
        F.state (Y * star X) + F.state (X * star Y) := by
    intro X Y hX hY
    have h := F.state_star_mul_self_comm (add_mem hX hY)
    simp only [star_add, add_mul, mul_add, map_add] at h
    rw [F.state_star_mul_self_comm hX, F.state_star_mul_self_comm hY] at h
    linear_combination h
  have h1 := key (star S) T (star_mem hS) hT
  have h2 := key (star S) (Complex.I • T) (star_mem hS)
    (N.basicConstruction.toStarSubalgebra.smul_mem hT Complex.I)
  simp only [star_star, star_smul, mul_smul_comm, smul_mul_assoc, map_smul, Complex.star_def,
    Complex.conj_I, smul_eq_mul] at h1 h2
  linear_combination (1 / 2 : ℂ) * h1 - (Complex.I / 2) * h2 +
    ((F.state (S * T) - F.state (T * S) - F.state (star T * star S) +
      F.state (star S * star T)) / 2) * Complex.I_sq

theorem eq_zero_of_state_le_zero {T : L2 M →L[ℂ] L2 M} (hT : T ∈ N.basicConstruction)
    (h : F.state (star T * T) ≤ 0) : T = 0 := by
  rw [F.state_star_mul_self, ← Complex.ofReal_zero, Complex.real_le_real] at h
  have hle : ∑' i, ‖T (F.vec i)‖ ^ 2 ≤ 0 := by
    by_contra hne
    have := mul_pos (inv_pos.2 F.dim_pos) (not_le.1 hne)
    linarith
  refine F.eq_zero_of_apply_vec (N.commute_rightMul_of_mem_basicConstruction hT) fun i => ?_
  have := ((F.summable_sq_norm_apply T).le_tsum i fun j _ => sq_nonneg _).trans hle
  simpa using le_antisymm this (sq_nonneg _)

/-- The basic construction is complete for the norm of the state on its unit ball. -/
theorem exists_limit {x : ℕ → L2 M →L[ℂ] L2 M} (hx : ∀ n, x n ∈ N.basicConstruction)
    (hnorm : ∀ n, ‖x n‖ ≤ 1)
    (hc : ∀ ε > (0 : ℝ), ∃ K, ∀ m ≥ K, ∀ n ≥ K,
      (F.state (star (x m - x n) * (x m - x n))).re < ε) :
    ∃ a ∈ N.basicConstruction, ‖a‖ ≤ 1 ∧
      Tendsto (fun n => (F.state (star (x n - a) * (x n - a))).re) atTop (𝓝 0) := by
  have hd := F.dim_pos
  let V : Submodule ℂ (L2 M) :=
    { carrier := {v | CauchySeq fun n => x n v}
      add_mem' := fun {u v} hu hv => by simpa using! hu.add hv
      zero_mem' := by simpa using! (cauchySeq_const (0 : L2 M) (β := ℕ))
      smul_mem' := fun c v hv => by
        simpa [Function.comp_def] using! (uniformContinuous_const_smul c).comp_cauchySeq hv }
  have hclosed : IsClosed (V : Set (L2 M)) := by
    refine isClosed_iff_frequently.2 fun v hv => ?_
    show CauchySeq fun n => x n v
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨w, hw, hwv⟩ :=
      (hv.and_eventually (Metric.ball_mem_nhds v (by positivity : 0 < ε / 3))).exists
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hw (ε / 3) (by positivity)
    refine ⟨K, fun m hm n hn => ?_⟩
    have hb : ∀ k, dist (x k v) (x k w) ≤ dist v w := fun k => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      simpa using (x k).le_of_opNorm_le (hnorm k) (v - w)
    have hwv' : dist v w < ε / 3 := by rwa [dist_comm]
    linarith [hK m hm n hn, hb m, hb n, dist_triangle4_right (x m v) (x n v) (x m w) (x n w)]
  have hvec : ∀ i, F.vec i ∈ V := fun i => by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := hc (F.dim⁻¹ * ε ^ 2) (by positivity)
    refine ⟨K, fun m hm n hn => ?_⟩
    have h := hK m hm n hn
    rw [F.state_star_mul_self, Complex.ofReal_re] at h
    have h' := ((F.summable_sq_norm_apply (x m - x n)).le_tsum i fun _ _ => sq_nonneg _).trans_lt
      (lt_of_mul_lt_mul_left h (inv_nonneg.2 hd.le))
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by simpa using h')
  have hrange : ∀ i ζ, F.map i ζ ∈ V := fun i ζ => DenseRange.induction_on
    (p := fun ζ => F.map i ζ ∈ V) denseRange_toL2 ζ (hclosed.preimage (F.map i).continuous)
    (fun a => by
      rw [F.map_toL2]
      show CauchySeq fun n => x n (rightMul (a : M) (F.vec i))
      have h : (fun n => x n (rightMul (a : M) (F.vec i))) =
          rightMul (a : M) ∘ fun n => x n (F.vec i) := funext fun n =>
        congrArg (fun S : L2 M →L[ℂ] L2 M => S (F.vec i))
          (N.commute_rightMul_of_mem_basicConstruction (hx n) a)
      rw [h]
      exact (rightMul (a : M)).uniformContinuous.comp_cauchySeq (hvec i))
  have hall : ∀ v, ∃ w, Tendsto (fun n => x n v) atTop (𝓝 w) := fun v =>
    cauchySeq_tendsto_of_complete (hclosed.mem_of_tendsto (F.hasSum v)
      (Eventually.of_forall fun t => sum_mem fun i _ => hrange i _))
  choose w hw using hall
  let L : L2 M →ₗ[ℂ] L2 M :=
    { toFun := w
      map_add' := fun u v => tendsto_nhds_unique (hw (u + v))
        (by simpa using (hw u).add (hw v))
      map_smul' := fun c v => tendsto_nhds_unique (hw (c • v))
        (by simpa using (hw v).const_smul c) }
  have hL : ∀ v, ‖L v‖ ≤ 1 * ‖v‖ := fun v =>
    le_of_tendsto' (hw v).norm fun n => (x n).le_of_opNorm_le (hnorm n) v
  set a := L.mkContinuous 1 hL
  refine ⟨a, ?_, L.mkContinuous_norm_le zero_le_one hL, ?_⟩
  · refine N.mem_basicConstruction_iff_commute_rightMul.2 fun n =>
      ContinuousLinearMap.ext fun v => ?_
    refine tendsto_nhds_unique (hw (rightMul (n : M) v)) ?_
    refine (((rightMul (n : M)).continuous.tendsto _).comp (hw v)).congr fun k => ?_
    exact (congrArg (fun S : L2 M →L[ℂ] L2 M => S v)
      (N.commute_rightMul_of_mem_basicConstruction (hx k) n)).symm
  · refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := hc (ε / 2) (by positivity)
    refine ⟨K, fun n hn => ?_⟩
    rw [dist_zero_right, F.state_star_mul_self, Complex.ofReal_re,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hd.le) (tsum_nonneg fun _ => sq_nonneg _))]
    have hbound : ∀ s : Finset F.ι,
        ∑ i ∈ s, ‖(x n - a) (F.vec i)‖ ^ 2 ≤ F.dim * (ε / 2) := fun s => by
      have hlim : Tendsto (fun m => ∑ i ∈ s, ‖(x n - x m) (F.vec i)‖ ^ 2) atTop
          (𝓝 (∑ i ∈ s, ‖(x n - a) (F.vec i)‖ ^ 2)) := by
        refine tendsto_finsetSum _ fun i _ => ?_
        exact ((tendsto_const_nhds.sub (hw _)).norm.pow 2)
      refine le_of_tendsto hlim (eventually_atTop.2 ⟨K, fun m hm => ?_⟩)
      have h := hK n hn m hm
      rw [F.state_star_mul_self, Complex.ofReal_re, inv_mul_lt_iff₀ hd] at h
      exact ((F.summable_sq_norm_apply _).sum_le_tsum s fun _ _ => sq_nonneg _).trans h.le
    have := (F.summable_sq_norm_apply (x n - a)).tsum_le_of_sum_le hbound
    rw [inv_mul_lt_iff₀ hd]
    nlinarith

/-- The trace of the basic construction given by a right frame. -/
@[reducible]
noncomputable def finiteVonNeumannAlgebra :
    FiniteVonNeumannAlgebra N.basicConstruction.toStarSubalgebra where
  tr := F.state.comp N.basicConstruction.toStarSubalgebra.toSubalgebra.val.toLinearMap
  tr_mul_comm a b := F.state_mul_comm a.2 b.2
  tr_one := F.state_one
  tr_star_mul_self_pos a ha := by
    show 0 < F.state (star (a : L2 M →L[ℂ] L2 M) * a)
    refine lt_of_le_of_ne ?_ fun h => ha (Subtype.ext (F.eq_zero_of_state_le_zero a.2 h.symm.le))
    rw [F.state_star_mul_self, Complex.zero_le_real]
    exact mul_nonneg (inv_nonneg.2 F.dim_pos.le) (tsum_nonneg fun _ => sq_nonneg _)
  complete_unitBall x hx hc := by
    obtain ⟨a, ha, ha1, hlim⟩ := F.exists_limit (fun n => (x n).2) hx hc
    exact ⟨⟨a, ha⟩, ha1, hlim⟩

theorem iiOneFactor :
    @IIOneFactor N.basicConstruction.toStarSubalgebra _ F.finiteVonNeumannAlgebra :=
  let _ := F.finiteVonNeumannAlgebra
  { center_eq := by
      refine Set.Subset.antisymm (fun z hz => ?_) ?_
      · obtain ⟨c, hc⟩ := N.exists_eq_smul_one_of_central z.2 fun S hS =>
          congrArg Subtype.val (Semigroup.mem_center_iff.1 hz ⟨S, hS⟩)
        exact ⟨c, Subtype.ext ((Algebra.algebraMap_eq_smul_one (A := L2 M →L[ℂ] L2 M) c).trans
          hc.symm)⟩
      · rintro _ ⟨c, rfl⟩
        exact Set.algebraMap_mem_center c
    not_finiteDimensional := fun _ => IIOneFactor.not_finiteDimensional (M := M)
      (Module.Finite.of_injective
        ((leftMul (M := M)).codRestrict N.basicConstruction.toStarSubalgebra
          N.leftMul_mem_basicConstruction).toAlgHom.toLinearMap
        fun a b h => leftMul_injective (congrArg Subtype.val h)) }

end RightFrame

end Canon.Subfactor
