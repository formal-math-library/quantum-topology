import Canon.TopologicalFour.LTwoSignature.Dimension
import Canon.TopManifold.RhoInvariant
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Tests for the regular representation and the von Neumann dimension

* The operator of a matrix: its values on the basis vectors, its coefficients, the identity, the
  order of a product, the adjoint, the translations, and the traces of powers of the library's
  spectral definition of the `L²`-signature.
* The dimension: the values `0`, `n`, one summand has dimension `1`, the constants of a group of
  order two have dimension `1 / 2`, a subspace and its complement add up to `n`, monotonicity,
  faithfulness on invariant subspaces, and invariance under equivariant unitaries.
-/

noncomputable section

namespace TopologicalFour.LTwo.Sanity

open GroupVonNeumann
open scoped InnerProductSpace

variable {Γ : Type*} [Group Γ] {n : ℕ}

/-- Reindexing sends basis vectors to basis vectors. -/
theorem lpReindex_delta {ι : Type*} (σ : ι ≃ ι) (i : ι) :
    lpReindex σ (delta i) = delta (σ i) := by
  ext k
  change delta i (σ.symm k) = delta (σ i) k
  by_cases h : k = σ i
  · subst h; rw [σ.symm_apply_apply, delta_apply_self, delta_apply_self]
  · rw [delta_apply_ne h, delta_apply_ne]
    exact fun e => h (by rw [← e, σ.apply_symm_apply])

/-- Translation moves the group coordinate from the left. -/
theorem translate_delta (g : Γ) (p : Γ × Fin n) :
    translate g (delta p) = delta (g * p.1, p.2) :=
  lpReindex_delta _ p

/-- A shift moves the group coordinate from the right. -/
theorem shift_delta (h g : Γ) (i j k : Fin n) :
    shift h i j (delta (g, k)) = if k = i then delta (g * h, j) else 0 := by
  simp only [shift, ContinuousLinearMap.comp_apply]
  have hr : restrictProj {p : Γ × Fin n | p.2 = i} (delta (g, k)) =
      if k = i then delta (g, k) else 0 := by
    ext q
    by_cases hq : q ∈ {p : Γ × Fin n | p.2 = i}
    · rw [restrictProj_apply_of_mem _ hq]
      split_ifs with hk
      · rfl
      · rw [delta_apply_ne, lp.coeFn_zero, Pi.zero_apply]
        rintro rfl
        exact hk hq
    · rw [restrictProj_apply_of_notMem _ hq]
      split_ifs with hk
      · rw [delta_apply_ne]
        rintro rfl
        exact hq hk
      · rfl
  rw [hr]
  split_ifs with hk
  · subst hk
    refine (lpReindex_delta _ (g, k)).trans ?_
    simp
  · exact map_zero _

/-- The operator of `A` sends the basis vector at `(g, i)` to the `i`-th row of `A` moved by `g`. -/
theorem regularOperator_delta (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) (g : Γ)
    (k : Fin n) : regularOperator A (delta (g, k)) =
      ∑ j, (A k j).coeff.sum fun h c => c • delta (g * h, j) := by
  simp only [regularOperator, sum_apply, Finsupp.sum,
    smul_apply, shift_delta, smul_ite, smul_zero]
  rw [Finset.sum_eq_single k (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
  simp

/-- The matrix coefficients of the operator are the coefficients of the matrix. -/
theorem regularOperator_apply_delta (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) (g h : Γ)
    (i j : Fin n) : regularOperator A (delta (g, i)) (g * h, j) = (A i j).coeff h := by
  rw [regularOperator_delta, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp only [Finsupp.sum, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single h]
    · rw [delta_apply_self, mul_one]
    · exact fun b _ hb => by rw [delta_apply_ne (by simp [Ne.symm hb]), mul_zero]
    · exact fun hh => by rw [Finsupp.notMem_support_iff.1 hh, zero_mul]
  · intro b _ hb
    simp only [Finsupp.sum, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_eq_zero fun c _ => by rw [delta_apply_ne (by simp [Ne.symm hb]), mul_zero]
  · simp

/-- The operator of a matrix commutes with the translations. -/
theorem regularOperator_translate (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) (g : Γ)
    (v : GroupL2 (Γ × Fin n)) :
    regularOperator A (translate g v) = translate g (regularOperator A v) := by
  let T : GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n) :=
    ((translate (n := n) g).toContinuousLinearEquiv :
      GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n))
  refine DFunLike.congr_fun (ext_delta (x := (regularOperator A).comp T)
    (y := T.comp (regularOperator A)) ?_) v
  rintro ⟨h, i⟩
  simp [T, regularOperator_delta, translate_delta, Finsupp.sum, map_sum, mul_assoc]

/-- The operator of the identity matrix is the identity. -/
theorem regularOperator_one :
    regularOperator (1 : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) = 1 := by
  classical
  refine ext_delta fun ⟨g, i⟩ => ?_
  rw [regularOperator_delta, Finset.sum_eq_single i]
  · simp [MonoidAlgebra.one_def]
  · intro j _ hj; simp [Ne.symm hj]
  · simp

/-- The operator of a product is that of the left factor followed by that of the right one. -/
theorem regularOperator_mul (A B : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) :
    regularOperator (A * B) = regularOperator B * regularOperator A := by
  classical
  refine ext_delta fun ⟨g, i⟩ => ?_
  ext ⟨k, j⟩
  obtain ⟨h, rfl⟩ : ∃ h, k = g * h := ⟨g⁻¹ * k, by simp⟩
  rw [regularOperator_apply_delta, mul_apply_eq_comp, regularOperator_delta,
    Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [Finsupp.sum, map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show g * h = g * a * (a⁻¹ * h) by group, regularOperator_apply_delta]

/-- The adjoint of the operator of `A` is that of the conjugate transpose of `A`. -/
theorem star_regularOperator (A B : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ))
    (hB : ∀ i j h, (B i j).coeff h = starRingEnd ℂ ((A j i).coeff h⁻¹)) :
    star (regularOperator A) = regularOperator B := by
  refine ext_delta fun ⟨g, i⟩ => ?_
  ext ⟨k, j⟩
  obtain ⟨h, rfl⟩ : ∃ h, k = g * h := ⟨g⁻¹ * k, by simp⟩
  rw [regularOperator_apply_delta, hB, ← inner_delta_left (g * h, j),
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_delta_left, ← regularOperator_apply_delta A (g * h) h⁻¹ j i,
    mul_inv_cancel_right]

/-- The traces of the powers of the operator are the moments of the spectral measure that defines
the `L²`-signature. -/
theorem sum_pow_apply_eq_powerTrace {Γ : Type} [Group Γ]
    (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) (m : ℕ) :
    ∑ i, (regularOperator A ^ m) (delta ((1 : Γ), i)) ((1 : Γ), i) =
      GroupRing.powerTrace A m := by
  have h : ∀ m : ℕ, regularOperator (A ^ m) = regularOperator A ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, regularOperator_one]
    | succ m ih => rw [pow_succ, pow_succ', regularOperator_mul, ih]
  rw [GroupRing.powerTrace, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h]
  simpa using regularOperator_apply_delta (A ^ m) (1 : Γ) 1 i i

/-- The dimension is the trace of the projection. -/
theorem vonNeumannDimension_eq_re (V : Submodule ℂ (GroupL2 (Γ × Fin n)))
    [V.HasOrthogonalProjection] :
    vonNeumannDimension V =
      ∑ i, (V.starProjection (delta ((1 : Γ), i)) ((1 : Γ), i)).re := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_delta_left ((1 : Γ), i)]
  have h : ⟪delta ((1 : Γ), i), V.starProjection (delta ((1 : Γ), i))⟫_ℂ =
      ⟪V.starProjection (delta ((1 : Γ), i)), V.starProjection (delta ((1 : Γ), i))⟫_ℂ := by
    rw [V.inner_starProjection_left_eq_right,
      V.starProjection_eq_self_iff.2 (V.starProjection_apply_mem _)]
  rw [h, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The zero subspace has dimension zero. -/
theorem vonNeumannDimension_bot :
    vonNeumannDimension (⊥ : Submodule ℂ (GroupL2 (Γ × Fin n))) = 0 := by
  simp [vonNeumannDimension]

/-- The whole space has dimension `n`. -/
theorem vonNeumannDimension_top :
    vonNeumannDimension (⊤ : Submodule ℂ (GroupL2 (Γ × Fin n))) = n := by
  have h : ∀ i : Fin n, ‖(⊤ : Submodule ℂ (GroupL2 (Γ × Fin n))).starProjection
      (delta ((1 : Γ), i))‖ ^ 2 = 1 := fun i => by
    rw [Submodule.starProjection_eq_self_iff.2 Submodule.mem_top, norm_delta, one_pow]
  rw [vonNeumannDimension, Finset.sum_congr rfl fun i _ => h i]
  simp

/-- A subspace and its orthogonal complement have dimensions adding up to `n`. -/
theorem vonNeumannDimension_add_orthogonal (V : Submodule ℂ (GroupL2 (Γ × Fin n)))
    [V.HasOrthogonalProjection] :
    vonNeumannDimension V + vonNeumannDimension Vᗮ = n := by
  rw [vonNeumannDimension, vonNeumannDimension, ← Finset.sum_add_distrib]
  have h : ∀ i : Fin n, ‖V.starProjection (delta ((1 : Γ), i))‖ ^ 2 +
      ‖Vᗮ.starProjection (delta ((1 : Γ), i))‖ ^ 2 = 1 := fun i => by
    rw [← Submodule.norm_sq_eq_add_norm_sq_starProjection (delta ((1 : Γ), i)) V, norm_delta,
      one_pow]
  rw [Finset.sum_congr rfl fun i _ => h i]
  simp

/-- A larger subspace has a larger dimension. -/
theorem vonNeumannDimension_mono {V W : Submodule ℂ (GroupL2 (Γ × Fin n))}
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (h : V ≤ W) :
    vonNeumannDimension V ≤ vonNeumannDimension W := by
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [show V.starProjection (delta ((1 : Γ), i)) =
    V.starProjection (W.starProjection (delta ((1 : Γ), i))) from
      (DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le h) _).symm]
  exact V.norm_starProjection_apply_le _

/-- On an invariant subspace the dimension is faithful. -/
theorem eq_bot_of_vonNeumannDimension_eq_zero (V : Submodule ℂ (GroupL2 (Γ × Fin n)))
    [V.HasOrthogonalProjection] (hV : ∀ g, ∀ v ∈ V, translate g v ∈ V)
    (h : vonNeumannDimension V = 0) : V = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  ext ⟨g, i⟩
  have h0 : V.starProjection (delta ((1 : Γ), i)) = 0 :=
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h i (Finset.mem_univ i)))
  have h1 : translate g⁻¹ v ((1 : Γ), i) = v (g, i) := by
    change v (((Equiv.mulLeft g⁻¹).prodCongr (Equiv.refl (Fin n))).symm ((1 : Γ), i)) = v (g, i)
    simp
  rw [← h1, ← inner_delta_left ((1 : Γ), i),
    ← V.starProjection_eq_self_iff.2 (hV g⁻¹ v hv), ← V.inner_starProjection_left_eq_right,
    h0,
    inner_zero_left]
  rfl

/-- One summand has dimension one. -/
theorem vonNeumannDimension_summand (i : Fin n) (V : Submodule ℂ (GroupL2 (Γ × Fin n)))
    [V.HasOrthogonalProjection]
    (hV : ∀ v, v ∈ V ↔ ∀ p : Γ × Fin n, p.2 ≠ i → v p = 0) :
    vonNeumannDimension V = 1 := by
  rw [vonNeumannDimension, Finset.sum_eq_single i]
  · rw [V.starProjection_eq_self_iff.2 ((hV _).2 fun p hp => delta_apply_ne (by
      rintro rfl; exact hp rfl)), norm_delta, one_pow]
  · intro j _ hj
    rw [V.starProjection_apply_eq_zero_iff.2 ((Submodule.mem_orthogonal' _ _).2 fun v hv => by
      rw [inner_delta_left]; exact (hV v).1 hv _ hj), norm_zero]
    norm_num
  · simp

/-- The squared norm of a vector is the sum of the squares of its coordinates. -/
theorem ofReal_norm_sq {ι : Type*} (f : GroupL2 ι) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∑' p, ENNReal.ofReal (‖f p‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable]

/-- The trace property: an operator that commutes with the translations and its adjoint have the
same sum of squares over the basis vectors at the identity. -/
theorem sum_norm_sq_star (T : GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n))
    (hT : ∀ g v, T (translate g v) = translate g (T v)) :
    ∑ i, ‖star T (delta ((1 : Γ), i))‖ ^ 2 = ∑ i, ‖T (delta ((1 : Γ), i))‖ ^ 2 := by
  have key : ∀ (g : Γ) (i j : Fin n), ‖star T (delta ((1 : Γ), i)) (g, j)‖ =
      ‖T (delta ((1 : Γ), j)) (g⁻¹, i)‖ := fun g i j => by
    rw [← inner_delta_left (g, j), ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, show (delta (g, j) : GroupL2 (Γ × Fin n)) =
        translate g (delta ((1 : Γ), j)) by rw [translate_delta, mul_one], hT, ← inner_conj_symm,
      inner_delta_left, RCLike.norm_conj]
    change ‖T (delta ((1 : Γ), j))
      (((Equiv.mulLeft g).prodCongr (Equiv.refl (Fin n))).symm ((1 : Γ), i))‖ = _
    simp
  refine (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  simp only [ofReal_norm_sq]
  rw [← tsum_fintype (L := .unconditional _), ← tsum_fintype (L := .unconditional _),
    ← ENNReal.tsum_prod, ← ENNReal.tsum_prod]
  let e : Fin n × (Γ × Fin n) ≃ Fin n × (Γ × Fin n) :=
    { toFun := fun q => (q.2.2, (q.2.1⁻¹, q.1))
      invFun := fun q => (q.2.2, (q.2.1⁻¹, q.1))
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  rw [← e.tsum_eq fun q : Fin n × (Γ × Fin n) =>
    ENNReal.ofReal (‖T (delta ((1 : Γ), q.1)) q.2‖ ^ 2)]
  exact tsum_congr fun ⟨i, g, j⟩ => by simp [e, key]

/-- The dimension of an invariant subspace is unchanged by an equivariant unitary. -/
theorem vonNeumannDimension_map (V : Submodule ℂ (GroupL2 (Γ × Fin n)))
    [V.HasOrthogonalProjection] (hV : ∀ g, ∀ v ∈ V, translate g v ∈ V)
    (u : GroupL2 (Γ × Fin n) ≃ₗᵢ[ℂ] GroupL2 (Γ × Fin n))
    (hu : ∀ g v, u (translate g v) = translate g (u v)) :
    vonNeumannDimension (V.map
      (u.toLinearEquiv : GroupL2 (Γ × Fin n) →ₗ[ℂ] GroupL2 (Γ × Fin n))) =
      vonNeumannDimension V := by
  have hP : ∀ g v, V.starProjection (translate g v) = translate g (V.starProjection v) :=
    fun g v => Submodule.eq_starProjection_of_mem_orthogonal'
      (hV g _ (V.starProjection_apply_mem v)) (z := translate g (v - V.starProjection v))
      ((Submodule.mem_orthogonal _ _).2 fun w hw => by
        rw [← (translate g).apply_symm_apply w, LinearIsometryEquiv.inner_map_map]
        refine (Submodule.mem_orthogonal _ _).1 (V.sub_starProjection_mem_orthogonal v) _ ?_
        convert hV g⁻¹ w hw using 1
        rw [LinearIsometryEquiv.symm_apply_eq]
        ext p
        change w p = (translate g⁻¹ w) (((Equiv.mulLeft g).prodCongr (Equiv.refl _)).symm p)
        change w p = w (((Equiv.mulLeft g⁻¹).prodCongr (Equiv.refl _)).symm
          (((Equiv.mulLeft g).prodCongr (Equiv.refl _)).symm p))
        simp [Prod.map])
      (by rw [map_sub]; simp)
  let U : GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n) := u.toContinuousLinearEquiv
  have hT := sum_norm_sq_star (U.comp V.starProjection) fun g v => by simp [U, hP, hu]
  have hnorm : ∀ v, ‖(U.comp V.starProjection) v‖ = ‖V.starProjection v‖ :=
    fun v => u.norm_map _
  have hstar : ∀ v, star (U.comp V.starProjection) v = V.starProjection (u.symm v) := fun v => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply, LinearIsometryEquiv.adjoint_eq_symm]
    exact DFunLike.congr_fun (isSelfAdjoint_starProjection V).adjoint_eq _
  simp only [hnorm, hstar] at hT
  rw [vonNeumannDimension, vonNeumannDimension, ← hT]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Submodule.starProjection_map_apply]; exact congrArg (· ^ 2) (u.norm_map _)

/-- In the group of order two the constant functions have dimension one half. -/
theorem vonNeumannDimension_constants :
    vonNeumannDimension (Submodule.span ℂ {(delta ((1 : Multiplicative (ZMod 2)), (0 : Fin 1)) +
      delta (Multiplicative.ofAdd 1, 0) :
        GroupL2 (Multiplicative (ZMod 2) × Fin 1))}) = 1 / 2 := by
  have hne : (((1 : Multiplicative (ZMod 2)), (0 : Fin 1)) ≠ (Multiplicative.ofAdd 1, 0)) := by
    decide
  set x : GroupL2 (Multiplicative (ZMod 2) × Fin 1) := delta (1, 0) with hx
  set y : GroupL2 (Multiplicative (ZMod 2) × Fin 1) := delta (Multiplicative.ofAdd 1, 0) with hy
  have hxy : ⟪x, y⟫_ℂ = 0 := by rw [hx, inner_delta_left, hy, delta_apply_ne hne]
  have hn : ‖x + y‖ ^ 2 = 2 := by
    rw [@norm_add_sq ℂ, hxy, hx, hy, norm_delta, norm_delta]; simp; norm_num
  rw [vonNeumannDimension, Fin.sum_univ_one, ← hx, Submodule.starProjection_singleton,
    norm_smul, mul_pow, hn, inner_add_left, ← inner_conj_symm y x, hxy,
    inner_self_eq_norm_sq_to_K, hx, norm_delta]
  simp
  norm_num

end TopologicalFour.LTwo.Sanity

end
