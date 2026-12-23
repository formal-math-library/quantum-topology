import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Basic
import Canon.Other.Proofs.Lemmas.Subfactor.HyperfiniteUniqueness.MatrixApproximation

/-!
# The almost invariant module

In an amenable tunnel, at a positive even level `i`, for a projection `R` of `S (i + 1)` and
finitely many elements `u` of `S i` commuting with `R`, there is an orthogonal system in
`R S (i + 1)`, as a right module over `S n′ ∩ S (i + 1)`, which is almost invariant under left
multiplication by the `u` with coefficients in `S n′ ∩ S i`.

For a minimal projection `p` of `S n′ ∩ S (i + 1)` the elements `y = R y p` of `S (i + 1)` are the
combinations of `η_l = R b_l p` with coefficients in `S n`, for a frame `b`. With a matrix algebra
in `S n` the finitely many vectors `η_l E_ab` satisfy the Bessel inequality and almost Parseval's
identity, and the spectral projection of their frame operator gives the orthonormal system.

## Main results

* `Canon.Subfactor.PopaClassification.exists_orthonormal_of_bessel`
* `Canon.Subfactor.PopaClassification.IsAmenableTunnel.exists_module`
-/

open scoped InnerProductSpace
open Matrix

universe u

noncomputable section

namespace Canon.Subfactor.PopaClassification

open FiniteVonNeumannAlgebra

section Bessel

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- If the frame operator of a family of vectors is diagonal in an orthonormal family that spans
them, squared norms of the images under a linear map sum to the eigenvalue weighted ones. -/
private theorem sum_norm_map_sq {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {f : ι → X} {b : κ → X} {μ : κ → ℝ}
    (hexp : ∀ ω, f ω = ∑ α, ⟪b α, f ω⟫_ℂ • b α)
    (hμ : ∀ α β, ∑ ω, ⟪f ω, b α⟫_ℂ * ⟪b β, f ω⟫_ℂ = if β = α then (μ α : ℂ) else 0)
    (B : X →ₗ[ℂ] Y) : ∑ ω, ‖B (f ω)‖ ^ 2 = ∑ α, μ α * ‖B (b α)‖ ^ 2 := by
  have h : ∀ ω, ((‖B (f ω)‖ ^ 2 : ℝ) : ℂ) =
      ∑ α, ∑ β, ⟪f ω, b α⟫_ℂ * ⟪b β, f ω⟫_ℂ * ⟪B (b α), B (b β)⟫_ℂ := fun ω => by
    rw [Complex.ofReal_pow]
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (B (f ω))).symm.trans ?_
    conv_lhs => rw [hexp ω]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      inner_conj_symm]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_congr rfl fun ω _ => h ω,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hμ, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Complex.ofReal_mul, Complex.ofReal_pow]
  exact congrArg _ (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (B (b α)))

/-- The expansion of a vector along an orthonormal family misses its norm less the coefficients. -/
private theorem norm_sub_sum_sq {κ : Type*} [Fintype κ] {e : κ → X} (he : Orthonormal ℂ e)
    (c : κ → ℂ) (v : X) : ‖v - ∑ α, c α • e α‖ ^ 2 =
      ‖v‖ ^ 2 - ∑ α, ‖⟪e α, v⟫_ℂ‖ ^ 2 + ∑ α, ‖c α - ⟪e α, v⟫_ℂ‖ ^ 2 := by
  have h1 : ‖∑ α, c α • e α‖ ^ 2 = ∑ α, ‖c α‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), he.inner_sum]
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h2 : ∀ z w : ℂ, ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * (starRingEnd ℂ) w).re + ‖w‖ ^ 2 :=
    fun z w => by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
  rw [norm_sub_sq (𝕜 := ℂ), h1, inner_sum]
  simp only [inner_smul_right, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, RCLike.re_to_complex, Complex.re_sum, inner_conj_symm]
  ring

open scoped Classical in
/-- A finite Bessel family that almost satisfies Parseval's identity at its own members is close
to an orthonormal family: sums of squares under linear maps are at most doubled, the defect
`‖v‖² - ∑ |⟪f_ω, v⟫|²`, summed over the members, bounds the difference of the total weights, and
at every vector the defect bounds the distance from the span of the orthonormal family. -/
theorem exists_orthonormal_of_bessel {ι : Type*} [Fintype ι] (f : ι → X)
    (hf : ∀ v, ∑ ω, ‖⟪f ω, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2)
    (Y : Type u) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] :
    ∃ (D : ℕ) (e : Fin D → X), Orthonormal ℂ e ∧
      (∀ B : X →ₗ[ℂ] Y, ∑ α, ‖B (e α)‖ ^ 2 ≤ 2 * ∑ ω, ‖B (f ω)‖ ^ 2) ∧
      (∀ v, ‖v - ∑ α, ⟪e α, v⟫_ℂ • e α‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 - ∑ ω, ‖⟪f ω, v⟫_ℂ‖ ^ 2)) ∧
      |(D : ℝ) - ∑ ω, ‖f ω‖ ^ 2| ≤
        2 * ∑ ω, (‖f ω‖ ^ 2 - ∑ ω', ‖⟪f ω', f ω⟫_ℂ‖ ^ 2) := by
  set E := Submodule.span ℂ (Set.range f) with hE
  have : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  let g : ι → E := fun ω => ⟨f ω, Submodule.subset_span ⟨ω, rfl⟩⟩
  let T : E →ₗ[ℂ] E := ∑ ω, (innerₛₗ ℂ (g ω)).smulRight (g ω)
  have hT : T.IsSymmetric := fun v w => by
    simp only [T, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
      innerₛₗ_apply_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_conj_symm]
    exact Finset.sum_congr rfl fun ω _ => mul_comm _ _
  set b := hT.eigenvectorBasis rfl with hb
  set μ := hT.eigenvalues (n := Module.finrank ℂ E) rfl with hμdef
  let c : Fin (Module.finrank ℂ E) → X := fun α => (b α : X)
  have hc : Orthonormal ℂ c := b.orthonormal.comp_linearIsometry E.subtypeₗᵢ
  have hexp : ∀ ω, f ω = ∑ α, ⟪c α, f ω⟫_ℂ • c α := fun ω => by
    simpa [c, g, Submodule.coe_inner] using congrArg Subtype.val (b.sum_repr' (g ω)).symm
  have hμ : ∀ α β, ∑ ω, ⟪f ω, c α⟫_ℂ * ⟪c β, f ω⟫_ℂ = if β = α then (μ α : ℂ) else 0 :=
    fun α β => by
      have h := congrArg (fun v => ⟪b β, v⟫_ℂ) (hT.apply_eigenvectorBasis rfl α)
      simp only [T, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
        innerₛₗ_apply_apply, inner_sum, inner_smul_right] at h
      rw [orthonormal_iff_ite.1 b.orthonormal, mul_ite, mul_one, mul_zero] at h
      simpa [c, g, Submodule.coe_inner, hμdef] using h
  have key := fun {Z : Type u} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    (B : X →ₗ[ℂ] Z) => sum_norm_map_sq hexp hμ B
  have hμsum : ∀ α, μ α = ∑ ω, ‖⟪f ω, c α⟫_ℂ‖ ^ 2 := fun α => by
    have h : ∀ ω, ⟪f ω, c α⟫_ℂ * ⟪c α, f ω⟫_ℂ = ((‖⟪f ω, c α⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun ω => by
      rw [← inner_conj_symm (c α), RCLike.mul_conj, Complex.ofReal_pow]; rfl
    have h' := hμ α α
    rw [if_pos rfl, Finset.sum_congr rfl fun ω _ => h ω, ← Complex.ofReal_sum] at h'
    exact_mod_cast h'.symm
  have hμ0 : ∀ α, 0 ≤ μ α := fun α => hμsum α ▸ Finset.sum_nonneg fun ω _ => sq_nonneg _
  have hμ1 : ∀ α, μ α ≤ 1 := fun α => by
    simpa [hμsum α, hc.1 α] using hf (c α)
  have hscalar : ∀ v, ∑ ω, ‖⟪f ω, v⟫_ℂ‖ ^ 2 = ∑ α, μ α * ‖⟪c α, v⟫_ℂ‖ ^ 2 := fun v => by
    have := sum_norm_map_sq (Y := ℂ) hexp hμ (innerₛₗ ℂ v)
    simpa only [innerₛₗ_apply_apply, norm_inner_symm v] using this
  have hnorm : ∑ ω, ‖f ω‖ ^ 2 = ∑ α, μ α := by
    simpa [hc.1] using key (LinearMap.id : X →ₗ[ℂ] X)
  have hsq : ∑ ω, ∑ ω', ‖⟪f ω', f ω⟫_ℂ‖ ^ 2 = ∑ α, μ α * μ α := by
    have : ∀ ω', ∑ ω, ‖⟪f ω', f ω⟫_ℂ‖ ^ 2 = ∑ α, μ α * ‖⟪f ω', c α⟫_ℂ‖ ^ 2 := fun ω' => by
      simpa only [innerₛₗ_apply_apply] using sum_norm_map_sq (Y := ℂ) hexp hμ (innerₛₗ ℂ (f ω'))
    rw [Finset.sum_comm, Finset.sum_congr rfl fun ω _ => this ω, Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => by rw [← Finset.mul_sum, ← hμsum]
  have hε : ∑ ω, (‖f ω‖ ^ 2 - ∑ ω', ‖⟪f ω', f ω⟫_ℂ‖ ^ 2) = ∑ α, μ α * (1 - μ α) := by
    rw [Finset.sum_sub_distrib, hnorm, hsq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  set A := Finset.univ.filter fun α => 1 / 2 ≤ μ α with hA
  let e : Fin A.card → X := fun j => c (A.equivFin.symm j)
  have hsum : ∀ φ : Fin (Module.finrank ℂ E) → ℝ,
      ∑ j, φ (A.equivFin.symm j) = ∑ α, if 1 / 2 ≤ μ α then φ α else 0 := fun φ => by
    rw [← Finset.sum_filter, ← hA, ← Finset.sum_coe_sort A]
    exact Equiv.sum_comp A.equivFin.symm fun α => φ α
  have hclose : |(A.card : ℝ) - ∑ α, μ α| ≤ 2 * ∑ α, μ α * (1 - μ α) := by
    rw [show (A.card : ℝ) = ∑ _j : Fin A.card, (1 : ℝ) by simp, hsum fun _ => 1,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    have := hμ0 α
    have := hμ1 α
    split_ifs with h
    · rw [abs_of_nonneg (by linarith)]
      nlinarith
    · rw [zero_sub, abs_neg, abs_of_nonneg (hμ0 α)]
      nlinarith
  have he : Orthonormal ℂ e :=
    hc.comp _ (Subtype.val_injective.comp A.equivFin.symm.injective)
  refine ⟨A.card, e, he, fun B => ?_, fun v => ?_, ?_⟩
  · rw [key, hsum fun α => ‖B (c α)‖ ^ 2, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    have := hμ0 α
    split_ifs with h <;> nlinarith [sq_nonneg ‖B (c α)‖]
  · rw [norm_sub_sum_sq he, hscalar, hsum fun α => ‖⟪c α, v⟫_ℂ‖ ^ 2]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero]
    have hle := hc.sum_inner_products_le v (s := Finset.univ)
    suffices 2 * ∑ α, μ α * ‖⟪c α, v⟫_ℂ‖ ^ 2 ≤
        ∑ α, (if 1 / 2 ≤ μ α then ‖⟪c α, v⟫_ℂ‖ ^ 2 else 0) + ∑ α, ‖⟪c α, v⟫_ℂ‖ ^ 2 by linarith
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have := hμ1 α
    split_ifs with h <;> nlinarith [sq_nonneg ‖⟪c α, v⟫_ℂ‖]
  · rw [hε, hnorm]
    exact hclose

end Bessel

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

section MatrixUnits

variable {N : ℕ} [NeZero N] (φ : Matrix (Fin N) (Fin N) ℂ →⋆ₐ[ℂ] M)

/-- The matrix units, scaled by the root of the size, as vectors of `L²`. -/
private def unitVec (q : Fin N × Fin N) : L2 M :=
  ((√(N : ℝ) : ℝ) : ℂ) • toL2 (φ (single q.1 q.2 1))

private theorem orthonormal_unitVec : Orthonormal ℂ (unitVec φ) := by
  rw [orthonormal_iff_ite]
  rintro ⟨a, b⟩ ⟨c, d⟩
  have hN : ((N : ℝ) : ℂ) ≠ 0 := by simp [NeZero.ne N]
  rw [unitVec, unitVec, inner_smul_left, inner_smul_right, inner_toL2, ← map_star, ← map_mul,
    tr_map_matrix, Matrix.star_eq_conjTranspose, conjTranspose_single, star_one,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
    Fintype.card_fin]
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd
      simp
    · simp [hbd]
  · simp [hac]

omit [NeZero N] in
private theorem sum_single_mul_single :
    ∑ a, ∑ b, single a b (1 : ℂ) * single b a 1 = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  simp only [single_mul_single_same, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.smul_sum, Matrix.sum_single_one, Nat.cast_smul_eq_nsmul]

omit [NeZero N] in
/-- The norms of the translates of an element by all matrix units. -/
private theorem sum_norm_mul_unit (y : M) :
    ∑ q : Fin N × Fin N, ‖toL2 (y * φ (single q.1 q.2 1))‖ ^ 2 = N * ‖toL2 y‖ ^ 2 := by
  have h : ∀ q : Fin N × Fin N, ‖toL2 (y * φ (single q.1 q.2 1))‖ ^ 2 =
      (tr (star y * y * φ (single q.1 q.2 1 * single q.2 q.1 1))).re := fun q => by
    rw [norm_toL2_sq, star_mul, ← map_star φ, Matrix.star_eq_conjTranspose, conjTranspose_single,
      star_one, mul_assoc, tr_mul_comm, map_mul φ]
    simp only [mul_assoc]
  rw [Finset.sum_congr rfl fun q _ => h q, ← Complex.re_sum, ← map_sum, ← Finset.mul_sum,
    ← map_sum, Fintype.sum_prod_type, sum_single_mul_single, map_smul, map_one, mul_smul_comm,
    mul_one, map_smul, smul_eq_mul, norm_toL2_sq]
  simp

/-- The squared distance from the matrix algebra. -/
private theorem sq_norm_sub_le (g : M) (X : Matrix (Fin N) (Fin N) ℂ) :
    ‖toL2 g‖ ^ 2 - ‖toL2 g - toL2 (φ X)‖ ^ 2 ≤ ∑ q, ‖⟪unitVec φ q, toL2 g⟫_ℂ‖ ^ 2 ∧
      ∑ q, ‖⟪unitVec φ q, toL2 g⟫_ℂ‖ ^ 2 ≤ ‖toL2 g‖ ^ 2 := by
  refine ⟨?_, (orthonormal_unitVec φ).sum_inner_products_le (toL2 g)⟩
  have hN : ((√(N : ℝ) : ℝ) : ℂ) ≠ 0 := by simp [NeZero.ne N]
  have hX : toL2 (φ X) =
      ∑ q : Fin N × Fin N, (X q.1 q.2 * (((√(N : ℝ) : ℝ) : ℂ))⁻¹) • unitVec φ q := by
    simp only [unitVec, mul_assoc, inv_mul_cancel₀ hN, mul_one, Fintype.sum_prod_type,
      ← map_smul, ← map_sum, smul_single, smul_eq_mul]
    rw [← matrix_eq_sum_single]
  rw [hX, norm_sub_sum_sq (orthonormal_unitVec φ)]
  have : ∀ w : Fin N × Fin N → ℂ, 0 ≤ ∑ q, ‖w q - ⟪unitVec φ q, toL2 g⟫_ℂ‖ ^ 2 :=
    fun w => Finset.sum_nonneg fun q _ => sq_nonneg _
  linarith [this fun q => X q.1 q.2 * (((√(N : ℝ) : ℝ) : ℂ))⁻¹]

end MatrixUnits

variable [IIOneFactor M]

section Corner

variable {T U : Subfactor M} {p : M} {r : ℕ} {b : Fin r → M}

private theorem condExp_star_mul_mul (hpU : ∀ y ∈ U, y * p = p * y) (hp : IsStarProjection p)
    (c v : M) (hv : v * p = v) :
    U.condExp (star (c * p) * v) = U.condExp (star c * v) := by
  refine U.condExp_eq_of_trace_mul fun y => ?_
  rw [U.trace_mul_condExp, star_mul, hp.isSelfAdjoint.star_eq]
  calc tr ((y : M) * (star c * v)) = tr ((y : M) * (star c * v) * p) := by
        rw [mul_assoc (y : M) _ p, mul_assoc (star c) v p, hv]
    _ = tr (p * ((y : M) * (star c * v))) := tr_mul_comm _ _
    _ = tr ((y : M) * (p * star c * v)) := by
        rw [← mul_assoc p (y : M), ← hpU y y.2]; simp only [mul_assoc]

/-- In the corner of `p` the coefficients along `b_l p` have the norm of the vector. -/
private theorem sum_norm_coeff (hpU : ∀ y ∈ U, y * p = p * y) (hp : IsStarProjection p)
    (hframe : ∀ y ∈ T, y = ∑ k, b k * (U.condExp (star (b k) * y) : M)) {v : M} (hv : v ∈ T)
    (hvp : v * p = v) :
    (∑ l, b l * p * (U.condExp (star (b l * p) * v) : M) = v) ∧
      ∑ l, ‖toL2 (U.condExp (star (b l * p) * v) : M)‖ ^ 2 = ‖toL2 v‖ ^ 2 := by
  have hsum : ∑ l, b l * p * (U.condExp (star (b l * p) * v) : M) = v := by
    simp only [condExp_star_mul_mul hpU hp _ v hvp]
    have : ∑ l, b l * p * (U.condExp (star (b l) * v) : M) =
        (∑ l, b l * (U.condExp (star (b l) * v) : M)) * p := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by
        rw [mul_assoc, mul_assoc, hpU _ (U.condExp _).2]
    rw [this, ← hframe v hv, hvp]
  refine ⟨hsum, ?_⟩
  have h : ∀ l, ‖toL2 (U.condExp (star (b l * p) * v) : M)‖ ^ 2 =
      (tr (star v * (b l * p * (U.condExp (star (b l * p) * v) : M)))).re := fun l => by
    set g := U.condExp (star (b l * p) * v)
    rw [norm_toL2_sq, ← Complex.conj_re (tr (star v * (b l * p * (g : M)))), ← tr_star,
      star_mul, star_star, star_mul, mul_assoc, ← StarMemClass.coe_star, U.trace_mul_condExp]
  rw [Finset.sum_congr rfl fun l _ => h l, ← Complex.re_sum, ← map_sum, ← Finset.mul_sum, hsum,
    norm_toL2_sq]

/-- The defect of the Bessel inequality for the vectors `b_l p E_ab` at a vector of the corner of
`p` is the distance of its coefficients from the matrix algebra. -/
private theorem bessel_le (hpU : ∀ y ∈ U, y * p = p * y) (hp : IsStarProjection p)
    (hframe : ∀ y ∈ T, y = ∑ k, b k * (U.condExp (star (b k) * y) : M)) {N : ℕ} [NeZero N]
    (φ : Matrix (Fin N) (Fin N) ℂ →⋆ₐ[ℂ] M) (hφ : ∀ X, φ X ∈ U) {v : M} (hv : v ∈ T)
    (hvp : v * p = v) :
    ∑ q : Fin r × Fin N × Fin N, ‖⟪((√(N : ℝ) : ℝ) : ℂ) •
        toL2 (b q.1 * p * φ (single q.2.1 q.2.2 1)), toL2 v⟫_ℂ‖ ^ 2 ≤ ‖toL2 v‖ ^ 2 ∧
      ∀ X : Fin r → Matrix (Fin N) (Fin N) ℂ,
        ‖toL2 v‖ ^ 2 - ∑ l, ‖toL2 ((U.condExp (star (b l * p) * v) : M) - φ (X l))‖ ^ 2 ≤
          ∑ q : Fin r × Fin N × Fin N, ‖⟪((√(N : ℝ) : ℝ) : ℂ) •
            toL2 (b q.1 * p * φ (single q.2.1 q.2.2 1)), toL2 v⟫_ℂ‖ ^ 2 := by
  have heq : ∀ (l : Fin r) (q : Fin N × Fin N), ⟪((√(N : ℝ) : ℝ) : ℂ) •
      toL2 (b l * p * φ (single q.1 q.2 1)), toL2 v⟫_ℂ =
      ⟪unitVec φ q, toL2 (U.condExp (star (b l * p) * v) : M)⟫_ℂ := fun l q => by
    rw [unitVec, inner_smul_left, inner_smul_left, inner_toL2, inner_toL2, ← map_star φ,
      U.trace_mul_condExp ⟨_, hφ _⟩, star_mul, ← map_star φ, mul_assoc]
  simp only [Fintype.sum_prod_type (f := fun q : Fin r × Fin N × Fin N => _), heq,
    ← (sum_norm_coeff hpU hp hframe hv hvp).2, map_sub]
  refine ⟨Finset.sum_le_sum fun l _ => (sq_norm_sub_le φ _ 0).2, fun X => ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun l _ => (sq_norm_sub_le φ _ (X l)).1

/-- The weighted sum `∑ b x b⋆` over a frame, for `x` commuting with the smaller factor, is a
scalar. -/
private theorem sum_frame_conj (hb : ∀ k, b k ∈ T)
    (hframe : ∀ y ∈ T, y = ∑ k, b k * (U.condExp (star (b k) * y) : M)) {κ : ℝ} {x : M}
    (hx : x ∈ T) (hxU : ∀ y ∈ U, y * x = x * y)
    (hκ : ∑ k, tr (b k * x * star (b k)) = (κ : ℂ) * tr x) :
    ∑ k, b k * x * star (b k) = ((κ : ℂ) * tr x) • (1 : M) := by
  have hmem : ∑ k, b k * x * star (b k) ∈ T :=
    sum_mem fun k _ => mul_mem (mul_mem (hb k) hx) (star_mem (hb k))
  have hcomm : ∀ y ∈ T,
      y * (∑ k, b k * x * star (b k)) = (∑ k, b k * x * star (b k)) * y := fun y hy => by
    have hyb : ∀ k, y * b k = ∑ m, b m * (U.condExp (star (b m) * (y * b k)) : M) :=
      fun k => hframe _ (mul_mem hy (hb k))
    have hby : ∀ m, star (b m) * y =
        ∑ k, (U.condExp (star (b m) * (y * b k)) : M) * star (b k) := fun m => by
      have := congrArg star (hframe _ (mul_mem (star_mem hy) (hb m)))
      simpa [← StarMemClass.coe_star, ← U.condExp_star, mul_assoc] using this
    calc y * (∑ k, b k * x * star (b k))
        = ∑ k, (y * b k) * (x * star (b k)) := by simp [Finset.mul_sum, mul_assoc]
      _ = ∑ k, ∑ m, b m * x * ((U.condExp (star (b m) * (y * b k)) : M) * star (b k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          conv_lhs => rw [hyb k, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_assoc, ← mul_assoc (U.condExp _ : M), hxU _ (U.condExp _).2]
          simp only [mul_assoc]
      _ = ∑ m, b m * x * (star (b m) * y) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => by rw [hby m, Finset.mul_sum]
      _ = (∑ k, b k * x * star (b k)) * y := by simp [Finset.sum_mul, mul_assoc]
  have hc : (⟨_, hmem⟩ : T) ∈ Set.center T :=
    Semigroup.mem_center_iff.2 fun y => Subtype.ext (hcomm y y.2)
  rw [IIOneFactor.center_eq] at hc
  obtain ⟨c, hc⟩ := hc
  have h1 : c • (1 : M) = ∑ k, b k * x * star (b k) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact congrArg Subtype.val hc
  have := congrArg tr h1
  rw [map_smul, tr_one, smul_eq_mul, mul_one, map_sum, hκ] at this
  rw [← h1, this]

/-- The orthonormal family of one block: for a matrix algebra in `U` that nearly contains the
coefficients `E_U ((b_l p)⋆ R b_m p)`, about `n²` times the weights of `p` and `R` many orthonormal
elements in the corner `R T p`, almost invariant under the operations that come from the matrix
algebra. -/
private theorem exists_block {R : M} (hR : IsStarProjection R) (hRT : R ∈ T)
    (hp : IsStarProjection p) (hpT : p ∈ T)
    (hpU : ∀ y ∈ U, y * p = p * y) (hUT : ∀ y ∈ U, y ∈ T) (hb : ∀ k, b k ∈ T)
    (hframe : ∀ y ∈ T, y = ∑ k, b k * (U.condExp (star (b k) * y) : M)) {κ : ℝ}
    (hκ : ∑ k, tr (b k * p * star (b k)) = (κ : ℂ) * tr p) {N : ℕ} [NeZero N]
    (φ : Matrix (Fin N) (Fin N) ℂ →⋆ₐ[ℂ] M) (hφ : ∀ X, φ X ∈ U) {η : ℝ}
    (hG : ∀ l m, ∃ X,
      ‖toL2 ((U.condExp (star (b l * p) * (R * (b m * p))) : M) - φ X)‖ ^ 2 ≤ η) :
    ∃ (D : ℕ) (e : Fin D → M), (∀ α, e α ∈ T ∧ e α * p = e α ∧ R * e α = e α) ∧
      (∀ α β, tr (star (e α) * e β) = if α = β then 1 else 0) ∧
      |(D : ℝ) - N ^ 2 * (κ * (tr p).re * (tr R).re)| ≤ 2 * (N ^ 2 * (r ^ 2 * η)) ∧
      (∀ B : M →ₗ[ℂ] L2 M, ∑ α, ‖B (e α)‖ ^ 2 ≤
        2 * (N * ∑ l, ∑ q : Fin N × Fin N, ‖B (R * (b l * p) * φ (single q.1 q.2 1))‖ ^ 2)) ∧
      ∀ z ∈ T, z * p = z → R * z = z →
        (∀ l, ∃ X, ‖toL2 ((U.condExp (star (b l * p) * z) : M) - φ X)‖ ^ 2 ≤ η) →
        ∑ q : Fin N × Fin N, ‖toL2 (z * φ (single q.1 q.2 1)) -
          ∑ α, tr (star (e α) * (z * φ (single q.1 q.2 1))) • toL2 (e α)‖ ^ 2 ≤
            2 * (N * (r * η)) := by
  let V₀ : Submodule ℂ M := T.toStarSubalgebra.toSubalgebra.toSubmodule ⊓
    LinearMap.ker (LinearMap.mulRight ℂ p - LinearMap.id) ⊓
    LinearMap.ker (LinearMap.mulLeft ℂ R - LinearMap.id)
  have hmem : ∀ {y}, y ∈ V₀ ↔ y ∈ T ∧ y * p = y ∧ R * y = y := fun {y} => by
    simp only [V₀, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, sub_eq_zero, and_assoc]
    rfl
  let V : Submodule ℂ (L2 M) := V₀.map toL2
  let eqv := Submodule.equivMapOfInjective toL2 toL2_injective V₀
  let bk : V →ₗ[ℂ] M := V₀.subtype ∘ₗ eqv.symm.toLinearMap
  have hbk : ∀ v : V, toL2 (bk v) = v := fun v => by
    exact (Submodule.coe_equivMapOfInjective_apply toL2 toL2_injective V₀ (eqv.symm v)).symm.trans
      (congrArg Subtype.val (eqv.apply_symm_apply v))
  have hbkmem : ∀ v, bk v ∈ T ∧ bk v * p = bk v ∧ R * bk v = bk v :=
    fun v => hmem.1 (eqv.symm v).2
  have hηmem : ∀ l (X : Matrix (Fin N) (Fin N) ℂ), R * (b l * p) * φ X ∈ V₀ := fun l X => by
    refine hmem.2 ⟨mul_mem (mul_mem hRT (mul_mem (hb l) hpT)) (hUT _ (hφ X)), ?_, ?_⟩
    · rw [mul_assoc _ (φ X), hpU _ (hφ X), ← mul_assoc, mul_assoc R, mul_assoc (b l),
        hp.isIdempotentElem.eq]
    · simp only [← mul_assoc, hR.isIdempotentElem.eq]
  let f : Fin r × Fin N × Fin N → V := fun q =>
    ⟨((√(N : ℝ) : ℝ) : ℂ) • toL2 (R * (b q.1 * p) * φ (single q.2.1 q.2.2 1)),
      V.smul_mem _ (Submodule.mem_map_of_mem (hηmem _ _))⟩
  have hin : ∀ (q) (v : V), ⟪f q, v⟫_ℂ = ⟪((√(N : ℝ) : ℝ) : ℂ) •
      toL2 (b q.1 * p * φ (single q.2.1 q.2.2 1)), toL2 (bk v)⟫_ℂ := fun q v => by
    rw [Submodule.coe_inner, ← hbk v]
    simp only [f, inner_smul_left, inner_toL2, star_mul, hR.isSelfAdjoint.star_eq, mul_assoc,
      (hbkmem v).2.2]
  have hf : ∀ v : V, ∑ q, ‖⟪f q, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := fun v => by
    simp only [hin, Submodule.coe_norm, ← hbk v]
    exact (bessel_le hpU hp hframe φ hφ (hbkmem v).1 (hbkmem v).2.1).1
  have hsqrt : ‖((√(N : ℝ) : ℝ) : ℂ)‖ ^ 2 = N := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  have hbkf : ∀ q, bk (f q) =
      ((√(N : ℝ) : ℝ) : ℂ) • (R * (b q.1 * p) * φ (single q.2.1 q.2.2 1)) := fun q =>
    toL2_injective (by rw [hbk, map_smul])
  obtain ⟨D, e, he, hB, hdist, hD⟩ := exists_orthonormal_of_bessel f hf (L2 M)
  -- the defect summed over the translates of an element by the matrix units
  have hdef : ∀ z, ∀ hz : z ∈ T, ∀ hzp : z * p = z,
      (∀ l, ∃ X, ‖toL2 ((U.condExp (star (b l * p) * z) : M) - φ X)‖ ^ 2 ≤ η) →
      ∑ q : Fin N × Fin N, (‖toL2 (z * φ (single q.1 q.2 1))‖ ^ 2 -
        ∑ q' : Fin r × Fin N × Fin N, ‖⟪((√(N : ℝ) : ℝ) : ℂ) •
          toL2 (b q'.1 * p * φ (single q'.2.1 q'.2.2 1)),
            toL2 (z * φ (single q.1 q.2 1))⟫_ℂ‖ ^ 2) ≤ N * (r * η) := fun z hz hzp hX => by
    choose X hX using hX
    have hzq : ∀ Y, z * φ Y * p = z * φ Y := fun Y => by
      rw [mul_assoc, hpU _ (hφ Y), ← mul_assoc, hzp]
    calc _ ≤ ∑ q : Fin N × Fin N, ∑ l,
          ‖toL2 (((U.condExp (star (b l * p) * z) : M) - φ (X l)) * φ (single q.1 q.2 1))‖ ^ 2 :=
        Finset.sum_le_sum fun q _ => by
          have h := (bessel_le hpU hp hframe φ hφ (v := z * φ (single q.1 q.2 1))
            (mul_mem hz (hUT _ (hφ _))) (hzq _)).2
            fun l => X l * single q.1 q.2 1
          have hE : ∀ l, (U.condExp (star (b l * p) * (z * φ (single q.1 q.2 1))) : M) =
              (U.condExp (star (b l * p) * z) : M) * φ (single q.1 q.2 1) := fun l => by
            rw [← mul_assoc]
            exact congrArg Subtype.val (U.condExp_mul_right _ ⟨_, hφ _⟩)
          simp only [hE, map_mul φ, ← sub_mul] at h
          linarith
      _ = ∑ l, N * ‖toL2 ((U.condExp (star (b l * p) * z) : M) - φ (X l))‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => sum_norm_mul_unit φ _
      _ ≤ ∑ _l : Fin r, N * η :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hX l) (by positivity)
      _ = N * (r * η) := by simp; ring
  have hweight : ∑ q, ‖f q‖ ^ 2 = N ^ 2 * (κ * (tr p).re * (tr R).re) := by
    have hl : ∀ l, ‖toL2 (R * (b l * p))‖ ^ 2 = (tr (R * (b l * p * star (b l)))).re := fun l => by
      rw [norm_toL2_sq, tr_mul_comm]
      calc (tr (R * (b l * p) * star (R * (b l * p)))).re
          = (tr (R * (b l * (p * p) * star (b l)) * R)).re := by
            simp only [star_mul, hR.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq, mul_assoc]
        _ = (tr (R * (b l * p * star (b l)))).re := by
            rw [hp.isIdempotentElem.eq, tr_mul_comm, ← mul_assoc, hR.isIdempotentElem.eq]
    simp only [Submodule.coe_norm, f, norm_smul, mul_pow, hsqrt,
      Fintype.sum_prod_type (f := fun q : Fin r × Fin N × Fin N => _), ← Finset.mul_sum,
      sum_norm_mul_unit, hl, ← Complex.re_sum, ← map_sum,
      sum_frame_conj hb hframe hpT hpU hκ, mul_smul_comm, mul_one, map_smul]
    rw [smul_eq_mul, FiniteVonNeumannAlgebra.tr_eq_re_of_isStarProjection hp,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
    ring
  have hterm : ∀ (l : Fin r) (q : Fin N × Fin N),
      ‖f (l, q)‖ ^ 2 - ∑ q', ‖⟪f q', f (l, q)⟫_ℂ‖ ^ 2 =
        N * (‖toL2 (R * (b l * p) * φ (single q.1 q.2 1))‖ ^ 2 -
          ∑ q' : Fin r × Fin N × Fin N, ‖⟪((√(N : ℝ) : ℝ) : ℂ) •
            toL2 (b q'.1 * p * φ (single q'.2.1 q'.2.2 1)),
              toL2 (R * (b l * p) * φ (single q.1 q.2 1))⟫_ℂ‖ ^ 2) := fun l q => by
    simp only [hin, hbkf, map_smul, inner_smul_right, norm_mul, mul_pow, hsqrt, ← Finset.mul_sum]
    rw [Submodule.coe_norm, mul_sub, ← hbk, hbkf, map_smul, norm_smul, mul_pow, hsqrt]
  have hE : ∑ q, (‖f q‖ ^ 2 - ∑ q', ‖⟪f q', f q⟫_ℂ‖ ^ 2) ≤ N ^ 2 * (r ^ 2 * η) := by
    rw [Fintype.sum_prod_type]
    simp only [hterm, ← Finset.mul_sum]
    calc (N : ℝ) * _ ≤ N * ∑ _l : Fin r, (N : ℝ) * (r * η) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hdef (R * (b l * p))
            (mul_mem hRT (mul_mem (hb l) hpT))
            (by rw [mul_assoc, mul_assoc (b l), hp.isIdempotentElem.eq]) fun l' => hG l' l)
            (by positivity)
      _ = _ := by simp; ring
  refine ⟨D, fun α => bk (e α), fun α => hbkmem _, fun α β => ?_, ?_, fun B => ?_,
    fun z hz hzp hRz hX => ?_⟩
  · rw [← inner_toL2, hbk, hbk, ← Submodule.coe_inner, orthonormal_iff_ite.1 he]
  · rw [← hweight]
    exact hD.trans (mul_le_mul_of_nonneg_left hE (by norm_num))
  · refine (hB (B ∘ₗ bk)).trans_eq ?_
    simp only [LinearMap.comp_apply, hbkf, map_smul, norm_smul, mul_pow, hsqrt, ← Finset.mul_sum,
      Fintype.sum_prod_type (f := fun q : Fin r × Fin N × Fin N => _)]
  · have hw : ∀ q : Fin N × Fin N, z * φ (single q.1 q.2 1) ∈ V₀ := fun q => hmem.2
      ⟨mul_mem hz (hUT _ (hφ _)), by rw [mul_assoc, hpU _ (hφ _), ← mul_assoc, hzp],
        by rw [← mul_assoc, hRz]⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hdef z hz hzp hX) (by norm_num))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    have h := hdist ⟨_, Submodule.mem_map_of_mem (hw q)⟩
    simp only [hin, Submodule.coe_norm, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul,
      hbk] at h
    simp only [Submodule.coe_inner] at h
    simp only [← inner_toL2, hbk]
    exact h

end Corner

section Assembly

omit [IIOneFactor M]

/-- The system of the scaled orthonormal families in pairwise inequivalent minimal projections is
orthogonal over the relative commutant. -/
private theorem tr_mul_eq_ite {A : StarSubalgebra ℂ M} {m : ℕ} {p : Fin m → M}
    (hp : ∀ k, IsStarProjection (p k) ∧ ∀ a ∈ A, ∃ c : ℂ, p k * a * p k = c • p k)
    (hpp' : ∀ k k', k ≠ k' → ∀ a ∈ A, p k * a * p k' = 0) {k k' : Fin m} {v w : M}
    (hv : v * p k = v) (hw : w * p k' = w) {c : M} (hc : c ∈ A)
    {P : Prop} [Decidable P] (hPk : P → k = k')
    (hvw : k = k' → tr (star v * w) = if P then ((tr (p k)).re : ℂ) else 0) :
    tr (c * (star v * w)) = if P then tr (c * p k) else 0 := by
  have hcorner : tr (c * (star v * w)) = tr (p k' * c * p k * (star v * w)) := by
    conv_lhs => rw [← hv, ← hw, star_mul, (hp k).1.isSelfAdjoint.star_eq]
    rw [show c * (p k * star v * (w * p k')) = c * p k * (star v * w) * p k' by
      simp only [mul_assoc], tr_mul_comm]
    simp only [mul_assoc]
  rcases eq_or_ne k k' with rfl | hk
  · obtain ⟨d, hd⟩ := (hp k).2 c hc
    have hcp : tr (c * p k) = d * tr (p k) := by
      conv_lhs => rw [← (hp k).1.isIdempotentElem.eq, ← mul_assoc, tr_mul_comm, ← mul_assoc, hd]
      rw [map_smul, smul_eq_mul]
    rw [hcorner, hd, smul_mul_assoc, map_smul, smul_eq_mul, hcp]
    have hpv : p k * (star v * w) = star v * w := by
      conv_rhs => rw [← hv, star_mul, (hp k).1.isSelfAdjoint.star_eq, mul_assoc]
    rw [hpv, hvw rfl, tr_eq_re_of_isStarProjection (hp k).1]
    split_ifs <;> simp
  · rw [hcorner, hpp' k' k hk.symm c hc, zero_mul, map_zero, if_neg fun h => hk (hPk h)]

/-- For finitely many elements and a finite dimensional algebra of coefficients, the nearest
combination: a finite dimensional space of combinations, with coefficients cut by projections. -/
private theorem exists_range (A : StarSubalgebra ℂ M) [FiniteDimensional ℂ A] {J : Type*}
    [Fintype J] [DecidableEq J] (x P : J → M) (hP : ∀ j, P j ∈ A ∧ IsStarProjection (P j))
    {q : M} (hq : q ∈ A ∧ IsStarProjection q) :
    ∃ W : Submodule ℂ (L2 M), ∃ _ : FiniteDimensional ℂ W,
      (∀ j, ∀ b ∈ A, P j * b = b → b * q = b → toL2 (x j * b) ∈ W) ∧
      ∀ y : L2 M, ∃ a : J → M, (∀ j, a j ∈ A ∧ P j * a j = a j ∧ a j * q = a j) ∧
        toL2 (∑ j, x j * a j) = W.starProjection y := by
  let Λ : (J → A) →ₗ[ℂ] L2 M :=
    { toFun := fun c => toL2 (∑ j, x j * (P j * (c j : M) * q))
      map_add' := fun c c' => by
        simp [mul_add, add_mul, Finset.sum_add_distrib, map_add]
      map_smul' := fun s c => by
        simp [← Finset.smul_sum, map_smul] }
  have hΛ : ∀ c : J → A, Λ c = toL2 (∑ j, x j * (P j * (c j : M) * q)) := fun c => rfl
  refine ⟨LinearMap.range Λ, inferInstance, fun j b hb hPb hbq =>
    ⟨Pi.single j ⟨b, hb⟩, ?_⟩, fun y => ?_⟩
  · rw [hΛ, Finset.sum_eq_single j (fun j' _ hj => by simp [Pi.single_eq_of_ne hj])
      (fun h => (h (Finset.mem_univ j)).elim), Pi.single_eq_same, hPb, hbq]
  · obtain ⟨c, hc⟩ := LinearMap.mem_range.1
      ((LinearMap.range Λ).starProjection_apply_mem y)
    refine ⟨fun j => P j * (c j : M) * q, fun j => ⟨?_, ?_, ?_⟩, (hΛ c).symm.trans hc⟩
    · exact mul_mem (mul_mem (hP j).1 (c j).2) hq.1
    · simp only [← mul_assoc, (hP j).2.isIdempotentElem.eq]
    · rw [mul_assoc, hq.2.isIdempotentElem.eq]

/-- Sums `∑ w a` are near a space that contains the products of the orthonormal families with
the `a`, if the `w` are near the spans of these families. -/
private theorem sum_dist_le (W : Submodule ℂ (L2 M)) [W.HasOrthogonalProjection] {ι σ : Type*}
    [Fintype ι] [Fintype σ] {D : ι → ℕ} (e : ∀ s, Fin (D s) → M) (w : ι → σ → M) (a : ι → M)
    {c : ℝ} (hW : ∀ s α, toL2 (e s α * a s) ∈ W)
    (hc : ∀ s, ∑ q, ‖toL2 (w s q) -
      ∑ α, tr (star (e s α) * w s q) • toL2 (e s α)‖ ^ 2 ≤ c) :
    ∑ q, ‖toL2 (∑ s, w s q * a s) - W.starProjection (toL2 (∑ s, w s q * a s))‖ ^ 2 ≤
      c * (Fintype.card ι * ∑ s, ‖a s‖ ^ 2) := by
  let g : ι → σ → M := fun s q => ∑ α, tr (star (e s α) * w s q) • e s α
  have hg : ∀ q, toL2 (∑ s, g s q * a s) ∈ W := fun q => by
    simp only [g, map_sum, Finset.sum_mul, smul_mul_assoc, map_smul]
    exact sum_mem fun s _ => sum_mem fun α _ => W.smul_mem _ (hW s α)
  have h : ∀ q, ‖toL2 (∑ s, w s q * a s) - W.starProjection (toL2 (∑ s, w s q * a s))‖ ^ 2 ≤
      (∑ s, ‖a s‖ ^ 2) * ∑ s, ‖toL2 (w s q - g s q)‖ ^ 2 := fun q => by
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
    refine ((W.starProjection_minimal _).trans_le (ciInf_le ?_ ⟨_, hg q⟩)).trans ?_
    · exact ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩
    · rw [← map_sub, ← Finset.sum_sub_distrib, map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [← sub_mul, mul_comm]
      exact norm_toL2_mul_le' _ _
  refine (Finset.sum_le_sum fun q _ => h q).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => ?_)
    (Finset.sum_nonneg fun s _ => sq_nonneg _)).trans_eq (b := (∑ s, ‖a s‖ ^ 2) * ∑ _s : ι, c)
    (by simp; ring)
  simpa only [g, map_sub, map_sum, map_smul] using hc s

/-- The difference of `u v` and its nearest element of a subspace of `L²`, as a linear map. -/
private def distMap (W : Submodule ℂ (L2 M)) [W.HasOrthogonalProjection] (u : M) :
    M →ₗ[ℂ] L2 M :=
  (LinearMap.id - W.starProjection.toLinearMap) ∘ₗ toL2 ∘ₗ LinearMap.mulLeft ℂ u

private theorem distMap_apply (W : Submodule ℂ (L2 M)) [W.HasOrthogonalProjection] (u v : M) :
    distMap W u v = toL2 (u * v) - W.starProjection (toL2 (u * v)) := by
  simp [distMap]

/-- One block: the operations that come from the matrix algebra move its orthonormal family
near the space of combinations. -/
private theorem sum_block_le (W : Submodule ℂ (L2 M)) [W.HasOrthogonalProjection] {r N : ℕ}
    (φ : Matrix (Fin N) (Fin N) ℂ →⋆ₐ[ℂ] M) (u : M) {D₀ : ℕ} (e₀ : Fin D₀ → M) (y : Fin r → M)
    (hB : ∀ B : M →ₗ[ℂ] L2 M, ∑ α, ‖B (e₀ α)‖ ^ 2 ≤
      2 * (N * ∑ l, ∑ q : Fin N × Fin N, ‖B (y l * φ (single q.1 q.2 1))‖ ^ 2))
    {r' : Fin r → ℕ} {D : ∀ l, Fin (r' l) → ℕ} (e : ∀ l s, Fin (D l s) → M)
    (z a : ∀ l, Fin (r' l) → M) (heq : ∀ l, u * y l = ∑ s, z l s * a l s)
    (hcomm : ∀ l s Y, φ Y * a l s = a l s * φ Y)
    (hW : ∀ l s α, toL2 (e l s α * a l s) ∈ W) {c : ℝ}
    (hz : ∀ l s, ∑ q : Fin N × Fin N, ‖toL2 (z l s * φ (single q.1 q.2 1)) -
      ∑ α, tr (star (e l s α) * (z l s * φ (single q.1 q.2 1))) • toL2 (e l s α)‖ ^ 2 ≤ c) :
    ∑ α, ‖toL2 (u * e₀ α) - W.starProjection (toL2 (u * e₀ α))‖ ^ 2 ≤
      2 * (N * (c * ∑ l, (r' l : ℝ) * ∑ s, ‖a l s‖ ^ 2)) := by
  have h0 := hB (distMap W u)
  simp only [distMap_apply] at h0
  refine h0.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) zero_le_two)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have heq' : ∀ Y, u * (y l * φ Y) = ∑ s, z l s * φ Y * a l s := fun Y => by
    rw [← mul_assoc, heq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [mul_assoc, ← hcomm, ← mul_assoc]
  simp only [heq']
  have h := sum_dist_le W (e l) (fun s (q : Fin N × Fin N) => z l s * φ (single q.1 q.2 1)) (a l)
    (hW l) (hz l)
  rwa [Fintype.card_fin] at h

/-- The nearest combinations with coefficients in a finite dimensional algebra, block by block:
kept on a set of blocks, zero on the others. -/
private theorem exists_coefficients (A : StarSubalgebra ℂ M) [FiniteDimensional ℂ A] {m : ℕ}
    {p : Fin m → M} (hp : ∀ k, p k ∈ A ∧ IsStarProjection (p k)) {D : Fin m → ℕ}
    (x : (Σ k, Fin (D k)) → M) (K : Finset (Fin m)) (u : M) (β : Fin m → ℝ)
    (hK : ∀ k ∈ K, ∀ (W : Submodule ℂ (L2 M)) [FiniteDimensional ℂ W],
      (∀ j, ∀ b ∈ A, p j.1 * b = b → b * p k = b → toL2 (x j * b) ∈ W) →
        ∑ α, ‖toL2 (u * x ⟨k, α⟩) - W.starProjection (toL2 (u * x ⟨k, α⟩))‖ ^ 2 ≤ β k)
    (hKc : ∀ k ∉ K, ∑ α, ‖toL2 (u * x ⟨k, α⟩)‖ ^ 2 ≤ β k) :
    ∃ a : (Σ k, Fin (D k)) → (Σ k, Fin (D k)) → M,
      (∀ j' j, a j' j ∈ A ∧ p j'.1 * a j' j = a j' j ∧ a j' j * p j.1 = a j' j) ∧
      ∑ j, ‖toL2 (u * x j - ∑ j', x j' * a j' j)‖ ^ 2 ≤ ∑ k, β k := by
  classical
  choose W hWfin hWmem hWa using fun k => exists_range A x (fun j => p j.1) (fun j => hp _)
    (q := p k) (hp k)
  choose c hcA hc using fun j => hWa j.1 (toL2 (u * x j))
  refine ⟨fun j' j => if j.1 ∈ K then c j j' else 0, fun j' j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hcA j j'
    · exact ⟨zero_mem _, mul_zero _, zero_mul _⟩
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : k ∈ K
  · simp only [if_pos hk, map_sub, hc]
    exact hK k hk (W k) (hWmem k)
  · simpa only [if_neg hk, mul_zero, Finset.sum_const_zero, sub_zero] using hKc k hk

end Assembly

/-- The weight of the blocks. -/
private theorem le_sum_mul {m : ℕ} {t D : Fin m → ℝ} {ν κ τ ρ : ℝ} (hν : 0 ≤ ν) (hρ : 0 ≤ ρ)
    (ht : ∀ k, 0 ≤ t k ∧ t k ≤ 1) (hD : ∀ k, |D k - ν * (κ * t k * τ)| ≤ 2 * (ν * ρ))
    (hρT : 2 * (m * ρ) ≤ τ * (κ * ∑ k, t k ^ 2) / 2) :
    ν * (τ * (κ * ∑ k, t k ^ 2) / 2) ≤ ∑ k, t k * D k := by
  have h : ∀ k, ν * τ * κ * t k ^ 2 - 2 * (ν * ρ) ≤ t k * D k := fun k => by
    have := mul_le_mul_of_nonneg_left (abs_le.1 (hD k)).1 (ht k).1
    have := mul_le_of_le_one_left (mul_nonneg zero_le_two (mul_nonneg hν hρ)) (ht k).2
    nlinarith
  have h' := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h k
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h'
  have := mul_le_mul_of_nonneg_left hρT hν
  linarith

/-- The bound for a block outside the covered set: its weight is at most that of its projection. -/
private theorem mul_le_of_abs_sub_le {t D ν κ τ ρ : ℝ} (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hτ : τ ≤ 1) (hD : |D - ν * (κ * t * τ)| ≤ 2 * (ν * ρ)) :
    t * D ≤ ν * (κ * t ^ 2 + 2 * ρ) := by
  have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hD).2 ht
  have h2 := mul_le_of_le_one_left (mul_nonneg zero_le_two (mul_nonneg hν hρ)) ht1
  have h3 := mul_le_of_le_one_right (mul_nonneg hν (mul_nonneg hκ (sq_nonneg t))) hτ
  linarith

/-- The total error of the blocks, inside and outside the covered set. -/
private theorem error_le {m : ℕ} (K : Finset (Fin m)) {t γ : Fin m → ℝ} {κ U θ ρ E : ℝ}
    (hκ : 0 ≤ κ) (hU : 0 ≤ U) (hθ : 0 ≤ θ) (hρ : 0 ≤ ρ)
    (hmass : ∑ k ∈ Kᶜ, t k ^ 2 ≤ θ * ∑ k ∈ K, t k ^ 2) (hγ : ∑ k ∈ K, γ k ≤ E) :
    ∑ k, (if k ∈ K then γ k else U * (κ * t k ^ 2 + 2 * ρ)) ≤
      E + (U * θ * (κ * ∑ k, t k ^ 2) + U * (2 * (m * ρ))) := by
  rw [← Finset.sum_add_sum_compl K, Finset.sum_congr rfl fun k hk => if_pos hk,
    Finset.sum_congr rfl fun k (hk : k ∈ Kᶜ) => if_neg (Finset.mem_compl.1 hk)]
  refine add_le_add hγ ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hU)
  · calc U * (κ * ∑ k ∈ Kᶜ, t k ^ 2) ≤ U * (κ * (θ * ∑ k, t k ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmass.trans
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _) hθ)) hκ) hU
      _ = _ := by ring
  · rw [mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_le_univ Kᶜ).trans_eq
      (Fintype.card_fin m))) (mul_nonneg zero_le_two hρ)

/-- The accuracy of the matrix algebra suffices for the mass and for the error. -/
private theorem budget {δ τ κT U c₁ c₂ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hκT : 0 < κT) (hU : 1 ≤ U)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ∃ η > 0, 2 * (η * c₁) ≤ τ * κT / 2 ∧
      η * c₂ + (U * (min δ 1 * τ / (8 * U)) * κT + U * (2 * (η * c₁))) ≤ δ * (τ * κT / 2) := by
  let ε := min δ 1 * τ
  have hε : 0 < ε := mul_pos (lt_min hδ one_pos) hτ
  let η := ε * κT / (16 * (1 + 2 * c₁ * U + c₂))
  have hden : 0 < 1 + 2 * c₁ * U + c₂ := by
    linarith [mul_nonneg (mul_nonneg zero_le_two hc₁) (zero_le_one.trans hU)]
  have hη : 0 < η := div_pos (mul_pos hε hκT) (mul_pos (by norm_num) hden)
  have hηC : η * (1 + 2 * c₁ * U + c₂) = ε * κT / 16 := by
    simp only [η]
    field_simp
  have h1 := mul_le_mul_of_nonneg_left hU (mul_nonneg zero_le_two (mul_nonneg hη.le hc₁))
  have h2 : ε * κT ≤ δ * τ * κT :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ.le) hκT.le
  have h3 : ε * κT ≤ τ * κT :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hτ.le (min_le_right _ _)) hκT.le
  have h4 := mul_pos hε hκT
  have h5 := mul_nonneg hη.le hc₂
  have h6 : U * (ε / (8 * U)) * κT = ε * κT / 8 := by field_simp
  refine ⟨η, hη, by linarith, ?_⟩
  linarith

open scoped Classical in
/-- In an amenable tunnel, at a positive even level `i`, finitely many elements of `S i` that
commute with a projection `R` of `S (i + 1)` almost leave invariant a finite orthogonal system in
`R S (i + 1)` of the right module `S (i + 1)` over `S n′ ∩ S (i + 1)`, with coefficients in
`S n′ ∩ S i`. -/
theorem IsAmenableTunnel.exists_module {S : ℕ → Subfactor M} {e : ℕ → M} {lam : ℝ}
    (h : IsAmenableTunnel S e lam) {i : ℕ} (hi : Even i) (hi2 : 2 ≤ i) (F : Finset M)
    (hF : ∀ u ∈ F, u ∈ S i) (R : M) (hR : R ∈ S (i + 1)) (hRp : IsStarProjection R) (hR0 : R ≠ 0)
    (hFR : ∀ u ∈ F, R * u = u * R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n D : ℕ) (p x : Fin D → M), i + 1 ≤ n ∧ D ≠ 0 ∧
      (∀ j, p j ∈ relComm S (i + 1) n ∧ IsStarProjection (p j) ∧ p j ≠ 0 ∧
        x j ∈ S (i + 1) ∧ x j * p j = x j ∧ R * x j = x j) ∧
      (∀ j j', ∀ b ∈ relComm S (i + 1) n, tr (b * (star (x j) * x j')) =
        if j = j' then tr (b * p j) else 0) ∧
      ∀ u ∈ F, ∃ a : Fin D → Fin D → M,
        (∀ j' j, a j' j ∈ relComm S i n ∧ p j' * a j' j = a j' j ∧ a j' j * p j = a j' j) ∧
        ∑ j, twoNorm (u * x j - ∑ j', x j' * a j' j) ^ 2 ≤ δ * ∑ j, (tr (p j)).re := by
  have htr : ∀ {q : M}, IsStarProjection q → q ≠ 0 → 0 < (tr q).re ∧ (tr q).re ≤ 1 := by
    intro q hq hq0
    have h1 := (Complex.lt_def.1 (tr_star_mul_self_pos q hq0)).1
    have h2 := tr_star_mul_self_re_le q
    rw [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq] at h1 h2
    exact ⟨h1, h2.trans (pow_le_one₀ (norm_nonneg _) (hq.norm_le q))⟩
  have hτ := htr hRp hR0
  let τ := (tr R).re
  let ε := min δ 1 * τ
  have hε : 0 < ε := mul_pos (lt_min hδ one_pos) hτ.1
  let U₀ := 1 + ∑ u ∈ F, ‖u‖ ^ 2
  have hU₀ : 1 ≤ U₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun u _ => sq_nonneg _)
  obtain ⟨n, m, p, K, hn, hKne, hp, hpp', hmass, hcov⟩ :=
    h.cover i hi hi2 (ε / (8 * U₀)) (div_pos hε (by linarith))
  obtain ⟨r, b, hb, hframe, κ, hκ0, hκ⟩ := h.frame (i + 1) n hn
  have hanti : Antitone fun j => (S j : Set M) := antitone_nat_of_succ_le h.antitone
  have hin : i ≤ n := (Nat.le_succ i).trans hn
  have hS1 : ∀ {y}, y ∈ S (i + 1) → y ∈ S i := fun hy => hanti (Nat.le_succ i) hy
  have hSn : ∀ {y}, y ∈ S n → y ∈ S (i + 1) := fun hy => hanti hn hy
  have hpmem : ∀ k, p k ∈ S (i + 1) ∧ ∀ y ∈ S n, y * p k = p k * y :=
    fun k => mem_relComm_iff.1 (hp k).1
  have hpA : ∀ k, p k ∈ relComm S i n :=
    fun k => mem_relComm_iff.2 ⟨hS1 (hpmem k).1, (hpmem k).2⟩
  choose r' l z a hza heq using fun (k : K) (u : F) (l' : Fin r) =>
    hcov k.1 k.2 (u.1 * b l') (mul_mem (hF _ u.2) (hS1 (hb l')))
  let t := fun k => (tr (p k)).re
  have ht : ∀ k, 0 < t k ∧ t k ≤ 1 := fun k => htr (hp k).2.1 (hp k).2.2.1
  have hT : 0 < ∑ k, t k ^ 2 :=
    let ⟨k, _⟩ := hKne
    Finset.sum_pos (fun k _ => pow_pos (ht k).1 2) ⟨k, Finset.mem_univ _⟩
  let C := fun (k : Fin m) => ∑ u : F, if hk : k ∈ K then
    ∑ l', (r' ⟨k, hk⟩ u l' : ℝ) * ∑ s, ‖a ⟨k, hk⟩ u l' s‖ ^ 2 else 0
  have hC : ∀ k, 0 ≤ C k := fun k => Finset.sum_nonneg fun u _ => by
    split_ifs
    · exact Finset.sum_nonneg fun l' _ =>
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun s _ => sq_nonneg _)
    · exact le_rfl
  obtain ⟨η, hη0, hbudget, hbudget'⟩ := budget (κT := κ * ∑ k, t k ^ 2) (U := U₀)
    (c₁ := m * r ^ 2) (c₂ := 4 * r * ∑ k ∈ K, C k) hδ hτ.1 (mul_pos hκ0 hT) hU₀ (by positivity)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hC k))
  -- a matrix algebra in `S n` near the coefficients
  let G : Finset M :=
    (Finset.univ.image fun q : Fin m × Fin r × Fin r =>
      ((S n).condExp (star (b q.2.1 * p q.1) * (R * (b q.2.2 * p q.1))) : M)) ∪
    Finset.univ.image fun q : Σ o : K × F × Fin r, Fin (r' o.1 o.2.1 o.2.2) × Fin r =>
      ((S n).condExp (star (b q.2.2 * p (l q.1.1 q.1.2.1 q.1.2.2 q.2.1)) *
        (R * z q.1.1 q.1.2.1 q.1.2.2 q.2.1)) : M)
  obtain ⟨K₀, hK₀⟩ := h.approx n G
    (fun x hx => by
      simp only [G, Finset.mem_union, Finset.mem_image] at hx
      rcases hx with ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩ <;> exact ((S n).condExp _).2)
    √η (Real.sqrt_pos.2 hη0)
  obtain ⟨φ, hφ, happ⟩ := hK₀ (K₀ + 1) (Nat.le_succ _) K₀.succ_ne_zero
  have happ' : ∀ x ∈ G, ∃ X, ‖toL2 (x - φ X)‖ ^ 2 ≤ η := fun x hx =>
    let ⟨X, hX⟩ := happ x hx
    ⟨X, by
      rw [norm_toL2, ← Real.sq_sqrt hη0.le]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hX.le 2⟩
  choose D ek hek horth hD hB hzk using fun k => exists_block (T := S (i + 1)) (U := S n) hRp hR
    (p := p k) (hp k).2.1 (hpmem k).1 (hpmem k).2 (fun _ => hSn) hb hframe (hκ _ (hp k).1) φ hφ
    (η := η) fun l' m' => happ' _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨(k, l', m'), Finset.mem_univ _, rfl⟩))
  let ν : ℝ := ((K₀ + 1 : ℕ) : ℝ) ^ 2
  have hν : 0 < ν := by positivity
  let x : (Σ k, Fin (D k)) → M := fun j => ((√(t j.1) : ℝ) : ℂ) • ek j.1 j.2
  have hnorm : ∀ (k : Fin m) (c : ℝ) (B : M →ₗ[ℂ] L2 M),
      (∑ α, ‖B (ek k α)‖ ^ 2 ≤ c) → ∑ α, ‖B (x ⟨k, α⟩)‖ ^ 2 ≤ c := fun k c B hc => by
    refine le_trans (Finset.sum_le_sum fun α _ => ?_) hc
    rw [map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (ht k).1.le]
    exact mul_le_of_le_one_left (sq_nonneg _) (ht k).2
  have hMass : ν * (τ * (κ * ∑ k, t k ^ 2) / 2) ≤ ∑ j : Σ k, Fin (D k), t j.1 := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (le_sum_mul (t := t) (D := fun k => (D k : ℝ)) (ρ := r ^ 2 * η) hν.le (by positivity)
      (fun k => ⟨(ht k).1.le, (ht k).2⟩) hD ?_).trans_eq
      (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    refine le_of_eq_of_le ?_ hbudget
    ring
  have hKin : ∀ (u : F), ∀ k ∈ K, ∀ (W : Submodule ℂ (L2 M)) [FiniteDimensional ℂ W],
      (∀ j, ∀ b ∈ relComm S i n, p j.1 * b = b → b * p k = b → toL2 (x j * b) ∈ W) →
        ∑ α, ‖toL2 (u.1 * x ⟨k, α⟩) - W.starProjection (toL2 (u.1 * x ⟨k, α⟩))‖ ^ 2 ≤
          ν * (η * (4 * r * C k)) := by
    intro u k hk W _ hW
    let k' : K := ⟨k, hk⟩
    have hn' := fun c => hnorm k c (distMap W u.1)
    simp only [distMap_apply] at hn'
    refine hn' _ ((sum_block_le W φ u.1 (ek k) (fun l' => R * (b l' * p k)) (hB k)
      (fun l' s => ek (l k' u l' s)) (fun l' s => R * z k' u l' s) (a k' u) (fun l' => ?_)
      (fun l' s Y => (mem_relComm_iff.1 (hza k' u l' s).2.2.1).2 _ (hφ Y))
      (fun l' s α => ?_) (c := 2 * (((K₀ + 1 : ℕ) : ℝ) * (r * η))) fun l' s => ?_).trans ?_)
    · rw [← mul_assoc, ← hFR _ u.2, mul_assoc, ← mul_assoc u.1, heq k', Finset.mul_sum]
      simp only [mul_assoc]
    · obtain ⟨-, -, haA, hla, hap⟩ := hza k' u l' s
      have hmul : x ⟨_, α⟩ * a k' u l' s = ((√(t (l k' u l' s)) : ℝ) : ℂ) •
          (ek (l k' u l' s) α * a k' u l' s) := smul_mul_assoc _ _ _
      have := hW ⟨_, α⟩ _ haA hla hap
      rwa [hmul, map_smul, W.smul_mem_iff (Complex.ofReal_ne_zero.2
        (Real.sqrt_ne_zero'.2 (ht _).1))] at this
    · refine hzk (l k' u l' s) (R * z k' u l' s) (mul_mem hR (hza k' u l' s).1)
        (by rw [mul_assoc, (hza k' u l' s).2.1])
        (by rw [← mul_assoc, hRp.isIdempotentElem.eq]) fun l'' => happ' _ ?_
      exact Finset.mem_union_right _
        (Finset.mem_image.2 ⟨⟨(k', u, l'), s, l''⟩, Finset.mem_univ _, rfl⟩)
    · have h1 : ∑ l', (r' k' u l' : ℝ) * ∑ s, ‖a k' u l' s‖ ^ 2 ≤ C k := by
        refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun v _ => ?_) (Finset.mem_univ u))
        · rw [dif_pos hk]
        · rw [dif_pos hk]
          exact Finset.sum_nonneg fun l' _ =>
            mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun s _ => sq_nonneg _)
      calc _ = ν * (η * (4 * r * ∑ l', (r' k' u l' : ℝ) * ∑ s, ‖a k' u l' s‖ ^ 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1 (by positivity)) hη0.le) hν.le
  have hKout : ∀ (u : F), ∀ k ∉ K, ∑ α, ‖toL2 (u.1 * x ⟨k, α⟩)‖ ^ 2 ≤
      ν * (U₀ * (κ * t k ^ 2 + 2 * (r ^ 2 * η))) := by
    intro u k _
    have hu' : ‖u.1‖ ^ 2 ≤ U₀ := le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (fun v _ => sq_nonneg ‖v‖) u.2)
    calc _ ≤ ∑ _α : Fin (D k), U₀ * t k :=
          Finset.sum_le_sum fun α _ => by
            refine (pow_le_pow_left₀ (norm_nonneg _) (norm_toL2_mul_le _ _) 2).trans ?_
            rw [mul_pow, map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
              sq_abs, Real.sq_sqrt (ht k).1.le, norm_toL2_sq, horth, if_pos rfl, Complex.one_re,
              mul_one]
            exact mul_le_mul_of_nonneg_right hu' (ht k).1.le
      _ = U₀ * (t k * D k) := by simp; ring
      _ ≤ U₀ * (ν * (κ * t k ^ 2 + 2 * (r ^ 2 * η))) := mul_le_mul_of_nonneg_left
          (mul_le_of_abs_sub_le hν.le hκ0.le (by positivity) (ht k).1.le (ht k).2 hτ.2 (hD k))
          (zero_le_one.trans hU₀)
      _ = _ := mul_left_comm _ _ _
  have hu : ∀ u : F, ∃ a' : (Σ k, Fin (D k)) → (Σ k, Fin (D k)) → M,
      (∀ j' j, a' j' j ∈ relComm S i n ∧ p j'.1 * a' j' j = a' j' j ∧
        a' j' j * p j.1 = a' j' j) ∧
      ∑ j, ‖toL2 (u.1 * x j - ∑ j', x j' * a' j' j)‖ ^ 2 ≤
        δ * ∑ j : Σ k, Fin (D k), t j.1 := by
    intro u
    have := h.finiteDimensional i n hin
    obtain ⟨a', ha', hle⟩ := exists_coefficients (relComm S i n) (p := p)
      (fun k => ⟨hpA k, (hp k).2.1⟩) x K u.1
      (fun k => ν * if k ∈ K then η * (4 * r * C k) else U₀ * (κ * t k ^ 2 + 2 * (r ^ 2 * η)))
      (fun k hk W _ hW => by simpa only [if_pos hk] using hKin u k hk W hW)
      (fun k hk => by simpa only [if_neg hk] using hKout u k hk)
    refine ⟨a', ha', hle.trans ?_⟩
    rw [← Finset.mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hMass hδ.le)
    rw [mul_left_comm δ]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hbudget') hν.le
    refine (error_le K (γ := fun k => η * (4 * r * C k)) (ρ := r ^ 2 * η) hκ0.le
      (zero_le_one.trans hU₀) (div_pos hε (by linarith)).le (by positivity) hmass
      le_rfl).trans_eq ?_
    simp only [← Finset.mul_sum]
    ring
  choose A hA hAle using hu
  let eqv := (Fintype.equivFin (Σ k, Fin (D k))).symm
  refine ⟨n, _, fun j => p (eqv j).1, fun j => x (eqv j), hn, fun h0 => ?_,
    fun j => ⟨(hp _).1, (hp _).2.1, (hp _).2.2.1, SMulMemClass.smul_mem _ (hek _ _).1, ?_, ?_⟩,
    fun j j' c hc => ?_, fun u hu => ?_⟩
  · have := Fintype.card_eq_zero_iff.1 h0
    exact (mul_pos hν (div_pos (mul_pos hτ.1 (mul_pos hκ0 hT)) two_pos)).not_ge
      (hMass.trans_eq (Fintype.sum_empty _))
  · simp only [x, smul_mul_assoc, (hek _ _).2.1]
  · simp only [x, mul_smul_comm, (hek _ _).2.2]
  · obtain ⟨⟨k, α⟩, rfl⟩ := eqv.symm.surjective j
    obtain ⟨⟨k', β⟩, rfl⟩ := eqv.symm.surjective j'
    simp only [eqv.apply_symm_apply, eqv.symm.injective.eq_iff]
    refine tr_mul_eq_ite (fun k => ⟨(hp k).2.1, (hp k).2.2.2⟩) hpp'
      (k' := k') (by simp only [x, smul_mul_assoc, (hek _ _).2.1])
      (by simp only [x, smul_mul_assoc, (hek _ _).2.1]) hc (fun h => congrArg Sigma.fst h) ?_
    rintro rfl
    simp only [x, star_smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, horth,
      Sigma.mk.injEq, heq_eq_eq, true_and]
    split_ifs
    · rw [mul_one, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (ht k).1.le]
    · simp
  · refine ⟨fun j' j => A ⟨u, hu⟩ (eqv j') (eqv j), fun j' j => hA _ _ _, ?_⟩
    rw [eqv.sum_comp fun j => (tr (p j.1)).re]
    refine le_of_eq_of_le ((Finset.sum_congr rfl fun j _ => ?_).trans (eqv.sum_comp fun j =>
      ‖toL2 (u * x j - ∑ j', x j' * A ⟨u, hu⟩ j' j)‖ ^ 2)) (hAle ⟨u, hu⟩)
    rw [← norm_toL2, eqv.sum_comp fun j' => x j' * A ⟨u, hu⟩ j' (eqv j)]

end Canon.Subfactor.PopaClassification
