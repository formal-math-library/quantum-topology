import Canon.Geometry.Manifold.DifferentialOperator.Symbol
import Canon.Lemmas.Manifold.DifferentialOperator.Trivial
import Canon.Published3.Analysis.DiracType
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic

/-!
# Tests for operators of Dirac type

* The symbol is the commutator of the operator with functions, and the principal symbol that the
  library defines for operators between vector bundles.
* The metric of an operator of Dirac type measures its symbols, is positive definite, and is the
  Gram matrix of the vectors `γ i x v` for every unit vector `v`.
* An operator of Dirac type splits along the level sets of a function without critical points, in
  exactly one way.
* The Cauchy–Riemann operator is of Dirac type for the standard metric of the plane; the operator
  `∂_0 + ∂_1` is not of Dirac type.
-/

namespace Published3.DiracType.DiracTypeSanity

noncomputable section

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-! ### The symbol -/

/-- The symbol is the commutator of the operator with functions: for `D = ∑ i, γ i ∂_i + B`,
a real function `f` and a `V`-valued function `u`, one has `D (f u) = f D u + σ(df) u`. -/
theorem operator_mul (γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W)
    (B : EuclideanSpace ℝ (Fin n) → V →L[ℝ] W) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → V) (x : EuclideanSpace ℝ (Fin n))
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) :
    ∑ i, γ i x (fderiv ℝ (fun y => f y • u y) x (EuclideanSpace.single i 1)) +
        B x (f x • u x) =
      f x • (∑ i, γ i x (fderiv ℝ u x (EuclideanSpace.single i 1)) + B x (u x)) +
        principalSymbol γ x (differential f x) (u x) := by
  have h : fderiv ℝ (fun y => f y • u y) x = f x • fderiv ℝ u x + (fderiv ℝ f x).smulRight (u x) :=
    fderiv_fun_smul hf hu
  simp only [h, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, Finset.sum_add_distrib,
    principalSymbol, differential, sum_apply, smul_add, Finset.smul_sum]
  abel

open scoped Manifold ContDiff in
/-- Property. For an operator `∑ i, γ i ∂_i + B` on smooth functions, seen as sections of trivial
bundles over `ℝⁿ`, the symbol is the principal symbol of degree one of the library. -/
theorem isPrincipalSymbol_principalSymbol (γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W)
    (B : EuclideanSpace ℝ (Fin n) → V →L[ℝ] W)
    (D : Manifold.contMDiffSections 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ℝ V
        (Bundle.Trivial (EuclideanSpace ℝ (Fin n)) V) →ₗ[ℝ]
      Manifold.contMDiffSections 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ℝ W
        (Bundle.Trivial (EuclideanSpace ℝ (Fin n)) W))
    (hD : ∀ u x, (D u).1 x = ∑ i, γ i x (fderiv ℝ (fun y => (u.1 y : V)) x
      (EuclideanSpace.single i 1)) + B x (u.1 x)) :
    Manifold.IsPrincipalSymbol 1 D fun x ξ =>
      (principalSymbol γ x fun i => ξ (show EuclideanSpace ℝ (Fin n) from
        EuclideanSpace.single i 1) : V →ₗ[ℝ] W) := by
  intro x f hf u
  have hu : ContDiff ℝ ∞ (fun y => (u.1 y : V)) :=
    (Manifold.mem_contMDiffSections_trivial_iff.1 u.2).contDiff
  have h := operator_mul γ B f (fun y => (u.1 y : V)) x
    (f.contMDiff.contDiff.differentiable (by simp) x) (hu.differentiable (by simp) x)
  have hdf : differential f x = fun i => mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x
      (show EuclideanSpace ℝ (Fin n) from EuclideanSpace.single i 1) := by
    funext i
    simp [differential, mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    rfl
  rw [hf, zero_smul, zero_smul, zero_add, hdf] at h
  rw [Nat.factorial_one, Nat.cast_one, one_smul, pow_one, hD]
  refine Eq.trans ?_ h
  simp [hf]

/-! ### The metric -/

/-- The symbols of an operator of Dirac type multiply all inner products by a factor, which is
positive for non-zero covectors. -/
theorem exists_inner_eq {γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W}
    {U : Set (EuclideanSpace ℝ (Fin n))} (h : IsDiracType γ U) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) (ξ : Fin n → ℝ) :
    ∃ c : ℝ, (ξ ≠ 0 → 0 < c) ∧ ∀ v w, inner ℝ (principalSymbol γ x ξ v) (principalSymbol γ x ξ w) =
      c * inner ℝ v w := by
  by_cases hξ : ξ = 0
  · subst hξ
    exact ⟨0, fun h => absurd rfl h, fun v w => by simp [principalSymbol]⟩
  · obtain ⟨c, hc, e, he⟩ := h.2 x hx ξ hξ
    refine ⟨c * c, fun _ => mul_pos hc hc, fun v w => ?_⟩
    rw [he, he, inner_smul_left, inner_smul_right, e.inner_map_map]
    simp [mul_assoc]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The square of the length of a covector is `tr (σ(ξ)* σ(ξ)) / dim V`. -/
theorem covectorNormSq_eq (γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : Fin n → ℝ) :
    covectorNormSq γ x ξ = (Module.finrank ℝ V : ℝ)⁻¹ * LinearMap.trace ℝ V
      (LinearMap.adjoint (principalSymbol γ x ξ : V →ₗ[ℝ] W) ∘ₗ
        (principalSymbol γ x ξ : V →ₗ[ℝ] W)) := by
  have h : (principalSymbol γ x ξ : V →ₗ[ℝ] W) = ∑ i, ξ i • (γ i x : V →ₗ[ℝ] W) := by
    ext v
    simp [principalSymbol]
  have h2 : LinearMap.adjoint (principalSymbol γ x ξ : V →ₗ[ℝ] W) ∘ₗ
      (principalSymbol γ x ξ : V →ₗ[ℝ] W) = ∑ i, ∑ j, (ξ i * ξ j) •
        (LinearMap.adjoint (γ i x : V →ₗ[ℝ] W) ∘ₗ (γ j x : V →ₗ[ℝ] W)) := by
    refine LinearMap.ext fun v => ?_
    rw [h, map_sum]
    simp [Finset.smul_sum, smul_smul]
  rw [h2, map_sum, Finset.mul_sum, covectorNormSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, covectorMetric, Matrix.of_apply, smul_eq_mul]
  ring

/-- For an operator of Dirac type the metric measures the symbol: `|σ(x, ξ) v|² = g(ξ, ξ) |v|²`. -/
theorem norm_principalSymbol_sq {γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W}
    {U : Set (EuclideanSpace ℝ (Fin n))} (h : IsDiracType γ U) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) (ξ : Fin n → ℝ) (v : V) :
    ‖principalSymbol γ x ξ v‖ ^ 2 = covectorNormSq γ x ξ * ‖v‖ ^ 2 := by
  obtain ⟨c, -, hc⟩ := exists_inner_eq h hx ξ
  have h1 : LinearMap.adjoint (principalSymbol γ x ξ : V →ₗ[ℝ] W) ∘ₗ
      (principalSymbol γ x ξ : V →ₗ[ℝ] W) = c • LinearMap.id := by
    refine LinearMap.ext fun w => ext_inner_left ℝ fun u => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    simpa [inner_smul_right] using hc u w
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hc, covectorNormSq_eq, h1,
    map_smul, LinearMap.trace_id, smul_eq_mul]
  rcases eq_or_ne (Module.finrank ℝ V) 0 with h0 | h0
  · have := Module.finrank_zero_iff.1 h0
    rw [Subsingleton.elim v 0, inner_zero_left, mul_zero, mul_zero]
  · field_simp

/-- The metric of an operator of Dirac type is positive definite. -/
theorem covectorNormSq_pos [Nontrivial V] {γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W}
    {U : Set (EuclideanSpace ℝ (Fin n))} (h : IsDiracType γ U) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) {ξ : Fin n → ℝ} (hξ : ξ ≠ 0) : 0 < covectorNormSq γ x ξ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨c, hc, e, he⟩ := h.2 x hx ξ hξ
  have h1 := norm_principalSymbol_sq h hx ξ v
  rw [he, norm_smul, e.norm_map, mul_pow] at h1
  have h2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  rw [← mul_right_cancel₀ h2.ne' h1]
  exact pow_pos (norm_pos_iff.2 hc.ne') 2

/-- The entries of the metric through an orthonormal basis. -/
theorem covectorMetric_apply (γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    covectorMetric γ x i j = (Module.finrank ℝ V : ℝ)⁻¹ *
      ∑ k, inner ℝ (γ i x (stdOrthonormalBasis ℝ V k)) (γ j x (stdOrthonormalBasis ℝ V k)) := by
  rw [covectorMetric, Matrix.of_apply, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ V)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rfl

/-- For an operator of Dirac type and any unit vector `v` the matrix of the metric is the Gram
matrix of the vectors `γ i x v`. -/
theorem covectorMetric_eq_inner {γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W}
    {U : Set (EuclideanSpace ℝ (Fin n))} (h : IsDiracType γ U) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) {v : V} (hv : ‖v‖ = 1) (i j : Fin n) :
    covectorMetric γ x i j = inner ℝ (γ i x v) (γ j x v) := by
  have hs (ξ : Fin n → ℝ) : ‖∑ i, ξ i • γ i x v‖ ^ 2 = covectorNormSq γ x ξ := by
    have := norm_principalSymbol_sq h hx ξ v
    rwa [hv, one_pow, mul_one, principalSymbol, sum_apply] at this
  have hg : covectorMetric γ x i j = covectorMetric γ x j i := by
    rw [covectorMetric_apply, covectorMetric_apply]
    simp only [real_inner_comm]
  have h1 := hs (Pi.single i 1)
  have h2 := hs (Pi.single j 1)
  have h3 := hs (Pi.single i 1 + Pi.single j 1)
  simp only [covectorNormSq, Pi.add_apply, Pi.single_apply, add_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, add_mul, mul_add, ite_mul,
    mul_ite, one_mul, mul_one, zero_mul, mul_zero] at h1 h2 h3
  rw [norm_add_sq_real] at h3
  linarith

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The Clifford relation of the symbols of two covectors of an operator of Dirac type. -/
theorem exists_inner_add_inner {γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W}
    {U : Set (EuclideanSpace ℝ (Fin n))} (h : IsDiracType γ U) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) (ξ η : Fin n → ℝ) :
    ∃ c : ℝ, ∀ v w, inner ℝ (principalSymbol γ x ξ v) (principalSymbol γ x η w) +
      inner ℝ (principalSymbol γ x η v) (principalSymbol γ x ξ w) = c * inner ℝ v w := by
  obtain ⟨a, -, ha⟩ := exists_inner_eq h hx ξ
  obtain ⟨b, -, hb⟩ := exists_inner_eq h hx η
  obtain ⟨c, -, hc⟩ := exists_inner_eq h hx (ξ + η)
  refine ⟨c - a - b, fun v w => ?_⟩
  have hadd (u : V) : principalSymbol γ x (ξ + η) u =
      principalSymbol γ x ξ u + principalSymbol γ x η u := by
    simp [principalSymbol, add_smul, Finset.sum_add_distrib]
  have h1 := hc v w
  rw [hadd, hadd, inner_add_left, inner_add_right, inner_add_right, ha, hb] at h1
  linarith

/-! ### Level sets -/

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- An operator of Dirac type splits along the level sets of every function without critical
points. -/
theorem exists_isLevelSplitting [Nontrivial V]
    {γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W} {U : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsDiracType γ U) {t : EuclideanSpace ℝ (Fin n) → ℝ}
    (ht : ∀ x ∈ U, differential t x ≠ 0) : ∃ N S, IsLevelSplitting γ t U N S := by
  have key (x : EuclideanSpace ℝ (Fin n)) : ∃ (N : Fin n → ℝ) (S : Fin n → V →L[ℝ] V), x ∈ U →
      ∑ i, differential t x i * N i = 1 ∧ ∑ i, differential t x i • S i = 0 ∧
      (∀ i v w, inner ℝ (S i v) w = -inner ℝ v (S i w)) ∧
      ∀ i v, γ i x v = principalSymbol γ x (differential t x) (N i • v + S i v) := by
    by_cases hx : x ∈ U
    swap
    · exact ⟨0, 0, fun h => absurd h hx⟩
    obtain ⟨c, hc, e, he⟩ := h.2 x hx _ (ht x hx)
    let T : Fin n → V →L[ℝ] V := fun i =>
      c⁻¹ • ((e.symm : W →L[ℝ] V) ∘L γ i x)
    have hT (i v) : principalSymbol γ x (differential t x) (T i v) = γ i x v := by
      rw [he]
      simp [T, hc.ne']
    have hinj : Function.Injective (principalSymbol γ x (differential t x)) := fun v w hvw => by
      rw [he, he] at hvw
      exact e.injective (smul_right_injective _ hc.ne' hvw)
    have hsum (v) : ∑ i, differential t x i • T i v = v := by
      refine hinj ?_
      rw [map_sum]
      simp only [map_smul, hT]
      rw [principalSymbol, sum_apply]
      rfl
    have hk (i) : ∃ k : ℝ, ∀ v w, inner ℝ (T i v) w + inner ℝ v (T i w) = 2 * k * inner ℝ v w := by
      obtain ⟨m, hm⟩ := exists_inner_add_inner h hx (Pi.single i 1) (differential t x)
      have hi (v : V) : principalSymbol γ x (Pi.single i 1) v = γ i x v := by
        simp [principalSymbol, Pi.single_apply]
      refine ⟨m / (2 * (c * c)), fun v w => ?_⟩
      have h1 := hm v w
      rw [hi, hi, ← hT, ← hT, he, he, he, he, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right, e.inner_map_map, e.inner_map_map] at h1
      simp only [conj_trivial] at h1
      field_simp
      linear_combination h1
    choose k hk using hk
    refine ⟨k, fun i => T i - k i • ContinuousLinearMap.id ℝ V, fun _ => ?_⟩
    have h1 : ∑ i, differential t x i * k i = 1 := by
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hv' : inner ℝ v v ≠ (0 : ℝ) := inner_self_ne_zero.2 hv
      have h2 : ∑ i, differential t x i * (inner ℝ (T i v) v + inner ℝ v (T i v)) =
          2 * inner ℝ v v := by
        have h3 : inner ℝ (∑ i, differential t x i • T i v) v +
            inner ℝ v (∑ i, differential t x i • T i v) = 2 * inner ℝ v v := by
          rw [hsum, two_mul]
        rw [← h3, sum_inner, inner_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          rw [inner_smul_left, inner_smul_right, conj_trivial, mul_add]
      simp only [hk] at h2
      have h4 : (∑ i, differential t x i * k i) * (2 * inner ℝ v v) = 1 * (2 * inner ℝ v v) := by
        rw [Finset.sum_mul, one_mul]
        exact (Finset.sum_congr rfl fun i _ => by ring).trans h2
      exact mul_right_cancel₀ (mul_ne_zero two_ne_zero hv') h4
    refine ⟨h1, ?_, fun i v w => ?_, fun i v => ?_⟩
    · ext v
      simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, sub_apply, sum_apply, smul_apply,
        hsum, ContinuousLinearMap.id_apply, ← Finset.sum_smul, h1, one_smul, sub_self, zero_apply]
    · have h2 := hk i v w
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
      linarith
    · simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, add_sub_cancel, hT]
  choose N S hNS using key
  exact ⟨N, fun i x => S x i, fun x hx => (hNS x hx).1, fun x hx => (hNS x hx).2.1,
    fun x hx => (hNS x hx).2.2.1, fun x hx => (hNS x hx).2.2.2⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The splitting along the level sets of a function is unique. -/
theorem isLevelSplitting_unique [Nontrivial V]
    {γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W} {U : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsDiracType γ U) {t : EuclideanSpace ℝ (Fin n) → ℝ}
    (ht : ∀ x ∈ U, differential t x ≠ 0) {N N' : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {S S' : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] V} (h1 : IsLevelSplitting γ t U N S)
    (h2 : IsLevelSplitting γ t U N' S') {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    N x = N' x ∧ ∀ i, S i x = S' i x := by
  obtain ⟨c, hc, e, he⟩ := h.2 x hx _ (ht x hx)
  have h3 (i v) : N x i • v + S i x v = N' x i • v + S' i x v := by
    have h4 := (h1.split x hx i v).symm.trans (h2.split x hx i v)
    rw [he, he] at h4
    exact e.injective (smul_right_injective _ hc.ne' h4)
  have hs {S : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] V} {N}
      (h : IsLevelSplitting γ t U N S) (i v) : inner ℝ (S i x v) v = 0 := by
    have h4 := h.skew x hx i v v
    have h5 := real_inner_comm v (S i x v)
    linarith
  have hN : N x = N' x := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    funext i
    have h4 := congrArg (fun w => inner ℝ w v) (h3 i v)
    simp only [inner_add_left, inner_smul_left, hs h1, hs h2, conj_trivial, add_zero] at h4
    exact mul_right_cancel₀ (inner_self_ne_zero.2 hv) h4
  refine ⟨hN, fun i => ContinuousLinearMap.ext fun v => ?_⟩
  have h4 := h3 i v
  rwa [hN, add_right_inj] at h4

/-! ### Examples -/

/-- For complex numbers `a`, `b` that are not real multiples of each other the operator
`a ∂_0 + b ∂_1` on complex functions on the plane is of Dirac type. -/
theorem isDiracType_complex {a b : ℂ} (hab : a.re * b.im - a.im * b.re ≠ 0) :
    IsDiracType (![fun _ => a • ContinuousLinearMap.id ℝ ℂ,
      fun _ => b • ContinuousLinearMap.id ℝ ℂ] :
        Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ →L[ℝ] ℂ) Set.univ := by
  refine ⟨fun i => ?_, fun x _ ξ hξ => ?_⟩
  · fin_cases i <;> exact contDiffOn_const
  · have ha : (ξ 0 * a + ξ 1 * b : ℂ) ≠ 0 := fun h => hξ <| by
      have h0 := congrArg Complex.re h
      have h1 := congrArg Complex.im h
      simp at h0 h1
      funext i
      fin_cases i
      · exact (mul_eq_zero.1 (by linear_combination b.im * h0 - b.re * h1 :
          ξ 0 * (a.re * b.im - a.im * b.re) = 0)).resolve_right hab
      · exact (mul_eq_zero.1 (by linear_combination a.re * h1 - a.im * h0 :
          ξ 1 * (a.re * b.im - a.im * b.re) = 0)).resolve_right hab
    refine ⟨‖(ξ 0 * a + ξ 1 * b : ℂ)‖, norm_pos_iff.2 ha,
      rotation (Circle.exp (Complex.arg (ξ 0 * a + ξ 1 * b))), fun v => ?_⟩
    rw [rotation_apply, Circle.coe_exp, Complex.real_smul, ← mul_assoc,
      Complex.norm_mul_exp_arg_mul_I]
    simp [principalSymbol, add_mul, mul_assoc]

/-- The Cauchy–Riemann operator `∂_0 + i ∂_1` on complex functions on the plane is of Dirac type. -/
theorem isDiracType_cauchyRiemann :
    IsDiracType (![fun _ => ContinuousLinearMap.id ℝ ℂ,
      fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ] :
        Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ →L[ℝ] ℂ) Set.univ := by
  simpa using isDiracType_complex (a := 1) (b := Complex.I) (by simp)

/-- The symbol of the Cauchy–Riemann operator at the covector `(2, 3)` is multiplication by
`2 + 3 i`. -/
theorem principalSymbol_cauchyRiemann :
    principalSymbol (![fun _ => ContinuousLinearMap.id ℝ ℂ,
      fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ] :
        Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ →L[ℝ] ℂ) 0 ![2, 3] 1 = 2 + 3 * Complex.I := by
  simp [principalSymbol]

/-- The metric of the Cauchy–Riemann operator is the standard metric of the plane. -/
theorem covectorMetric_cauchyRiemann (x : EuclideanSpace ℝ (Fin 2)) :
    covectorMetric (![fun _ => ContinuousLinearMap.id ℝ ℂ,
      fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ] :
        Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ →L[ℝ] ℂ) x = 1 := by
  ext i j
  rw [covectorMetric_eq_inner isDiracType_cauchyRiemann (Set.mem_univ x) (v := 1) (by simp)]
  fin_cases i <;> fin_cases j <;> simp [Complex.inner]

/-- For the operator `∂_0 + (1 + i) ∂_1` the square of the length of the covector `(1, 1)` is that
of the complex number `2 + i`. -/
theorem covectorNormSq_oblique :
    covectorNormSq (![fun _ => ContinuousLinearMap.id ℝ ℂ,
      fun _ => (1 + Complex.I) • ContinuousLinearMap.id ℝ ℂ] :
        Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ →L[ℝ] ℂ) 0 ![1, 1] = 5 := by
  have h := isDiracType_complex (a := 1) (b := 1 + Complex.I) (by simp)
  rw [one_smul] at h
  have h1 := norm_principalSymbol_sq h (Set.mem_univ 0) ![1, 1] 1
  rw [norm_one, one_pow, mul_one] at h1
  rw [← h1, ← Complex.normSq_eq_norm_sq]
  simp [principalSymbol, Complex.normSq_apply]
  norm_num

/-- The operator `∂_0 + ∂_1` on functions on the plane is not of Dirac type: its symbol vanishes at
the covector `(1, -1)`. -/
theorem not_isDiracType :
    ¬ IsDiracType (fun _ _ => ContinuousLinearMap.id ℝ ℝ :
      Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ →L[ℝ] ℝ) Set.univ := by
  intro h
  obtain ⟨c, hc, e, he⟩ := h.2 0 trivial ![1, -1] (fun h => one_ne_zero (congrFun h 0))
  have h1 := he 1
  rw [principalSymbol, Fin.sum_univ_two] at h1
  simp [hc.ne'] at h1

/-- Along the lines on which the first coordinate is constant, the Cauchy–Riemann operator is
`∂_0 + S` with `S = i ∂_1`. -/
theorem isLevelSplitting_cauchyRiemann :
    IsLevelSplitting (![fun _ => ContinuousLinearMap.id ℝ ℂ,
      fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ] :
        Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ →L[ℝ] ℂ) (fun x => x 0) Set.univ (fun _ => ![1, 0])
      ![fun _ => 0, fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ] := by
  have hd (x : EuclideanSpace ℝ (Fin 2)) : differential (fun x => x 0) x = ![1, 0] := by
    have h : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) => x 0) x =
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      ContinuousLinearMap.fderiv (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    funext i
    rw [differential, h]
    fin_cases i <;> simp
  refine ⟨fun x _ => ?_, fun x _ => ?_, fun x _ i v w => ?_, fun x _ i v => ?_⟩
  · simp [hd]
  · simp [hd, principalSymbol]
  · fin_cases i <;> simp [Complex.inner]
    ring
  · fin_cases i <;> simp [hd, principalSymbol]

/-- Non-example. The operator zero has no such form with the vector field zero: `dt(N)` is not
`1`. -/
theorem not_isLevelSplitting_normal :
    ¬ IsLevelSplitting (fun _ _ => 0 : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ →L[ℝ] ℂ)
      (fun x => x 0) Set.univ (fun _ => 0) (fun _ _ => 0) := by
  intro h
  simpa using h.normal 0 (Set.mem_univ _)

/-- Non-example. The operator zero has no such form with `S = i (∂_0 + ∂_1)`, which differentiates
across the lines on which the first coordinate is constant. -/
theorem not_isLevelSplitting_tangential :
    ¬ IsLevelSplitting (fun _ _ => 0 : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ →L[ℝ] ℂ)
      (fun x => x 0) Set.univ (fun _ => ![1, 0])
      (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) := by
  intro h
  have hd : differential (fun x : EuclideanSpace ℝ (Fin 2) => x 0) 0 = ![1, 0] := by
    have h : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) => x 0) 0 =
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      ContinuousLinearMap.fderiv (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    funext i
    rw [differential, h]
    fin_cases i <;> simp
  have h1 := congrArg (fun f : ℂ →L[ℝ] ℂ => f 1) (h.tangential 0 (Set.mem_univ _))
  simp [hd, principalSymbol] at h1

end

end Published3.DiracType.DiracTypeSanity
