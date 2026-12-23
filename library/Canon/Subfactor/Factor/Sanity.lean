import Canon.Subfactor.Factor
import Canon.Lemmas.VonNeumann.Basic
import Canon.Lemmas.VonNeumann.Trace
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Lemmas.VonNeumann.TypeI
import Canon.Lemmas.VonNeumann.Diagonal
import Canon.Lemmas.VonNeumann.Comparison
import Canon.Lemmas.VonNeumann.FactorTypes
import Canon.Lemmas.VonNeumann.TypeIIOneTrace
import Canon.Lemmas.VonNeumann.BoundedVector
import Canon.Lemmas.VonNeumann.UnitBall
import Canon.Subfactor.Witnesses.GroupVonNeumann
import Canon.VonNeumann.Witnesses.FinitaryPermutations
import Mathlib.Algebra.Central.Defs
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Tests for factors, traces and factors of type II₁

Examples: all bounded operators (a factor, with the normalised matrix trace in finite dimension),
group von Neumann algebras (with the vector state at the identity; factors of type II₁ for groups
with infinite conjugacy classes, hyperfinite for the finitary permutations), and the diagonal
operators on `ℓ²` and the direct sum of all matrix algebras, each with a weighted sum of the
diagonal entries (traces on algebras that are not factors). Non-examples: diagonal operators and commutative groups (not factors), vector states that
are not tracial or not faithful, all operators on an infinite-dimensional space (no trace), and
type I factors and the diagonal operators on `ℓ²` (not of type II₁). Properties: the centre in
Mathlib's sense, the unitary linking two nonzero projections of a factor and the comparison of
projections, linearity, positivity, normality (also as countable additivity on the coordinate
projections of `ℓ²`) and uniqueness of the trace, completeness of the unit ball in the norm of the
trace, and finiteness. Links: the notions agree with `VonNeumannAlgebra.IsFactor`, on a factor with
`VonNeumannAlgebra.IsTracialState`, and on separable spaces with `VonNeumannAlgebra.IsTypeIIOne`.
-/

namespace VonNeumannAlgebra

namespace FactorSanity

open scoped ComplexConjugate ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Factors -/

/-- The algebra of all bounded operators on a Hilbert space is a factor. -/
theorem isFactor_allOperators : (allOperators H).IsFactorB :=
  VonNeumannAlgebra.isFactor_allOperators

/-- The scalar operators form a factor. -/
theorem isFactor_scalarOperators : (scalarOperators H).IsFactorB := by
  intro z hz _
  exact mem_scalarOperators.1 hz

/-- A von Neumann algebra is a factor exactly when the centre of the algebra, in Mathlib's sense,
consists of the scalars only. -/
theorem isFactor_iff_center_eq_bot (M : VonNeumannAlgebra H) :
    M.IsFactorB ↔ Subalgebra.center ℂ M.toStarSubalgebra = ⊥ := by
  constructor
  · intro h
    refine le_antisymm ?_ bot_le
    intro z hz
    rw [Subalgebra.mem_center_iff] at hz
    have hz' : (z : H →L[ℂ] H) ∈ M.commutant := by
      rw [mem_commutant_iff]
      intro g hg
      have := hz ⟨g, hg⟩
      exact congrArg Subtype.val this
    obtain ⟨c, hc⟩ := h z z.2 hz'
    rw [Algebra.mem_bot]
    refine ⟨c, Subtype.ext ?_⟩
    rw [hc]
    simp [Algebra.algebraMap_eq_smul_one]
  · intro h z hz hz'
    have hmem : (⟨z, hz⟩ : M.toStarSubalgebra) ∈ Subalgebra.center ℂ M.toStarSubalgebra := by
      rw [Subalgebra.mem_center_iff]
      intro g
      apply Subtype.ext
      exact (mem_commutant_iff.1 hz') g g.2
    rw [h, Algebra.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simp only [Algebra.algebraMap_eq_smul_one] at this
    simpa using this.symm

/-- A von Neumann algebra is a factor exactly when it is a central algebra over `ℂ` in Mathlib's
sense. -/
theorem isFactor_iff_isCentral (M : VonNeumannAlgebra H) :
    M.IsFactorB ↔ Algebra.IsCentral ℂ M.toStarSubalgebra :=
  (isFactor_iff_center_eq_bot M).trans ⟨fun h => ⟨h.le⟩, fun h => le_bot_iff.1 h.out⟩

/-- A von Neumann algebra is a factor exactly when its commutant is. -/
theorem isFactor_commutant_iff (M : VonNeumannAlgebra H) : M.commutant.IsFactorB ↔ M.IsFactorB := by
  constructor
  · intro h z hz hz'
    exact h z hz' (by rwa [commutant_commutant])
  · intro h z hz hz'
    exact h z (by rwa [commutant_commutant] at hz') hz

/-- In a factor, a central idempotent is `0` or `1`. -/
theorem IsFactorB.eq_zero_or_eq_one {M : VonNeumannAlgebra H} (hM : M.IsFactorB)
    {p : H →L[ℂ] H} (hp : p ∈ M) (hp' : p ∈ M.commutant) (hpp : p * p = p) : p = 0 ∨ p = 1 := by
  obtain ⟨c, rfl⟩ := hM p hp hp'
  rw [smul_mul_smul_comm, mul_one] at hpp
  by_cases h1 : (1 : H →L[ℂ] H) = 0
  · left
    rw [h1, smul_zero]
  · have hc : c * c = c := by
      by_contra hne
      apply h1
      have h2 : (c * c - c) • (1 : H →L[ℂ] H) = 0 := by rw [sub_smul, hpp, sub_self]
      exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)
    have hc' : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hc, sub_self]
    rcases mul_eq_zero.1 hc' with h | h
    · left
      rw [h, zero_smul]
    · right
      rw [sub_eq_zero.1 h, one_smul]

/-- Two nonzero projections of a factor are linked by a unitary: for a nonzero operator `p` and
a nonzero element `q` of a factor `M`, in particular for nonzero projections `p`, `q` of `M`,
some unitary `u` of `M` has `p * u * q ≠ 0`. -/
theorem IsFactorB.exists_unitary_mul_mul_ne_zero {M : VonNeumannAlgebra H} (hM : M.IsFactorB)
    {p q : H →L[ℂ] H} (hq : q ∈ M) (hp0 : p ≠ 0) (hq0 : q ≠ 0) :
    ∃ u ∈ M, u ∈ unitary (H →L[ℂ] H) ∧ p * u * q ≠ 0 := by
  by_contra hcon
  have hzero : ∀ u ∈ M, u ∈ unitary (H →L[ℂ] H) → p * u * q = 0 := by
    intro u hu hu'
    by_contra h
    exact hcon ⟨u, hu, hu', h⟩
  -- a positive contraction `a` is the average of the unitaries `a ± i √(1 - a²)`
  have h01 : ∀ a ∈ M, 0 ≤ a → a ≤ 1 → p * a * q = 0 := by
    intro a ha ha0 ha1
    have hs : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha0
    have hn : ‖a‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg a ha0).mpr ha1
    have hu := IsSelfAdjoint.self_add_I_smul_cfcSqrt_sub_sq_mem_unitary a hs hn
    have hrM : CFC.sqrt (1 - a ^ 2) ∈ M := M.sqrt_mem (sub_mem (one_mem M) (pow_mem ha 2))
    have huM : a + Complex.I • CFC.sqrt (1 - a ^ 2) ∈ M := add_mem ha (M.smul_mem _ hrM)
    have h1 := hzero _ huM hu
    have h2 := hzero _ (star_mem huM) (Unitary.star_mem hu)
    have hrs : star (CFC.sqrt (1 - a ^ 2)) = CFC.sqrt (1 - a ^ 2) :=
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
    rw [star_add, star_smul, hs.star_eq, hrs, Complex.star_def, Complex.conj_I] at h2
    have h3 : (2 : ℂ) • (p * a * q) = 0 := by
      have h4 : p * (a + Complex.I • CFC.sqrt (1 - a ^ 2)) * q +
          p * (a + -Complex.I • CFC.sqrt (1 - a ^ 2)) * q = (2 : ℂ) • (p * a * q) := by
        simp only [mul_add, add_mul, neg_smul, mul_neg, neg_mul, two_smul]
        abel
      rw [← h4, h1, h2, add_zero]
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  have hall : ∀ m ∈ M, p * m * q = 0 := fun m hm =>
    induction_of_nonneg_le_one M (fun x => p * x * q = 0)
      (fun x y hx hy => by rw [mul_sub, sub_mul, hx, hy, sub_zero])
      (fun c x hx => by rw [mul_smul_comm, smul_mul_assoc, hx, smul_zero]) h01 hm
  obtain ⟨m, hm, hne⟩ := exists_mul_mul_ne_zero M hM hq hq0 hp0
  exact hne (hall m hm)

/-- Comparison of projections (Murray and von Neumann): two projections `p`, `q` of a factor `M`
are comparable. Either `p` is equivalent to a projection under `q`, by a partial isometry `v` of
`M` with `star v * v = p` and `v * star v ≤ q`, or `q` is equivalent to a projection under `p`.
The order `e ≤ q` of projections is written `q * e = e`. -/
theorem IsFactorB.exists_partialIsometry_comparison {M : VonNeumannAlgebra H} (hM : M.IsFactorB)
    {p q : H →L[ℂ] H} (hp : p ∈ M) (hq : q ∈ M) (hpp : IsStarProjection p)
    (hqq : IsStarProjection q) :
    (∃ v ∈ M, star v * v = p ∧ q * (v * star v) = v * star v) ∨
      ∃ w ∈ M, star w * w = q ∧ p * (w * star w) = w * star w := by
  obtain ⟨v, hvM, -, hvp, hqv, h | h⟩ :=
    VonNeumannAlgebra.exists_partialIsometry_comparison M hM hp hq hpp hqq
  · exact Or.inl ⟨v, hvM, h, by rw [← mul_assoc, hqv]⟩
  · refine Or.inr ⟨star v, star_mem hvM, by rw [star_star, h], ?_⟩
    have h1 : p * star v = star v := by
      have := congrArg star hvp
      rwa [star_mul, hpp.isSelfAdjoint.star_eq] at this
    rw [star_star, ← mul_assoc, h1]

/-- On the zero Hilbert space the zero algebra satisfies the definition of a factor. -/
theorem isFactor_of_subsingleton [Subsingleton H] (M : VonNeumannAlgebra H) : M.IsFactorB := by
  intro z _ _
  exact ⟨0, Subsingleton.elim _ _⟩

/-- The commutant of a self-adjoint operator that is not a scalar is not a factor. -/
theorem not_isFactor_ofCommutant_singleton {p : H →L[ℂ] H} (hp : star p = p)
    (hne : ∀ c : ℂ, p ≠ c • (1 : H →L[ℂ] H)) : ¬ (ofCommutant {p}).IsFactorB := by
  intro h
  have hS : ∀ g ∈ ({p} : Set (H →L[ℂ] H)), star g ∈ ({p} : Set (H →L[ℂ] H)) := by
    intro g hg
    rw [Set.mem_singleton_iff] at hg ⊢
    rw [hg, hp]
  have h1 : p ∈ ofCommutant {p} := by
    rw [mem_ofCommutant_of_star_mem hS]
    intro g hg
    rw [Set.mem_singleton_iff.1 hg]
  have h2 : p ∈ (ofCommutant {p}).commutant := by
    rw [mem_commutant_iff]
    intro g hg
    rw [mem_ofCommutant_of_star_mem hS] at hg
    exact (hg p rfl).symm
  obtain ⟨c, hc⟩ := h p h1 h2
  exact hne c hc

/-- The rank-one projection onto a unit vector `u` is not a scalar when some nonzero vector is
orthogonal to `u`; so its commutant (the operators that are diagonal for the decomposition into
the line of `u` and its orthogonal complement) is not a factor. -/
theorem not_isFactor_ofCommutant_rankOne {u v : H} (hu : ‖u‖ = 1) (hv : v ≠ 0)
    (huv : inner ℂ u v = 0) :
    ¬ (ofCommutant {InnerProductSpace.rankOne ℂ u u}).IsFactorB := by
  apply not_isFactor_ofCommutant_singleton
  · rw [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  · intro c hc
    have h1 := congrArg (fun T : H →L[ℂ] H => T v) hc
    have h2 := congrArg (fun T : H →L[ℂ] H => T u) hc
    simp only [InnerProductSpace.rankOne_apply, huv, zero_smul, smul_apply,
      one_apply_eq_self] at h1 h2
    have hc0 : c = 0 := (smul_eq_zero.1 h1.symm).resolve_right hv
    rw [hc0, zero_smul, inner_self_eq_norm_sq_to_K, hu] at h2
    have hu0 : u = 0 := by simpa using h2
    rw [hu0, norm_zero] at hu
    exact zero_ne_one hu

/-- Concretely: the diagonal operators on `ℂ²` do not form a factor. -/
theorem not_isFactor_diagonal :
    ¬ (ofCommutant {InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))}).IsFactorB := by
  apply not_isFactor_ofCommutant_rankOne (v := EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
  · simp
  · intro h
    have := congrFun (congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x.ofLp) h) 1
    simp at this
  · simp [EuclideanSpace.inner_single_left]

/-! ### Traces -/

/-- Example: the normalised matrix trace is a trace on the algebra of all operators of a nonzero
finite-dimensional Hilbert space. -/
theorem isTrace_normalizedTrace [FiniteDimensional ℂ H] [Nontrivial H] :
    (allOperators H).IsTrace (normalizedTrace H) :=
  isTrace_allOperators_normalizedTrace

/-- Example: the vector state at the identity element is a trace on the von Neumann algebra of
any subgroup of any group. -/
theorem isTrace_groupTrace {G : Type*} [Group G] (Λ : Subgroup G) :
    (GroupVonNeumann.groupVN Λ).IsTrace GroupVonNeumann.groupTrace :=
  GroupVonNeumann.isTrace_groupVN Λ

variable {M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- A trace is additive on the algebra. -/
theorem IsTrace.map_add (hτ : M.IsTrace τ) {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) :
    τ (x + y) = τ x + τ y :=
  VonNeumannAlgebra.IsTrace.map_add hτ hx hy

/-- A trace is homogeneous on the algebra. -/
theorem IsTrace.map_smul (hτ : M.IsTrace τ) (c : ℂ) {x : H →L[ℂ] H} (hx : x ∈ M) :
    τ (c • x) = c * τ x :=
  VonNeumannAlgebra.IsTrace.map_smul hτ c hx

/-- A trace takes the value `c` at the scalar operator `c`. -/
theorem IsTrace.map_smul_one (hτ : M.IsTrace τ) (c : ℂ) : τ (c • (1 : H →L[ℂ] H)) = c := by
  rw [VonNeumannAlgebra.IsTrace.map_smul hτ c (one_mem M), hτ.map_one, mul_one]

/-- A trace sends adjoints to complex conjugates. -/
theorem IsTrace.map_star (hτ : M.IsTrace τ) {x : H →L[ℂ] H} (hx : x ∈ M) :
    τ (star x) = conj (τ x) :=
  VonNeumannAlgebra.IsTrace.map_star hτ hx

/-- A trace is positive: its value at `star x * x` is a nonnegative real number. -/
theorem IsTrace.star_mul_self_nonneg (hτ : M.IsTrace τ) {x : H →L[ℂ] H} (hx : x ∈ M) :
    0 ≤ τ (star x * x) :=
  VonNeumannAlgebra.IsTrace.star_mul_self_nonneg hτ hx

/-- A trace is bounded by the operator norm, so it is a state on the algebra. -/
theorem IsTrace.norm_le (hτ : M.IsTrace τ) {x : H →L[ℂ] H} (hx : x ∈ M) : ‖τ x‖ ≤ ‖x‖ :=
  VonNeumannAlgebra.IsTrace.norm_le hτ hx

/-- The trace of a projection of the algebra is a real number between `0` and `1`. -/
theorem IsTrace.projection_mem_Icc (hτ : M.IsTrace τ) {p : H →L[ℂ] H} (hp : p ∈ M)
    (hsa : star p = p) (hpp : p * p = p) : 0 ≤ τ p ∧ τ p ≤ 1 := by
  have h1 : 0 ≤ τ p := by
    have := VonNeumannAlgebra.IsTrace.star_mul_self_nonneg hτ hp
    rwa [hsa, hpp] at this
  have hq : (1 - p) ∈ M := sub_mem (one_mem M) hp
  have h2 : 0 ≤ τ (1 - p) := by
    have := VonNeumannAlgebra.IsTrace.star_mul_self_nonneg hτ hq
    have hsq : star (1 - p) * (1 - p) = 1 - p := by
      rw [star_sub, star_one, hsa, sub_mul, one_mul, mul_sub, mul_one, hpp, sub_self, sub_zero]
    rwa [hsq] at this
  rw [hτ.map_sub (one_mem M) hp, hτ.map_one] at h2
  exact ⟨h1, sub_nonneg.1 h2⟩

/-- A nonzero projection of the algebra has nonzero trace (faithfulness). -/
theorem IsTrace.projection_ne_zero (hτ : M.IsTrace τ) {p : H →L[ℂ] H} (hp : p ∈ M)
    (hsa : star p = p) (hpp : p * p = p) (h0 : p ≠ 0) : τ p ≠ 0 := by
  intro h
  apply h0
  apply hτ.eq_zero_of_star_mul_self hp
  rw [hsa, hpp, h]

/-- Normality: along a bounded sequence of elements of the algebra that converges pointwise
(in the strong operator topology) to an element of the algebra, the traces converge. -/
theorem IsTrace.tendsto_of_tendsto_apply (hτ : M.IsTrace τ) {x : ℕ → H →L[ℂ] H}
    {y : H →L[ℂ] H} (hx : ∀ k, x k ∈ M) (hy : y ∈ M) {C : ℝ} (hC : ∀ k, ‖x k‖ ≤ C)
    (hlim : ∀ v : H, Filter.Tendsto (fun k => x k v) Filter.atTop (nhds (y v))) :
    Filter.Tendsto (fun k => τ (x k)) Filter.atTop (nhds (τ y)) := by
  obtain ⟨⟨ξ, hξ, hval⟩, -⟩ := hτ
  have h1 : (fun k => τ (x k)) = fun k => ∑' n, inner ℂ (ξ n) (x k (ξ n)) := by
    funext k
    exact hval _ (hx k)
  rw [h1, hval _ hy]
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => C * ‖ξ n‖ ^ 2)
    (hξ.mul_left C) ?_ ?_
  · intro n
    exact (Filter.Tendsto.inner tendsto_const_nhds (hlim (ξ n)))
  · refine Filter.Eventually.of_forall fun k n => ?_
    calc ‖inner ℂ (ξ n) (x k (ξ n))‖ ≤ ‖ξ n‖ * ‖x k (ξ n)‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ n‖ * (‖x k‖ * ‖ξ n‖) :=
        mul_le_mul_of_nonneg_left ((x k).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖ξ n‖ * (C * ‖ξ n‖) := by
        gcongr
        exact hC k
      _ = C * ‖ξ n‖ ^ 2 := by ring

/-- The unit ball is complete for the norm of the trace: a sequence `x n` in the unit ball of
`M` that is a Cauchy sequence for the norm `a ↦ √(τ (star a * a))` of a trace `τ` converges in
this norm to an element `y` of the unit ball of `M`. -/
theorem IsTrace.exists_tendsto_of_cauchy (hτ : M.IsTrace τ) {x : ℕ → H →L[ℂ] H}
    (hxM : ∀ n, x n ∈ M) (hx1 : ∀ n, ‖x n‖ ≤ 1)
    (hcau : ∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, ‖τ (star (x m - x n) * (x m - x n))‖ < ε) :
    ∃ y ∈ M, ‖y‖ ≤ 1 ∧
      Filter.Tendsto (fun n => τ (star (x n - y) * (x n - y))) Filter.atTop (nhds 0) := by
  obtain ⟨Ξ, hΞ, hΞf⟩ := hτ.exists_vecSum
  have key : ∀ a ∈ M, τ (star a * a) = ((‖ampApply Ξ a‖ ^ 2 : ℝ) : ℂ) := fun a ha => by
    rw [hΞ _ (mul_mem (star_mem ha) ha), vecSum_star_mul_self]
  have hcs : CauchySeq fun n => ampApply Ξ (x n) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hcau (ε ^ 2) (by positivity)
    refine ⟨n₀, fun m hm n hn => ?_⟩
    have h1 := hn₀ m hm n hn
    rw [key _ (sub_mem (hxM m) (hxM n)), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _), ampApply_sub] at h1
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h1
  obtain ⟨η, hη⟩ := cauchySeq_tendsto_of_complete hcs
  have hmem : η ∈ ampApply Ξ '' {h : H →L[ℂ] H | h ∈ M ∧ ‖h‖ ≤ 1} :=
    (isClosed_image_ampApply_ball M Ξ hΞf).mem_of_tendsto hη
      (Filter.Eventually.of_forall fun n => ⟨x n, ⟨hxM n, hx1 n⟩, rfl⟩)
  obtain ⟨y, ⟨hyM, hy1⟩, rfl⟩ := hmem
  refine ⟨y, hyM, hy1, ?_⟩
  have h2 : Filter.Tendsto (fun n => ‖ampApply Ξ (x n) - ampApply Ξ y‖ ^ 2) Filter.atTop
      (nhds 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hη).pow 2
  have h3 : Filter.Tendsto (fun n => ((‖ampApply Ξ (x n) - ampApply Ξ y‖ ^ 2 : ℝ) : ℂ))
      Filter.atTop (nhds ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp h2
  rw [Complex.ofReal_zero] at h3
  refine h3.congr fun n => ?_
  rw [key _ (sub_mem (hxM n) hyM), ampApply_sub]

/-- Uniqueness: two traces of a factor agree on it. -/
theorem IsTrace.eq_of_isFactor (hM : M.IsFactorB) (hτ : M.IsTrace τ) {τ' : (H →L[ℂ] H) → ℂ}
    (hτ' : M.IsTrace τ') {a : H →L[ℂ] H} (ha : a ∈ M) : τ' a = τ a :=
  VonNeumannAlgebra.IsTrace.eq_of_isFactor hM hτ hτ' ha

/-- Value: every trace on the algebra of all operators of a finite-dimensional Hilbert space is
the normalised matrix trace. -/
theorem IsTrace.eq_normalizedTrace [FiniteDimensional ℂ H] [Nontrivial H]
    (hτ : (allOperators H).IsTrace τ) (x : H →L[ℂ] H) : τ x = normalizedTrace H x :=
  VonNeumannAlgebra.IsTrace.eq_of_isFactor VonNeumannAlgebra.isFactor_allOperators
    isTrace_allOperators_normalizedTrace hτ (mem_allOperators x)

/-- Value: a trace on the algebra of all operators of a finite-dimensional Hilbert space takes the
value `1 / dim H` at the projection onto the line of a unit vector. -/
theorem IsTrace.apply_rankOne [FiniteDimensional ℂ H] [Nontrivial H]
    (hτ : (allOperators H).IsTrace τ) {u : H} (hu : ‖u‖ = 1) :
    τ (InnerProductSpace.rankOne ℂ u u) = (Module.finrank ℂ H : ℂ)⁻¹ := by
  rw [IsTrace.eq_normalizedTrace hτ, normalizedTrace]
  have h : LinearMap.trace ℂ H ((InnerProductSpace.rankOne ℂ u u : H →L[ℂ] H) : H →ₗ[ℂ] H) = 1 := by
    rw [InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K, hu]
    simp
  rw [h, mul_one]

/-- Finiteness: in a von Neumann algebra with a trace every isometry is unitary. -/
theorem IsTrace.isometry_unitary (hτ : M.IsTrace τ) {v : H →L[ℂ] H} (hv : v ∈ M)
    (h : star v * v = 1) : v * star v = 1 :=
  hτ.mul_star_eq_one_of_star_mul_eq_one hv h

/-- Non-example: on an infinite-dimensional Hilbert space the algebra of all operators has no
trace. -/
theorem not_isTrace_allOperators_of_infinite (hH : ¬ FiniteDimensional ℂ H)
    (τ : (H →L[ℂ] H) → ℂ) : ¬ (allOperators H).IsTrace τ :=
  not_isTrace_allOperators hH τ

/-- Non-example: a trace rescaled by `2` is not a trace, since it is not normalised. -/
theorem not_isTrace_two_mul (hτ : M.IsTrace τ) : ¬ M.IsTrace fun x => 2 * τ x := by
  intro h
  have h1 := h.map_one
  rw [hτ.map_one] at h1
  norm_num at h1

/-- Non-example: the vector state at a unit vector `u` is not a trace on the algebra of all
operators when there is a unit vector orthogonal to `u`, since it is not tracial. -/
theorem not_isTrace_vectorState {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℂ u v = 0) : ¬ (allOperators H).IsTrace fun x => inner ℂ u (x u) := by
  intro h
  have h1 := h.mul_comm (mem_allOperators (InnerProductSpace.rankOne ℂ u v))
    (mem_allOperators (InnerProductSpace.rankOne ℂ v u))
  simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hu, hv, huv] at h1
  have hvu : inner ℂ v u = 0 := by rw [← inner_conj_symm, huv, map_zero]
  simp [hvu] at h1

/-- Non-example: on the commutant of the projection onto the line of a unit vector `u` (the
operators that are diagonal for the decomposition into that line and its orthogonal complement)
the vector functional at `u` is not a trace when there is a unit vector orthogonal to `u`: it is
tracial there (see `vectorState_ofCommutant_mul_comm`) but not faithful. -/
theorem not_isTrace_vectorState_ofCommutant {u v : H} (hv : ‖v‖ = 1)
    (huv : inner ℂ u v = 0) :
    ¬ (ofCommutant {InnerProductSpace.rankOne ℂ u u}).IsTrace fun x => inner ℂ u (x u) := by
  intro h
  have hvu : inner ℂ v u = 0 := by rw [← inner_conj_symm, huv, map_zero]
  have hS : ∀ g ∈ ({InnerProductSpace.rankOne ℂ u u} : Set (H →L[ℂ] H)),
      star g ∈ ({InnerProductSpace.rankOne ℂ u u} : Set (H →L[ℂ] H)) := by
    intro g hg
    rw [Set.mem_singleton_iff] at hg ⊢
    rw [hg, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  have hmem : InnerProductSpace.rankOne ℂ v v ∈ ofCommutant {InnerProductSpace.rankOne ℂ u u} := by
    rw [mem_ofCommutant_of_star_mem hS]
    intro g hg
    rw [Set.mem_singleton_iff.1 hg]
    ext w
    simp [InnerProductSpace.rankOne_apply, huv, hvu]
  have h0 := h.eq_zero_of_star_mul_self hmem (by
    simp [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.rankOne_apply, hvu])
  have h1 := congrArg (fun T : H →L[ℂ] H => T v) h0
  simp only [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hv,
    zero_apply] at h1
  have hv0 : v = 0 := by simpa using h1
  rw [hv0, norm_zero] at hv
  exact zero_ne_one hv

/-- On the commutant of the projection onto the line of a unit vector `u`, the vector state at
`u` is tracial. -/
theorem vectorState_ofCommutant_mul_comm {u : H} (hu : ‖u‖ = 1) {x y : H →L[ℂ] H}
    (hx : x ∈ ofCommutant {InnerProductSpace.rankOne ℂ u u})
    (hy : y ∈ ofCommutant {InnerProductSpace.rankOne ℂ u u}) :
    inner ℂ u ((x * y) u) = inner ℂ u ((y * x) u) := by
  have key : ∀ z ∈ ofCommutant {InnerProductSpace.rankOne ℂ u u},
      z u = inner ℂ u (z u) • u := by
    intro z hz
    rw [mem_ofCommutant] at hz
    have h := congrArg (fun T : H →L[ℂ] H => T u) (hz _ rfl).1
    simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K,
      hu] at h
    simpa using h.symm
  rw [mul_apply_eq_comp, mul_apply_eq_comp, key y hy, key x hx, map_smul, map_smul,
    inner_smul_right, inner_smul_right, mul_comm]

/-! ### Factors of type II₁ -/

/-- Example: the von Neumann algebra of the group of all permutations of the natural numbers
is a factor of type II₁. -/
theorem isIIOneFactor_groupVN_perm_nat :
    (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))).IsIIOneFactor :=
  GroupVonNeumann.isIIOneFactor_groupVN_perm_nat

/-- Example: the von Neumann algebra of a nontrivial subgroup all of whose nontrivial conjugacy
classes are infinite is a factor of type II₁. -/
theorem isIIOneFactor_groupVN {G : Type*} [Group G] (Λ : Subgroup G) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g ∈ Λ, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    (GroupVonNeumann.groupVN Λ).IsIIOneFactor :=
  GroupVonNeumann.isIIOneFactor_groupVN Λ hne hICC

open GroupVonNeumann in
/-- Example: the von Neumann algebra of the group of finitary permutations of the natural numbers,
acting on `ℓ²` of that group, is a factor, and the vector state at the identity is a trace
on it. -/
theorem isFactor_and_isTrace_groupVN_finitaryPerm :
    (groupVN (⊤ : Subgroup finitaryPerm)).IsFactorB ∧
      (groupVN (⊤ : Subgroup finitaryPerm)).IsTrace groupTrace := by
  refine ⟨isFactor_groupVN_top_iff.2 fun g hg => ?_, isTrace_groupVN ⊤⟩
  refine Set.Infinite.of_image (Subtype.val : finitaryPerm → Equiv.Perm ℕ)
    ((finitaryPerm_conjClass_infinite (g : Equiv.Perm ℕ) fun h => hg (Subtype.ext h)).mono ?_)
  rintro _ ⟨ρ, hρ, rfl⟩
  exact ⟨⟨ρ, hρ⟩ * g * (⟨ρ, hρ⟩ : finitaryPerm)⁻¹, ⟨⟨ρ, hρ⟩, rfl⟩, rfl⟩

open GroupVonNeumann in
/-- That factor is hyperfinite: it is the closure, in the weak operator topology, of the union of
an increasing sequence of finite-dimensional algebras, spanned by the translations by the
permutations of the numbers below `n`. -/
theorem exists_closure_groupVN_finitaryPerm :
    ∃ A : ℕ → StarSubalgebra ℂ (GroupL2 finitaryPerm →L[ℂ] GroupL2 finitaryPerm),
      Monotone A ∧ (∀ n, FiniteDimensional ℂ (A n)) ∧
        ContinuousLinearMapWOT.ofCLM '' (groupVN (⊤ : Subgroup finitaryPerm) :
            Set (GroupL2 finitaryPerm →L[ℂ] GroupL2 finitaryPerm)) =
          closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n, (A n :
            Set (GroupL2 finitaryPerm →L[ℂ] GroupL2 finitaryPerm))) := by
  have hmono : Monotone fun n => (permBelow n).subgroupOf finitaryPerm :=
    fun _ _ hmn _ hσ => permBelow_mono hmn hσ
  refine ⟨fun n => groupSpan ((permBelow n).subgroupOf finitaryPerm),
    fun _ _ hmn => groupSpan_mono (hmono hmn), fun n => ?_, ?_⟩
  · have : Finite (permBelow n) := finite_permBelow n
    have : Finite ((permBelow n).subgroupOf finitaryPerm) :=
      Finite.of_injective (fun σ => (⟨((σ : finitaryPerm) : Equiv.Perm ℕ), σ.2⟩ : permBelow n))
        fun σ τ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val (p := (· ∈ permBelow n))) h))
    exact finiteDimensional_groupSpan _
  · rw [image_ofCLM_groupVN, coe_groupSpan_eq_iUnion ⊤ _ hmono]
    ext σ
    obtain ⟨n, hn⟩ := σ.2
    exact iff_of_true trivial (Set.mem_iUnion.2 ⟨n, hn⟩)

/-- Non-example (type I): the algebra of all bounded operators on a Hilbert space is never a
factor of type II₁, although it is always a factor. -/
theorem not_isIIOneFactor_allOperators : ¬ (allOperators H).IsIIOneFactor :=
  VonNeumannAlgebra.not_isIIOneFactor_allOperators

/-- Non-example: the scalar operators do not form a factor of type II₁. -/
theorem not_isIIOneFactor_scalarOperators : ¬ (scalarOperators H).IsIIOneFactor := by
  rintro ⟨-, hdim, -⟩
  apply hdim
  have hle : (scalarOperators H).toStarSubalgebra.toSubalgebra.toSubmodule ≤
      Submodule.span ℂ {(1 : H →L[ℂ] H)} := by
    intro x hx
    obtain ⟨c, rfl⟩ := mem_scalarOperators.1 hx
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ {(1 : H →L[ℂ] H)}) :=
    FiniteDimensional.span_singleton ℂ 1
  exact Submodule.finiteDimensional_of_le hle

/-- The von Neumann algebra of a group is a factor exactly when the conjugacy class of every
element other than `1` is infinite. -/
theorem isFactor_groupVN_top_iff {G : Type*} [Group G] :
    (GroupVonNeumann.groupVN (⊤ : Subgroup G)).IsFactorB ↔
      ∀ g : G, g ≠ 1 → {k : G | ∃ h : G, k = h * g * h⁻¹}.Infinite :=
  GroupVonNeumann.isFactor_groupVN_top_iff

/-- Non-example: the von Neumann algebra of a commutative group with more than one element is
not a factor, hence not a factor of type II₁, although it has a trace (and is
infinite-dimensional when the group is infinite). -/
theorem not_isFactor_groupVN_of_comm {G : Type*} [CommGroup G] {g : G} (hg : g ≠ 1) :
    ¬ (GroupVonNeumann.groupVN (⊤ : Subgroup G)).IsFactorB := by
  intro h
  have h1 : GroupVonNeumann.leftRegular G g ∈ GroupVonNeumann.groupVN (⊤ : Subgroup G) :=
    GroupVonNeumann.leftRegular_mem_groupVN (Subgroup.mem_top g)
  have h2 : GroupVonNeumann.leftRegular G g ∈
      (GroupVonNeumann.groupVN (⊤ : Subgroup G)).commutant := by
    rw [mem_commutant_iff]
    intro x hx
    rw [GroupVonNeumann.mem_groupVN_iff] at hx
    refine (hx _ fun k _ => ?_).symm
    rw [← GroupVonNeumann.leftRegular_mul, ← GroupVonNeumann.leftRegular_mul, mul_comm]
  obtain ⟨c, hc⟩ := h _ h1 h2
  have h3 := congrArg (fun T : GroupVonNeumann.GroupL2 G →L[ℂ] GroupVonNeumann.GroupL2 G =>
    T (GroupVonNeumann.delta 1) g) hc
  simp only [GroupVonNeumann.leftRegular_delta, mul_one, smul_apply, one_apply_eq_self] at h3
  rw [GroupVonNeumann.delta_apply_self] at h3
  have h4 : (c • (GroupVonNeumann.delta (1 : G) : GroupVonNeumann.GroupL2 G)) g = 0 := by
    change c • ((GroupVonNeumann.delta (1 : G) : GroupVonNeumann.GroupL2 G) g) = 0
    rw [GroupVonNeumann.delta_apply_ne hg, smul_zero]
  rw [h4] at h3
  exact one_ne_zero h3

/-- Non-example: the von Neumann algebra of the integers is infinite-dimensional and has a trace,
but it is not a factor of type II₁. -/
theorem not_isIIOneFactor_groupVN_int :
    ¬ (GroupVonNeumann.groupVN (⊤ : Subgroup (Multiplicative ℤ))).IsIIOneFactor := by
  rintro ⟨h, -⟩
  refine not_isFactor_groupVN_of_comm (g := Multiplicative.ofAdd (1 : ℤ)) ?_ h
  intro h1
  have := congrArg Multiplicative.toAdd h1
  simp at this

/-- A factor of type II₁ acts on an infinite-dimensional Hilbert space. -/
theorem IsIIOneFactor.not_finiteDimensional (hM : M.IsIIOneFactor) :
    ¬ FiniteDimensional ℂ H := by
  intro hH
  apply hM.2.1
  have h : FiniteDimensional ℂ (H →L[ℂ] H) :=
    LinearEquiv.finiteDimensional (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := H) (F' := H))
  exact FiniteDimensional.of_injective M.toStarSubalgebra.toSubalgebra.toSubmodule.subtype
    Subtype.val_injective

/-- A factor of type II₁ is finite: its isometries are unitary. -/
theorem IsIIOneFactor.isometry_unitary (hM : M.IsIIOneFactor) {v : H →L[ℂ] H} (hv : v ∈ M)
    (h : star v * v = 1) : v * star v = 1 := by
  obtain ⟨-, -, τ, hτ⟩ := hM
  exact hτ.mul_star_eq_one_of_star_mul_eq_one hv h

/-- A factor of type II₁ has exactly one trace, as far as its values on the factor go. -/
theorem IsIIOneFactor.trace_unique (hM : M.IsIIOneFactor) {τ τ' : (H →L[ℂ] H) → ℂ}
    (hτ : M.IsTrace τ) (hτ' : M.IsTrace τ') {a : H →L[ℂ] H} (ha : a ∈ M) : τ' a = τ a :=
  VonNeumannAlgebra.IsTrace.eq_of_isFactor hM.1 hτ hτ' ha

/-- A factor of type II₁ is not the algebra of all operators. -/
theorem IsIIOneFactor.ne_allOperators (hM : M.IsIIOneFactor) : M ≠ allOperators H := by
  rintro rfl
  exact VonNeumannAlgebra.not_isIIOneFactor_allOperators hM

/-! ### Concrete instances on `ℂ²` and on `ℓ²` -/

/-- The algebra of all `2 × 2` matrices, acting on `ℂ²`, is a factor. -/
theorem isFactor_allOperators_two : (allOperators (EuclideanSpace ℂ (Fin 2))).IsFactorB :=
  VonNeumannAlgebra.isFactor_allOperators

/-- Half the matrix trace is a trace on the algebra of all operators on `ℂ²`. -/
theorem isTrace_half_trace_two :
    (allOperators (EuclideanSpace ℂ (Fin 2))).IsTrace
      fun x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) =>
        (1 / 2 : ℂ) * LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
          (x : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  have h := isTrace_allOperators_normalizedTrace (H := EuclideanSpace ℂ (Fin 2))
  have he : normalizedTrace (EuclideanSpace ℂ (Fin 2)) =
      fun x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) =>
        (1 / 2 : ℂ) * LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
          (x : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    funext x
    rw [normalizedTrace]
    simp
  rwa [he] at h

/-- The vector state at the first basis vector is not a trace on the diagonal operators on `ℂ²`:
it is not faithful. -/
theorem not_isTrace_vectorState_diagonal :
    ¬ (ofCommutant {InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))}).IsTrace fun x =>
        inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
          (x (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) := by
  apply not_isTrace_vectorState_ofCommutant (v := EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
  · simp
  · simp [EuclideanSpace.inner_single_left]

/-- The weighted trace with weights `2/3` and `1/3` on `ℂ²` is a faithful normal state on the
algebra of all operators, but it is not a trace: it is not tracial. -/
theorem not_isTrace_weighted_two :
    ¬ (allOperators (EuclideanSpace ℂ (Fin 2))).IsTrace fun x =>
      (2 / 3 : ℂ) * inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
          (x (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) +
        (1 / 3 : ℂ) * inner ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
          (x (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) := by
  intro h
  have h1 := h.mul_comm
    (mem_allOperators (InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))))
    (mem_allOperators (InnerProductSpace.rankOne ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))))
  simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, inner_smul_right,
    EuclideanSpace.inner_single_left, PiLp.single_apply] at h1
  norm_num at h1

/-- The space `ℓ²` of square-summable sequences is infinite-dimensional. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) := by
  intro h
  have hb : Orthonormal ℂ fun n : ℕ => (lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have := hb.linearIndependent.finite
  exact not_finite ℕ

/-- The scalar operators on `ℓ²` do not form a factor of type II₁, although the Hilbert space is
infinite-dimensional and they form a factor with a trace. -/
theorem not_isIIOneFactor_scalarOperators_l2 :
    ¬ (scalarOperators (lp (fun _ : ℕ => ℂ) 2)).IsIIOneFactor :=
  not_isIIOneFactor_scalarOperators

/-- The algebra of all bounded operators on `ℓ²` is an infinite-dimensional factor but not a
factor of type II₁: it has no trace. -/
theorem not_isIIOneFactor_allOperators_l2 :
    ¬ (allOperators (lp (fun _ : ℕ => ℂ) 2)).IsIIOneFactor :=
  VonNeumannAlgebra.not_isIIOneFactor_allOperators

/-! ### The diagonal operators on `ℓ²`: a trace on an algebra that is not a factor -/

/-- Example: on the commutative algebra of diagonal operators on `ℓ²`, the weighted sum
`x ↦ ∑ (16/25) (9/25)^n ⟪e_n, x e_n⟫` of the diagonal entries is a trace. -/
theorem isTrace_diagonal_geomState :
    (DiagonalOperators.diagonal ℕ).IsTrace DiagonalOperators.geomState := by
  refine ⟨⟨DiagonalOperators.geomVec, DiagonalOperators.summable_norm_sq_geomVec,
    fun x _ => rfl⟩, DiagonalOperators.geomState_one, fun x hx y hy => ?_,
    fun x _ h => DiagonalOperators.eq_zero_of_geomState_star_mul_self h⟩
  rw [DiagonalOperators.mul_comm_of_mem_diagonal hx hy]

/-- Normality as countable additivity: for every trace on the diagonal operators on `ℓ²`, the
traces of the coordinate projections add up to `1`, the trace of the identity. -/
theorem hasSum_trace_diagonal
    (φ : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) → ℂ)
    (hφ : (DiagonalOperators.diagonal ℕ).IsTrace φ) :
    HasSum (fun n => φ (DiagonalOperators.coordProj ℕ n)) 1 := by
  obtain ⟨⟨ξ, hξ, hval⟩, h1, -⟩ := hφ
  have hrow : ∀ k, HasSum (fun n => ‖ξ k n‖ ^ 2) (‖ξ k‖ ^ 2) := by
    intro k
    have h : HasSum (fun n => ((‖ξ k n‖ ^ 2 : ℝ) : ℂ)) ((‖ξ k‖ ^ 2 : ℝ) : ℂ) := by
      simpa [inner_self_eq_norm_sq_to_K] using lp.hasSum_inner (𝕜 := ℂ) (ξ k) (ξ k)
    exact Complex.hasSum_ofReal.1 h
  have hsum : Summable fun p : ℕ × ℕ => ‖ξ p.1 p.2‖ ^ 2 := by
    rw [summable_prod_of_nonneg fun p => sq_nonneg _]
    refine ⟨fun k => (hrow k).summable, ?_⟩
    simpa only [(hrow _).tsum_eq] using hξ
  have htot : ∑' k, ‖ξ k‖ ^ 2 = 1 := by
    have h := hval 1 (one_mem _)
    rw [h1] at h
    have h3 : ((∑' k, ‖ξ k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_tsum, h]
      refine tsum_congr fun k => ?_
      rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K]
      norm_cast
    exact_mod_cast h3
  have hall : HasSum (fun p : ℕ × ℕ => ‖ξ p.1 p.2‖ ^ 2) 1 := by
    have h := hsum.hasSum
    rw [hsum.tsum_prod] at h
    simpa only [(hrow _).tsum_eq, htot] using h
  have hswap : HasSum (fun p : ℕ × ℕ => ‖ξ p.2 p.1‖ ^ 2) 1 :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hall
  have hreal : HasSum (fun n => ∑' k, ‖ξ k n‖ ^ 2) 1 :=
    hswap.prod_fiberwise fun n => (hswap.summable.prod_factor n).hasSum
  have hφn : ∀ n, φ (DiagonalOperators.coordProj ℕ n) = ((∑' k, ‖ξ k n‖ ^ 2 : ℝ) : ℂ) := by
    intro n
    rw [hval _ (DiagonalOperators.coordProj_mem_diagonal n), Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [DiagonalOperators.coordProj_apply, inner_smul_right, lp.inner_single_right]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hφn]
  have h := Complex.hasSum_ofReal.2 hreal
  rwa [Complex.ofReal_one] at h

/-- The diagonal operators on `ℓ²` form an infinite-dimensional algebra. -/
theorem not_finiteDimensional_diagonal_l2 :
    ¬ FiniteDimensional ℂ (DiagonalOperators.diagonal ℕ).toStarSubalgebra :=
  DiagonalOperators.not_finiteDimensional_diagonal

/-- The diagonal operators on `ℓ²` do not form a factor: the first coordinate projection lies in
the centre and is not a scalar. -/
theorem not_isFactor_diagonal_l2 : ¬ (DiagonalOperators.diagonal ℕ).IsFactorB := by
  intro h
  obtain ⟨c, hc⟩ := h _ (DiagonalOperators.coordProj_mem_diagonal 0) (by
    rw [mem_commutant_iff]
    intro g hg
    exact DiagonalOperators.mul_comm_of_mem_diagonal hg
      (DiagonalOperators.coordProj_mem_diagonal 0))
  have h0 := congrArg (fun T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 =>
    T (lp.single 2 1 (1 : ℂ)) 1) hc
  have h1 := congrArg (fun T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 =>
    T (lp.single 2 0 (1 : ℂ)) 0) hc
  simp [DiagonalOperators.coordProj_apply] at h0 h1
  rw [← h0] at h1
  exact one_ne_zero h1

/-- The diagonal operators on `ℓ²` are infinite-dimensional and carry a trace, yet they are not a
factor of type II₁, because they are not a factor. -/
theorem not_isIIOneFactor_diagonal_l2 : ¬ (DiagonalOperators.diagonal ℕ).IsIIOneFactor :=
  fun h => not_isFactor_diagonal_l2 h.1

/-! ### The direct sum of all matrix algebras: a trace that needs infinitely many vectors -/

/-- Example: on the square-summable functions of the pairs `(n, i)` with `i ≤ n`, the operators that
keep the functions on each block `n` form the direct sum of all matrix algebras. The sum of their
diagonal entries, with weight `(9/16) (1/4)^n` on the block `n`, is a trace. Infinitely many vectors
are needed: the block `n` alone needs `n + 1`. -/
theorem isTrace_matrixBlocks :
    (ofCommutant (Set.range fun n : ℕ => ∑ i : Fin (n + 1),
      DiagonalOperators.coordProj (Σ n : ℕ, Fin (n + 1)) ⟨n, i⟩)).IsTrace fun x =>
        ∑' p : Σ n : ℕ, Fin (n + 1), 9 / 16 * (1 / 4) ^ p.1 *
          inner ℂ (lp.single 2 p (1 : ℂ)) (x (lp.single 2 p (1 : ℂ))) := by
  -- the weights add up to `1`
  have hone : HasSum (fun p : Σ n : ℕ, Fin (n + 1) => (9 / 16 * (1 / 4) ^ p.1 : ℝ)) 1 := by
    have hfib : ∀ n : ℕ, HasSum (fun _ : Fin (n + 1) => (9 / 16 * (1 / 4) ^ n : ℝ))
        (9 / 16 * (((n + 1).choose 1 : ℕ) * (1 / 4) ^ n)) := fun n => by
      convert hasSum_fintype fun _ : Fin (n + 1) => (9 / 16 * (1 / 4) ^ n : ℝ) using 1
      simp
      ring
    have hblock : HasSum
        (fun n : ℕ => (9 / 16 * (((n + 1).choose 1 : ℕ) * (1 / 4) ^ n) : ℝ)) 1 := by
      have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := (1 / 4 : ℝ))
        (by norm_num)).mul_left (9 / 16)
      norm_num at h ⊢
      exact h
    have hs : Summable fun p : Σ n : ℕ, Fin (n + 1) => (9 / 16 * (1 / 4) ^ p.1 : ℝ) := by
      rw [summable_sigma_of_nonneg fun p => by positivity]
      refine ⟨fun n => (hfib n).summable, ?_⟩
      simpa only [(hfib _).tsum_eq] using hblock.summable
    have h := hs.hasSum
    rwa [(h.sigma hfib).unique hblock] at h
  -- the elements of the algebra keep the blocks
  have hmem : ∀ x ∈ ofCommutant (Set.range fun n : ℕ => ∑ i : Fin (n + 1),
      DiagonalOperators.coordProj (Σ n : ℕ, Fin (n + 1)) ⟨n, i⟩), ∀ (n : ℕ) (i : Fin (n + 1)),
      x (lp.single 2 ⟨n, i⟩ (1 : ℂ)) = ∑ j : Fin (n + 1),
        x (lp.single 2 ⟨n, i⟩ (1 : ℂ)) ⟨n, j⟩ •
          (lp.single 2 ⟨n, j⟩ (1 : ℂ) : lp (fun _ : Σ n : ℕ, Fin (n + 1) => ℂ) 2) := by
    intro x hx n i
    have h := congrArg (fun T => T (lp.single 2 ⟨n, i⟩ (1 : ℂ)))
      ((mem_ofCommutant.1 hx) _ ⟨n, rfl⟩).1
    simp only [mul_apply_eq_comp, sum_apply, DiagonalOperators.coordProj_apply] at h
    rw [h, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  -- the diagonal entries are bounded
  have hsum : ∀ x : lp (fun _ : Σ n : ℕ, Fin (n + 1) => ℂ) 2 →L[ℂ]
      lp (fun _ : Σ n : ℕ, Fin (n + 1) => ℂ) 2, Summable fun p : Σ n : ℕ, Fin (n + 1) =>
        (9 / 16 * (1 / 4) ^ p.1 * inner ℂ (lp.single 2 p (1 : ℂ)) (x (lp.single 2 p (1 : ℂ))) :
          ℂ) := fun x => by
    refine Summable.of_norm_bounded (hone.summable.mul_right ‖x‖) fun p => ?_
    rw [norm_mul]
    refine mul_le_mul (le_of_eq ?_) ?_ (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_pow]
      norm_num
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [DiagonalOperators.norm_single_one, one_mul]
      simpa [DiagonalOperators.norm_single_one] using x.le_opNorm (lp.single 2 p (1 : ℂ))
  -- the functional is a sum of vector functionals
  have hweight : ∀ n : ℕ, (3 / 4 * (1 / 2) ^ n : ℝ) ^ 2 = 9 / 16 * (1 / 4) ^ n := fun n => by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  refine ⟨⟨Function.extend Encodable.encode (fun p : Σ n : ℕ, Fin (n + 1) =>
    ((3 / 4 * (1 / 2) ^ p.1 : ℝ) : ℂ) • lp.single 2 p (1 : ℂ)) 0, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have hnorm : (fun k => ‖Function.extend Encodable.encode (fun p : Σ n : ℕ, Fin (n + 1) =>
        ((3 / 4 * (1 / 2) ^ p.1 : ℝ) : ℂ) • (lp.single 2 p (1 : ℂ) : lp (fun _ => ℂ) 2)) 0 k‖ ^ 2) =
        Function.extend Encodable.encode (fun p : Σ n : ℕ, Fin (n + 1) =>
          (9 / 16 * (1 / 4) ^ p.1 : ℝ)) 0 := by
      funext k
      rw [Function.apply_extend fun v : lp (fun _ : Σ n : ℕ, Fin (n + 1) => ℂ) 2 => ‖v‖ ^ 2]
      congr 1
      · funext p
        rw [Function.comp_apply, norm_smul, DiagonalOperators.norm_single_one, mul_one,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, hweight]
      · funext j
        simp
    rw [hnorm]
    exact ((hasSum_extend_zero Encodable.encode_injective).2 hone).summable
  · intro x _
    have hval : (fun k => inner ℂ (Function.extend Encodable.encode
        (fun p : Σ n : ℕ, Fin (n + 1) => ((3 / 4 * (1 / 2) ^ p.1 : ℝ) : ℂ) •
          (lp.single 2 p (1 : ℂ) : lp (fun _ => ℂ) 2)) 0 k)
        (x (Function.extend Encodable.encode (fun p : Σ n : ℕ, Fin (n + 1) =>
          ((3 / 4 * (1 / 2) ^ p.1 : ℝ) : ℂ) • (lp.single 2 p (1 : ℂ) : lp (fun _ => ℂ) 2)) 0 k))) =
        Function.extend Encodable.encode (fun p : Σ n : ℕ, Fin (n + 1) => 9 / 16 * (1 / 4) ^ p.1 *
          inner ℂ (lp.single 2 p (1 : ℂ)) (x (lp.single 2 p (1 : ℂ)))) 0 := by
      funext k
      rw [Function.apply_extend fun v : lp (fun _ : Σ n : ℕ, Fin (n + 1) => ℂ) 2 =>
        inner ℂ v (x v)]
      congr 1
      · funext p
        rw [Function.comp_apply, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
          Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two, hweight]
        push_cast
        rfl
      · funext j
        simp
    rw [hval, tsum_extend_zero Encodable.encode_injective]
  · have h := Complex.hasSum_ofReal.2 hone
    rw [Complex.ofReal_one] at h
    refine (tsum_congr fun p => ?_).trans h.tsum_eq
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, DiagonalOperators.norm_single_one]
    push_cast
    ring
  · intro x hx y hy
    beta_reduce
    rw [(hsum _).tsum_sigma, (hsum _).tsum_sigma]
    refine tsum_congr fun n => ?_
    rw [tsum_fintype, tsum_fintype]
    dsimp only
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    have hexp : ∀ x ∈ ofCommutant (Set.range fun n : ℕ => ∑ i : Fin (n + 1),
        DiagonalOperators.coordProj (Σ n : ℕ, Fin (n + 1)) ⟨n, i⟩),
        ∀ y ∈ ofCommutant (Set.range fun n : ℕ => ∑ i : Fin (n + 1),
          DiagonalOperators.coordProj (Σ n : ℕ, Fin (n + 1)) ⟨n, i⟩), ∀ i : Fin (n + 1),
        inner ℂ (lp.single 2 ⟨n, i⟩ (1 : ℂ)) ((x * y) (lp.single 2 ⟨n, i⟩ (1 : ℂ))) =
          ∑ j : Fin (n + 1), y (lp.single 2 ⟨n, i⟩ (1 : ℂ)) ⟨n, j⟩ *
            x (lp.single 2 ⟨n, j⟩ (1 : ℂ)) ⟨n, i⟩ := by
      intro x hx y hy i
      conv_lhs => rw [mul_apply_eq_comp, hmem y hy n i, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, inner_smul_right, lp.inner_single_left]
      simp
    rw [Finset.sum_congr rfl fun i _ => hexp x hx y hy i,
      Finset.sum_congr rfl fun i _ => hexp y hy x hx i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro x _ h
    have h1 : (∑' p : Σ n : ℕ, Fin (n + 1), (9 / 16 * (1 / 4) ^ p.1 *
        ‖x (lp.single 2 p (1 : ℂ))‖ ^ 2 : ℝ)) = 0 := by
      rw [← Complex.ofReal_eq_zero, Complex.ofReal_tsum, ← h]
      refine tsum_congr fun p => ?_
      rw [DiagonalOperators.inner_single_star_mul_self]
      push_cast
      ring
    have hs := hsum (star x * x)
    simp only [DiagonalOperators.inner_single_star_mul_self] at hs
    have hs' : Summable fun p : Σ n : ℕ, Fin (n + 1) => (9 / 16 * (1 / 4) ^ p.1 *
        ‖x (lp.single 2 p (1 : ℂ))‖ ^ 2 : ℝ) := by
      rw [← Complex.summable_ofReal]
      refine hs.congr fun p => ?_
      push_cast
      ring
    have hzero := (hasSum_zero_iff_of_nonneg fun p => by positivity).1 (h1 ▸ hs'.hasSum)
    refine DiagonalOperators.ext_single fun p => ?_
    have hp := congrFun hzero p
    have hpos : (9 / 16 * (1 / 4) ^ p.1 : ℝ) ≠ 0 := by positivity
    simpa [hpos] using hp

/-! ### The same notions in the form of closed sets of operators -/

/-- A von Neumann algebra is a factor exactly when it is one in the sense of
`VonNeumannAlgebra.IsFactor`, where the intersection with the commutant is the set of scalars. -/
theorem isFactorB_iff_isFactor (M : VonNeumannAlgebra H) : M.IsFactorB ↔ M.IsFactor :=
  isFactor_iff_isFactorB.symm

/-- The tracial states of a factor, weakly continuous functionals on the algebra alone, are the
restrictions of its traces. -/
theorem IsFactorB.isTracialState_iff {M : VonNeumannAlgebra H} (hM : M.IsFactorB)
    (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ) :
    M.IsTracialState τ ↔
      ∃ τ' : (H →L[ℂ] H) → ℂ, M.IsTrace τ' ∧ ∀ x : M.toStarSubalgebra, τ' x = τ x := by
  refine ⟨fun h => h.exists_isTrace, fun ⟨τ', hτ', hval⟩ => ?_⟩
  obtain ⟨σ, hσ, hσ'⟩ := hM.exists_isTracialState_of_isTrace hτ'
  rwa [LinearMap.ext fun x => (hval x).symm.trans (hσ' x).symm]

/-- On a separable Hilbert space the factors of type II₁ are those of
`VonNeumannAlgebra.IsTypeIIOne`: the factors, neither of type I nor of type III, that have a
tracial state. -/
theorem isIIOneFactor_iff_isTypeIIOne [hH : TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) : M.IsIIOneFactor ↔ M.IsTypeIIOne :=
  ⟨fun h => isTypeIIOne_iff_separableSpace_and_isIIOneFactor.2 ⟨hH, h⟩,
    fun h => (isTypeIIOne_iff_separableSpace_and_isIIOneFactor.1 h).2⟩

end FactorSanity

end VonNeumannAlgebra
