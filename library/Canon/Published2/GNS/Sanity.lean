import Canon.Algebra.Star.TracialState
import Canon.Analysis.CStarAlgebra.Representation
import Canon.Lemmas.Links2.GNS.CStarAlgebra
import Canon.Published2.GNS
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Tests for the Gelfand–Naimark–Segal construction
-/

namespace Published2.GNSTest

universe u

open scoped ComplexOrder InnerProductSpace ComplexConjugate
open MulOpposite

/-! ### Characterisation by a cyclic vector -/

section Representation

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem inner_apply_apply {f : A →ₗ[ℂ] ℂ} {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
    (h : π.IsGNSTriple f Ω) (a b : A) : ⟪π a Ω, π b Ω⟫_ℂ = f (star a * b) := by
  rw [← h.inner_apply, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
    mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]

variable [StarModule ℂ A] (φ : AdmissibleFunctional A)

/-- The class of the unit is a cyclic vector, and its vector functional is `φ`. -/
theorem isGNSTriple : φ.leftMul.IsGNSTriple φ.toLinearMap (φ.toL2 1) where
  inner_apply a := by simp
  denseRange := by simpa using φ.denseRange_toL2

/-- The Hilbert space, its representation and its cyclic vector are unique up to a unitary. -/
theorem exists_unitary (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) (h : π.IsGNSTriple φ.toLinearMap Ω) :
    ∃ U : φ.L2 ≃ₗᵢ[ℂ] H, (∀ a, U (φ.toL2 a) = π a Ω) ∧ ∀ a x, U (φ.leftMul a x) = π a (U x) := by
  let v : A →ₗ[ℂ] H := (ContinuousLinearMap.apply ℂ H Ω).toLinearMap ∘ₗ π.toLinearMap
  have hv : ∀ a, ‖v (LinearEquiv.refl ℂ A a)‖ = ‖φ.toL2 a‖ := fun a => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj, φ.norm_toL2_sq,
      ← inner_apply_apply h, inner_self_eq_norm_sq_to_K]
    simp [v]
  let U := (LinearEquiv.refl ℂ A).extendOfIsometry φ.toL2 v φ.denseRange_toL2 h.denseRange hv
  have hU : ∀ a, U (φ.toL2 a) = π a Ω :=
    LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ A) φ.toL2 v φ.denseRange_toL2
      h.denseRange hv
  refine ⟨U, hU, fun a x => ?_⟩
  refine φ.denseRange_toL2.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  rw [φ.leftMul_toL2, hU, hU, map_mul, mul_apply_eq_comp]

/-- The functionals with a representation by bounded operators are the admissible ones. -/
theorem exists_admissible_iff (f : A →ₗ[ℂ] ℂ) :
    (∃ φ : AdmissibleFunctional A, φ.toLinearMap = f) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H), π.IsGNSTriple f Ω := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.L2, _, _, inferInstance, φ.leftMul, φ.toL2 1, isGNSTriple φ⟩
  · rintro ⟨H, _, _, _, π, Ω, h⟩
    have hn : ∀ a, f (star a * a) = ((‖π a Ω‖ ^ 2 : ℝ) : ℂ) := fun a => by
      rw [← inner_apply_apply h, inner_self_eq_norm_sq_to_K]
      norm_cast
    refine ⟨⟨f, fun a => ?_, fun a => ⟨‖π a‖ ^ 2, fun b => ?_⟩⟩, rfl⟩
    · rw [hn]
      exact Complex.zero_le_real.2 (sq_nonneg _)
    · rw [hn, hn, ← Complex.ofReal_mul, Complex.real_le_real, ← mul_pow, map_mul]
      gcongr
      exact (π a).le_opNorm _

/-- Exactly the elements of length zero become zero. -/
theorem toL2_eq_zero_iff (a : A) : φ.toL2 a = 0 ↔ φ (star a * a) = 0 := by
  rw [← φ.inner_toL2, inner_self_eq_zero]

end Representation

/-! ### Right multiplications -/

section Trace

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (τ : TracialState A)

/-- The tracial state is faithful (`LinearMap.IsFaithfulTracialState`) exactly when the algebra
embeds in its Hilbert space. -/
theorem isFaithfulTracialState_iff :
    τ.toLinearMap.IsFaithfulTracialState ↔ Function.Injective τ.toL2 := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h a ha => ?_, fun h => ⟨τ.map_one, τ.map_mul_comm, fun a => ?_, fun a ha => ?_⟩⟩
  · by_contra h0
    exact (h.2.2.2 a h0).ne' ((toL2_eq_zero_iff _ a).1 ha)
  · simpa using (τ.conj_apply a 1).symm
  · exact (τ.nonneg a).lt_of_ne' fun h0 => ha (h a ((toL2_eq_zero_iff _ a).2 h0))

/-- Left and right multiplications commute. -/
theorem leftMul_comm_rightMul (a b : A) (x : τ.L2) :
    τ.leftMul a ((τ.rightMul b).unop x) = (τ.rightMul b).unop (τ.leftMul a x) := by
  refine τ.denseRange_toL2.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun c => ?_
  simp [mul_assoc]

/-- Right multiplication by `b` is `J b* J`, where `J` is the antiunitary that extends the
involution of the algebra. -/
theorem exists_conjugation : ∃ J : τ.L2 ≃ₛₗᵢ[starRingEnd ℂ] τ.L2,
    (∀ a, J (τ.toL2 a) = τ.toL2 (star a)) ∧
      ∀ b x, (τ.rightMul b).unop x = J (τ.leftMul (star b) (J x)) := by
  have hv : ∀ a, ‖τ.toL2 (starLinearEquiv ℂ a)‖ = ‖τ.toL2 a‖ := fun a => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj, τ.norm_toL2_sq,
      τ.norm_toL2_sq, starLinearEquiv_apply, star_star]
    exact τ.map_mul_comm a (star a)
  let J := (starLinearEquiv ℂ (A := A)).extendOfIsometry τ.toL2 τ.toL2 τ.denseRange_toL2
    τ.denseRange_toL2 hv
  have hJ : ∀ a, J (τ.toL2 a) = τ.toL2 (star a) :=
    LinearEquiv.extendOfIsometry_eq (starLinearEquiv ℂ (A := A)) τ.toL2 τ.toL2 τ.denseRange_toL2
      τ.denseRange_toL2 hv
  refine ⟨J, hJ, fun b x => ?_⟩
  refine τ.denseRange_toL2.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  simp [hJ]

/-- The class of the unit is a unit vector. -/
theorem norm_toL2_one : ‖τ.toL2 1‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.ofReal_inj, τ.norm_toL2_sq]
  simp [τ.map_one]

/-- A faithful trace embeds the algebra in the Hilbert space and in its operators. -/
theorem injective_of_faithful (h : ∀ a, τ (star a * a) = 0 → a = 0) :
    Function.Injective τ.toL2 ∧ Function.Injective τ.leftMul := by
  have h₁ : Function.Injective τ.toL2 := (injective_iff_map_eq_zero _).2 fun a ha =>
    h a ((toL2_eq_zero_iff τ.toAdmissibleFunctional a).1 ha)
  refine ⟨h₁, fun a b hab => h₁ ?_⟩
  simpa using congrArg (fun T => T (τ.toL2 1)) hab

end Trace

/-! ### Positive functionals on C*-algebras -/

section CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ)

/-- On a C*-algebra the construction agrees with that of Mathlib. -/
theorem exists_unitary_gns (φ : AdmissibleFunctional A) (hφ : φ.toLinearMap = f.toLinearMap) :
    ∃ U : φ.L2 ≃ₗᵢ[ℂ] f.GNS, (∀ a, U (φ.toL2 a) = f.toPreGNS a) ∧
      ∀ a x, U (φ.leftMul a x) = f.gnsStarAlgHom a (U x) := by
  have h : ∀ a, f.gnsStarAlgHom a (f.toPreGNS 1) = f.toPreGNS a := fun a => by simp
  obtain ⟨U, hU, hU'⟩ := exists_unitary φ f.gnsStarAlgHom (f.toPreGNS 1) {
    inner_apply a := by
      rw [h, UniformSpace.Completion.inner_coe, f.preGNS_inner_def, hφ]
      simp
    denseRange := by
      simp only [h]
      exact UniformSpace.Completion.denseRange_coe (α := f.PreGNS) }
  exact ⟨U, fun a => (hU a).trans (h a), hU'⟩

end CStarAlgebra

/-! ### Matrices -/

section Matrix

open scoped Matrix.Norms.L2Operator

/-- The normalised trace of square matrices. -/
noncomputable def matrixTrace (n : ℕ) [NeZero n] : TracialState (Matrix (Fin n) (Fin n) ℂ) where
  toAdmissibleFunctional := .ofCStarAlgebra ((n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ) fun a =>
    mul_nonneg (by simp) (Matrix.posSemidef_conjTranspose_mul_self a).trace_nonneg
  map_one := by simp [AdmissibleFunctional.ofCStarAlgebra, NeZero.ne]
  map_mul_comm a b := by simp [AdmissibleFunctional.ofCStarAlgebra, Matrix.trace_mul_comm a b]

variable (n : ℕ) [NeZero n]

theorem matrixTrace_apply (a : Matrix (Fin n) (Fin n) ℂ) :
    matrixTrace n a = (n : ℂ)⁻¹ * a.trace := rfl

theorem matrixTrace_faithful (a : Matrix (Fin n) (Fin n) ℂ) (h : matrixTrace n (star a * a) = 0) :
    a = 0 := by
  rw [matrixTrace_apply, mul_eq_zero_iff_left (by simp [NeZero.ne]), Matrix.star_eq_conjTranspose,
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at h
  exact h

/-- The Hilbert space of a faithful functional on a finite-dimensional algebra is that algebra. -/
theorem surjective_toL2 {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [FiniteDimensional ℂ A] (φ : AdmissibleFunctional A) : Function.Surjective φ.toL2 := by
  rw [← LinearMap.range_eq_top]
  have h := (LinearMap.range φ.toL2).closed_of_finiteDimensional
  have h' : (LinearMap.range φ.toL2 : Set φ.L2) = Set.univ := by
    rw [← h.closure_eq]
    exact φ.denseRange_toL2.closure_range
  exact SetLike.coe_injective h'

/-- The Hilbert space of the trace of `n × n` matrices has dimension `n ^ 2`. -/
theorem finrank_matrixTrace : Module.finrank ℂ (matrixTrace n).L2 = n ^ 2 := by
  rw [← (LinearEquiv.ofBijective (matrixTrace n).toL2
    ⟨(injective_of_faithful _ (matrixTrace_faithful n)).1, surjective_toL2 _⟩).finrank_eq,
    Module.finrank_matrix, Module.finrank_self]
  simp [sq]

/-- The upper left entry of a `2 × 2` matrix, as an admissible functional. -/
noncomputable def corner : AdmissibleFunctional (Matrix (Fin 2) (Fin 2) ℂ) :=
  .ofCStarAlgebra (Matrix.entryLinearMap ℂ ℂ 0 0) fun a =>
    (Matrix.posSemidef_conjTranspose_mul_self a).diag_nonneg

/-- The involution is applied to the first argument of the pre-inner product. -/
theorem corner_preInner : corner.preInner.inner !![0, 1; 0, 0] !![0, 1; 0, 0] = 0 ∧
    corner.preInner.inner !![0, 0; 1, 0] !![0, 0; Complex.I, 0] = Complex.I := by
  have h (a b : Matrix (Fin 2) (Fin 2) ℂ) : corner.preInner.inner a b = (star a * b) 0 0 := rfl
  rw [h, h]
  simp [Matrix.mul_apply]

/-- The upper left entry is no trace. -/
theorem corner_not_tracial :
    ¬∃ τ : TracialState (Matrix (Fin 2) (Fin 2) ℂ), τ.toAdmissibleFunctional = corner := by
  rintro ⟨τ, hτ⟩
  have := τ.map_mul_comm !![0, 1; 0, 0] !![0, 0; 1, 0]
  rw [hτ] at this
  simp [corner, AdmissibleFunctional.ofCStarAlgebra] at this

/-- Twice the normalised trace is no tracial state. -/
theorem two_smul_not_tracial : ¬∃ τ : TracialState ℂ, ∀ z, τ z = 2 * z := by
  rintro ⟨τ, hτ⟩
  simpa [hτ] using τ.map_one

end Matrix

/-! ### A functional that is not faithful -/

/-- The first coordinate on `ℂ × ℂ`. -/
noncomputable def firstCoordinate : TracialState (ℂ × ℂ) where
  toAdmissibleFunctional := .ofCStarAlgebra (LinearMap.fst ℂ ℂ ℂ) fun a => star_mul_self_nonneg a.1
  map_one := rfl
  map_mul_comm a b := mul_comm a.1 b.1

/-- The second coordinate dies in the Hilbert space, which is a line. -/
theorem firstCoordinate_toL2 (a : ℂ × ℂ) :
    firstCoordinate.toL2 a = a.1 • firstCoordinate.toL2 1 := by
  rw [← sub_eq_zero, ← map_smul, ← map_sub]
  refine (toL2_eq_zero_iff _ _).2 (mul_eq_zero_of_right _ ?_)
  simp

/-! ### A positive functional that is not admissible -/

section Unbounded

open Asymptotics Filter

theorem isBigO_pow_of_le {k l : ℕ} (h : k ≤ l) :
    (fun n : ℕ => (n + 1 : ℝ) ^ k) =O[atTop] fun n : ℕ => (n + 1 : ℝ) ^ l :=
  IsBigO.of_bound 1 <| .of_forall fun n => by
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by simp) h

/-- The sequences of polynomial growth. -/
def polynomialGrowth : StarSubalgebra ℂ (ℕ → ℂ) where
  carrier := {f | ∃ k : ℕ, f =O[atTop] fun n => (n + 1 : ℝ) ^ k}
  mul_mem' := fun ⟨k, hk⟩ ⟨l, hl⟩ => ⟨k + l, (hk.mul hl).congr_right fun n => (pow_add _ k l).symm⟩
  add_mem' := fun ⟨k, hk⟩ ⟨l, hl⟩ => ⟨max k l,
    (hk.trans (isBigO_pow_of_le (le_max_left k l))).add
      (hl.trans (isBigO_pow_of_le (le_max_right k l)))⟩
  algebraMap_mem' c := ⟨0, (isBigO_const_const c one_ne_zero atTop).congr_right fun n =>
    (pow_zero _).symm⟩
  star_mem' := fun ⟨k, hk⟩ => ⟨k, hk.norm_left.congr_left (by simp) |>.of_norm_left⟩

theorem summable_polynomialGrowth {f : ℕ → ℂ} (hf : f ∈ polynomialGrowth) :
    Summable fun n => f n / 2 ^ n := by
  obtain ⟨k, hk⟩ := hf
  have h : Summable fun n : ℕ => (n + 1 : ℝ) ^ k * (1 / 2) ^ (n + 1) := by
    simpa using (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one k
      (r := (1 / 2 : ℝ)) (by norm_num))
  refine summable_of_isBigO_nat (h.mul_right 2) ?_
  refine (hk.mul (isBigO_refl (fun n : ℕ => ((2 : ℂ) ^ n)⁻¹) atTop).norm_right).congr
    (fun n => (div_eq_mul_inv _ _).symm) fun n => ?_
  simp [pow_succ, mul_assoc]

/-- The functional that sends a sequence `f` of polynomial growth to the sum of `f n / 2 ^ n`. -/
noncomputable def weightedSum : polynomialGrowth →ₗ[ℂ] ℂ where
  toFun f := ∑' n, (f : ℕ → ℂ) n / 2 ^ n
  map_add' f g := by
    rw [← (summable_polynomialGrowth f.2).tsum_add (summable_polynomialGrowth g.2)]
    exact tsum_congr fun n => add_div _ _ _
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
    exact tsum_congr fun n => mul_div_assoc _ _ _

/-- This functional is positive, but multiplication by the sequence `n` is not bounded for it. -/
theorem weightedSum_not_admissible : (∀ f, 0 ≤ weightedSum (star f * f)) ∧
    ¬∃ φ : AdmissibleFunctional polynomialGrowth, φ.toLinearMap = weightedSum := by
  constructor
  · intro f
    refine tsum_nonneg fun n => ?_
    exact div_nonneg (star_mul_self_nonneg ((f : ℕ → ℂ) n)) (by positivity)
  · rintro ⟨φ, hφ⟩
    have hX : (fun n : ℕ => (n : ℂ)) ∈ polynomialGrowth := ⟨1, .of_bound 1 <| .of_forall fun n => by
      rw [one_mul, pow_one, Complex.norm_natCast, Real.norm_of_nonneg (by positivity)]
      simp⟩
    obtain ⟨C, hC⟩ := φ.bounded ⟨_, hX⟩
    obtain ⟨m, hm⟩ := exists_nat_gt C
    have hδ : (Pi.single (m + 1) 1 : ℕ → ℂ) ∈ polynomialGrowth :=
      ⟨0, (isBigO_zero _ _).congr' ((eventually_gt_atTop (m + 1)).mono fun n hn => by
        simp [hn.ne']) .rfl⟩
    have hsum : ∀ f : polynomialGrowth, (∀ n ≠ m + 1, (f : ℕ → ℂ) n = 0) →
        weightedSum f = (f : ℕ → ℂ) (m + 1) / 2 ^ (m + 1) := fun f hf =>
      tsum_eq_single (m + 1) fun n hn => by rw [hf n hn, zero_div]
    have h := hC ⟨_, hδ⟩
    rw [hφ, hsum _ fun n hn => by simp [hn], hsum _ fun n hn => by simp [hn]] at h
    replace h : (((m + 1) * (m + 1) / 2 ^ (m + 1) : ℝ) : ℂ) ≤ ((C / 2 ^ (m + 1) : ℝ) : ℂ) := by
      simpa [div_eq_mul_inv] using h
    rw [Complex.real_le_real, div_le_div_iff_of_pos_right (by positivity)] at h
    nlinarith [m.cast_nonneg (α := ℝ)]

end Unbounded

end Published2.GNSTest
