import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The Gelfand–Naimark–Segal construction on a star algebra

A positive linear functional `φ` on a unital complex `*`-algebra `A` gives the pre-inner product
`(a, b) ↦ φ (a* b)` on `A`, and separation and completion turn `A` into a Hilbert space
`L²(A, φ)`.  When left multiplications are bounded they extend to a representation of `A` on this
space.  When `φ` is moreover a trace, right multiplications are bounded too, and the space is a
bimodule.

The algebra needs no norm: it may be the group algebra of a discrete group or the union of an
increasing sequence of matrix algebras.  On a C*-algebra left multiplications are bounded for every
positive functional.

## Main definitions

* `Published2.AdmissibleFunctional A`: the positive functionals with bounded left multiplications.
* `Published2.AdmissibleFunctional.preInner φ`: the pre-inner product of `φ` on `A`.
* `Published2.AdmissibleFunctional.L2 φ`: the Hilbert space `L²(A, φ)`.
* `Published2.AdmissibleFunctional.toL2 φ`: the map from `A` to `L²(A, φ)`.
* `Published2.AdmissibleFunctional.leftMul φ`: the representation of `A` on `L²(A, φ)`.
* `Published2.TracialState A`: the tracial states with bounded left multiplications.
* `Published2.TracialState.rightMul τ`: the right action of `A` on `L²(A, τ)`.
-/

namespace Published2

open scoped ComplexOrder InnerProductSpace ComplexConjugate
open UniformSpace MulOpposite

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- An **admissible positive functional** on a unital complex `*`-algebra `A`: a linear functional
`φ` with `φ (a* a) ≥ 0` for every `a`, such that every left multiplication is bounded for the
seminorm `φ (b* b) ^ (1 / 2)`: for every `a` there is a constant `C` with
`φ ((a b)* (a b)) ≤ C * φ (b* b)` for all `b`.  These are the functionals that have a
Gelfand–Naimark–Segal representation by bounded operators.

See more: standard textbooks
Convention: the algebra is unital and carries no norm; on a C*-algebra the second condition follows from the first. -/
structure AdmissibleFunctional (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] where
  /-- The linear functional. -/
  toLinearMap : A →ₗ[ℂ] ℂ
  /-- The functional is positive. -/
  nonneg : ∀ a, 0 ≤ toLinearMap (star a * a)
  /-- Left multiplications are bounded. -/
  bounded : ∀ a, ∃ C : ℝ, ∀ b,
    toLinearMap (star (a * b) * (a * b)) ≤ C * toLinearMap (star b * b)

namespace AdmissibleFunctional

instance : CoeFun (AdmissibleFunctional A) fun _ => A → ℂ := ⟨fun φ => φ.toLinearMap⟩

variable (φ : AdmissibleFunctional A)

/-- A positive functional is hermitian. -/
theorem conj_apply (a b : A) : conj (φ (star b * a)) = φ (star a * b) := by
  have h : ∀ c, (φ (star c * c)).im = 0 := fun c => ((Complex.le_def.1 (φ.nonneg c)).2).symm
  have h₁ := h (a + b)
  have h₂ := h (a + Complex.I • b)
  simp only [star_add, add_mul, mul_add, map_add, Complex.add_im, h a, h b, star_smul,
    smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, Complex.star_def, Complex.conj_I,
    zero_add, add_zero] at h₁ h₂
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im, h b] at h₁ h₂ ⊢
    linarith
  · simp [Complex.mul_re, Complex.mul_im, h b] at h₁ h₂ ⊢
    linarith

/-- The **pre-inner product** `⟪a, b⟫ = φ (a* b)` of a positive functional `φ` on the algebra `A`.
It is positive semidefinite; the elements `a` with `φ (a* a) = 0` have length zero.

See more: banica-principles-operator-algebras p.159
Convention: the form is conjugate linear in its first argument, as all inner products here, the source's `φ (a b*)` linear. For a trace the two are conjugate to each other; for others they differ, and only the standard `φ (a* b)`, taken here, makes left multiplication by `a*` adjoint to that by `a`. -/
@[implicit_reducible]
def preInner : PreInnerProductSpace.Core ℂ A where
  inner a b := φ (star a * b)
  conj_inner_symm a b := φ.conj_apply a b
  re_inner_nonneg a := (Complex.le_def.1 (φ.nonneg a)).1
  add_left a b c := by rw [star_add, add_mul, map_add]
  smul_left a b r := by rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul, Complex.star_def]

/-- A copy of the algebra `A`, with the pre-inner product of the functional. -/
private def PreL2 (_φ : AdmissibleFunctional A) := A

private instance : AddCommGroup φ.PreL2 := (inferInstance : AddCommGroup A)

private instance : Module ℂ φ.PreL2 := (inferInstance : Module ℂ A)

private noncomputable instance : SeminormedAddCommGroup φ.PreL2 :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (F := φ.PreL2) (c := φ.preInner)

private noncomputable instance : InnerProductSpace ℂ φ.PreL2 :=
  InnerProductSpace.ofCore (F := φ.PreL2) φ.preInner

/-- The elements of the algebra as elements of the copy. -/
private def pre : A ≃ₗ[ℂ] φ.PreL2 := LinearEquiv.refl ℂ A

/-- The Hilbert space `L²(A, φ)` of an admissible functional: the completion of the algebra `A` for
the pre-inner product `φ (a* b)`, in which the elements of length zero become zero.

See more: banica-principles-operator-algebras p.159 -/
abbrev L2 := Completion φ.PreL2

/-- The linear map from the algebra `A` to the Hilbert space `L²(A, φ)` which sends an element to
its class.  Its range is dense.

See more: banica-principles-operator-algebras p.159 -/
noncomputable def toL2 : A →ₗ[ℂ] φ.L2 :=
  (Completion.toComplₗᵢ (𝕜 := ℂ) (E := φ.PreL2)).toLinearMap ∘ₗ φ.pre.toLinearMap

@[simp]
theorem inner_toL2 (a b : A) : ⟪φ.toL2 a, φ.toL2 b⟫_ℂ = φ (star a * b) :=
  Completion.inner_coe (𝕜 := ℂ) (φ.pre a) (φ.pre b)

theorem denseRange_toL2 : DenseRange φ.toL2 := Completion.denseRange_coe (α := φ.PreL2)

/-- Two bounded operators on `L²(A, φ)` that agree on the vectors of the elements are equal. -/
theorem ext_toL2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S T : φ.L2 →L[ℂ] E}
    (h : ∀ a, S (φ.toL2 a) = T (φ.toL2 a)) : S = T :=
  ContinuousLinearMap.ext fun x =>
    φ.denseRange_toL2.induction_on x (isClosed_eq S.continuous T.continuous) h

/-- Adjoints on `L²(A, φ)` are determined by the inner products with the vectors of the elements. -/
theorem star_eq_of_inner_toL2 {S T : φ.L2 →L[ℂ] φ.L2}
    (h : ∀ a b, ⟪S (φ.toL2 a), φ.toL2 b⟫_ℂ = ⟪φ.toL2 a, T (φ.toL2 b)⟫_ℂ) : star T = S := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff S T).2 fun x y => ?_).symm
  exact φ.denseRange_toL2.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) h x y

theorem norm_toL2_sq (a : A) : ((‖φ.toL2 a‖ ^ 2 : ℝ) : ℂ) = φ (star a * a) := by
  rw [← inner_toL2, Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (φ.toL2 a)).symm

/-- A bound for the functional is a bound for the norm of `L²(A, φ)`. -/
theorem exists_norm_toL2_le {T : A → A}
    (hT : ∃ C : ℝ, ∀ b, φ (star (T b) * T b) ≤ C * φ (star b * b)) :
    ∃ C, ∀ b, ‖φ.toL2 (T b)‖ ≤ C * ‖φ.toL2 b‖ := by
  obtain ⟨C, hC⟩ := hT
  refine ⟨√|C|, fun b => (abs_le_of_sq_le_sq' ?_ (by positivity)).2⟩
  have h := hC b
  rw [← norm_toL2_sq, ← norm_toL2_sq, ← Complex.ofReal_mul, Complex.real_le_real] at h
  rw [mul_pow, Real.sq_sqrt (abs_nonneg C)]
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))

/-- Left multiplication by `a` on `L²(A, φ)`: the continuous extension of `b ↦ a b`. -/
private noncomputable def mulLeft (a : A) : φ.L2 →L[ℂ] φ.L2 :=
  (φ.toL2 ∘ₗ LinearMap.mulLeft ℂ a).extendOfNorm φ.toL2

private theorem mulLeft_toL2 (a b : A) : φ.mulLeft a (φ.toL2 b) = φ.toL2 (a * b) :=
  LinearMap.extendOfNorm_eq φ.denseRange_toL2
    (φ.exists_norm_toL2_le (T := fun b => a * b) (φ.bounded a)) b

/-- The **Gelfand–Naimark–Segal representation** of the `*`-algebra `A` on the Hilbert space
`L²(A, φ)` of an admissible functional `φ`: the element `a` acts by left multiplication, as the
bounded operator that sends the class of `b` to the class of `a b`.

See more: banica-principles-operator-algebras p.159 -/
noncomputable def leftMul : A →⋆ₐ[ℂ] (φ.L2 →L[ℂ] φ.L2) where
  toFun := φ.mulLeft
  map_one' := φ.ext_toL2 fun b => by simp [mulLeft_toL2]
  map_mul' a a' := φ.ext_toL2 fun b => by simp [mulLeft_toL2, mul_assoc]
  map_zero' := φ.ext_toL2 fun b => by simp [mulLeft_toL2]
  map_add' a a' := φ.ext_toL2 fun b => by simp [mulLeft_toL2, add_mul]
  commutes' r := φ.ext_toL2 fun b => by simp [mulLeft_toL2, Algebra.algebraMap_eq_smul_one]
  map_star' a := (φ.star_eq_of_inner_toL2 fun b c => by
    simp [mulLeft_toL2, mul_assoc]).symm

@[simp]
theorem leftMul_toL2 (a b : A) : φ.leftMul a (φ.toL2 b) = φ.toL2 (a * b) := φ.mulLeft_toL2 a b

end AdmissibleFunctional

/-- A **tracial state** on a unital complex `*`-algebra `A` for which left multiplications are
bounded: an admissible positive functional `τ` with `τ 1 = 1` and `τ (a b) = τ (b a)`.  It need not
be faithful.

See more: standard textbooks -/
structure TracialState (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] extends
    AdmissibleFunctional A where
  /-- The functional takes the value one at the unit. -/
  map_one : toLinearMap 1 = 1
  /-- The functional is a trace. -/
  map_mul_comm : ∀ a b, toLinearMap (a * b) = toLinearMap (b * a)

namespace TracialState

open AdmissibleFunctional

instance : CoeFun (TracialState A) fun _ => A → ℂ := ⟨fun τ => τ.toLinearMap⟩

variable (τ : TracialState A)

private theorem bounded_right (b : A) : ∃ C : ℝ, ∀ a,
    τ (star (a * b) * (a * b)) ≤ C * τ (star a * a) := by
  obtain ⟨C, hC⟩ := τ.bounded (star b)
  refine ⟨C, fun a => ?_⟩
  have h := hC (star a)
  rwa [star_mul, star_star, star_star, τ.map_mul_comm (a * b), τ.map_mul_comm a,
    ← star_mul] at h

/-- Right multiplication by `b` on `L²(A, τ)`: the continuous extension of `a ↦ a b`. -/
private noncomputable def mulRight (b : A) : τ.L2 →L[ℂ] τ.L2 :=
  (τ.toL2 ∘ₗ LinearMap.mulRight ℂ b).extendOfNorm τ.toL2

private theorem mulRight_toL2 (b a : A) : τ.mulRight b (τ.toL2 a) = τ.toL2 (a * b) :=
  LinearMap.extendOfNorm_eq τ.denseRange_toL2
    (τ.exists_norm_toL2_le (T := fun a => a * b) (τ.bounded_right b)) a

/-- The **right action** of the `*`-algebra `A` on the Hilbert space `L²(A, τ)` of a tracial state
`τ`: the element `b` acts by right multiplication, as the bounded operator that sends the class of
`a` to the class of `a b`.  It is a `*`-homomorphism to the opposite of the algebra of operators.

See more: banica-principles-operator-algebras p.235
Convention: a right action is a homomorphism to the opposite algebra; the source writes right multiplication by `b` as `J b* J`, with `J` the antilinear map that extends the involution. -/
noncomputable def rightMul : A →⋆ₐ[ℂ] (τ.L2 →L[ℂ] τ.L2)ᵐᵒᵖ where
  toFun b := op (τ.mulRight b)
  map_one' := congrArg op <| τ.ext_toL2 fun a => by simp [mulRight_toL2]
  map_mul' b b' := congrArg op <| τ.ext_toL2 fun a => by simp [mulRight_toL2, mul_assoc]
  map_zero' := congrArg op <| τ.ext_toL2 fun a => by simp [mulRight_toL2]
  map_add' b b' := congrArg op <| τ.ext_toL2 fun a => by simp [mulRight_toL2, mul_add]
  commutes' r := congrArg op <| τ.ext_toL2 fun a => by
    simp [mulRight_toL2, Algebra.algebraMap_eq_smul_one]
  map_star' b := congrArg op <| (τ.star_eq_of_inner_toL2 fun a c => by
    rw [unop_op, mulRight_toL2, mulRight_toL2, inner_toL2, inner_toL2, star_mul, star_star,
      mul_assoc, τ.map_mul_comm b, mul_assoc]).symm

@[simp]
theorem rightMul_toL2 (b a : A) : (τ.rightMul b).unop (τ.toL2 a) = τ.toL2 (a * b) :=
  τ.mulRight_toL2 b a

end TracialState

end Published2
