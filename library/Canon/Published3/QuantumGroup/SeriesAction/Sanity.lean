/-
Tests of the action of an infinite series of tensors.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Canon.Published3.QuantumGroup.SeriesAction
import Canon.Published3.QuantumGroup.WeightOperator.Sanity
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType
import Canon.QuantumGroup.OIntBraiding

/-!
# The action of a series of tensors, tested

On a tensor `v ⊗ w` a series `∑ x_ν ⊗ y_ν` acts as the sum of the `x_ν v ⊗ y_ν w`; a single term
acts as usual, and the powers of the derivative of polynomials give a series that acts although none
of its terms acts as zero.  For integrable modules of a quantum group the quasi-R-matrix acts, and
its action composed with the operator `κ⁻¹` is the universal R-matrix.
-/

namespace Published3.SeriesActionSanity

open TensorProduct

variable {R : Type*} [CommRing R] {U U' : Type*} [Ring U] [Algebra R U] [Ring U'] [Algebra R U']
variable {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
variable {ι : Type*} (ρ : U →ₐ[R] Module.End R V) (σ : U' →ₐ[R] Module.End R W)

/-- A series of elementary tensors `x_ν ⊗ y_ν` sends `v ⊗ w` to the sum of the `x_ν v ⊗ y_ν w`. -/
theorem seriesAction_tmul {x : ι → U} {y : ι → U'}
    (hΘ : ∀ t : V ⊗[R] W, {ν | Module.endTensorEndAlgHom (R := R) (S := R) (A := R)
      (Algebra.TensorProduct.map ρ σ (x ν ⊗ₜ y ν)) t ≠ 0}.Finite) (v : V) (w : W) :
    seriesAction ρ σ hΘ (v ⊗ₜ w) = ∑ᶠ ν, ρ (x ν) v ⊗ₜ[R] σ (y ν) w :=
  rfl

/-- A family with one element acts as that element. -/
theorem seriesAction_unit {Θ : Unit → U ⊗[R] U'}
    (hΘ : ∀ t : V ⊗[R] W, {ν | Module.endTensorEndAlgHom (R := R) (S := R) (A := R)
      (Algebra.TensorProduct.map ρ σ (Θ ν)) t ≠ 0}.Finite) :
    seriesAction ρ σ hΘ = Module.endTensorEndAlgHom (R := R) (S := R) (A := R)
      (Algebra.TensorProduct.map ρ σ (Θ ())) :=
  LinearMap.ext fun _ => finsum_unique _

/-- The polynomials as a module over themselves, with `X` acting as the derivative. -/
noncomputable def derivativeAction : Polynomial ℚ →ₐ[ℚ] Module.End ℚ (Polynomial ℚ) :=
  Polynomial.aeval (Polynomial.derivative (R := ℚ) : Module.End ℚ (Polynomial ℚ))

theorem derivativeAction_tmul (n : ℕ) (p q : Polynomial ℚ) :
    Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ) (Algebra.TensorProduct.map
      derivativeAction derivativeAction ((Polynomial.X ^ n) ⊗ₜ[ℚ] (Polynomial.X ^ n))) (p ⊗ₜ q) =
      Polynomial.derivative^[n] p ⊗ₜ Polynomial.derivative^[n] q := by
  have h (p : Polynomial ℚ) : derivativeAction (Polynomial.X ^ n) p =
      Polynomial.derivative^[n] p := by
    rw [derivativeAction, map_pow, Polynomial.aeval_X, Module.End.pow_apply]
  rw [← h, ← h]
  rfl

/-- The infinite series `∑ Xⁿ ⊗ Xⁿ` acts on the tensor square of the polynomials, `X` acting by the
derivative, although no power of the derivative is zero.  It sends `x ⊗ x` to `x ⊗ x + 1 ⊗ 1`. -/
theorem exists_seriesAction_derivative :
    ∃ hΘ, seriesAction (Θ := fun n : ℕ => (Polynomial.X ^ n) ⊗ₜ[ℚ] (Polynomial.X ^ n))
        derivativeAction derivativeAction hΘ (Polynomial.X ⊗ₜ Polynomial.X) =
      Polynomial.X ⊗ₜ Polynomial.X + 1 ⊗ₜ 1 := by
  refine ⟨fun t => ?_, ?_⟩
  · induction t with
    | zero => simp
    | add s t hs ht =>
      refine (hs.union ht).subset fun n hn => ?_
      by_contra h0
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h0
      exact hn (by rw [map_add, h0.1, h0.2, add_zero])
    | tmul p q =>
      refine (Set.finite_le_nat p.natDegree).subset fun n hn => ?_
      by_contra h
      exact hn (by rw [derivativeAction_tmul, Polynomial.iterate_derivative_eq_zero (not_le.1 h),
        zero_tmul])
  · refine (finsum_eq_sum_of_support_subset (s := Finset.range 2) _ fun n hn => ?_).trans ?_
    · refine Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun h => hn ?_))
      refine (derivativeAction_tmul n _ _).trans ?_
      rw [Polynomial.iterate_derivative_eq_zero (by rwa [Polynomial.natDegree_X]), zero_tmul]
    · simp only [derivativeAction_tmul]
      simp [Finset.sum_range_succ]

section Integrable

open _root_.QuantumGroup _root_.QuantumGroup.OIntRep

universe u

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [CharZero k] {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- The quasi-R-matrix `Θ` of a quantum group, `q = s ^ D`, acts on the tensor products of
integrable modules, and the universal R-matrix is `Θ κ⁻¹`, where `κ` multiplies `m ⊗ n` by
`q ^ (μ, ν)` for `m` of weight `μ` and `n` of weight `ν`. -/
theorem universalRMatrix_eq {Θ : (I →₀ ℤ) → Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C)}
    (h : Uq.IsQuasiRMatrix k (s ^ C.index) C Θ) (M N : OIntRep C (s ^ C.index)) :
    ∃ hΘ, (universalRMatrix C s).1 M N = seriesAction (Θ := Θ) M.ρ N.ρ hΘ *
      weightOperator (isInternal_weightPiece M) (isInternal_weightPiece N)
        fun x y => ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) := by
  obtain ⟨θ, hθ, hval⟩ := hasStandardForm_universalRMatrix C s
  obtain rfl : θ = Θ := hθ.eq Fact.out Fact.out h
  let S : Submodule k (M.V ⊗[k] N.V) :=
    { carrier := {t | {ν | tensorAct M N (θ ν) t ≠ 0}.Finite}
      add_mem' := fun {a b} ha hb => (ha.union hb).subset fun ν hν => by
        by_contra h0
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h0
        exact hν (by rw [map_add, h0.1, h0.2, add_zero])
      zero_mem' := by simp
      smul_mem' := fun c t ht => ht.subset fun ν hν h0 => hν (by rw [map_smul, h0, smul_zero]) }
  have hS : S.mkQ = 0 := ext_tmul fun x y v hv w hw =>
    (Submodule.Quotient.mk_eq_zero S).mpr (hval M N x y v hv w hw).1
  have hΘ : ∀ t, {ν | tensorAct M N (θ ν) t ≠ 0}.Finite := fun t =>
    (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.congr_fun hS t)
  refine ⟨hΘ, ext_tmul fun x y v hv w hw => ?_⟩
  rw [(hval M N x y v hv w hw).2, Module.End.mul_apply,
    WeightOperatorSanity.weightOperator_tmul _ _ _ hv hw, map_smul]
  rfl

end Integrable

end Published3.SeriesActionSanity
