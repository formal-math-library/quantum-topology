/-
Tests of the specialisation of a quantum group at a transcendental parameter.
-/
import Canon.Published3.QuantumGroup.GenericSpecialisation

/-!
# Specialisation at a transcendental parameter, tested

The isomorphism `F(q) ⊗ U_A ≃ U_q(𝔤)` is the identity on Lusztig's form `U_A`, and this determines
it; its inverse sends `E_i ^ n` to `[n]! ⊗ E_i^(n)`.

The specialisation at a transcendental `ζ` sends the divided powers and the `K_μ` to those of the
restricted quantum group and the scalar `q` to `ζ`; it is the only ring homomorphism that extends
the map of the integral form in this way.  It is injective, and an isomorphism for `k = ℚ(q)` and
`ζ = q`.
-/

namespace Published3.GenericSpecialisationSanity

open _root_.QuantumGroup
open scoped TensorProduct

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

section BaseChange

variable {R₀ F : Type*} [CommRing R₀] [Field F] [Algebra R₀ F] [FaithfulSMul R₀ F]
  [IsFractionRing R₀ F] {R : LatticeDatum C Λ}

/-- The isomorphism sends `c ⊗ x` to `c x`. -/
theorem lusztigFormBaseChange_tmul (c : RatFunc F) (x : Uq.lusztigForm R₀ F R) :
    lusztigFormBaseChange R₀ F R (c ⊗ₜ x) = c • (x : Uq (RatFunc F) (genericParameter F) R) :=
  lusztigFormMul_tmul R₀ F R c x

/-- An algebra map over `F(q)` that is the identity on Lusztig's form is the isomorphism. -/
theorem eq_lusztigFormBaseChange
    (f : RatFunc F ⊗[laurentSubalgebra R₀ F] Uq.lusztigForm R₀ F R →ₐ[RatFunc F]
      Uq (RatFunc F) (genericParameter F) R)
    (hf : ∀ x : Uq.lusztigForm R₀ F R, f (1 ⊗ₜ x) = x) (y) :
    f y = lusztigFormBaseChange R₀ F R y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul c x =>
    have h : c ⊗ₜ[laurentSubalgebra R₀ F] x =
        c • ((1 : RatFunc F) ⊗ₜ[laurentSubalgebra R₀ F] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [lusztigFormBaseChange_tmul, h, map_smul, hf]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The inverse sends `E_i ^ n` to `[n]! ⊗ E_i^(n)`. -/
theorem symm_E_pow (i : I) (n : ℕ) :
    (lusztigFormBaseChange R₀ F R).symm (Uq.E (RatFunc F) (genericParameter F) R i ^ n) =
      qFactorial (genericParameter F ^ C.d i) n ⊗ₜ[laurentSubalgebra R₀ F]
        (⟨dividedPowerB (genericParameter F ^ C.d i) (Uq.E (RatFunc F) (genericParameter F) R i) n,
          Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ : Uq.lusztigForm R₀ F R) := by
  rw [AlgEquiv.symm_apply_eq, lusztigFormBaseChange_tmul]
  exact (qFactorial_smul_dividedPower_of_isUnit _ _ (isUnit_iff_ne_zero.2 (qFactorial_ne_zero _
    (pow_zpow_eq_one (genericParameter F) ratFuncX_zpow_eq_one (C.d_pos i).ne') n))).symm

end BaseChange

section Specialisation

variable (R : LatticeDatum C Λ) {k : Type*} [Field k] (ζ : kˣ) (hζ : Transcendental ℤ (ζ : k))

/-- On Laurent polynomials the embedding of `ℚ(q)` in `k` is the specialisation of the integral
form. -/
theorem ratFuncEval_coe (a : laurentSubalgebra ℤ ℚ) :
    ratFuncEval ζ hζ a = RestrictedUq.specializationHom k ζ a :=
  IsFractionRing.lift_algebraMap (injective_specializationHom ζ hζ) a

/-- The embedding of `ℚ(q)` in `k` sends `q` to `ζ`. -/
theorem ratFuncEval_X : ratFuncEval ζ hζ RatFunc.X = ζ :=
  (ratFuncEval_coe ζ hζ (RestrictedUq.parameterUnit : laurentSubalgebra ℤ ℚ)).trans
    (congrArg Units.val (RestrictedUq.map_parameterUnit k ζ))

/-- The specialisation sends `c x` to `c(ζ) ⊗ x`, for `x` in Lusztig's form. -/
theorem genericSpecialisation_eq_tmul (c : RatFunc ℚ) (x : Uq.lusztigForm ℤ ℚ R) :
    letI := specializationAlgebra k ζ
    genericSpecialisation R ζ hζ (c • (x : Uq (RatFunc ℚ) (genericParameter ℚ) R)) =
      (ratFuncEval ζ hζ c ⊗ₜ[laurentSubalgebra ℤ ℚ] x :
        k ⊗[laurentSubalgebra ℤ ℚ] Uq.lusztigForm ℤ ℚ R) := by
  rw [← lusztigFormBaseChange_tmul]
  let := specializationAlgebra k ζ
  refine (congrArg _ ((lusztigFormBaseChange ℤ ℚ R).symm_apply_apply (c ⊗ₜ x))).trans ?_
  exact Algebra.TensorProduct.map_tmul _ _ _ _

/-- The specialisation sends `c x` to `c(ζ) x`, for `x` in Lusztig's form. -/
theorem genericSpecialisation_smul_coe (c : RatFunc ℚ) (x : Uq.lusztigForm ℤ ℚ R) :
    genericSpecialisation R ζ hζ (c • (x : Uq (RatFunc ℚ) (genericParameter ℚ) R)) =
      ratFuncEval ζ hζ c • RestrictedUq.ofLusztigForm R k ζ x := by
  rw [genericSpecialisation_eq_tmul]
  let := specializationAlgebra k ζ
  change _ = ratFuncEval ζ hζ c • ((1 : k) ⊗ₜ[laurentSubalgebra ℤ ℚ] x)
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The specialisation extends the map of Lusztig's form. -/
theorem genericSpecialisation_coe (x : Uq.lusztigForm ℤ ℚ R) :
    genericSpecialisation R ζ hζ (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      RestrictedUq.ofLusztigForm R k ζ x := by
  simpa using genericSpecialisation_smul_coe R ζ hζ 1 x

/-- The scalar `c` of `ℚ(q)` goes to the scalar `c(ζ)`. -/
theorem genericSpecialisation_smul (c : RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) :
    genericSpecialisation R ζ hζ (c • x) =
      ratFuncEval ζ hζ c • genericSpecialisation R ζ hζ x := by
  have h := genericSpecialisation_smul_coe R ζ hζ c 1
  rw [map_one, OneMemClass.coe_one] at h
  rw [← smul_one_mul, map_mul, h, smul_one_mul]

/-- The generator `E_i` goes to `E_i`. -/
theorem genericSpecialisation_E (i : I) :
    genericSpecialisation R ζ hζ (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) =
      RestrictedUq.E R k ζ i 1 :=
  (congrArg _ (dividedPower_one (genericParameter ℚ ^ C.d i) _)).symm.trans
    (genericSpecialisation_coe R ζ hζ ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩)

/-- The generator `F_i` goes to `F_i`. -/
theorem genericSpecialisation_F (i : I) :
    genericSpecialisation R ζ hζ (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) =
      RestrictedUq.F R k ζ i 1 :=
  (congrArg _ (dividedPower_one (genericParameter ℚ ^ C.d i) _)).symm.trans
    (genericSpecialisation_coe R ζ hζ ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩)

/-- The generator `K_μ` goes to `K_μ`. -/
theorem genericSpecialisation_K (μ : Λ) :
    genericSpecialisation R ζ hζ (Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ) =
      RestrictedUq.K R k ζ μ :=
  genericSpecialisation_coe R ζ hζ ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩

/-- A ring homomorphism that extends the map of Lusztig's form is the specialisation. -/
theorem eq_genericSpecialisation
    (f : Uq (RatFunc ℚ) (genericParameter ℚ) R →+* RestrictedUq R k ζ)
    (hf : ∀ x : Uq.lusztigForm ℤ ℚ R, f x = RestrictedUq.ofLusztigForm R k ζ x) :
    f = genericSpecialisation R ζ hζ := by
  have hc : f.comp (algebraMap (RatFunc ℚ) _) =
      (genericSpecialisation R ζ hζ).comp (algebraMap (RatFunc ℚ) _) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (laurentSubalgebra ℤ ℚ))
      (RingHom.ext fun a => ?_)
    exact (hf (algebraMap _ _ a)).trans (genericSpecialisation_coe R ζ hζ (algebraMap _ _ a)).symm
  ext y
  have hy : y ∈ Submodule.span (RatFunc ℚ)
      (Uq.lusztigForm ℤ ℚ R : Set (Uq (RatFunc ℚ) (genericParameter ℚ) R)) :=
    span_lusztigForm ℤ ℚ R ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem x hx => exact (hf ⟨x, hx⟩).trans (genericSpecialisation_coe R ζ hζ ⟨x, hx⟩).symm
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul, map_mul, hx]
    exact congrArg (· * genericSpecialisation R ζ hζ x) (DFunLike.congr_fun hc c)

/-- A homomorphism of fields has a retraction that is linear over the smaller field. -/
theorem exists_retraction {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    ∃ r : L →+ K, ∀ a b, r (f a * b) = a * r b ∧ r (f a) = a := by
  let := f.toAlgebra
  obtain ⟨r, hr⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 f.injective)
  exact ⟨r, fun a b => ⟨r.map_smul a b, DFunLike.congr_fun hr a⟩⟩

/-- The specialisation is injective. -/
theorem injective_genericSpecialisation : Function.Injective (genericSpecialisation R ζ hζ) := by
  obtain ⟨r, hr⟩ := exists_retraction (ratFuncEval ζ hζ)
  let := specializationAlgebra k ζ
  let r' : k →ₗ[laurentSubalgebra ℤ ℚ] RatFunc ℚ :=
    { r with
      map_smul' a x :=
        (congrArg (fun c => r (c * x)) (ratFuncEval_coe ζ hζ a).symm).trans (hr a x).1 }
  have h : ∀ y, r'.rTensor (Uq.lusztigForm ℤ ℚ R)
      (genericSpecialisation R ζ hζ (lusztigFormBaseChange ℤ ℚ R y)) = y := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact map_zero _
    | tmul c x =>
      rw [lusztigFormBaseChange_tmul, genericSpecialisation_eq_tmul]
      exact congrArg (· ⊗ₜ[laurentSubalgebra ℤ ℚ] x) (hr c 0).2
    | add a b ha hb => rw [map_add, map_add]; exact (map_add _ _ _).trans (congrArg₂ _ ha hb)
  intro y z hyz
  obtain ⟨y, rfl⟩ := (lusztigFormBaseChange ℤ ℚ R).surjective y
  obtain ⟨z, rfl⟩ := (lusztigFormBaseChange ℤ ℚ R).surjective z
  rw [← h y, hyz, h z]

/-- If `ζ` generates the field `k`, the specialisation is surjective. -/
theorem surjective_genericSpecialisation (h : Function.Surjective (ratFuncEval ζ hζ)) :
    Function.Surjective (genericSpecialisation R ζ hζ) := by
  let := specializationAlgebra k ζ
  intro y
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul c x =>
    obtain ⟨c, rfl⟩ := h c
    exact ⟨c • (x : Uq (RatFunc ℚ) (genericParameter ℚ) R),
      genericSpecialisation_eq_tmul R ζ hζ c x⟩
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add _ _ _⟩

/-- At the value `q` itself the specialisation is an isomorphism. -/
theorem bijective_genericSpecialisation : Function.Bijective
    (genericSpecialisation R (genericParameter ℚ) (by
      convert transcendental_int_ratFunc_X; exacts [Subsingleton.elim _ _, rfl])) := by
  refine ⟨injective_genericSpecialisation R _ _,
    surjective_genericSpecialisation R _ _ fun c => ⟨c, ?_⟩⟩
  refine DFunLike.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ))
    (Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_) : _ = RingHom.id (RatFunc ℚ)) c
  simpa using ratFuncEval_X (genericParameter ℚ) _

end Specialisation

end Published3.GenericSpecialisationSanity
