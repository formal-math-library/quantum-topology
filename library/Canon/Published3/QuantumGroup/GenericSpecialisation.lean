/-
The quantum group over `F(q)` as an extension of scalars of its integral form, and its values at
transcendental parameters.
-/
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.IntegralFormBaseChange
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorRep

/-!
# Specialisation of the quantum group at a transcendental parameter

Lusztig's form `U_A` of the quantum group `U_q(𝔤)` over `ℚ(q)` maps to the restricted quantum
group at every value `ζ` of the parameter.  At a transcendental `ζ` the map extends to the whole
of `U_q(𝔤)`, because `U_q(𝔤)` arises from `U_A` by extension of scalars.

## Main definitions

* `Published3.lusztigFormBaseChange`: the isomorphism `F(q) ⊗ U_A ≃ U_q(𝔤)`.
* `Published3.genericSpecialisation`: the homomorphism from `U_q(𝔤)` over `ℚ(q)` to the
  restricted quantum group at a transcendental `ζ`.
-/

noncomputable section

open TensorProduct

namespace Published3

open _root_.QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

section BaseChange

variable (R₀ F : Type*) [CommRing R₀] [Field F] [Algebra R₀ F] [FaithfulSMul R₀ F]
  (R : LatticeDatum C Λ)

/-- The homomorphism `F(q) ⊗ U_A → U_q(𝔤)` of algebras over `F(q)` with `c ⊗ x ↦ c x`. -/
def lusztigFormMul : RatFunc F ⊗[laurentSubalgebra R₀ F] Uq.lusztigForm R₀ F R →ₐ[RatFunc F]
    Uq (RatFunc F) (genericParameter F) R :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (Uq.lusztigForm R₀ F R).val
    fun c x => Algebra.commutes c (x : Uq (RatFunc F) (genericParameter F) R)

theorem lusztigFormMul_tmul (c : RatFunc F) (x : Uq.lusztigForm R₀ F R) :
    lusztigFormMul R₀ F R (c ⊗ₜ x) = c • (x : Uq (RatFunc F) (genericParameter F) R) :=
  (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (Algebra.smul_def c _).symm

/-- Lusztig's form spans the quantum group over `F(q)`. -/
theorem span_lusztigForm : Submodule.span (RatFunc F)
    (Uq.lusztigForm R₀ F R : Set (Uq (RatFunc F) (genericParameter F) R)) = ⊤ := by
  have h : Algebra.adjoin (RatFunc F)
      (Uq.lusztigForm R₀ F R : Set (Uq (RatFunc F) (genericParameter F) R)) = ⊤ := by
    rw [eq_top_iff, ← Uq.adjoin_generators]
    refine Algebra.adjoin_mono ?_
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, (dividedPower_one _ _).symm⟩))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, (dividedPower_one _ _).symm⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)
  rw [← Algebra.toSubmodule_eq_top, Algebra.adjoin_eq_span] at h
  rw [← h]
  exact congrArg (fun s : Set _ => Submodule.span _ s)
    (congrArg SetLike.coe (Submonoid.closure_eq (Uq.lusztigForm R₀ F R).toSubmonoid).symm)

theorem bijective_lusztigFormMul [IsFractionRing R₀ F] :
    Function.Bijective (lusztigFormMul R₀ F R) := by
  obtain ⟨e, he⟩ := exists_tensor_linearEquiv_of_span_eq_top
    (Subalgebra.toSubmodule (Uq.lusztigForm R₀ F R))
    (exists_mul_mem_laurentSubalgebra R₀ F) (span_lusztigForm R₀ F R)
  have h : (lusztigFormMul R₀ F R).toLinearMap = e.toLinearMap :=
    TensorProduct.AlgebraTensorModule.ext fun c x =>
      (lusztigFormMul_tmul R₀ F R c x).trans (he c x).symm
  have h' : ⇑(lusztigFormMul R₀ F R) = ⇑e := congrArg DFunLike.coe h
  rw [h']
  exact e.bijective

/-- The canonical isomorphism `F(q) ⊗ U_A ≃ U_q(𝔤)` of algebras over `F(q)`, `c ⊗ x ↦ c x`, where
`U_A` is Lusztig's form of the quantum group over the ring `A = R₀[q, q⁻¹]` and `F` is the field of
fractions of `R₀`: the quantum group arises from its integral form by extension of scalars.

See more: sawin-roots-of-unity p.6
Convention: the source has `R₀ = ℤ` and `F = ℚ`. -/
def lusztigFormBaseChange [IsFractionRing R₀ F] :
    RatFunc F ⊗[laurentSubalgebra R₀ F] Uq.lusztigForm R₀ F R ≃ₐ[RatFunc F]
      Uq (RatFunc F) (genericParameter F) R :=
  AlgEquiv.ofBijective (lusztigFormMul R₀ F R) (bijective_lusztigFormMul R₀ F R)

end BaseChange

section Specialisation

variable (R : LatticeDatum C Λ) {k : Type*} [Field k] (ζ : kˣ) (hζ : Transcendental ℤ (ζ : k))

include hζ in
theorem injective_specializationHom : Function.Injective (RestrictedUq.specializationHom k ζ) :=
  (laurentAEval_injective ζ hζ).comp
    (laurentEquivAdjoin (genericParameter ℚ) transcendental_int_ratFunc_X).symm.injective

/-- The embedding `ℚ(q) → k` of fields with `q ↦ ζ`, for a transcendental element `ζ` of `k`. -/
def ratFuncEval : RatFunc ℚ →+* k :=
  IsFractionRing.lift (injective_specializationHom ζ hζ)

/-- Specialisation of the quantum group `U_q(𝔤)` over `ℚ(q)` at a transcendental element `ζ` of a
field `k`: the ring homomorphism to the restricted quantum group `U_ζ = k ⊗ U_A` at `ζ` that sends
`c x` to `c(ζ) ⊗ x`, for a rational function `c` and an element `x` of Lusztig's form `U_A` over
`A = ℤ[q, q⁻¹]`.  It extends the homomorphism `U_A → U_ζ`, which exists at every `ζ`, and sends
`E_i`, `F_i`, `K_μ` to the elements of the same name.

See more: standard textbooks -/
def genericSpecialisation : Uq (RatFunc ℚ) (genericParameter ℚ) R →+* RestrictedUq R k ζ :=
  letI := specializationAlgebra k ζ
  letI f : RatFunc ℚ →ₐ[laurentSubalgebra ℤ ℚ] k :=
    { ratFuncEval ζ hζ with
      commutes' := IsFractionRing.lift_algebraMap (injective_specializationHom ζ hζ) }
  (Algebra.TensorProduct.map f (AlgHom.id _ (Uq.lusztigForm ℤ ℚ R))).toRingHom.comp
    (lusztigFormBaseChange ℤ ℚ R).symm.toRingEquiv.toRingHom

end Specialisation

end Published3

end
