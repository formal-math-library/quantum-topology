import Canon.Lemmas.Frobenius.MatrixSkewTrace
import Canon.RingTheory.Frobenius.IntegerTrace
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Tests for Frobenius rings

* Examples: the integers with the identity; the dual numbers `ℤ[ε]` with the coefficient of `ε`;
  the integral group ring of a finite group with the coefficient of the identity element.
* Non-examples: the zero map on a non-zero ring; twice the identity on `ℤ`, whose pairing is
  nondegenerate but not perfect; the constant coefficient on the dual numbers, whose pairing is
  degenerate; the sum of the off-diagonal entries on `2 × 2` integer matrices, whose pairing is
  perfect but not symmetric.
* Properties: the pairing is nondegenerate; every additive map to `ℤ` is `b ↦ θ (a * b)` for a
  unique `a`; the pairing is perfect in the other argument as well.
-/

namespace AddMonoidHom.IsFrobeniusTraceTests

section Properties

variable {A : Type*} [Ring A] {θ : A →+ ℤ}

/-- The pairing of a Frobenius ring is nondegenerate: only `0` pairs to zero with everything. -/
theorem eq_zero_of_forall_mul_eq_zero (h : θ.IsFrobeniusTrace) {a : A}
    (ha : ∀ b, θ (a * b) = 0) : a = 0 :=
  h.bijective_adjoint.1 (by
    rw [map_zero]
    exact AddMonoidHom.ext ha)

/-- In a Frobenius ring every additive map `φ : A → ℤ` is `b ↦ θ (a * b)` for exactly one `a`. -/
theorem existsUnique_forall_eq_mul (h : θ.IsFrobeniusTrace) (φ : A →+ ℤ) :
    ∃! a, ∀ b, φ b = θ (a * b) := by
  obtain ⟨a, ha⟩ := h.bijective_adjoint.2 φ
  refine ⟨a, fun b => (DFunLike.congr_fun ha b).symm, fun a' ha' => h.bijective_adjoint.1 ?_⟩
  rw [ha]
  exact AddMonoidHom.ext fun b => (ha' b).symm

/-- The pairing of a Frobenius ring is perfect in the other argument as well: the map sending
`a` to `b ↦ θ (b * a)` is a bijection from `A` onto its additive maps to `ℤ`. -/
theorem bijective_mulRight (h : θ.IsFrobeniusTrace) :
    Function.Bijective fun a : A => θ.comp (AddMonoidHom.mulRight a) := by
  have he : (fun a : A => θ.comp (AddMonoidHom.mulRight a)) =
      (AddMonoidHom.compHom θ).comp AddMonoidHom.mul :=
    funext fun a => AddMonoidHom.ext fun b => h.map_mul_comm b a
  rw [he]
  exact h.bijective_adjoint

/-- The trace of a Frobenius ring on a non-zero ring is not zero. -/
theorem ne_zero [Nontrivial A] (h : θ.IsFrobeniusTrace) : θ ≠ 0 := by
  rintro rfl
  exact one_ne_zero (eq_zero_of_forall_mul_eq_zero h (a := (1 : A)) fun b => rfl)

end Properties

section Integers

/-- The integers with the identity map are a Frobenius ring. -/
theorem isFrobeniusTrace_id : (AddMonoidHom.id ℤ).IsFrobeniusTrace where
  map_mul_comm a b := congrArg _ (mul_comm a b)
  bijective_adjoint := by
    refine ⟨fun a a' h => ?_, fun φ => ⟨φ 1, ?_⟩⟩
    · simpa using DFunLike.congr_fun h 1
    · ext
      simp

/-- The zero map on a non-zero ring is not the trace of a Frobenius ring. -/
theorem not_isFrobeniusTrace_zero : ¬ (0 : ℤ →+ ℤ).IsFrobeniusTrace :=
  fun h => ne_zero h rfl

/-- Multiplication by `2` on the integers is not the trace of a Frobenius ring: its pairing
`(a, b) ↦ 2 * a * b` is nondegenerate, but the identity of `ℤ` is not of the form
`b ↦ 2 * a * b`, so the pairing is not perfect. -/
theorem not_isFrobeniusTrace_mulLeft_two :
    (∀ a : ℤ, (∀ b, AddMonoidHom.mulLeft (2 : ℤ) (a * b) = 0) → a = 0) ∧
      ¬ (AddMonoidHom.mulLeft (2 : ℤ)).IsFrobeniusTrace := by
  refine ⟨fun a ha => ?_, fun h => ?_⟩
  · simpa using ha 1
  · obtain ⟨a, ha⟩ := h.bijective_adjoint.2 (AddMonoidHom.id ℤ)
    have h1 : (2 : ℤ) * (a * 1) = 1 := DFunLike.congr_fun ha 1
    omega

end Integers

section DualNumbers

/-- The dual numbers `ℤ[ε]` with the coefficient of `ε` are a Frobenius ring. -/
theorem isFrobeniusTrace_dualNumber_snd :
    (TrivSqZeroExt.sndHom ℤ ℤ).toAddMonoidHom.IsFrobeniusTrace where
  map_mul_comm a b := congrArg _ (mul_comm a b)
  bijective_adjoint := by
    have key : ∀ a b : DualNumber ℤ, (a * b).snd = a.fst * b.snd + a.snd * b.fst := fun a b => by
      simp [mul_comm]
    refine ⟨fun a a' h => ?_, fun φ =>
      ⟨TrivSqZeroExt.inl (φ (TrivSqZeroExt.inr 1)) + TrivSqZeroExt.inr (φ (TrivSqZeroExt.inl 1)),
        ?_⟩⟩
    · have h1 : (a * TrivSqZeroExt.inl 1).snd = (a' * TrivSqZeroExt.inl 1).snd :=
        DFunLike.congr_fun h (TrivSqZeroExt.inl 1)
      have h2 : (a * TrivSqZeroExt.inr 1).snd = (a' * TrivSqZeroExt.inr 1).snd :=
        DFunLike.congr_fun h (TrivSqZeroExt.inr 1)
      rw [key, key] at h1 h2
      simp only [TrivSqZeroExt.snd_inl, mul_zero, TrivSqZeroExt.fst_inl, mul_one, zero_add,
        TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inr, add_zero] at h1 h2
      exact TrivSqZeroExt.ext h2 h1
    · ext b
      have hb : b = b.fst • TrivSqZeroExt.inl (1 : ℤ) + b.snd • TrivSqZeroExt.inr (1 : ℤ) := by
        ext <;> simp
      change ((TrivSqZeroExt.inl (φ (TrivSqZeroExt.inr 1)) +
        TrivSqZeroExt.inr (φ (TrivSqZeroExt.inl 1)) : DualNumber ℤ) * b).snd = φ b
      conv_rhs => rw [hb]
      rw [key, map_add, map_zsmul, map_zsmul]
      simp [mul_comm, add_comm]

/-- The dual numbers `ℤ[ε]` with the constant coefficient are not a Frobenius ring: `ε` pairs
to zero with everything. -/
theorem not_isFrobeniusTrace_dualNumber_fst :
    ¬ (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap.toAddMonoidHom.IsFrobeniusTrace := fun h => by
  have h0 : (TrivSqZeroExt.inr 1 : DualNumber ℤ) = 0 :=
    eq_zero_of_forall_mul_eq_zero h fun b => by
      change (TrivSqZeroExt.inr 1 * b : DualNumber ℤ).fst = 0
      simp
  simpa using congrArg TrivSqZeroExt.snd h0

end DualNumbers

section GroupRing

variable (G : Type*) [Group G] [Finite G]

/-- The integral group ring of a finite group, with the coefficient of the identity element, is
a Frobenius ring. -/
theorem isFrobeniusTrace_groupRing :
    ((Finsupp.applyAddHom (1 : G)).comp
      (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := G)).toAddMonoidHom).IsFrobeniusTrace where
  map_mul_comm a b := by
    change (a * b).coeff 1 = (b * a).coeff 1
    rw [MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_mul_apply_right]
    simp [mul_comm]
  bijective_adjoint := by
    have key : ∀ (a : MonoidAlgebra ℤ G) (g : G) (n : ℤ),
        (a * MonoidAlgebra.single g n).coeff 1 = a.coeff g⁻¹ * n := fun a g n => by
      rw [MonoidAlgebra.coeff_mul_single_apply, one_mul]
    refine ⟨fun a a' h => ?_, fun φ => ?_⟩
    · refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
      have hg : (a * MonoidAlgebra.single g⁻¹ 1).coeff 1 =
          (a' * MonoidAlgebra.single g⁻¹ 1).coeff 1 :=
        DFunLike.congr_fun h (MonoidAlgebra.single g⁻¹ 1)
      simpa [key] using hg
    · cases nonempty_fintype G
      refine ⟨MonoidAlgebra.ofCoeff
        (Finsupp.equivFunOnFinite.symm fun g => φ (MonoidAlgebra.single g⁻¹ 1)), ?_⟩
      refine MonoidAlgebra.addMonoidHom_ext fun g n => ?_
      change ((MonoidAlgebra.ofCoeff
        (Finsupp.equivFunOnFinite.symm fun g => φ (MonoidAlgebra.single g⁻¹ 1)) :
          MonoidAlgebra ℤ G) * MonoidAlgebra.single g n).coeff 1 = φ (MonoidAlgebra.single g n)
      rw [key]
      have hn : (MonoidAlgebra.single g n : MonoidAlgebra ℤ G) =
          n • MonoidAlgebra.single g 1 := by
        simp
      rw [hn, map_zsmul]
      simp [mul_comm]

end GroupRing

section Matrices

/-- On the `2 × 2` integer matrices the sum of the off-diagonal entries has a perfect pairing,
but it is not the trace of a Frobenius ring, because it is not symmetric on products. -/
theorem not_isFrobeniusTrace_offDiagAddHom :
    Function.Bijective ((AddMonoidHom.compHom Matrix.offDiagAddHom).comp
      (AddMonoidHom.mul (R := Matrix (Fin 2) (Fin 2) ℤ))) ∧
      ¬ Matrix.offDiagAddHom.IsFrobeniusTrace :=
  ⟨Matrix.bijective_compHom_offDiagAddHom_mul,
    fun h => Matrix.offDiagAddHom_mul_ne (h.map_mul_comm _ _)⟩

end Matrices

end AddMonoidHom.IsFrobeniusTraceTests
