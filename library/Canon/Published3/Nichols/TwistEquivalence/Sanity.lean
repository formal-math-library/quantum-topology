/-
Tests of twist-equivalence of braidings of diagonal type.
-/
import Canon.Published3.Nichols.TwistEquivalence
import Canon.Lemmas.Links3.Nichols.TwistedNicholsAlgebra
import Canon.RingTheory.HopfAlgebra.BraidedVectorSpace.Diagonal
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Tests of twist-equivalence

Twist-equivalence is an equivalence relation; two braidings are twist-equivalent exactly when a
bilinear form twists the one into the other, and then a linear isomorphism of their Nichols algebras
keeps the generators.  Over an algebraically closed field every braiding of diagonal type is
twist-equivalent to a symmetric one.  The quantum plane is twist-equivalent to the
flip of the plane, and the flip of a line is not twist-equivalent to its negative.
-/

namespace Published3.Nichols.TwistEquivalenceSanity

variable {I k : Type*} [Field k]

/-- Twist-equivalence is an equivalence relation. -/
theorem equivalence : Equivalence (IsTwistEquivalent (I := I) (k := k)) where
  refl _ := ⟨fun _ => rfl, fun _ _ => rfl⟩
  symm h := ⟨fun i => (h.1 i).symm, fun i j => (h.2 i j).symm⟩
  trans h h' := ⟨fun i => (h.1 i).trans (h'.1 i), fun i j => (h.2 i j).trans (h'.2 i j)⟩

/-- The twist of the braiding `q` by the bilinear form with the values `σ i j` on the generators is
the braiding with the matrix `σ i j * (σ j i)⁻¹ * q i j`, and the braidings that are
twist-equivalent to `q` are the twists of `q`. -/
theorem iff_exists_twist (q q' : I → I → kˣ) :
    IsTwistEquivalent q q' ↔
      ∃ σ : I → I → kˣ, ∀ i j, q' i j = σ i j * (σ j i)⁻¹ * q i j := by
  classical
  constructor
  · intro h
    let := linearOrderOfSTO (WellOrderingRel (α := I))
    refine ⟨fun i j => if i ≤ j then q' i j * (q i j)⁻¹ else 1, fun i j => ?_⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij.le, hij.not_ge]
    · simp [h.1 i]
    · have h2 := h.2 i j
      simp only [hij.le, hij.not_ge, if_true, if_false, one_mul, mul_inv, inv_inv]
      rw [mul_assoc, mul_comm (q j i), h2, mul_comm (q' i j), inv_mul_cancel_left]
  · rintro ⟨σ, h⟩
    refine ⟨fun i => by rw [h i i, mul_inv_cancel, one_mul], fun i j => ?_⟩
    rw [h i j, h j i, mul_mul_mul_comm,
      show σ i j * (σ j i)⁻¹ * (σ j i * (σ i j)⁻¹) = 1 by group, one_mul]

/-- The Nichols algebras of twist-equivalent braidings are isomorphic as vector spaces, by an
isomorphism that keeps the generators. -/
theorem exists_nicholsAlgebra_equiv [DecidableEq I] {q q' : I → I → kˣ}
    (h : IsTwistEquivalent q q') :
    ∃ ψ : NicholsAlgebra q ≃ₗ[k] NicholsAlgebra q', ψ 1 = 1 ∧
      ∀ i, ψ (Ideal.Quotient.mk _ (FreeAlgebra.ι k i)) =
        Ideal.Quotient.mk _ (FreeAlgebra.ι k i) := by
  obtain ⟨σ, hσ⟩ := (iff_exists_twist q q').1 h
  refine ⟨Links.NicholsTwist.twistEquiv hσ, ?_, fun i => ?_⟩
  · exact (Links.NicholsTwist.twistEquiv_mk hσ 1).trans (by simp)
  · exact (Links.NicholsTwist.twistEquiv_mk hσ _).trans (by simp)

/-- Over an algebraically closed field every braiding of diagonal type is twist-equivalent to one
with a symmetric matrix. -/
theorem exists_symmetric [IsAlgClosed k] (q : I → I → kˣ) :
    ∃ q' : I → I → kˣ, (∀ i j, q' i j = q' j i) ∧ IsTwistEquivalent q q' := by
  classical
  have hroot : ∀ x : kˣ, ∃ y : kˣ, y * y = x := fun x => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_eq_mul_self (x : k)
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact x.ne_zero (by simp at hy)
    exact ⟨Units.mk0 y hy0, Units.ext hy.symm⟩
  choose r hr using hroot
  refine ⟨fun i j => if i = j then q i i else r (q i j * q j i), fun i j => ?_, fun i => by simp,
    fun i j => ?_⟩
  · by_cases hij : i = j
    · subst hij
      rfl
    · simp [hij, Ne.symm hij, mul_comm]
  · by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij, mul_comm (q j i), hr]

/-- The matrices of scalars of twist-equivalent braidings are twist-equivalent in the sense of
`Matrix.IsTwistEquivalent`, and conversely. -/
theorem iff_matrix (q q' : I → I → kˣ) :
    IsTwistEquivalent q q' ↔
      Matrix.IsTwistEquivalent (Matrix.of fun i j => (q i j : k))
        (Matrix.of fun i j => (q' i j : k)) := by
  simp [IsTwistEquivalent, Matrix.IsTwistEquivalent, Units.ext_iff]

/-- The flip of a line is not twist-equivalent to its negative: the symmetric algebra of the line
is not the exterior algebra. -/
theorem not_isTwistEquivalent_neg :
    ¬ IsTwistEquivalent (fun _ _ : Fin 1 => (1 : ℚˣ)) fun _ _ => -1 :=
  fun h => absurd (h.1 0) (by decide +kernel)

/-- The quantum plane `x y = t y x` is twist-equivalent to the flip of the plane, here for
`t = 2`. -/
theorem isTwistEquivalent_quantumPlane :
    IsTwistEquivalent ![![1, Units.mk0 (2 : ℚ) two_ne_zero],
      ![(Units.mk0 (2 : ℚ) two_ne_zero)⁻¹, 1]] fun _ _ : Fin 2 => 1 := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> simp

/-- The braiding of the plane with `q 0 1 = q 1 0 = 2` is not twist-equivalent to the flip. -/
theorem not_isTwistEquivalent_flip :
    ¬ IsTwistEquivalent ![![1, Units.mk0 (2 : ℚ) two_ne_zero],
      ![Units.mk0 (2 : ℚ) two_ne_zero, 1]] fun _ _ : Fin 2 => 1 := by
  intro h
  have h1 := congrArg Units.val (h.2 0 1)
  norm_num at h1

end Published3.Nichols.TwistEquivalenceSanity
