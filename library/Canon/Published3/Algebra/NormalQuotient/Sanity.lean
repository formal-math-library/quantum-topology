import Canon.Lemmas.Links3.Algebra.SkewPolynomialVariable
import Canon.Published3.Algebra.NormalElement.Sanity
import Canon.Published3.Algebra.NormalQuotient
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Tests of quotients by a normal regular element

* The target is the quotient ring by the two-sided ideal of the element;
* for a commutative ring the elements are those that are not zero divisors;
* the variable of a skew polynomial ring, whose quotient is the ring of coefficients, is an example
  if the endomorphism is bijective, and only then.
-/

namespace Published3

variable {A B : Type*} [Ring A] [Ring B] {π : A →+* B} {z : A}

/-- Property. The target of the homomorphism is the quotient by the two-sided ideal of `z`. -/
theorem IsNormalQuotient.exists_ringEquiv (h : IsNormalQuotient π z) :
    ∃ e : (TwoSidedIdeal.span {z}).ringCon.Quotient ≃+* B,
      ∀ a, e ((TwoSidedIdeal.span {z}).ringCon.mk' a) = π a := by
  have hI : TwoSidedIdeal.span {z} = TwoSidedIdeal.ker π := by
    refine le_antisymm (TwoSidedIdeal.span_le.2 ?_) fun a ha => ?_
    · rw [Set.singleton_subset_iff]
      exact (TwoSidedIdeal.mem_ker π).2 ((h.mem_ker_iff z).2 ⟨1, mul_one z⟩)
    · obtain ⟨b, rfl⟩ := (h.mem_ker_iff a).1 ((TwoSidedIdeal.mem_ker π).1 ha)
      exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl)
  rw [hI]
  exact ⟨RingEquiv.ofBijective (RingCon.kerLift π)
    ⟨RingCon.kerLift_injective π, fun b => (h.surjective b).imp' (RingCon.toQuotient ·) fun _ hb =>
      hb⟩, fun _ => rfl⟩

/-- Value. For a commutative ring, the projection to the ring modulo `z` is such a quotient exactly
if `z` is not a zero divisor. -/
theorem isNormalQuotient_mk_iff {A : Type*} [CommRing A] {z : A} :
    IsNormalQuotient (Ideal.Quotient.mk (Ideal.span {z})) z ↔ z ∈ nonZeroDivisors A := by
  rw [← isRegular_iff_mem_nonZeroDivisors]
  refine ⟨fun h => ⟨h.regular, fun a b hab => h.regular (by simpa [mul_comm z] using hab)⟩, fun h =>
    ⟨Ideal.Quotient.mk_surjective, isNormalElement_of_forall_commute fun a => Commute.all _ _,
      h.left, fun a => ?_⟩⟩
  rw [Ideal.mk_ker, Ideal.mem_span_singleton]
  exact exists_congr fun b => eq_comm

/-- Value. The ring of the integers modulo `n` is the quotient of the integers by `n` if `n` is not
zero. -/
theorem isNormalQuotient_intCast_iff {n : ℕ} :
    IsNormalQuotient (Int.castRingHom (ZMod n)) n ↔ n ≠ 0 := by
  refine ⟨?_, fun hn => ⟨ZMod.intCast_surjective, isNormalElement_of_forall_commute fun _ =>
    Commute.all _ _, fun a b hab => by simpa [hn] using hab, fun a =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd a n).trans (exists_congr fun _ => eq_comm)⟩⟩
  rintro h rfl
  exact absurd (h.regular (by simp : ((0 : ℕ) : ℤ) * 0 = (0 : ℕ) * 1)) (by decide)

/-- Non-example. The ring of the integers modulo two is not such a quotient of the ring of the
integers modulo four, because two is a zero divisor. -/
theorem not_isNormalQuotient_two :
    ¬ IsNormalQuotient (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) 2 := fun h =>
  absurd (h.regular (by decide : (2 : ZMod 4) * 2 = 2 * 0)) (by decide)

/-- Value. The evaluation of skew polynomials at zero is the quotient by the variable exactly if the
endomorphism of the coefficients is bijective. -/
theorem isNormalQuotient_skewVariable_iff {R : Type*} [Ring R] {σ : R →+* R} :
    IsNormalQuotient (SkewPolynomialRing.lift (RingHom.id R) 0
      fun a => (zero_mul a).trans (mul_zero _).symm) (SkewPolynomialRing.X σ) ↔
        Function.Bijective σ := by
  refine ⟨fun h => ⟨SkewPolynomialRing.isLeftRegular_X_iff.1 h.regular,
    isNormalElement_X_iff.1 h.isNormalElement⟩, fun h =>
    ⟨fun a => ⟨_, SkewPolynomialRing.lift_C _ _ _ a⟩, isNormalElement_X_iff.2 h.2,
      SkewPolynomialRing.isLeftRegular_X_iff.2 h.1, fun p => ⟨fun hp => ?_, ?_⟩⟩⟩
  · obtain ⟨a, q, rfl⟩ := SkewPolynomialRing.exists_C_add_mul_X_eq p
    rw [RingHom.mem_ker, map_add, map_mul, SkewPolynomialRing.lift_X, mul_zero, add_zero,
      SkewPolynomialRing.lift_C, RingHom.id_apply] at hp
    rw [hp, map_zero, zero_add]
    exact (SkewPolynomialRing.exists_mul_X_eq h.2 q).imp fun _ => Eq.symm
  · rintro ⟨q, rfl⟩
    rw [RingHom.mem_ker, map_mul, SkewPolynomialRing.lift_X, zero_mul]

/-- Value. In the opposite ring the variable can always be cancelled on the left, and the evaluation
at zero is the quotient by it exactly if the endomorphism of the coefficients is onto. -/
theorem isNormalQuotient_op_skewVariable_iff {R : Type*} [Ring R] {σ : R →+* R} :
    IsNormalQuotient (RingHom.op (SkewPolynomialRing.lift (RingHom.id R) 0
      fun a => (zero_mul a).trans (mul_zero _).symm)) (MulOpposite.op (SkewPolynomialRing.X σ)) ↔
        Function.Surjective σ := by
  have hn : IsNormalElement (MulOpposite.op (SkewPolynomialRing.X σ)) ↔
      IsNormalElement (SkewPolynomialRing.X σ) := by
    rw [isNormalElement_iff, isNormalElement_iff, and_comm, MulOpposite.op_surjective.forall,
      MulOpposite.op_surjective.forall]
    simp only [MulOpposite.op_surjective.exists, ← MulOpposite.op_mul, MulOpposite.op_inj]
  have h0 (a : R) : 0 * RingHom.id R a = RingHom.id R (σ a) * 0 := by rw [zero_mul, mul_zero]
  rw [← isNormalElement_X_iff, ← hn]
  refine ⟨fun h => h.isNormalElement, fun h => ⟨fun a => ⟨MulOpposite.op _, congrArg MulOpposite.op
    (SkewPolynomialRing.lift_C _ 0 h0 a.unop)⟩, h, fun a b hab => MulOpposite.unop_injective
    (SkewPolynomialRing.isRightRegular_X (congrArg MulOpposite.unop hab)),
    fun p => ⟨fun hp => ?_, ?_⟩⟩⟩
  · obtain ⟨a, q, hq⟩ := SkewPolynomialRing.exists_C_add_mul_X_eq p.unop
    have ha : SkewPolynomialRing.lift (RingHom.id R) 0 h0 p.unop = 0 := congrArg MulOpposite.unop hp
    rw [← hq, map_add, map_mul, SkewPolynomialRing.lift_X, mul_zero, add_zero,
      SkewPolynomialRing.lift_C, RingHom.id_apply] at ha
    rw [ha, map_zero, zero_add] at hq
    exact ⟨MulOpposite.op q, congrArg MulOpposite.op hq⟩
  · rintro ⟨q, rfl⟩
    refine congrArg MulOpposite.op
      ((map_mul (SkewPolynomialRing.lift (RingHom.id R) 0 h0) _ _).trans ?_)
    rw [MulOpposite.unop_op, SkewPolynomialRing.lift_X, mul_zero]

end Published3
