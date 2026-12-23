/-
Tests for the divisor of a differential on a function field.
-/
import Canon.Lemmas.Links3.FunctionField.FormDivisor
import Canon.Lemmas.Links3.FunctionField.RationalDivisor
import Canon.Published3.FunctionField.Adeles
import Canon.Published3.FunctionField.Basic.Sanity
import Canon.Published3.FunctionField.FormDivisor

/-!
# Tests for `Canon.Published3.FunctionField.FormDivisor`

The order of `f dt` at a place where `t` has order one is that of `f`. Multiplying a differential by
a function adds their divisors, so the divisors of two differentials are linearly equivalent. The
degree of such a divisor is `2g - 2`. On the projective line the differential `f dX` has the divisor
of `f` minus twice the point at infinity.
-/

namespace Published3.FormDivisorSanity

open AlgebraicSet KaehlerDifferential Polynomial Published3.FunctionField
open CurveField (IsCurveField)

variable {k : Type*} [Field k]

/-- A function field of one variable has the finiteness properties used in the lemmas. -/
theorem isCurveField (K : Type*) [Field K] [Algebra k K] [h : IsFunctionField k K] :
    IsCurveField k K :=
  let ⟨h1, h2⟩ := isFunctionField_iff_trdeg.1 h
  { h1 with trdeg_eq_one := h2 }

/-- The dimension of the first cohomology of a family of subspaces. -/
theorem finrank_H1 {K V : Type*} [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
    (L : Place k K → Submodule k V) :
    Module.finrank k (CurveField.H1 L) = Module.finrank k (H1 L) := by
  have h : (boundedAdeles L).map (adeles L).subtype = CurveField.boundedAdeles L :=
    (Submodule.map_comap_subtype _ _).trans (inf_eq_right.2 (CurveField.boundedAdeles_le_adeles L))
  have h' : (CurveField.principalPart L).submoduleOf (adeles L) = trivialAdeles L := by
    refine Submodule.map_injective_of_injective (Submodule.subtype_injective _) ?_
    rw [trivialAdeles, Submodule.map_sup, h]
    simp only [Submodule.submoduleOf, Submodule.map_comap_subtype]
    rw [inf_comm, inf_comm (adeles L)]
    exact sup_inf_assoc_of_le _ (CurveField.boundedAdeles_le_adeles L)
  exact LinearEquiv.finrank_eq (Submodule.quotEquivOfEq _ _ h' : CurveField.H1 L ≃ₗ[k] H1 L)

variable [IsAlgClosed k]

section General

variable {K : Type*} [Field K] [Algebra k K] [IsFunctionField k K]

/-- **The order does not depend on the coordinate:** for every element `t` of order one at `x` the
order of `f dt` is that of `f`. -/
theorem formOrder_smul_D_coordinate (x : Place k K) {t : K} (ht : x.ord t = 1) (f : K) :
    formOrder x (f • D k K t) = x.ord f := by
  have := isCurveField (k := k) K
  exact formOrder_smul_D ht f

/-- The order of the differential 0 is 0. -/
theorem formOrder_zero (x : Place k K) : formOrder x (0 : Ω[K⁄k]) = 0 := by
  have := isCurveField (k := k) K
  obtain ⟨t, -, ht⟩ := CurveField.exists_ord_eq_one x
  rw [← zero_smul K (D k K t), formOrder_smul_D_coordinate x ht, x.ord_zero]

variable [CharZero k]

/-- The order of a product of a function and a differential is the sum of their orders. -/
theorem formOrder_smul (x : Place k K) {f : K} (hf : f ≠ 0) {ω : Ω[K⁄k]} (hω : ω ≠ 0) :
    formOrder x (f • ω) = x.ord f + formOrder x ω := by
  have := isCurveField (k := k) K
  obtain ⟨t, -, ht⟩ := CurveField.exists_ord_eq_one x
  obtain ⟨g, rfl⟩ := CurveField.exists_smul_eq_of_ne_zero
    (CurveField.D_ne_zero_of_ord_eq_one x ht) ω
  have hg : g ≠ 0 := fun h => hω (by rw [h, zero_smul])
  rw [smul_smul, formOrder_smul_D ht, formOrder_smul_D ht, x.ord_mul hf hg]

/-- The divisors of nonzero differentials are linearly equivalent. -/
theorem formDivisor_smul {f : K} (hf : f ≠ 0) {ω : Ω[K⁄k]} (hω : ω ≠ 0) :
    formDivisor (f • ω) = principalDivisor f + formDivisor ω := by
  have := isCurveField (k := k) K
  ext x
  rw [Finsupp.add_apply, formDivisor_apply, formDivisor_apply, principalDivisor_apply,
    formOrder_smul x hf hω]

/-- The divisor of a nonzero differential has degree `2g - 2`. -/
theorem degree_formDivisor {ω : Ω[K⁄k]} (hω : ω ≠ 0) :
    degree (formDivisor ω) = 2 * genus k K - 2 := by
  have := isCurveField (k := k) K
  have h : CurveField.genus k K = genus k K := finrank_H1 _
  rw [← h, ← CurveField.degree_formDivisor hω, degree_eq_sum, formDivisor_eq]
  rfl

end General

/-- The field of rational functions is a function field. -/
instance : IsFunctionField k (RatFunc k) :=
  IsFunctionFieldSanity.isFunctionField_iff_functionField.2
    ⟨Algebra.id _, inferInstance, inferInstanceAs (FiniteDimensional (RatFunc k) (RatFunc k))⟩

/-- The differential `dX` has no zeros and no poles on the affine line, and a double pole at
infinity. -/
theorem formOrder_smul_D_X (x : Place k (RatFunc k)) {f : RatFunc k} (hf : f ≠ 0) :
    formOrder x (f • D k (RatFunc k) RatFunc.X) =
      x.ord f - Finsupp.single (placeInfty k) 2 x := by
  have := isCurveField (k := k) (RatFunc k)
  rcases x.eq_placeInfty_or_exists_eq_placeOfPrime with rfl | ⟨u, rfl⟩
  · have hX : (placeInfty k).ord (RatFunc.X : RatFunc k) = -1 := by
      rw [ord_placeInfty, RatFunc.intDegree_X]
    have ht : (placeInfty k).ord (RatFunc.X : RatFunc k)⁻¹ = 1 := by
      rw [Place.ord_inv, hX, neg_neg]
    have h : D k (RatFunc k) RatFunc.X =
        (-(RatFunc.X : RatFunc k) ^ 2) • D k (RatFunc k) (RatFunc.X)⁻¹ := by
      have := (D k (RatFunc k)).leibniz_inv (RatFunc.X : RatFunc k)⁻¹
      rwa [inv_inv] at this
    rw [h, smul_smul, formOrder_smul_D ht, Finsupp.single_eq_same, mul_neg, Place.ord_neg,
      Place.ord_mul _ hf (pow_ne_zero 2 RatFunc.X_ne_zero), Place.ord_pow, hX]
    ring
  · obtain ⟨a, ha⟩ : ∃ a : k, u.asIdeal = Ideal.span {X - C a} := by
      obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal u.asIdeal).principal
      have hu : ¬IsUnit p := fun h =>
        u.isPrime.ne_top (hp.trans (Ideal.span_singleton_eq_top.2 h))
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p fun h =>
        hu (isUnit_iff_degree_eq_zero.2 h)
      refine ⟨a, u.isMaximal.eq_of_le (fun h => not_isUnit_X_sub_C a
        (Ideal.span_singleton_eq_top.1 h)) ?_⟩
      rw [hp]
      exact Ideal.span_singleton_le_span_singleton.2 (dvd_iff_isRoot.2 ha)
    have h : D k (RatFunc k) RatFunc.X =
        D k (RatFunc k) (algebraMap k[X] (RatFunc k) (X - C a)) := by
      rw [map_sub, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
        Derivation.map_algebraMap, sub_zero]
    rw [h, formOrder_smul_D (ord_placeOfPrime_generator u ha),
      Finsupp.single_eq_of_ne (placeOfPrime_ne_placeInfty u), sub_zero]

/-- The divisor of `f dX` is the divisor of `f` minus twice the point at infinity. -/
theorem formDivisor_smul_D_X {f : RatFunc k} (hf : f ≠ 0) :
    formDivisor (f • D k (RatFunc k) RatFunc.X) =
      principalDivisor f - Finsupp.single (placeInfty k) 2 := by
  have h : ∀ x : Place k (RatFunc k), formOrder x (f • D k (RatFunc k) RatFunc.X) =
      (principalDivisor f - Finsupp.single (placeInfty k) 2 : Place k (RatFunc k) →₀ ℤ) x :=
    fun x => by rw [formOrder_smul_D_X x hf, Finsupp.sub_apply, principalDivisor_ratFunc_apply]
  have hfin : (Function.support fun x : Place k (RatFunc k) =>
      formOrder x (f • D k (RatFunc k) RatFunc.X)).Finite := by
    rw [funext h]
    exact Finsupp.hasFiniteSupport _
  rw [formDivisor, dif_pos hfin]
  exact Finsupp.ext h

end Published3.FormDivisorSanity
