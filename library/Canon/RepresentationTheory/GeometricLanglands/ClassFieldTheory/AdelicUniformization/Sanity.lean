import Canon.Lemmas.Links3.FunctionField.LineDivisor
import Canon.RepresentationTheory.GeometricLanglands.ClassFieldTheory.AdelicUniformization

/-!
# Tests for the adelic uniformization

An idèle that is a uniformizer at one closed point and a unit elsewhere goes to the line bundle of
this point. Every line bundle comes from an idèle, and the idèles of the trivial bundle are those
that are a function up to units. On the projective line the uniformizer at infinity goes to a bundle
of infinite order, so that the degree is not lost.
-/

namespace ComplementaryLemmas.FunctionField.AdelicUniformizationSanity

universe u

open AlgebraicSet Published3.FunctionField

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- **A uniformizer at a closed point goes to the line bundle of this point**, whatever the units at
the other points are. -/
theorem adelicUniformization_uniformizer (x : Place k F) {f : F} (hf : x.ord f = 1)
    (a : FunctionField.IdeleGroup k F)
    (hx : (a : FunctionField.AdeleRing k F) (placeOf x) = algebraMap F (placeOf x).Completion f)
    (h : ∀ y, y ≠ x → Valued.v ((a : FunctionField.AdeleRing k F) (placeOf y)) = 1) :
    adelicUniformization a = QuotientAddGroup.mk (Finsupp.single x 1) := by
  classical
  refine congrArg _ (Finsupp.ext fun y => ?_)
  rw [Finsupp.single_apply]
  split_ifs with hy
  · obtain rfl := hy
    exact (congrArg (localOrder x) hx).trans ((localOrder_algebraMap x f).trans hf)
  · exact localOrder_eq_zero y (h y (Ne.symm hy))

/-- The divisor of a product of idèles is the sum of their divisors. -/
theorem ideleDivisor_mul (a b : FunctionField.IdeleGroup k F) :
    ideleDivisor (a * b) = ideleDivisor a + ideleDivisor b :=
  Finsupp.ext fun x => localOrder_mul x (component_ne_zero a _) (component_ne_zero b _)

/-- The product of idèles goes to the tensor product of the line bundles. -/
theorem adelicUniformization_mul (a b : FunctionField.IdeleGroup k F) :
    adelicUniformization (a * b) = adelicUniformization a + adelicUniformization b :=
  congrArg QuotientAddGroup.mk (ideleDivisor_mul a b)

/-- The idèle with the component `f` at `x` has the order of `f` at `x` as its only coefficient. -/
theorem ideleDivisor_singleIdele (x : Place k F) (f : Fˣ) :
    ideleDivisor (singleIdele x f) = Finsupp.single x (x.ord f) := by
  classical
  refine Finsupp.ext fun y => ?_
  rw [Finsupp.single_apply]
  split_ifs with hy
  · obtain rfl := hy
    exact (congrArg (localOrder x) (singleIdele_same x f)).trans (localOrder_algebraMap x f)
  · refine localOrder_eq_zero y ?_
    rw [singleIdele_of_ne f (Ne.symm hy), map_one]

/-- Every line bundle comes from an idèle. -/
theorem adelicUniformization_surjective :
    Function.Surjective
      (adelicUniformization : FunctionField.IdeleGroup k F → DivisorClass k F) := by
  have h (D : Place k F →₀ ℤ) : ∃ a : FunctionField.IdeleGroup k F, ideleDivisor a = D := by
    induction D using Finsupp.induction_linear with
    | zero =>
      refine ⟨1, Finsupp.ext fun x => localOrder_eq_zero x ?_⟩
      exact map_one _
    | add D E hD hE =>
      obtain ⟨a, rfl⟩ := hD
      obtain ⟨b, rfl⟩ := hE
      exact ⟨a * b, ideleDivisor_mul a b⟩
    | single x n =>
      obtain ⟨f, hf⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_surjective F
        (IsDiscreteValuationRing.maximalIdeal x.ring) (WithZero.exp (-n))
      have hf0 : f ≠ 0 := by
        rintro rfl
        exact WithZero.exp_ne_zero (hf.symm.trans (map_zero _))
      refine ⟨singleIdele x (Units.mk0 f hf0), (ideleDivisor_singleIdele x _).trans (congrArg _ ?_)⟩
      exact (congrArg (fun t => -WithZero.log t) hf).trans (by rw [WithZero.log_exp, neg_neg])
  intro c
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨a, rfl⟩ := h D
  exact ⟨a, rfl⟩

/-- The idèles of the trivial line bundle are those that agree with one function up to units. -/
theorem adelicUniformization_eq_zero_iff [CurveField.IsCurveField k F]
    (a : FunctionField.IdeleGroup k F) : adelicUniformization a = 0 ↔
      ∃ f : F, f ≠ 0 ∧ ∀ x : Place k F, Valued.v ((a : FunctionField.AdeleRing k F) (placeOf x)) =
        Valued.v (algebraMap F (placeOf x).Completion f) := by
  have key (f : F) (hf : f ≠ 0) : principalDivisor f = ideleDivisor a ↔ ∀ x : Place k F,
      Valued.v ((a : FunctionField.AdeleRing k F) (placeOf x)) =
        Valued.v (algebraMap F (placeOf x).Completion f) := by
    refine Finsupp.ext_iff.trans (forall_congr' fun x => ?_)
    rw [← localOrder_eq_iff x (component_ne_zero a _) ((map_ne_zero _).2 hf), localOrder_algebraMap,
      principalDivisor_apply_of_finite (finite_support_ord f), eq_comm]
    rfl
  refine (QuotientAddGroup.eq_zero_iff _).trans (exists_congr fun f => ?_)
  exact and_congr_right fun hf => key f hf

/-- On the projective line the multiples of the class of a uniformizer at infinity are not zero. -/
theorem zsmul_adelicUniformization_infty_ne_zero {n : ℤ} (hn : n ≠ 0) :
    n • adelicUniformization
      (singleIdele (placeInfty k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹) ≠ 0 := by
  intro h
  obtain ⟨f, -, hf⟩ := (QuotientAddGroup.eq_zero_iff
    (n • ideleDivisor (singleIdele (placeInfty k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹))).1 h
  have h1 := degree_principalDivisor_ratFunc f
  rw [hf, ideleDivisor_singleIdele, Units.val_inv_eq_inv_val, Units.val_mk0, Place.ord_inv,
    ord_placeInfty, RatFunc.intDegree_X, neg_neg, Finsupp.smul_single, degree_single,
    placeDegree_placeInfty] at h1
  simp [hn] at h1

end ComplementaryLemmas.FunctionField.AdelicUniformizationSanity
