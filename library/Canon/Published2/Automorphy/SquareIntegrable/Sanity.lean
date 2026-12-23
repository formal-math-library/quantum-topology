/-
Tests of square integrable automorphic maps.
-/
import Canon.Lemmas.Links2.Automorphy.Multiplicative
import Canon.Published2.Automorphy.SquareIntegrable
import Canon.Published2.FlatForm.HalfSpace.Sanity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Square integrable automorphic maps: tests

* The fundamental domain does not matter (`isSquareIntegrable_iff`).
* For the trivial group the square integrable automorphic maps are the square integrable functions
  (`isSquareIntegrable_iff_memLp`), and for the translations of the line by integers they are the
  square integrable functions on the circle (`isSquareIntegrable_comp_coe_iff`).  A function with a
  periodic norm that is not periodic is not one of them (`isSquareIntegrable_exp_iff`), but it is
  square integrable for the automorphy factor of a character, provided that the character is unitary
  (`isSquareIntegrable_character_iff`).
* On hyperbolic 3-space they are the square integrable forms of degree zero
  (`isSquareIntegrable_iff_ofFunction`).
-/

noncomputable section

namespace Published2.Automorphy.SquareIntegrableTests

open Hyperbolic MeasureTheory
open scoped Manifold MatrixGroups

attribute [local instance] FlatForm.halfSpaceChart

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D] [MeasurableSpace D] {μ : Measure D}
  {G : Type*} [Group G] [MulAction G D] [MeasurableConstSMul G D] [SMulInvariantMeasure G D μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Every fundamental domain decides whether an automorphic map is square integrable. -/
theorem isSquareIntegrable_iff [Countable G] {J : G → D → V ≃L[𝕜] V} (hJ : IsUnitaryFactor I J)
    {F : Set D} (hF : IsFundamentalDomain G F μ) (r : D → V) : IsSquareIntegrable I μ J r ↔
      IsAutomorphic J r ∧ AEStronglyMeasurable r μ ∧ ∫⁻ x in F, ‖r x‖ₑ ^ 2 ∂μ < ⊤ := by
  refine (and_iff_right ‹Countable G›).trans <|
    (and_iff_right fun g => measurePreserving_smul g μ).trans <| (and_iff_right hJ).trans <|
    and_congr_right fun hr => and_congr_right fun _ => ⟨?_, fun h => ⟨F, hF, h⟩⟩
  rintro ⟨F', hF', h⟩
  rwa [hF.setLIntegral_eq hF' _ fun g x => ?_]
  rw [hr, enorm_eq_iff_norm_eq.2 (hJ.2 g x (r x))]

omit [TopologicalSpace D] in
/-- The square integrable functions in terms of the integral of the squared norm. -/
theorem memLp_two_iff (r : D → V) :
    MemLp r 2 μ ↔ AEStronglyMeasurable r μ ∧ ∫⁻ x, ‖r x‖ₑ ^ 2 ∂μ < ⊤ := by
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top]
  simp

omit [MeasurableSpace D] [MeasurableConstSMul G D] in
/-- The trivial factor is unitary. -/
theorem isUnitaryFactor_refl : IsUnitaryFactor I fun (_ : G) (_ : D) => .refl 𝕜 V :=
  ⟨⟨fun _ => contMDiff_const, fun _ _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

/-- For the trivial group every square integrable function is automorphic. -/
theorem isSquareIntegrable_iff_memLp [Subsingleton G] (r : D → V) :
    IsSquareIntegrable I μ (fun (_ : G) _ => .refl 𝕜 V) r ↔ MemLp r 2 μ := by
  have h1 : ∀ (g : G) (x : D), g • x = x := fun g x => by rw [Subsingleton.elim g 1, one_smul]
  have h2 : IsFundamentalDomain G Set.univ μ :=
    .mk' .univ fun x => ⟨1, Set.mem_univ _, fun g _ => Subsingleton.elim g 1⟩
  rw [isSquareIntegrable_iff isUnitaryFactor_refl h2, memLp_two_iff, Measure.restrict_univ]
  exact and_iff_right fun g x => congrArg r (h1 g x)

end General

/-- The translations of the line by integers: an automorphic map is a function on the circle, and it
is square integrable if it is so on the circle. -/
theorem isSquareIntegrable_comp_coe_iff {f : UnitAddCircle → ℂ} (hf : Measurable f) :
    IsSquareIntegrable 𝓘(ℝ) volume (fun (_ : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      (_ : ℝ) => .refl ℝ ℂ) (fun x => f x) ↔ MemLp f 2 := by
  have h1 := isAddFundamentalDomain_Ioc one_pos 0
  have h2 : IsFundamentalDomain (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      (Set.Ioc (0 : ℝ) (0 + 1)) := ⟨h1.nullMeasurableSet, h1.ae_covers, h1.aedisjoint⟩
  rw [isSquareIntegrable_iff isUnitaryFactor_refl h2,
    ← (AddCircle.measurePreserving_mk 1 0).map_eq,
    memLp_map_measure_iff hf.aestronglyMeasurable (by fun_prop), memLp_two_iff]
  have h7 : Measurable fun x : ℝ => f x := hf.comp AddCircle.measurable_mk'
  refine ⟨fun h => ⟨h7.aestronglyMeasurable, h.2.2⟩, fun h => ⟨fun g x => congrArg f ?_,
    h7.aestronglyMeasurable, h.2⟩⟩
  exact (AddCircle.coe_add _ _ _).trans (add_eq_right.2
    ((QuotientAddGroup.eq_zero_iff _).2 g.toAdd.2))

/-- The function `exp (2 π i θ x)` has the absolute value one if `θ` is real. -/
theorem norm_exp {θ : ℂ} (hθ : θ.im = 0) (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * θ * x)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [hθ]

/-- The function `exp (2 π i θ x)` on the line is automorphic, for every complex number `θ`, if the
integer `n` acts on the values by `exp (2 π i θ n)`.  It is square integrable exactly when `θ` is
real, as this action is unitary for no other `θ`. -/
theorem isSquareIntegrable_character_iff (θ : ℂ) :
    IsSquareIntegrable 𝓘(ℝ) volume (fun (g : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      (_ : ℝ) => ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0
        (Complex.exp (2 * Real.pi * Complex.I * θ * (g.toAdd : ℝ))) (Complex.exp_ne_zero _)))
      (fun x => Complex.exp (2 * Real.pi * Complex.I * θ * x)) ↔ θ.im = 0 := by
  constructor
  · rintro ⟨-, -, h, -⟩
    have h1 := h.2 (.ofAdd ⟨1, AddSubgroup.mem_zmultiples 1⟩) 0 (1 : ℂ)
    have h2 : ‖Complex.exp (2 * Real.pi * Complex.I * θ * ((1 : ℝ) : ℂ)) * 1‖ = ‖(1 : ℂ)‖ := h1
    rw [mul_one, norm_one, Complex.norm_exp, Real.exp_eq_one_iff] at h2
    simpa [Real.pi_ne_zero] using h2
  · intro hθ
    have h1 := isAddFundamentalDomain_Ioc one_pos 0
    refine ⟨inferInstance, fun g => measurePreserving_smul g _,
      ⟨⟨fun _ => contMDiff_const, fun g h _ v => ?_⟩, fun g _ v => ?_⟩, fun g x => ?_,
      Continuous.aestronglyMeasurable (by fun_prop), Set.Ioc (0 : ℝ) (0 + 1),
      ⟨h1.nullMeasurableSet, h1.ae_covers, h1.aedisjoint⟩, ?_⟩
    · change Complex.exp (2 * Real.pi * Complex.I * θ * ((g.toAdd + h.toAdd : ℝ) : ℂ)) * v =
        Complex.exp (2 * Real.pi * Complex.I * θ * (g.toAdd : ℝ)) *
          (Complex.exp (2 * Real.pi * Complex.I * θ * (h.toAdd : ℝ)) * v)
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
    · exact (norm_mul _ v).trans (by rw [Units.val_mk0, norm_exp hθ, one_mul])
    · change Complex.exp (2 * Real.pi * Complex.I * θ * ((g.toAdd + x : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * θ * (g.toAdd : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * θ * x)
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    · simp only [← enorm_norm (Complex.exp _), norm_exp hθ, enorm_one, one_pow, lintegral_one,
        Measure.restrict_apply_univ, measure_Ioc_lt_top]

/-- The function `exp (2 π i θ x)` on the line is a square integrable function on the circle exactly
when `θ` is an integer. -/
theorem isSquareIntegrable_exp_iff (θ : ℝ) :
    IsSquareIntegrable 𝓘(ℝ) volume (fun (_ : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      (_ : ℝ) => .refl ℝ ℂ) (fun x => Complex.exp (2 * Real.pi * Complex.I * θ * x)) ↔
        ∃ n : ℤ, θ = n := by
  constructor
  · rintro ⟨-, -, -, h, -⟩
    have h1 := h (.ofAdd ⟨1, AddSubgroup.mem_zmultiples 1⟩) 0
    have h2 : Complex.exp (2 * Real.pi * Complex.I * θ * ((1 + 0 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * θ * ((0 : ℝ) : ℂ)) := h1
    rw [add_zero, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Complex.exp_eq_one_iff] at h2
    obtain ⟨n, hn⟩ := h2
    exact ⟨n, Complex.ofReal_injective (mul_left_cancel₀ Complex.two_pi_I_ne_zero
      (by rw [hn, Complex.ofReal_intCast, mul_comm]))⟩
  · rintro ⟨n, rfl⟩
    have h1 := isAddFundamentalDomain_Ioc one_pos 0
    refine ⟨inferInstance, fun g => measurePreserving_smul g _, isUnitaryFactor_refl,
      fun g x => ?_, Continuous.aestronglyMeasurable (by fun_prop), Set.Ioc (0 : ℝ) (0 + 1),
      ⟨h1.nullMeasurableSet, h1.ae_covers, h1.aedisjoint⟩, ?_⟩
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 g.toAdd.2
      have h2 : g • x = k + x := congrArg (· + x) (hk.symm.trans (zsmul_one k))
      have h3 : 2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) * ((k + x : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) * x +
            (n * k : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      exact (congrArg (fun y : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) * y))
        h2).trans ((congrArg Complex.exp h3).trans (Complex.exp_periodic.int_mul _ _))
    · simp only [← enorm_norm (Complex.exp _), norm_exp (Complex.ofReal_im _), enorm_one, one_pow,
        lintegral_one, Measure.restrict_apply_univ, measure_Ioc_lt_top]

/-- Matrices act on hyperbolic 3-space by measurable maps. -/
instance measurableConstSMul_halfSpace : MeasurableConstSMul SL(2, ℂ) UpperHalfSpace :=
  ⟨fun g => (isometry_smul UpperHalfSpace g).continuous.measurable⟩

/-- Matrices preserve the volume of hyperbolic 3-space. -/
instance smulInvariantMeasure_halfSpace :
    SMulInvariantMeasure SL(2, ℂ) UpperHalfSpace UpperHalfSpace.hyperbolicVolume :=
  ⟨fun g _ hs => (UpperHalfSpace.measurePreserving_isometryEquiv (moebius g)).measure_preimage
    hs.nullMeasurableSet⟩

/-- The square integrable forms of degree zero on hyperbolic 3-space are the square integrable
automorphic maps for the trivial factor. -/
theorem isSquareIntegrable_iff_ofFunction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Γ : Subgroup SL(2, ℂ)) [Countable Γ] (f : UpperHalfSpace → V) :
    IsSquareIntegrable 𝓘(ℝ, ℂ × ℝ) UpperHalfSpace.hyperbolicVolume (fun (_ : Γ) _ => .refl ℝ V) f ↔
      FlatForm.IsSquareIntegrable 1 Γ (DifferentialForm.ofFunction _ f) := by
  refine (and_iff_right ‹Countable Γ›).trans <|
    (and_iff_right fun g => measurePreserving_smul g _).trans <|
    (and_iff_right isUnitaryFactor_refl).trans <|
    and_congr ?_ (and_congr ?_ (exists_congr fun F => and_congr_right fun _ => ?_))
  · exact (FlatForm.EquivariantTests.isEquivariant_ofFunction_iff (I := 𝓘(ℝ, ℂ × ℝ))
      ((1 : SL(2, ℂ) →* V →L[ℝ] V).comp Γ.subtype) f).symm
  · exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (ℂ × ℝ) V (Fin 0)).isometry.isEmbedding
      |>.aestronglyMeasurable_comp_iff).symm
  · simp [FlatForm.HalfSpaceTests.normSq_ofFunction_one, ENNReal.ofReal_pow]

end Published2.Automorphy.SquareIntegrableTests

end
