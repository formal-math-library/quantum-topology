import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.EvenBinomialValues
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The lattice of the even binomials in commuting variables

The span over `ℤ[v, v⁻¹]` of the products of even binomials in variables `y i`, with `c = e i`,
contains the exponentials of the integral combinations of the `y i`. So it consists of the
elements of the span of these exponentials, up to a factor, whose values at the points `y i = z i
e i` are integral; in particular it is closed under products and under the shifts of the
variables by multiples of the `e i`, and contains the binomials of integral combinations of the
variables.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 5.4 and Appendix B.3.

## Main definitions

* `Canon.FormalQuantumGroup.binomialSpan`: the span.

## Main statements

* `Canon.FormalQuantumGroup.IsIntegerValued.mem_binomialSpan`: the criterion.
* `Canon.FormalQuantumGroup.binomialSpan_mul_mem`, `shiftVariables_mem_binomialSpan`,
  `binomial_combination_mem`: its consequences.
-/

noncomputable section

open scoped LaurentPolynomial
open PowerSeries

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I]

variable (I) in
/-- The series in commuting variables indexed by `I`. -/
abbrev VariableSeries : Type _ := PowerSeries (MvPolynomial I ℂ)

/-- The product of the even binomials of the variables. -/
def variableBinomial (e : I → ℕ) (κ : I → ℕ) : VariableSeries I :=
  ∏ i, evenCartanSeries (e i : ℂ) (MvPolynomial.X i : MvPolynomial I ℂ) (κ i)

/-- The span over `ℤ[v, v⁻¹]` of the products of even binomials. -/
def binomialSpan (e : I → ℕ) : Submodule ↥formalParameterHom.range (VariableSeries I) :=
  Submodule.span _ (Set.range (variableBinomial e))

/-- The exponential of an integral combination of the variables. -/
def variableExp (z : I → ℤ) : VariableSeries I :=
  expSeries (k := ℂ) (∑ i, (z i : ℂ) • (MvPolynomial.X i : MvPolynomial I ℂ))

/-- The value at `y i = z i e i`. -/
def variableValue (e : I → ℕ) (z : I → ℤ) : (VariableSeries I) →ₐ[ℂ] PowerSeries ℂ :=
  mapAlgHom (MvPolynomial.aeval fun i ↦ (z i : ℂ) * e i)

/-- The shift `y i ↦ y i + N i e i`. -/
def shiftVariables (e : I → ℕ) (N : I → ℤ) : (VariableSeries I) →ₐ[ℂ] (VariableSeries I) :=
  mapAlgHom (MvPolynomial.aeval fun i ↦ MvPolynomial.X i + MvPolynomial.C ((N i : ℂ) * e i))

/-- An element of the span of the exponentials, up to a factor, with integral values. -/
def IsIntegerValued (e : I → ℕ) (f : VariableSeries I) : Prop :=
  (∀ z, variableValue e z f ∈ formalParameterHom.range) ∧
    ∃ s ∈ formalParameterHom.range, s ≠ 0 ∧ scalarSeries s * f ∈
      Submodule.span ↥formalParameterHom.range (Set.range (variableExp (I := I)))

variable {e : I → ℕ}

omit [Fintype I] in
/-- A scalar of `ℤ[v, v⁻¹]` acts by its series. -/
theorem subring_smul_eq (r : ↥formalParameterHom.range) (f : VariableSeries I) :
    r • f = scalarSeries (r : PowerSeries ℂ) * f :=
  Algebra.smul_def (r : PowerSeries ℂ) f

omit [Fintype I] in
/-- Spans over `ℤ[v, v⁻¹]` are stable under its series. -/
theorem scalarSeries_mul_mem {p : Submodule ↥formalParameterHom.range (VariableSeries I)}
    {s : PowerSeries ℂ} (hs : s ∈ formalParameterHom.range) {f : VariableSeries I} (hf : f ∈ p) :
    scalarSeries s * f ∈ p :=
  subring_smul_eq ⟨s, hs⟩ f ▸ p.smul_mem _ hf

omit [Fintype I] in
/-- The scalar series embed. -/
theorem scalarSeries_ne_zero {s : PowerSeries ℂ} (hs : s ≠ 0) :
    scalarSeries (A := MvPolynomial I ℂ) s ≠ 0 := fun h ↦
  hs (PowerSeries.map_injective _ (RingHom.injective _) (h.trans (map_zero _).symm))

/-- The exponentials multiply. -/
theorem variableExp_add (z w : I → ℤ) : variableExp (z + w) = variableExp z * variableExp w := by
  rw [variableExp, variableExp, variableExp, ← expSeries_add_of_commute (Commute.all _ _),
    ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by simp [add_smul])

/-- The value of an exponential is a power of `v`. -/
theorem variableValue_variableExp_mem (z w : I → ℤ) :
    variableValue e z (variableExp w) ∈ formalParameterHom.range := by
  rw [variableValue, variableExp, mapAlgHom_expSeries_apply]
  have hx : MvPolynomial.aeval (fun i ↦ (z i : ℂ) * e i)
      (∑ i, (w i : ℂ) • (MvPolynomial.X i : MvPolynomial I ℂ)) =
      ((∑ i, w i * (z i * e i) : ℤ) : ℂ) := by
    simp [map_sum]
  rw [hx]
  convert formalExp_intCast_mem (∑ i, w i * (z i * e i)) using 1
  ext m
  simp [expSeries, QuantumGroup.formalExp, coeff_rescale, mul_comm]

/-- The value of a product of binomials. -/
theorem variableValue_variableBinomial (z : I → ℤ) (κ : I → ℕ) :
    variableValue e z (variableBinomial e κ) = ∏ i, evenBinomialValue (e i) (κ i) (z i) := by
  rw [variableBinomial, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [variableValue, mapAlgHom_evenCartanSeries, MvPolynomial.aeval_X]

variable (he : ∀ i, e i ≠ 0)
include he

/-- One variable: the binomials of one variable, times the others, are stable under its
exponential and that of its negative. -/
theorem expSeries_mul_variableBinomial_mem [DecidableEq I] (i : I) (κ : I → ℕ) :
    expSeries (k := ℂ) (MvPolynomial.X i : MvPolynomial I ℂ) * variableBinomial e κ ∈
        binomialSpan e ∧
      expSeries (k := ℂ) (-MvPolynomial.X i : MvPolynomial I ℂ) * variableBinomial e κ ∈
        binomialSpan e := by
  set y : MvPolynomial I ℂ := MvPolynomial.X i
  set g := fun n ↦ evenCartanSeries (e i : ℂ) y n
  set R : (VariableSeries I) := ∏ j ∈ Finset.univ.erase i,
    evenCartanSeries (e j : ℂ) (MvPolynomial.X j : MvPolynomial I ℂ) (κ j)
  have hg : ∀ n, g n * R ∈ binomialSpan e := fun n ↦ by
    refine Submodule.subset_span ⟨Function.update κ i n, ?_⟩
    rw [variableBinomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact congrArg₂ _ (by simp [g, y]) (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have hc : (e i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (he i)
  set E := expSeries (k := ℂ) y
  set E' := expSeries (k := ℂ) (-y)
  have hE : E' * E = 1 := expSeries_neg_mul y
  have hshift : ∀ c : ℂ, expSeries (k := ℂ) (y + c • (1 : MvPolynomial I ℂ)) =
      scalarSeries (QuantumGroup.formalExp c : PowerSeries ℂ) * E := fun c ↦ by
    rw [expSeries_add_of_commute (Commute.all _ _), mul_comm]
    congr 1
    ext m : 1
    simp [expSeries, scalarSeries, QuantumGroup.formalExp, coeff_rescale, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, mul_comm]
  have hmem : ∀ (z : ℤ), (QuantumGroup.formalExp ((e i : ℂ) * z) : PowerSeries ℂ) ∈
      formalParameterHom.range := fun z ↦ by
    have := formalExp_intCast_mem ((e i : ℤ) * z)
    push_cast at this
    exact this
  -- the four moves
  have h1 : ∀ m, E * g (2 * m) * R ∈ binomialSpan e := fun m ↦ by
    have h := evenCartanSeries_odd hc y m
    rw [hshift] at h
    set u := (QuantumGroup.formalExp ((e i : ℂ) * -(m : ℂ)) : PowerSeries ℂ) with hu
    set u' := (QuantumGroup.formalExp ((e i : ℂ) * (m : ℂ)) : PowerSeries ℂ) with hu'
    have huu : u' * u = 1 := by
      rw [hu, hu', ← Units.val_mul, ← QuantumGroup.formalExp_add, ← mul_add, add_neg_cancel,
        mul_zero]
      simp [QuantumGroup.formalExp]
    have hs : scalarSeries (A := MvPolynomial I ℂ) u' * scalarSeries u = 1 := by
      rw [← map_mul, huu, map_one]
    have e1 : E * g (2 * m) = scalarSeries u' * (scalarSeries
        ((QuantumGroup.formalExp ((e i : ℂ) * ((2 * m : ℕ) + 1)) : PowerSeries ℂ) - 1) *
          g (2 * m + 1) + g (2 * m)) := by
      linear_combination (-scalarSeries u') * h - E * g (2 * m) * hs
    rw [e1, mul_assoc, add_mul, mul_assoc]
    refine scalarSeries_mul_mem (by simpa [hu'] using hmem m)
      (add_mem (scalarSeries_mul_mem (sub_mem ?_ (one_mem _)) (hg _)) (hg _))
    have := hmem (2 * m + 1)
    push_cast at this ⊢
    exact this
  have h2 : ∀ m, E' * g (2 * m + 1) * R ∈ binomialSpan e := fun m ↦ by
    have h := evenCartanSeries_even hc y m
    rw [hshift] at h
    have e1 : E' * g (2 * m + 1) = scalarSeries
          (QuantumGroup.formalExp ((e i : ℂ) * ((m : ℂ) + 1)) : PowerSeries ℂ) * g (2 * m + 1) -
        scalarSeries ((QuantumGroup.formalExp ((e i : ℂ) * ((2 * m + 1 : ℕ) + 1)) :
          PowerSeries ℂ) - 1) * g (2 * m + 1 + 1) := by
      linear_combination h + scalarSeries
        (QuantumGroup.formalExp ((e i : ℂ) * ((m : ℂ) + 1)) : PowerSeries ℂ) *
          g (2 * m + 1) * hE
    rw [e1, sub_mul, mul_assoc, mul_assoc]
    refine sub_mem (scalarSeries_mul_mem ?_ (hg _))
      (scalarSeries_mul_mem (sub_mem ?_ (one_mem _)) (hg _))
    · have := hmem (m + 1)
      push_cast at this
      exact this
    · have := hmem (2 * m + 1 + 1)
      push_cast at this ⊢
      exact this
  have h3 : ∀ m, E * g (2 * m + 1) * R ∈ binomialSpan e := fun m ↦ by
    have h := evenCartanSeries_even hc y m
    rw [hshift] at h
    set u := (QuantumGroup.formalExp ((e i : ℂ) * ((m : ℂ) + 1)) : PowerSeries ℂ) with hu
    set u' := (QuantumGroup.formalExp ((e i : ℂ) * -((m : ℂ) + 1)) : PowerSeries ℂ) with hu'
    have huu : u' * u = 1 := by
      rw [hu, hu', ← Units.val_mul, ← QuantumGroup.formalExp_add, ← mul_add, neg_add_cancel,
        mul_zero]
      simp [QuantumGroup.formalExp]
    have hs : scalarSeries (A := MvPolynomial I ℂ) u' * scalarSeries u = 1 := by
      rw [← map_mul, huu, map_one]
    set D := scalarSeries (A := MvPolynomial I ℂ) ((QuantumGroup.formalExp
      ((e i : ℂ) * ((2 * m + 1 : ℕ) + 1)) : PowerSeries ℂ) - 1)
    have e1 : E * g (2 * m + 1) =
        scalarSeries u' * (g (2 * m + 1) + D * (E * g (2 * (m + 1)))) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      linear_combination (-scalarSeries u') * E * h - E * g (2 * m + 1) * hs -
        scalarSeries u' * (scalarSeries u * E * g (2 * m + 1) - g (2 * m + 1)) * hE
    rw [e1, mul_assoc, add_mul, mul_assoc D]
    refine scalarSeries_mul_mem ?_ (add_mem (hg _) (scalarSeries_mul_mem (sub_mem ?_ (one_mem _))
      (h1 _)))
    · have := hmem (-((m : ℤ) + 1))
      push_cast at this
      exact this
    · have := hmem (2 * m + 1 + 1)
      push_cast at this ⊢
      exact this
  have h4 : ∀ m, E' * g (2 * m) * R ∈ binomialSpan e := fun m ↦ by
    have h := evenCartanSeries_odd hc y m
    rw [hshift] at h
    have e1 : E' * g (2 * m) = scalarSeries
          (QuantumGroup.formalExp ((e i : ℂ) * -(m : ℂ)) : PowerSeries ℂ) * g (2 * m) -
        scalarSeries
            ((QuantumGroup.formalExp ((e i : ℂ) * ((2 * m : ℕ) + 1)) : PowerSeries ℂ) - 1) *
          (E' * g (2 * m + 1)) := by
      linear_combination E' * h + scalarSeries
        (QuantumGroup.formalExp ((e i : ℂ) * -(m : ℂ)) : PowerSeries ℂ) * g (2 * m) * hE
    rw [e1, sub_mul, mul_assoc, mul_assoc (scalarSeries (_ - 1))]
    refine sub_mem (scalarSeries_mul_mem ?_ (hg _))
      (scalarSeries_mul_mem (sub_mem ?_ (one_mem _)) (h2 _))
    · have := hmem (-(m : ℤ))
      push_cast at this
      exact this
    · have := hmem (2 * m + 1)
      push_cast at this ⊢
      exact this
  rw [variableBinomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← mul_assoc]
  obtain ⟨m, h | h⟩ := Nat.even_or_odd' (κ i)
  · rw [h]; exact ⟨h1 m, h4 m⟩
  · rw [h]; exact ⟨h3 m, h2 m⟩

/-- The span is stable under the exponentials. -/
theorem variableExp_mul_mem (z : I → ℤ) {f : VariableSeries I} (hf : f ∈ binomialSpan e) :
    variableExp z * f ∈ binomialSpan e := by
  classical
  have key : ∀ (i : I) (f : VariableSeries I), f ∈ binomialSpan e →
      expSeries (k := ℂ) (MvPolynomial.X i : MvPolynomial I ℂ) * f ∈ binomialSpan e ∧
        expSeries (k := ℂ) (-MvPolynomial.X i : MvPolynomial I ℂ) * f ∈ binomialSpan e := by
    intro i f hf
    induction hf using Submodule.span_induction with
    | mem x hx => obtain ⟨κ, rfl⟩ := hx; exact expSeries_mul_variableBinomial_mem he i κ
    | zero => simp
    | add a b _ _ ha hb => simp only [mul_add]; exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
    | smul r a _ ha =>
      simp only [mul_smul_comm]
      exact ⟨Submodule.smul_mem _ _ ha.1, Submodule.smul_mem _ _ ha.2⟩
  have key' : ∀ (i : I) (n : ℤ) (f : VariableSeries I), f ∈ binomialSpan e →
      expSeries (k := ℂ) ((n : ℂ) • (MvPolynomial.X i : MvPolynomial I ℂ)) * f ∈
        binomialSpan e := by
    intro i n
    induction n using Int.induction_on with
    | zero => simp [expSeries_zero_eq_one]
    | succ n ih =>
      intro f hf
      rw [Int.cast_add, Int.cast_one, add_smul, one_smul,
        expSeries_add_of_commute (Commute.all _ _), mul_assoc]
      exact ih _ (key i f hf).1
    | pred n ih =>
      intro f hf
      rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul, sub_eq_add_neg,
        expSeries_add_of_commute (Commute.all _ _), mul_assoc]
      exact ih _ (key i f hf).2
  suffices ∀ s : Finset I, ∀ f ∈ binomialSpan e, expSeries (k := ℂ)
      (∑ i ∈ s, (z i : ℂ) • (MvPolynomial.X i : MvPolynomial I ℂ)) * f ∈ binomialSpan e from
    this Finset.univ f hf
  intro s
  induction s using Finset.induction_on with
  | empty => simp [expSeries_zero_eq_one]
  | insert i s hi ih =>
    intro f hf
    rw [Finset.sum_insert hi, expSeries_add_of_commute (Commute.all _ _), mul_assoc]
    exact key' i _ _ (ih f hf)

omit he in
/-- One is in the span. -/
theorem one_mem_binomialSpan : (1 : VariableSeries I) ∈ binomialSpan e :=
  Submodule.subset_span ⟨0, by simp [variableBinomial, evenCartanSeries, pochhammerQuotient,
  expSeries_zero_eq_one]⟩

/-- The criterion: the elements with integral values, in the span of the exponentials up to a
factor, are in the span of the binomials. -/
theorem IsIntegerValued.mem_binomialSpan {f : VariableSeries I} (hf : IsIntegerValued e f) :
    f ∈ binomialSpan e := by
  classical
  obtain ⟨hval, s, hs, hs0, hsf⟩ := hf
  have hsf' : scalarSeries s * f ∈ binomialSpan e := by
    refine Submodule.span_le.2 ?_ hsf
    rintro _ ⟨z, rfl⟩
    simpa using variableExp_mul_mem he z one_mem_binomialSpan
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hsf'
  -- the coefficients are multiples of `s`
  suffices hdiv : ∀ κ, ∃ b : ↥formalParameterHom.range, (a κ : PowerSeries ℂ) = s * b by
    choose b hb using hdiv
    refine (mul_left_cancel₀ (scalarSeries_ne_zero hs0) ?_ :
      f = ∑ κ ∈ a.support, b κ • variableBinomial e κ) ▸
        Submodule.sum_mem _ fun κ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨κ, rfl⟩)
    rw [← ha, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [subring_smul_eq, subring_smul_eq, ← mul_assoc, ← map_mul, ← hb]
  intro κ
  induction hN : ∑ i, κ i using Nat.strong_induction_on generalizing κ with
  | _ N ih =>
    set p : I → ℤ := fun i ↦ samplePoint (κ i)
    set V := fun μ ↦ variableValue e p (variableBinomial e μ) with hVdef
    have hV : ∀ μ, V μ ∈ formalParameterHom.range := fun μ ↦ by
      simp only [hVdef, variableValue_variableBinomial]
      exact prod_mem fun i _ ↦ evenBinomial_value_mem (he i) _ _
    have hsum : ∑ μ ∈ a.support, (a μ : PowerSeries ℂ) * V μ = s * variableValue e p f := by
      have hS : ∀ t : PowerSeries ℂ, scalarSeries (A := ℂ) t = t := fun t ↦ by
        ext m; simp [scalarSeries]
      have := congrArg (variableValue e p) ha
      simp only [Finsupp.sum, map_sum, subring_smul_eq, map_mul, variableValue,
        mapAlgHom_scalarSeries, hS] at this
      exact this
    obtain ⟨w, hw, hVκ⟩ : ∃ w ∈ formalParameterHom.range, V κ * w = 1 := by
      choose b hb hb1 using fun i ↦ evenBinomial_value_isUnit (he i) (κ i)
      refine ⟨∏ i, b i, prod_mem fun i _ ↦ hb i, ?_⟩
      simp only [hVdef, variableValue_variableBinomial, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ hb1 i
    have hrest : ∀ μ ∈ a.support.erase κ,
        ∃ b : ↥formalParameterHom.range, (a μ : PowerSeries ℂ) * V μ = s * b := by
      intro μ hμ
      by_cases hle : μ ≤ κ
      · have hlt : ∑ i, μ i < N := hN ▸ Finset.sum_lt_sum (fun i _ ↦ hle i) (by
          by_contra hc
          push Not at hc
          exact Finset.ne_of_mem_erase hμ (funext fun i ↦
            le_antisymm (hle i) (hc i (Finset.mem_univ i))))
        obtain ⟨b, hb⟩ := ih _ hlt μ rfl
        exact ⟨⟨b * V μ, mul_mem b.2 (hV μ)⟩, by rw [hb, mul_assoc]⟩
      · obtain ⟨i, hi⟩ := not_forall.1 hle
        refine ⟨0, ?_⟩
        simp only [hVdef, variableValue_variableBinomial]
        rw [Finset.prod_eq_zero (Finset.mem_univ i)
          (evenBinomial_value_eq_zero (he i) (not_le.1 hi))]
        simp
    choose! b hb using hrest
    refine ⟨⟨w * (variableValue e p f - ∑ μ ∈ a.support.erase κ, (b μ : PowerSeries ℂ)),
      mul_mem hw (sub_mem (hval p) (sum_mem fun μ _ ↦ (b μ).2))⟩, ?_⟩
    have hκ : (a κ : PowerSeries ℂ) * V κ +
        ∑ μ ∈ a.support.erase κ, (a μ : PowerSeries ℂ) * V μ = s * variableValue e p f := by
      rcases em (κ ∈ a.support) with h | h
      · rw [Finset.add_sum_erase _ (fun μ ↦ (a μ : PowerSeries ℂ) * V μ) h, hsum]
      · rw [Finsupp.notMem_support_iff.1 h, Subring.coe_zero, zero_mul, zero_add,
          Finset.erase_eq_of_notMem h, hsum]
    rw [Finset.sum_congr rfl hb, ← Finset.mul_sum] at hκ
    show (a κ : PowerSeries ℂ) = s * (w * _)
    linear_combination w * hκ - (a κ : PowerSeries ℂ) * hVκ

omit he in
/-- The exponentials span a ring. -/
theorem expSpan_mul_mem {f g : VariableSeries I}
    (hf : f ∈ Submodule.span ↥formalParameterHom.range (Set.range (variableExp (I := I))))
    (hg : g ∈ Submodule.span ↥formalParameterHom.range (Set.range (variableExp (I := I)))) :
    f * g ∈ Submodule.span ↥formalParameterHom.range (Set.range (variableExp (I := I))) := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      exact Submodule.subset_span ⟨z + w, variableExp_add z w⟩

omit he in
/-- Integral values and denominators multiply. -/
theorem IsIntegerValued.mul {f g : VariableSeries I} (hf : IsIntegerValued e f)
    (hg : IsIntegerValued e g) : IsIntegerValued e (f * g) := by
  obtain ⟨hf, s, hs, hs0, hsf⟩ := hf
  obtain ⟨hg, t, ht, ht0, htg⟩ := hg
  refine ⟨fun z ↦ by rw [map_mul]; exact mul_mem (hf z) (hg z), s * t, mul_mem hs ht,
    mul_ne_zero hs0 ht0, ?_⟩
  rw [map_mul, mul_mul_mul_comm]
  exact expSpan_mul_mem hsf htg

omit he in
/-- A combination of the exponentials is integer valued. -/
theorem IsIntegerValued.variableExp (z : I → ℤ) : IsIntegerValued e (variableExp z) :=
  ⟨fun w ↦ variableValue_variableExp_mem w z, 1, one_mem _, one_ne_zero, by
    rw [map_one, one_mul]; exact Submodule.subset_span ⟨z, rfl⟩⟩

/-- The binomial of an integral combination of the variables, shifted by a multiple of its step,
is integer valued when the combination takes multiples of the step as values. -/
theorem isIntegerValued_binomial (i : I) (c c' : I → ℤ)
    (hc : ∀ j, c j * e j = e i * c' j) (u : ℤ) (n : ℕ) :
    IsIntegerValued e (evenCartanSeries (e i : ℂ)
      ((∑ j, (c j : ℂ) • (MvPolynomial.X j : MvPolynomial I ℂ)) +
        ((u : ℂ) * e i) • (1 : MvPolynomial I ℂ)) n) := by
  have hei : (e i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (he i)
  refine ⟨fun z ↦ ?_, pochhammerSeries (e i : ℂ) n, ?_, pochhammerSeries_ne_zero hei n, ?_⟩
  · rw [variableValue, mapAlgHom_evenCartanSeries]
    convert evenBinomial_value_mem (he i) n (∑ j, c' j * z j + u) using 2
    simp only [map_add, map_sum, map_smul, map_one, MvPolynomial.aeval_X, smul_eq_mul, mul_one,
      Int.cast_add, Int.cast_sum, Int.cast_mul, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := congrArg (Int.cast : ℤ → ℂ) (hc j)
    push_cast at this
    linear_combination (z j : ℂ) * this
  · refine prod_mem fun j _ ↦ sub_mem ?_ (one_mem _)
    rw [show (e i : ℂ) * ((j : ℂ) + 1) = (((e i : ℤ) * (j + 1) : ℤ) : ℂ) by push_cast; ring]
    exact formalExp_intCast_mem _
  · rw [scalarSeries_mul_evenCartanSeries hei]
    have hexp : ∀ x : ℂ, ∀ w : I → ℤ, x ∈ Set.range (Int.cast : ℤ → ℂ) →
        expSeries (k := ℂ) ((∑ j, (w j : ℂ) • (MvPolynomial.X j : MvPolynomial I ℂ)) +
          x • (1 : MvPolynomial I ℂ)) ∈
        Submodule.span ↥formalParameterHom.range (Set.range (variableExp (I := I))) := by
      rintro _ w ⟨x, rfl⟩
      rw [expSeries_add_of_commute (Commute.all _ _), mul_comm]
      convert scalarSeries_mul_mem (formalExp_intCast_mem x) (Submodule.subset_span
        (s := Set.range (variableExp (I := I))) ⟨w, rfl⟩) using 2
      · ext m : 1
        simp [expSeries, scalarSeries, QuantumGroup.formalExp, coeff_rescale, Algebra.smul_def,
          MvPolynomial.algebraMap_eq, mul_comm]
      · rfl
    have h1 : (1 : VariableSeries I) ∈
        Submodule.span ↥formalParameterHom.range (Set.range (variableExp (I := I))) :=
      Submodule.subset_span ⟨0, by simp [FormalQuantumGroup.variableExp, expSeries_zero_eq_one]⟩
    refine expSpan_mul_mem ?_ (Finset.prod_induction _
      (· ∈ Submodule.span ↥formalParameterHom.range (Set.range (variableExp (I := I))))
      (fun a b ↦ expSpan_mul_mem) h1 fun j _ ↦ sub_mem ?_ h1)
    · rw [show (-((n / 2 : ℕ) : ℂ)) • ((∑ j, (c j : ℂ) • (MvPolynomial.X j : MvPolynomial I ℂ)) +
          ((u : ℂ) * e i) • (1 : MvPolynomial I ℂ)) =
        (∑ j, ((-((n / 2 : ℕ) : ℤ) * c j : ℤ) : ℂ) • MvPolynomial.X j) +
          ((-((n / 2 : ℕ) : ℤ) * (u * e i) : ℤ) : ℂ) • (1 : MvPolynomial I ℂ) by
        simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, smul_add, Finset.smul_sum,
          smul_smul]]
      exact hexp _ _ ⟨_, rfl⟩
    · rw [add_assoc, ← add_smul, show (u : ℂ) * e i + (e i : ℂ) * ((j : ℂ) - ((n - 1) / 2 : ℕ)) =
          (((u + j - ((n - 1) / 2 : ℕ)) * e i : ℤ) : ℂ) by
        simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast]
        ring]
      exact hexp _ _ ⟨_, rfl⟩

/-- The products of binomials are integer valued. -/
theorem isIntegerValued_variableBinomial (κ : I → ℕ) :
    IsIntegerValued e (variableBinomial e κ) := by
  classical
  refine Finset.prod_induction _ _ (fun a b ↦ IsIntegerValued.mul)
    ⟨fun z ↦ by rw [map_one]; exact one_mem _, 1, one_mem _, one_ne_zero, by
      rw [map_one, one_mul]
      exact Submodule.subset_span ⟨0, by
        simp [FormalQuantumGroup.variableExp, expSeries_zero_eq_one]⟩⟩ fun i _ ↦ ?_
  convert isIntegerValued_binomial he i (Pi.single i 1) (Pi.single i 1) (fun j ↦ by
    rcases eq_or_ne j i with rfl | hj <;> simp [*, mul_comm]) 0 (κ i) using 2
  simp [Pi.single_apply]

/-- The span is closed under products. -/
theorem binomialSpan_mul_mem {f g : VariableSeries I} (hf : f ∈ binomialSpan e)
    (hg : g ∈ binomialSpan e) : f * g ∈ binomialSpan e := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  | mem x hx =>
    obtain ⟨κ, rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
    | mem y hy =>
      obtain ⟨μ, rfl⟩ := hy
      exact ((isIntegerValued_variableBinomial he κ).mul
        (isIntegerValued_variableBinomial he μ)).mem_binomialSpan he

/-- The span is stable under the shifts of the variables. -/
theorem shiftVariables_mem_binomialSpan (N : I → ℤ) {f : VariableSeries I}
    (hf : f ∈ binomialSpan e) : shiftVariables e N f ∈ binomialSpan e := by
  classical
  induction hf using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha =>
    rw [subring_smul_eq, map_mul, shiftVariables, mapAlgHom_scalarSeries]
    exact scalarSeries_mul_mem r.2 ha
  | mem x hx =>
    obtain ⟨κ, rfl⟩ := hx
    rw [variableBinomial, map_prod]
    refine Finset.prod_induction _ (· ∈ binomialSpan e) (fun a b ↦ binomialSpan_mul_mem he)
      one_mem_binomialSpan fun i _ ↦ IsIntegerValued.mem_binomialSpan he ?_
    rw [shiftVariables, mapAlgHom_evenCartanSeries]
    convert isIntegerValued_binomial he i (Pi.single i 1) (Pi.single i 1) (fun j ↦ by
      rcases eq_or_ne j i with rfl | hj <;> simp [*, mul_comm]) (N i) (κ i) using 2
    simp [Pi.single_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- The binomials of integral combinations of the variables, shifted, times exponentials, are in
the span. -/
theorem binomial_combination_mem (i : I) (c c' z : I → ℤ)
    (hc : ∀ j, c j * e j = e i * c' j) (u : ℤ) (n : ℕ) :
    variableExp z * evenCartanSeries (e i : ℂ)
      ((∑ j, (c j : ℂ) • (MvPolynomial.X j : MvPolynomial I ℂ)) +
        ((u : ℂ) * e i) • (1 : MvPolynomial I ℂ)) n ∈ binomialSpan e :=
  variableExp_mul_mem he z ((isIntegerValued_binomial he i c c' hc u n).mem_binomialSpan he)

end Canon.FormalQuantumGroup

end
