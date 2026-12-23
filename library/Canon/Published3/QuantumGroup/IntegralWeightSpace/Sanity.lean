/-
Tests of the weight spaces of the integral form of Lusztig's algebra `f`.
-/
import Canon.Published3.QuantumGroup.IntegralWeightSpace
import Canon.QuantumGroup.LusztigIntegralForm.Sanity
import Canon.Lemmas.QuantumGroup.CanonicalElement

/-!
# The weight spaces of the integral form of `f`, tested

The integral form is the direct sum of its weight spaces.  The weight space `_A f(ν)` is spanned
over `ℤ[q, q⁻¹]` by the products of divided powers of weight `ν`, and over `ℚ(q)` it spans `f_ν`.
The weight space of `0` is `ℤ[q, q⁻¹]`, and that of `n` times an index `i` is spanned by `θ_i^(n)`.
-/

namespace Published3.IntegralWeightSpaceSanity

open QuantumGroup LusztigAlgebra LusztigIntegralFormSanity

variable {I : Type*} (C : CartanDatum I)

/-- The integral form is the direct sum of its weight spaces. -/
theorem integralForm_eq_iSup :
    iSupIndep (integralWeightSpace C) ∧
      ⨆ ν, integralWeightSpace C ν = Subalgebra.toSubmodule (LusztigAlgebraB.integralForm C) :=
  ⟨iSupIndep_integralForm_inf_weightSpace C, iSup_integralForm_inf_weightSpace C⟩

/-- The weights of the integral form add up under multiplication. -/
theorem mul_mem_integralWeightSpace {μ ν : I →₀ ℕ} {x y : LusztigAlgebraB C}
    (hx : x ∈ integralWeightSpace C μ) (hy : y ∈ integralWeightSpace C ν) :
    x * y ∈ integralWeightSpace C (μ + ν) :=
  ⟨(LusztigAlgebraB.integralForm C).mul_mem hx.1 hy.1,
    LusztigAlgebraB.mul_mem_weightSpace C hx.2 hy.2⟩

/-- The weight space of weight `0` is `ℤ[q, q⁻¹]`. -/
theorem integralWeightSpace_zero :
    integralWeightSpace C 0 = Submodule.span (laurentSubalgebra ℤ ℚ) {1} := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · have h1 : x ∈ LusztigAlgebraB.weightSpace C 0 := hx.2
    rw [LusztigAlgebraB.weightSpace_zero, Submodule.mem_span_singleton] at h1
    obtain ⟨a, rfl⟩ := h1
    exact Submodule.mem_span_singleton.mpr ⟨⟨a, (smul_one_mem_iff C a).mp hx.1⟩, rfl⟩
  · rintro _ rfl
    exact ⟨(LusztigAlgebraB.integralForm C).one_mem, LusztigAlgebraB.one_mem_weightSpace C⟩

/-- The weight space of `n` times an index `i` is the module over `ℤ[q, q⁻¹]` spanned by the
divided power `θ_i^(n)`. -/
theorem integralWeightSpace_single (i : I) (n : ℕ) :
    integralWeightSpace C (Finsupp.single i n) =
      Submodule.span (laurentSubalgebra ℤ ℚ) {dividedPowerB
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) n} := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · have h1 : x ∈ LusztigAlgebraB.weightSpace C (Finsupp.single i n) := hx.2
    rw [LusztigAlgebraB.weightSpace_single, Submodule.mem_span_singleton] at h1
    obtain ⟨a, rfl⟩ := h1
    have h2 := hx.1
    rw [LusztigAlgebraB.theta_pow_eq_smul_dividedPower, smul_smul] at h2 ⊢
    exact Submodule.mem_span_singleton.mpr
      ⟨⟨_, (smul_dividedPower_theta_mem_iff C i _ n).mp h2⟩, rfl⟩
  · rintro _ rfl
    exact ⟨dividedPower_theta_mem C i n,
      LusztigAlgebraB.dividedPower_theta_mem_weightSpace C _ i n⟩

/-- The products of divided powers lie in the weight spaces of the integral form. -/
theorem prod_mem_integralWeightSpace (w : List (I × ℕ)) :
    (w.map fun p => dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d p.1)
      (LusztigAlgebraB.theta C p.1) p.2).prod ∈
        integralWeightSpace C (w.map fun p => Finsupp.single p.1 p.2).sum := by
  induction w with
  | nil => exact (integralWeightSpace_zero C).ge (Submodule.mem_span_singleton_self 1)
  | cons p w ih =>
    exact mul_mem_integralWeightSpace C
      ((integralWeightSpace_single C p.1 p.2).ge (Submodule.mem_span_singleton_self _)) ih

/-- The weight space `_A f(ν)` is spanned over `ℤ[q, q⁻¹]` by the products of divided powers of the
generators whose weight is `ν`. -/
theorem integralWeightSpace_eq_span (ν : I →₀ ℕ) :
    integralWeightSpace C ν = Submodule.span (laurentSubalgebra ℤ ℚ)
      {x | ∃ w : List (I × ℕ), (w.map fun p => Finsupp.single p.1 p.2).sum = ν ∧
        x = (w.map fun p => dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d p.1)
          (LusztigAlgebraB.theta C p.1) p.2).prod} := by
  set S : (I →₀ ℕ) → Submodule (laurentSubalgebra ℤ ℚ) (LusztigAlgebraB C) := fun ν =>
    Submodule.span (laurentSubalgebra ℤ ℚ)
      {x | ∃ w : List (I × ℕ), (w.map fun p => Finsupp.single p.1 p.2).sum = ν ∧
        x = (w.map fun p => dividedPowerB
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d p.1)
          (LusztigAlgebraB.theta C p.1) p.2).prod} with hS
  have hST : ∀ μ, S μ ≤ integralWeightSpace C μ := fun μ => Submodule.span_le.mpr (by
    rintro _ ⟨w, rfl, rfl⟩
    exact prod_mem_integralWeightSpace C w)
  have htop : Subalgebra.toSubmodule (LusztigAlgebraB.integralForm C) ≤ ⨆ μ, S μ := by
    rw [LusztigAlgebraB.integralForm, LusztigAlgebraB.dividedPowerSubalgebra,
      Algebra.adjoin_eq_span, Submodule.span_le]
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    obtain ⟨w, rfl⟩ : ∃ w : List (I × ℕ), w.map (fun p => dividedPowerB
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d p.1)
        (LusztigAlgebraB.theta C p.1) p.2) = l :=
      (Set.range_list_map _).ge fun x hx => by
        obtain ⟨i, n, rfl⟩ := hl x hx
        exact ⟨(i, n), rfl⟩
    exact Submodule.mem_iSup_of_mem _ (Submodule.subset_span ⟨w, rfl, rfl⟩)
  refine le_antisymm (fun x hx => ?_) (hST ν)
  have h1 := htop hx.1
  rw [iSup_split_single _ ν, Submodule.mem_sup] at h1
  obtain ⟨a, ha, b, hb, rfl⟩ := h1
  have hb' : b ∈ ⨆ (μ) (_ : μ ≠ ν), integralWeightSpace C μ := iSup₂_mono (fun μ _ => hST μ) hb
  have h2 : b = 0 := Submodule.disjoint_def.mp ((integralForm_eq_iSup C).1 ν) b
    ((Submodule.add_mem_iff_right _ (hST ν ha)).mp hx) hb'
  rwa [h2, add_zero]

/-- Over the field `ℚ(q)` the weight space `_A f(ν)` spans the weight space `f_ν`. -/
theorem span_integralWeightSpace (ν : I →₀ ℕ) :
    Submodule.span (RatFunc ℚ) (integralWeightSpace C ν : Set (LusztigAlgebraB C)) =
      LusztigAlgebraB.weightSpace C ν := by
  refine le_antisymm (Submodule.span_le.mpr fun x hx => hx.2) (Submodule.span_le.mpr ?_)
  rintro _ ⟨w, rfl, rfl⟩
  exact Submodule.subset_span ⟨mk_word_mem C w, Submodule.subset_span ⟨w, rfl, rfl⟩⟩

end Published3.IntegralWeightSpaceSanity
