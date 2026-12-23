/-
The Yang-Lee category: proof of the statement.
-/
import Canon.YangLee.Statements
import Canon.Lemmas.FusionMat.FibonacciGalois
import Canon.Lemmas.FusionMat.FibonacciRules
import Canon.Lemmas.TensorCat.UnitaryRibbonDim

/-!
# The Yang-Lee category is modular and not unitary: proof

Every conjugate of the Fibonacci category is a Fibonacci category `Fib d` braided at a root `z` of
the tenth cyclotomic polynomial, for which the invariants are known over any field.  Only the
values of `σ` at `z` and at `φ⁻¹` are particular to the Yang-Lee category.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat FSymbol.Fibonacci

universe v u

namespace YangLee

namespace FibonacciConjugate

variable (σ : ℂ →+* ℂ)

/-- The parameter `a` of a conjugate is `z - z⁴ - 1` at the root `z = σ ζ`. -/
theorem conjugateParameters_a :
    (conjugateParameters σ).a = σ zeta - σ zeta ^ 4 - 1 := by
  simp [conjugateParameters]

/-- The invariants of the Fibonacci category conjugated by `σ`. -/
theorem invariants [RightRigidCategory (FibonacciConjugate σ).Obj] :
    IsModularTensorCategory ℂ (twist σ) ∧
      HasFusionRules ℂ FusionRules.fibonacci (label σ) ∧
      (∀ i, ribbonScalarDim ℂ (twist σ) (label σ i) =
        !![1, (σ (zeta - zeta ^ 4 - 1))⁻¹] 0 i) ∧
      (∀ i, twistScalar ℂ (twist σ) (label σ i) = !![1, σ zeta ^ 4] 0 i) ∧
      (∀ i j, sMatrix ℂ (twist σ) (SimpleClass.mk (label σ i)) (SimpleClass.mk (label σ j)) =
        !![1, (σ (zeta - zeta ^ 4 - 1))⁻¹; (σ (zeta - zeta ^ 4 - 1))⁻¹, -1] i j) ∧
      premodularDim ℂ (twist σ) = 1 + (σ (zeta - zeta ^ 4 - 1))⁻¹ ^ 2 := by
  have ha := conjugateParameters_a σ
  have hz := cyclotomic_sigma_zeta σ
  let _ : RightRigidCategory (Fib (conjugateParameters σ)) :=
    ‹RightRigidCategory (FibonacciConjugate σ).Obj›
  refine ⟨Fib.isModularTensorCategory (conjugateParameters σ) hz ha (by norm_num),
    Fib.hasFusionRules (conjugateParameters σ),
    fun i => (Fib.ribbonScalarDim_obj (conjugateParameters σ) hz ha i).trans ?_,
    fun i => (Fib.twistScalar_obj (conjugateParameters σ) hz i).trans ?_,
    fun i j => ?_, Fib.premodularDim_eq_one_add_sq (conjugateParameters σ) hz ha⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · let _ := Fib.braidedCategory (conjugateParameters σ) (σ zeta) hz ha
    exact ((Fib.realization (conjugateParameters σ)).sMatrix_classEquiv
      (Fib.realization_generates _) (Fib.twist _ _ hz) i j).trans
      (Fib.endScalar_sPairing_obj (conjugateParameters σ) hz ha i j)

/-- The S-matrix of the category conjugated by `σ` is the image of that of Fibonacci. -/
theorem sMatrix_eq_map [RightRigidCategory (FibonacciConjugate (RingHom.id ℂ)).Obj]
    [RightRigidCategory (FibonacciConjugate σ).Obj] (i j : Fin 2) :
    sMatrix ℂ (twist σ) (SimpleClass.mk (label σ i)) (SimpleClass.mk (label σ j)) =
      σ (sMatrix ℂ (twist (RingHom.id ℂ)) (SimpleClass.mk (label (RingHom.id ℂ) i))
        (SimpleClass.mk (label (RingHom.id ℂ) j))) := by
  rw [(invariants σ).2.2.2.2.1, (invariants (RingHom.id ℂ)).2.2.2.2.1]
  fin_cases i <;> fin_cases j <;> simp

end FibonacciConjugate

/-- The Yang-Lee category is a non-unitary modular category.

Route: the page gives the statement as an example, without a proof. Its remark that Galois
conjugation keeps the fusion matrices is read off a model: the conjugate category is a matrix
model of a Fibonacci category at the root `σ ζ`
(`YangLee.FibonacciConjugate.conjugateParameters_a`), with the fusion rules, twists, dimensions
and S-matrix of `YangLee.FibonacciConjugate.invariants`, the conjugates of those at `ζ`
(`YangLee.FibonacciConjugate.sMatrix_eq_map`); `σ ζ` is `ζ³` or `ζ⁷`. In a unitary ribbon category
the dimension of every object is the trace of the positive `η† η` of a coevaluation, hence
non-negative (`TensorCat.ribbonScalarDim_nonneg_of_dagger`), and ribbon equivalences keep
dimensions (`TensorCat.IsRibbonEquivalent.exists_ribbonScalarDim_eq`), so `(1 - √5)/2 < 0`
excludes an equivalence (`TensorCat.IsRibbonEquivalent.false_of_neg_dim`). -/
theorem yangLee_category_nonunitary_modular_proved (σ : ℂ →+* ℂ)
    (hσ : σ ((√5 : ℝ) : ℂ) = -((√5 : ℝ) : ℂ)) :
    Nonempty (RightRigidCategory (FibonacciConjugate (RingHom.id ℂ)).Obj) ∧
    Nonempty (RightRigidCategory (FibonacciConjugate σ).Obj) ∧
    ∀ (_ : RightRigidCategory (FibonacciConjugate (RingHom.id ℂ)).Obj)
      (_ : RightRigidCategory (FibonacciConjugate σ).Obj),
      (IsModularTensorCategory ℂ (FibonacciConjugate.twist (RingHom.id ℂ)) ∧
        HasFusionRules ℂ FusionRules.fibonacci (FibonacciConjugate.label (RingHom.id ℂ))) ∧
      (IsModularTensorCategory ℂ (FibonacciConjugate.twist σ) ∧
        HasFusionRules ℂ FusionRules.fibonacci (FibonacciConjugate.label σ)) ∧
      (ribbonScalarDim ℂ (FibonacciConjugate.twist (RingHom.id ℂ))
          (FibonacciConjugate.label (RingHom.id ℂ) 1) = (Real.goldenRatio : ℂ) ∧
        twistScalar ℂ (FibonacciConjugate.twist (RingHom.id ℂ))
          (FibonacciConjugate.label (RingHom.id ℂ) 1) =
            Complex.exp (4 * Real.pi * Complex.I / 5)) ∧
      (∀ i j : Fin 2,
        sMatrix ℂ (FibonacciConjugate.twist σ) (SimpleClass.mk (FibonacciConjugate.label σ i))
            (SimpleClass.mk (FibonacciConjugate.label σ j)) =
          σ (sMatrix ℂ (FibonacciConjugate.twist (RingHom.id ℂ))
            (SimpleClass.mk (FibonacciConjugate.label (RingHom.id ℂ) i))
            (SimpleClass.mk (FibonacciConjugate.label (RingHom.id ℂ) j)))) ∧
      (∀ i : Fin 2,
        twistScalar ℂ (FibonacciConjugate.twist σ) (FibonacciConjugate.label σ i) =
          σ (twistScalar ℂ (FibonacciConjugate.twist (RingHom.id ℂ))
            (FibonacciConjugate.label (RingHom.id ℂ) i))) ∧
      (twistScalar ℂ (FibonacciConjugate.twist σ) (FibonacciConjugate.label σ 0) = 1 ∧
        ribbonScalarDim ℂ (FibonacciConjugate.twist σ) (FibonacciConjugate.label σ 1) =
          (((1 - √5) / 2 : ℝ) : ℂ) ∧
        twistScalar ℂ (FibonacciConjugate.twist σ) (FibonacciConjugate.label σ 1) =
          σ (Complex.exp (4 * Real.pi * Complex.I / 5)) ∧
        (σ (Complex.exp (4 * Real.pi * Complex.I / 5)) =
            Complex.exp (2 * Real.pi * Complex.I / 5) ∨
          σ (Complex.exp (4 * Real.pi * Complex.I / 5)) =
            Complex.exp (-(2 * Real.pi * Complex.I / 5)))) ∧
      (∀ D D' : ℂ, D ^ 2 = premodularDim ℂ (FibonacciConjugate.twist (RingHom.id ℂ)) →
        D' ^ 2 = premodularDim ℂ (FibonacciConjugate.twist σ) →
        ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ σ D = ε * D' ∧ ∀ i j : Fin 2,
          sMatrix ℂ (FibonacciConjugate.twist σ) (SimpleClass.mk (FibonacciConjugate.label σ i))
              (SimpleClass.mk (FibonacciConjugate.label σ j)) / D' =
            ε * σ (sMatrix ℂ (FibonacciConjugate.twist (RingHom.id ℂ))
              (SimpleClass.mk (FibonacciConjugate.label (RingHom.id ℂ) i))
              (SimpleClass.mk (FibonacciConjugate.label (RingHom.id ℂ) j)) / D)) ∧
      ∀ (E : Type u) [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
        [BraidedCategory E] [RightRigidCategory E] [DaggerCategory E] (θ : 𝟭 E ≅ 𝟭 E),
        IsUnitaryRibbon θ → IsModularTensorCategory ℂ θ →
          ¬ IsRibbonEquivalent ℂ (FibonacciConjugate.twist σ) θ := by
  refine ⟨(Fib.nonempty_rigidCategory (conjugateParameters _)).map fun r => r.toRightRigidCategory,
    (Fib.nonempty_rigidCategory (conjugateParameters σ)).map fun r => r.toRightRigidCategory,
    fun r₀ r => ?_⟩
  obtain ⟨m₀, f₀, d₀, t₀, -, p₀⟩ := FibonacciConjugate.invariants (RingHom.id ℂ)
  obtain ⟨m, f, d, t, -, p⟩ := FibonacciConjugate.invariants σ
  have h4 : zeta ^ 4 = Complex.exp (4 * Real.pi * Complex.I / 5) := by
    rw [zeta, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsqrt : ((√5 : ℝ) : ℂ) * ((√5 : ℝ) : ℂ) = 5 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hφ : (zeta - zeta ^ 4 - 1)⁻¹ = (Real.goldenRatio : ℂ) := by
    refine inv_eq_of_mul_eq_one_right ?_
    have h := sqrt_five_eq
    rw [Real.goldenRatio]
    push_cast
    linear_combination -(1 + ((√5 : ℝ) : ℂ)) / 4 * h + (1 / 4 : ℂ) * hsqrt
  have hd : ribbonScalarDim ℂ (FibonacciConjugate.twist σ) (FibonacciConjugate.label σ 1) =
      (((1 - √5) / 2 : ℝ) : ℂ) :=
    (d 1).trans (inv_sigma_invPhi hσ)
  refine ⟨⟨m₀, f₀⟩, ⟨m, f⟩, ⟨(d₀ 1).trans (by simpa using hφ), (t₀ 1).trans (by simpa using h4)⟩,
    FibonacciConjugate.sMatrix_eq_map σ, fun i => ?_, ⟨t 0, hd, (t 1).trans ?_, ?_⟩,
    fun D D' hD hD' => ?_, fun E _ _ _ _ _ _ _ θ hu hm he => ?_⟩
  · rw [t i, t₀ i]
    fin_cases i <;> simp
  · simp [← h4]
  · rw [← h4]
    exact sigma_zeta_pow_four hσ
  · have hsq : σ D ^ 2 = D' ^ 2 := by
      rw [← map_pow, hD, hD', p, p₀]
      simp
    have hD0 : D' ≠ 0 := by
      intro h0
      rw [h0, p, inv_sigma_invPhi hσ] at hD'
      norm_cast at hD'
      nlinarith
    obtain ⟨ε, hε, hDε⟩ : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ σ D = ε * D' := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
      · exact ⟨1, .inl rfl, by rw [h, one_mul]⟩
      · exact ⟨-1, .inr rfl, by rw [h, neg_one_mul]⟩
    refine ⟨ε, hε, hDε, fun i j => ?_⟩
    rw [map_div₀, hDε, FibonacciConjugate.sMatrix_eq_map σ i j]
    rcases hε with rfl | rfl <;> field_simp
  · obtain ⟨⟨⟨hP, hL⟩, hunit, -⟩, -, -, hdual, hpos⟩ := hu
    have := hP
    have := hL
    exact he.false_of_neg_dim hunit hpos
      (fun X => (hdual X).imp fun X' h => h.imp fun _ h => h.1) hd one_sub_sqrt_five_div_two_neg

end YangLee

end
