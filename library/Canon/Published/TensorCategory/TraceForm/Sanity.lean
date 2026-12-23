import Canon.Lemmas.Links.TensorCategory.AlgebraTrace
import Canon.Published.TensorCategory.TraceForm
import Canon.TensorCat.FRS.SpecialFrobenius.Sanity

/-!
# Tests for the trace forms of an algebra

On an element of the algebra the two forms are the traces of the multiplications by this element on
the right and on the left, and the unit has the dimension of the algebra as its value. For a
finite-dimensional algebra over a field these are the traces of linear maps: the values are `1` at
the indicator functions on a finite set and `2` and `0` at the elements `1` and `ε` of the dual
numbers, and in the algebra of the maps of a set with two elements to itself the two forms differ.
In a ribbon category both forms of a special symmetric Frobenius algebra are proportional to the
counit.
-/

namespace Published.TensorCategory.TraceFormSanity

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj PivotalCategoryB TensorCat

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (A : C) [MonObj A]

/-- On an element `a` of the algebra the trace form over the first factor is the trace of the
multiplication by `a` on the right. -/
theorem comp_leftTraceForm (a : 𝟙_ C ⟶ A) :
    a ≫ leftTraceForm A = leftTrace ((ρ_ A).inv ≫ A ◁ a ≫ μ[A]) := by
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ a ≫
        (η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ≫ (Aᘁ : C) ◁ (pivotalIso A).inv) ▷ A) ⊗≫
        (Aᘁ : C) ◁ μ[A] ≫ ε_ A (Aᘁ : C) := by
        rw [leftTraceForm]; monoidal
    _ = _ := by rw [whisker_exchange, leftTrace]; monoidal

/-- On an element `a` of the algebra the trace form over the second factor is the trace of the
multiplication by `a` on the left. -/
theorem comp_rightTraceForm (a : 𝟙_ C ⟶ A) :
    a ≫ rightTraceForm A = rightTrace ((λ_ A).inv ≫ a ▷ A ≫ μ[A]) := by
  calc _ = 𝟙 _ ⊗≫ (a ▷ 𝟙_ C ≫ A ◁ η_ A (Aᘁ : C)) ⊗≫
        (μ[A] ≫ (pivotalIso A).hom) ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) := by
        rw [rightTraceForm]; monoidal
    _ = _ := by rw [← whisker_exchange, rightTrace]; monoidal

/-- The unit of the algebra is sent to the dimension of the algebra. -/
theorem one_leftTraceForm : η[A] ≫ leftTraceForm A = dim A := by
  rw [comp_leftTraceForm, MonObj.mul_one, Iso.inv_hom_id, dim]

/-- The unit of the algebra is sent to the trace of the identity. -/
theorem one_rightTraceForm : η[A] ≫ rightTraceForm A = rightTrace (𝟙 A) := by
  rw [comp_rightTraceForm, MonObj.one_mul, Iso.inv_hom_id]

end General

section Frobenius

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- In a ribbon category the trace form over the second factor of a special symmetric Frobenius
algebra is a multiple of the counit. -/
theorem rightTraceForm_eq_smul_counit (A : C) [FrobeniusObj A]
    (h : IsSpecialSymmetricFrobenius k θ A) {d : k} (hd : Δ[A] ≫ μ[A] = d • 𝟙 A) :
    letI := twistPivotal θ h.isRibbon.1
    rightTraceForm A = d • ε[A] := by
  refine Eq.trans ?_ (SpecialFrobeniusSanity.naturalCounit_eq_smul A h hd)
  change (ρ_ A).inv ≫ A ◁ η_ A (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).inv ≫
    (μ[A] ≫ θ.hom.app A ≫ drinfeldMorphism A) ▷ (Aᘁ : C) ≫
      ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) = _
  rw [← drinfeldMorphism_whiskerRight_comp_evaluation]
  simp

/-- So is the trace form over the first factor, with the same scalar. -/
theorem leftTraceForm_eq_smul_counit (A : C) [FrobeniusObj A]
    (h : IsSpecialSymmetricFrobenius k θ A) {d : k} (hd : Δ[A] ≫ μ[A] = d • 𝟙 A) :
    letI := twistPivotal θ h.isRibbon.1
    leftTraceForm A = d • ε[A] := by
  have hb : η[A] ≫ Δ[A] ≫ pairingMapRight A ε[A] ▷ A = coevaluationTwisted θ A := by
    rw [h.symmetric]
    calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (η[A] ≫ Δ[A]) ≫ coevaluationTwisted θ A ▷ (A ⊗ A)) ⊗≫
          (Aᘁ : C) ◁ (μ[A] ≫ ε[A]) ▷ A ⊗≫ 𝟙 _ := by
          rw [pairingMapLeft]; monoidal
      _ = coevaluationTwisted θ A ⊗≫ (Aᘁ : C) ◁ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫
          (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A ≫ (λ_ A).hom) := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [(SpecialFrobeniusSanity.zigzag A).2]; monoidal
  change (λ_ A).inv ≫ (η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ≫
    (Aᘁ : C) ◁ ((twistPivotal θ h.isRibbon.1).pivotalIso A).inv) ▷ A ≫
      (α_ (Aᘁ : C) A A).hom ≫ (Aᘁ : C) ◁ μ[A] ≫ ε_ A (Aᘁ : C) = _
  rw [SymmetricFrobeniusModels.coevaluation_twistPivotal h.isRibbon, ← hb]
  calc _ = (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫
        (pairingMapRight A ε[A] ▷ (A ⊗ A) ≫ (Aᘁ : C) ◁ μ[A]) ≫ ε_ A (Aᘁ : C) := by monoidal
    _ = (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] ≫ ε[A] := by
        rw [← whisker_exchange, Category.assoc, SpecialFrobeniusSanity.pairingMapRight_evaluation]
    _ = Δ[A] ≫ μ[A] ≫ ε[A] := by
        rw [comp_whiskerRight_assoc, ← reassoc_of% FrobeniusObj.mul_comul A,
          ← Category.assoc (η[A] ▷ A), MonObj.one_mul, Iso.inv_hom_id_assoc]
    _ = _ := by rw [← Category.assoc, hd, Linear.smul_comp, Category.id_comp]
end Frobenius

section VectorSpaces

open Links.AlgebraTrace

variable (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A]

attribute [local instance] vecMonObj vecPivotal

/-- The value of the trace form over the first factor at an element of the algebra. -/
noncomputable abbrev leftValue (a : A) : k := (leftTraceForm (FGModuleCat.of k A)).hom.hom a

/-- The value of the trace form over the second factor at an element of the algebra. -/
noncomputable abbrev rightValue (a : A) : k := (rightTraceForm (FGModuleCat.of k A)).hom.hom a

/-- For a finite-dimensional algebra the trace form over the first factor sends `a` to the trace of
`x ↦ x * a`. -/
theorem leftValue_eq_trace (a : A) :
    leftValue k A a = LinearMap.trace k A (LinearMap.mulRight k a) := by
  have h : leftValue k A ((1 : k) • a) = LinearMap.trace k A (LinearMap.mulRight k a) • (1 : k) :=
    congrArg (fun g => (g.hom.hom (1 : k) : k))
      ((comp_leftTraceForm _ (element k A a)).trans (leftTrace_mul_element k A a))
  rwa [one_smul, smul_eq_mul, _root_.mul_one] at h

/-- The trace form over the second factor sends `a` to the trace of `x ↦ a * x`. -/
theorem rightValue_eq_trace (a : A) :
    rightValue k A a = LinearMap.trace k A (LinearMap.mulLeft k a) := by
  have h : rightValue k A ((1 : k) • a) = LinearMap.trace k A (LinearMap.mulLeft k a) • (1 : k) :=
    congrArg (fun g => (g.hom.hom (1 : k) : k))
      ((comp_rightTraceForm _ (element k A a)).trans (rightTrace_element_mul k A a))
  rwa [one_smul, smul_eq_mul, _root_.mul_one] at h

/-- In the functions on a finite set the indicator function of a point has the value `1`. -/
theorem leftValue_pi_single (n : ℕ) (i : Fin n) :
    leftValue ℚ (Fin n → ℚ) (Pi.single i 1) = 1 := by
  rw [leftValue_eq_trace, LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin n))]
  simp [Matrix.trace, Pi.single_apply]

/-- In the dual numbers the unit has the value `2`. -/
theorem leftValue_dualNumber_one : leftValue ℚ (DualNumber ℚ) 1 = 2 := by
  have h : Module.finrank ℚ (DualNumber ℚ) = 2 := by
    rw [show Module.finrank ℚ (DualNumber ℚ) = Module.finrank ℚ (ℚ × ℚ) from rfl,
      Module.finrank_prod, Module.finrank_self]
  rw [leftValue_eq_trace, LinearMap.mulRight_one, LinearMap.trace_id, h, Nat.cast_ofNat]

/-- In the dual numbers the nilpotent element has the value `0`. -/
theorem leftValue_dualNumber_eps : leftValue ℚ (DualNumber ℚ) DualNumber.eps = 0 := by
  rw [leftValue_eq_trace]
  refine (LinearMap.isNilpotent_trace_of_isNilpotent ⟨2, LinearMap.ext fun x => ?_⟩).eq_zero
  simp [pow_two, _root_.mul_assoc]

attribute [local instance] fintypeEnd

/-- The two forms differ: in the algebra of the monoid of all maps of a set with two elements to
itself their values at a constant map are `2` and `1`. -/
theorem leftValue_constantMap :
    leftValue ℚ (MonoidAlgebra ℚ (Function.End (Fin 2))) (MonoidAlgebra.single constantMap 1) = 2 ∧
      rightValue ℚ (MonoidAlgebra ℚ (Function.End (Fin 2))) (MonoidAlgebra.single constantMap 1) =
        1 := by
  rw [leftValue_eq_trace, rightValue_eq_trace]
  exact ⟨trace_mulRight_constantMap, trace_mulLeft_constantMap⟩

end VectorSpaces

end Published.TensorCategory.TraceFormSanity
