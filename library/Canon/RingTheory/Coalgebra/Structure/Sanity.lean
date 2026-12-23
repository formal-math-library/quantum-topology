import Canon.RingTheory.Coalgebra.Structure
import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for coalgebra structures

* The three laws in the form of the sources, and the converse: a comultiplication and a counit
  with these laws make a coalgebra structure, and only these do.
* The counit of a coalgebra structure is determined by its comultiplication.
* Examples: the complex numbers with `Δ 1 = 1 ⊗ 1`; the vector space with basis a set `X`, with
  `Δ x = x ⊗ x` and `ε x = 1`, both as Mathlib has it and built from the three laws; tensor
  products of coalgebras.
* Non-examples: the zero map on the complex numbers is not the comultiplication of any coalgebra
  structure, and twice the standard comultiplication is not one with the identity as counit.
-/

namespace CoalgebraStructureSanity

open TensorProduct

section Laws

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- The comultiplication of a coalgebra structure. -/
def comul (c : CoalgebraStructure R A) : A →ₗ[R] A ⊗[R] A :=
  c.toCoalgebraStruct.comul

/-- The counit of a coalgebra structure. -/
def counit (c : CoalgebraStructure R A) : A →ₗ[R] R :=
  c.toCoalgebraStruct.counit

/-- Property. The comultiplication is coassociative: `(Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ`, where
`(A ⊗ A) ⊗ A` is identified with `A ⊗ (A ⊗ A)`. -/
theorem coassoc (c : CoalgebraStructure R A) :
    (TensorProduct.assoc R A A A).toLinearMap ∘ₗ (comul c).rTensor A ∘ₗ comul c =
      (comul c).lTensor A ∘ₗ comul c :=
  c.coassoc

/-- Property. The counit is a left counit: `(ε ⊗ id) ∘ Δ = id`, where `R ⊗ A` is identified
with `A`. -/
theorem lid_counit_comul (c : CoalgebraStructure R A) :
    (TensorProduct.lid R A).toLinearMap ∘ₗ (counit c).rTensor A ∘ₗ comul c = LinearMap.id := by
  ext a
  have h := congrArg (TensorProduct.lid R A) (LinearMap.congr_fun c.rTensor_counit_comp_comul a)
  rw [TensorProduct.mk_apply, TensorProduct.lid_tmul, one_smul] at h
  exact h

/-- Property. The counit is a right counit: `(id ⊗ ε) ∘ Δ = id`, where `A ⊗ R` is identified
with `A`. -/
theorem rid_counit_comul (c : CoalgebraStructure R A) :
    (TensorProduct.rid R A).toLinearMap ∘ₗ (counit c).lTensor A ∘ₗ comul c = LinearMap.id := by
  ext a
  have h := congrArg (TensorProduct.rid R A) (LinearMap.congr_fun c.lTensor_counit_comp_comul a)
  rw [LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.rid_tmul, one_smul] at h
  exact h

/-- The coalgebra structure with a given comultiplication and counit that satisfy the three laws
in the form of the sources. -/
abbrev ofLaws (Δ : A →ₗ[R] A ⊗[R] A) (ε : A →ₗ[R] R)
    (h₁ : (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ)
    (h₂ : (TensorProduct.lid R A).toLinearMap ∘ₗ ε.rTensor A ∘ₗ Δ = LinearMap.id)
    (h₃ : (TensorProduct.rid R A).toLinearMap ∘ₗ ε.lTensor A ∘ₗ Δ = LinearMap.id) :
    CoalgebraStructure R A where
  comul := Δ
  counit := ε
  coassoc := h₁
  rTensor_counit_comp_comul := by
    ext a
    apply (TensorProduct.lid R A).injective
    rw [TensorProduct.mk_apply, TensorProduct.lid_tmul, one_smul]
    exact LinearMap.congr_fun h₂ a
  lTensor_counit_comp_comul := by
    ext a
    apply (TensorProduct.rid R A).injective
    rw [LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.rid_tmul, one_smul]
    exact LinearMap.congr_fun h₃ a

/-- Property. A comultiplication `Δ` and a counit `ε` belong to a coalgebra structure exactly
when they satisfy coassociativity and the two counit laws. -/
theorem exists_iff (Δ : A →ₗ[R] A ⊗[R] A) (ε : A →ₗ[R] R) :
    (∃ c : CoalgebraStructure R A, comul c = Δ ∧ counit c = ε) ↔
      (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ ∧
        (TensorProduct.lid R A).toLinearMap ∘ₗ ε.rTensor A ∘ₗ Δ = LinearMap.id ∧
        (TensorProduct.rid R A).toLinearMap ∘ₗ ε.lTensor A ∘ₗ Δ = LinearMap.id := by
  constructor
  · rintro ⟨c, rfl, rfl⟩
    exact ⟨coassoc c, lid_counit_comul c, rid_counit_comul c⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨ofLaws Δ ε h₁ h₂ h₃, rfl, rfl⟩

/-- Property. Over the complex numbers, the setting of the sources: a coalgebra structure on a
complex vector space is a pair of linear maps `Δ` and `ε` with the three laws. -/
theorem exists_iff_complex {V : Type*} [AddCommGroup V] [Module ℂ V] (Δ : V →ₗ[ℂ] V ⊗[ℂ] V)
    (ε : V →ₗ[ℂ] ℂ) :
    (∃ c : CoalgebraStructure ℂ V, comul c = Δ ∧ counit c = ε) ↔
      (TensorProduct.assoc ℂ V V V).toLinearMap ∘ₗ Δ.rTensor V ∘ₗ Δ = Δ.lTensor V ∘ₗ Δ ∧
        (TensorProduct.lid ℂ V).toLinearMap ∘ₗ ε.rTensor V ∘ₗ Δ = LinearMap.id ∧
        (TensorProduct.rid ℂ V).toLinearMap ∘ₗ ε.lTensor V ∘ₗ Δ = LinearMap.id :=
  exists_iff Δ ε

/-- Property. The counit is determined by the comultiplication: two coalgebra structures with
the same comultiplication have the same counit. -/
theorem counit_eq_of_comul_eq (c d : CoalgebraStructure R A) (h : comul c = comul d) :
    counit c = counit d := by
  ext a
  have e₁ : (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map (counit c) (counit d) =
      counit c ∘ₗ (TensorProduct.rid R A).toLinearMap ∘ₗ (counit d).lTensor A := by
    ext x y
    simp [mul_comm]
  have e₂ : (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map (counit c) (counit d) =
      counit d ∘ₗ (TensorProduct.lid R A).toLinearMap ∘ₗ (counit c).rTensor A := by
    ext x y
    simp
  have h₁ := LinearMap.congr_fun (rid_counit_comul d) a
  have h₂ := LinearMap.congr_fun (lid_counit_comul c) a
  have h₃ := LinearMap.congr_fun (e₁.symm.trans e₂) (comul c a)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe] at h₁ h₂ h₃
  rw [h₂, h, h₁] at h₃
  exact h₃

end Laws

section Examples

/-- Example. The complex numbers are a coalgebra over themselves. -/
abbrev complex : CoalgebraStructure ℂ ℂ :=
  CommSemiring.toCoalgebra ℂ

/-- Value. On the complex numbers the comultiplication is `z ↦ 1 ⊗ z` and the counit is the
identity. -/
theorem complex_apply (z : ℂ) : comul complex z = 1 ⊗ₜ[ℂ] z ∧ counit complex z = z :=
  ⟨rfl, rfl⟩

/-- Example. The complex vector space with basis a set `X` is a coalgebra in which every element
of `X` is its own tensor square. -/
noncomputable abbrev finsupp (X : Type*) : CoalgebraStructure ℂ (X →₀ ℂ) :=
  Finsupp.instCoalgebra ℂ X ℂ

/-- Value. On the vector space with basis `X`, the comultiplication sends a basis vector `x` to
`x ⊗ x` and the counit sends it to `1`. -/
theorem finsupp_single (X : Type*) (x : X) :
    comul (finsupp X) (Finsupp.single x 1) = Finsupp.single x 1 ⊗ₜ[ℂ] Finsupp.single x 1 ∧
      counit (finsupp X) (Finsupp.single x 1) = 1 := by
  refine ⟨?_, ?_⟩
  · change Coalgebra.comul (R := ℂ) (Finsupp.single x (1 : ℂ)) = _
    rw [Finsupp.comul_single]
    rfl
  · change Coalgebra.counit (R := ℂ) (Finsupp.single x (1 : ℂ)) = 1
    rw [Finsupp.counit_single]
    rfl

/-- The linear map `x ↦ x ⊗ x` on the complex vector space with basis `X`. -/
noncomputable def diagonal (X : Type*) : (X →₀ ℂ) →ₗ[ℂ] (X →₀ ℂ) ⊗[ℂ] (X →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun x => Finsupp.single x (1 : ℂ) ⊗ₜ[ℂ] Finsupp.single x (1 : ℂ)

/-- The linear map `x ↦ 1` on the complex vector space with basis `X`. -/
noncomputable def augmentation (X : Type*) : (X →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun _ => (1 : ℂ)

/-- Example. The coalgebra of a set `X`, built from the three laws: the vector space with basis
`X`, the comultiplication `x ↦ x ⊗ x` and the counit `x ↦ 1`. -/
noncomputable abbrev ofSet (X : Type*) : CoalgebraStructure ℂ (X →₀ ℂ) :=
  ofLaws (diagonal X) (augmentation X)
    (by
      ext x
      simp [diagonal])
    (by
      ext x
      simp [diagonal, augmentation])
    (by
      ext x
      simp [diagonal, augmentation])

/-- Value. In the coalgebra of a set `X` the comultiplication of a basis vector `x` is `x ⊗ x`
and its counit is `1`. -/
theorem ofSet_single (X : Type*) (x : X) :
    comul (ofSet X) (Finsupp.single x 1) = Finsupp.single x 1 ⊗ₜ[ℂ] Finsupp.single x 1 ∧
      counit (ofSet X) (Finsupp.single x 1) = 1 := by
  refine ⟨?_, ?_⟩
  · change diagonal X (Finsupp.single x 1) = _
    rw [diagonal, Finsupp.linearCombination_single, one_smul]
  · change augmentation X (Finsupp.single x 1) = _
    rw [augmentation, Finsupp.linearCombination_single, one_smul]

/-- Example. The tensor product of two coalgebras is a coalgebra. -/
noncomputable abbrev tensor {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (c : CoalgebraStructure ℂ V) (d : CoalgebraStructure ℂ W) :
    CoalgebraStructure ℂ (V ⊗[ℂ] W) :=
  letI : Coalgebra ℂ V := c
  letI : Coalgebra ℂ W := d
  TensorProduct.instCoalgebra

/-- Value. The counit of a tensor product of coalgebras is the product of the counits. -/
theorem counit_tensor {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (c : CoalgebraStructure ℂ V) (d : CoalgebraStructure ℂ W) (v : V) (w : W) :
    counit (tensor c d) (v ⊗ₜ[ℂ] w) = counit c v * counit d w := by
  rw [mul_comm]
  rfl

end Examples

section NonExamples

/-- Non-example. The zero map on the complex numbers is not the comultiplication of a coalgebra
structure: no counit can satisfy the counit law. -/
theorem not_exists_comul_eq_zero : ¬ ∃ c : CoalgebraStructure ℂ ℂ, comul c = 0 := by
  rintro ⟨c, hc⟩
  have h := LinearMap.congr_fun (lid_counit_comul c) 1
  rw [hc] at h
  simp at h

/-- Non-example. Twice the standard comultiplication of the complex numbers, with the identity as
counit, is not a coalgebra structure: `(ε ⊗ id) (Δ 1) = 2`. -/
theorem not_exists_comul_eq_two_smul :
    ¬ ∃ c : CoalgebraStructure ℂ ℂ, comul c = (2 : ℂ) • comul complex ∧
      counit c = LinearMap.id := by
  rintro ⟨c, hc, hε⟩
  have h := LinearMap.congr_fun (lid_counit_comul c) 1
  rw [hc, hε] at h
  simp [complex_apply] at h

end NonExamples

end CoalgebraStructureSanity
