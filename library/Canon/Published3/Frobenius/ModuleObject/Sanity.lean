import Canon.Published3.Frobenius.ModuleObject
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for the Frobenius object of a Frobenius algebra

* Converse: every Frobenius object of the category of modules is, up to an isomorphism that
  respects all four structure maps, that of a Frobenius algebra.
* Morphisms: a linear map between two Frobenius algebras is a morphism of their Frobenius objects
  exactly if it is a homomorphism of algebras and of coalgebras.  For an isomorphism of algebras
  it is enough that it preserves the counit.
* Commutative and symmetric Frobenius algebras give commutative and symmetric Frobenius objects.
* Values for the `2 × 2` matrices with the trace: the multiplication sends `E₀₁ ⊗ E₁₀` to `E₀₀`,
  and the object is not commutative.
* Values for the dual numbers: the comultiplication sends `1` to `1 ⊗ ε + ε ⊗ 1`.
* Non-example: the group algebra of the group of order two with its group-like comultiplication,
  a bialgebra, does not give a Frobenius object.
-/

namespace Published3

namespace FrobeniusAlgebra

open CategoryTheory MonoidalCategory MonObj ComonObj TensorProduct

universe u

section Converse

variable {k : Type u} [CommRing k]

/-- **A Frobenius object of the category of modules is precisely a Frobenius algebra**: every
Frobenius object is isomorphic, by an isomorphism that respects all four structure maps, to the
one given by a Frobenius algebra. -/
theorem exists_iso_toFrobeniusObj (X : ModuleCat.{u} k) [FrobeniusObj X] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Coalgebra k A) (_ : FrobeniusAlgebra k A)
      (e : ModuleCat.of k A ≅ X),
      @IsFrobeniusHom _ _ _ _ _ (toFrobeniusObj k A) inferInstance e.hom := by
  let : Ring X := ModuleCat.MonModuleEquivalenceAlgebra.MonObj.toRing X
  let : Algebra k X := ModuleCat.MonModuleEquivalenceAlgebra.Algebra_of_Mon_ X
  let : Coalgebra k X := (CoalgCat.ofComonObj X).instCoalgebra
  have hμ : LinearMap.mul' k X = μ[X].hom := TensorProduct.ext' fun a b => rfl
  have hf : FrobeniusAlgebra k X := by
    refine ⟨?_, ?_⟩
    · rw [hμ]
      exact ModuleCat.hom_ext_iff.1 (FrobeniusObj.mul_comul' X)
    · rw [hμ]
      exact ModuleCat.hom_ext_iff.1 (FrobeniusObj.mul_comul X)
  refine ⟨X, inferInstance, inferInstance, inferInstance, hf, Iso.refl _, ?_⟩
  exact @IsFrobeniusHom.mk _ _ _ _ _ (toFrobeniusObj k X) _ _
    (@IsMonHom.mk _ _ _ _ _ (toFrobeniusObj k X).toMonObj _ _ rfl
      (ModuleCat.hom_ext (TensorProduct.ext' fun a b => rfl)))
    (@IsComonHom.mk _ _ _ _ _ (toFrobeniusObj k X).toComonObj _ _ rfl
      (ModuleCat.hom_ext (LinearMap.ext fun a =>
        LinearMap.congr_fun (TensorProduct.map_id (R := k) (M := X) (N := X)) (Δ[X].hom a)).symm))

variable {A B : Type u} [Ring A] [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A]
  [Ring B] [Algebra k B] [Coalgebra k B] [FrobeniusAlgebra k B]

/-- A linear map between two Frobenius algebras is a morphism of their Frobenius objects exactly
if it is at once a homomorphism of algebras and of coalgebras. -/
theorem isFrobeniusHom_ofHom_iff (f : A →ₗ[k] B) :
    @IsFrobeniusHom _ _ _ _ _ (toFrobeniusObj k A) (toFrobeniusObj k B) (ModuleCat.ofHom f) ↔
      ∃ g : A →ₐc[k] B, ∀ a, g a = f a := by
  constructor
  · intro h
    obtain ⟨h1, hm⟩ := (ModuleCat.isMonHom_ofHom_iff f).1 h.toIsMonHom
    obtain ⟨hc, hΔ⟩ := (ModuleCat.isComonHom_ofHom_iff f).1 h.toIsComonHom
    exact ⟨{ f with
      counit_comp := LinearMap.ext hc
      map_comp_comul := LinearMap.ext fun a => (hΔ a).symm
      map_one' := h1
      map_mul' := hm }, fun a => rfl⟩
  · rintro ⟨g, hg⟩
    have hg' : (g : A →ₗ[k] B) = f := LinearMap.ext hg
    subst hg'
    exact @IsFrobeniusHom.mk _ _ _ _ _ (toFrobeniusObj k A) (toFrobeniusObj k B) _
      ((ModuleCat.isMonHom_ofHom_iff _).2 ⟨map_one g, map_mul g⟩)
      ((ModuleCat.isComonHom_ofHom_iff _).2 ⟨fun a => CoalgHomClass.counit_comp_apply g a,
        fun a => (CoalgHomClass.map_comp_comul_apply g a).symm⟩)

/-- An isomorphism of algebras that preserves the counit is a morphism of Frobenius objects. -/
theorem isFrobeniusHom_of_algEquiv (e : A ≃ₐ[k] B)
    (h : ∀ a, Coalgebra.counit (R := k) (e a) = Coalgebra.counit (R := k) a) :
    @IsFrobeniusHom _ _ _ _ _ (toFrobeniusObj k A) (toFrobeniusObj k B)
      (ModuleCat.ofHom e.toLinearMap) :=
  (isFrobeniusHom_ofHom_iff e.toLinearMap).2
    (_root_.FrobeniusAlgebra.exists_bialgHom_of_algEquiv e h)

variable (k A) in
/-- The Frobenius object of a Frobenius algebra is commutative exactly if the algebra is, and
symmetric exactly if the counit is a trace. -/
theorem isCommMonObj_iff_and_isSymmetric_iff :
    (@IsCommMonObj _ _ _ _ (ModuleCat.of k A) (toFrobeniusObj k A).toMonObj ↔
        ∀ a b : A, a * b = b * a) ∧
      (@IsSymmetricFrobeniusObj _ _ _ _ (ModuleCat.of k A) (toFrobeniusObj k A) ↔
        FrobeniusAlgebra.IsSymmetric k A) := by
  refine ⟨ModuleCat.isCommMonObj_iff, fun h => ?_, fun h => ?_⟩
  · exact { counit_mul_comm := ModuleCat.braiding_mul_counit_iff.1 h.braiding_mul_counit }
  · exact @IsSymmetricFrobeniusObj.mk _ _ _ _ _ (toFrobeniusObj k A)
      (ModuleCat.braiding_mul_counit_iff.2 h.counit_mul_comm)

end Converse

section Matrices

/-- The Frobenius object of the rational `2 × 2` matrices with the trace as counit. -/
noncomputable abbrev matrixTwo : FrobeniusObj (ModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  @toFrobeniusObj ℚ (Matrix (Fin 2) (Fin 2) ℚ) _ _ _ (Frobenius.matrixCoalgebra ℚ (Fin 2))
    (_root_.FrobeniusAlgebra.of_copairing _ _ _ _ _ _)

/-- The multiplication of the Frobenius object of the `2 × 2` matrices sends `E₀₁ ⊗ E₁₀` to
`E₀₀`, and `E₁₀ ⊗ E₀₁` to `E₁₁`. -/
theorem matrixTwo_mul :
    matrixTwo.mul.hom (Matrix.single 0 1 1 ⊗ₜ[ℚ] Matrix.single 1 0 1) = Matrix.single 0 0 1 ∧
      matrixTwo.mul.hom (Matrix.single 1 0 1 ⊗ₜ[ℚ] Matrix.single 0 1 1) =
        Matrix.single 1 1 1 := by
  constructor
  · change (Matrix.single 0 1 1 * Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) = _
    simp
  · change (Matrix.single 1 0 1 * Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) = _
    simp

/-- The Frobenius object of the `2 × 2` matrices with the trace is symmetric, but it is not
commutative. -/
theorem matrixTwo_symmetric_not_comm :
    @IsSymmetricFrobeniusObj _ _ _ _ _ matrixTwo ∧
      ¬ @IsCommMonObj _ _ _ _ _ matrixTwo.toMonObj := by
  let c := Frobenius.matrixCoalgebra ℚ (Fin 2)
  have f : FrobeniusAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    _root_.FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  obtain ⟨h₁, h₂⟩ := isCommMonObj_iff_and_isSymmetric_iff ℚ (Matrix (Fin 2) (Fin 2) ℚ)
  refine ⟨h₂.2 { counit_mul_comm := fun a b => Matrix.trace_mul_comm a b }, fun h => ?_⟩
  have := congrFun (congrFun (h₁.1 h (Matrix.single 0 1 1) (Matrix.single 1 0 1)) 0) 0
  simp at this

end Matrices

section DualNumbers

/-- The Frobenius object of the rational dual numbers, with the coefficient of `ε` as counit. -/
noncomputable abbrev dualNumbers : FrobeniusObj (ModuleCat.of ℚ (DualNumber ℚ)) :=
  @toFrobeniusObj ℚ (DualNumber ℚ) _ _ _ (Frobenius.dualNumberCoalgebra ℚ)
    (_root_.FrobeniusAlgebra.of_copairing _ _ _ _ _ _)

/-- The comultiplication of the Frobenius object of the dual numbers sends `1` to
`1 ⊗ ε + ε ⊗ 1`, and its counit sends `1` to `0` and `ε` to `1`. -/
theorem dualNumbers_comul_counit :
    dualNumbers.comul.hom (1 : DualNumber ℚ) =
        (1 : DualNumber ℚ) ⊗ₜ[ℚ] DualNumber.eps + DualNumber.eps ⊗ₜ[ℚ] (1 : DualNumber ℚ) ∧
      dualNumbers.counit.hom (1 : DualNumber ℚ) = (0 : ℚ) ∧
      dualNumbers.counit.hom (DualNumber.eps : DualNumber ℚ) = (1 : ℚ) := by
  refine ⟨(Frobenius.copairingComul_apply _ _ _ _).trans ?_, rfl, rfl⟩
  simp [Fin.sum_univ_two, Frobenius.dualNumberLeft, Frobenius.dualNumberRight]

end DualNumbers

section NonExample

/-- The group algebra of the group of order two, with the comultiplication `g ↦ g ⊗ g` and the
counit `g ↦ 1` that make it a bialgebra, is not a Frobenius object of the category of abelian
groups. -/
theorem not_frobeniusObj_groupLike :
    ¬ ∃ F : FrobeniusObj (ModuleCat.of ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))),
      F.toMonObj = ModuleCat.monObjOfAlgebra ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) ∧
      F.toComonObj = ModuleCat.comonObjOfCoalgebra ℤ
        (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) := by
  rintro ⟨F, hm, hc⟩
  have h₁ := F.mul_comul
  have h₂ := F.mul_comul'
  rw [hm, hc] at h₁ h₂
  have := ModuleCat.frobeniusAlgebra_of_mul_comul h₁ h₂
  have e := _root_.FrobeniusAlgebra.eq_counit_smul_one_of_bialgebra (R := ℤ)
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ))
  have e' := congrArg (fun a => a.coeff (Multiplicative.ofAdd (1 : ZMod 2))) e
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  simp [MonoidAlgebra.one_def, hne] at e'

end NonExample

end FrobeniusAlgebra

end Published3
