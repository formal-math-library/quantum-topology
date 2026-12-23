import Canon.Published2.BimoduleForm.Adjoint
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests for the adjoint of a map between bimodules with inner products

It is the only map with its defining property, it is an involution that reverses composition, and on
matrices with the inner product given by the trace it is the conjugate transpose.
-/

namespace Published2.BimoduleAdjointTests

open CategoryTheory TensorProduct Subfactor BimoduleForm

universe u

section Star

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] {X Y Z : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}
  (φ : BimodPairing X) (ψ : BimodPairing Y) (χ : BimodPairing Z)

/-- The adjoint is the only map with its defining property. -/
theorem adjoint_eq_iff (f : X ⟶ Y) (g : Y ⟶ X) :
    adjoint φ ψ f = g ↔ ∀ (y : Y) (x : X), φ (g.hom y) x = ψ y (f.hom x) := by
  have h := existsUnique_adjoint φ ψ f
  exact ⟨fun hg => hg ▸ h.choose_spec.1, fun hg => (h.choose_spec.2 g hg).symm⟩

/-- The adjoint of the identity is the identity. -/
theorem adjoint_id : adjoint φ φ (𝟙 X) = 𝟙 X :=
  (adjoint_eq_iff φ φ _ _).2 fun _ _ => rfl

/-- The adjoint reverses composition. -/
theorem adjoint_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    adjoint φ χ (f ≫ g) = adjoint ψ χ g ≫ adjoint φ ψ f := by
  refine (adjoint_eq_iff _ _ _ _).2 fun z x => ?_
  exact ((adjoint_eq_iff φ ψ f _).1 rfl _ x).trans ((adjoint_eq_iff ψ χ g _).1 rfl z _)

/-- A map is the adjoint of its adjoint. -/
theorem adjoint_adjoint (f : X ⟶ Y) : adjoint ψ φ (adjoint φ ψ f) = f := by
  refine (adjoint_eq_iff _ _ _ _).2 fun x y => ?_
  rw [← star_apply, ← star_apply φ, (adjoint_eq_iff φ ψ f _).1 rfl]

/-- If the multiplications by `z` and by `z⋆` on the left are maps of bimodules, then they are
adjoint. -/
theorem adjoint_smul {z : A} {f g : X ⟶ X}
    (hf : ∀ x : X, f.hom x = (z ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x)
    (hg : ∀ x : X, g.hom x = (star z ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x) : adjoint φ φ f = g := by
  refine (adjoint_eq_iff _ _ _ _).2 fun y x => ?_
  rw [hf, hg, φ.2.2.2.2.1, star_star]

end Star

section Matrix

variable (n : ℕ)

/-- The `n × n` matrices as a bimodule over the complex numbers. -/
noncomputable abbrev matrixBimod : ModuleCat.{0} (ℂ ⊗[ℂ] ℂᵐᵒᵖ) :=
  algBimod (Algebra.ofId ℂ (Matrix (Fin n) (Fin n) ℂ)) (Algebra.ofId ℂ (Matrix (Fin n) (Fin n) ℂ))

variable {n}

/-- A matrix as an element of the bimodule. -/
noncomputable abbrev ofMatrix : Matrix (Fin n) (Fin n) ℂ ≃+ matrixBimod n := algBimod.equiv _ _

/-- The complex numbers act on the matrices from both sides in the same way. -/
theorem ofMatrix_symm_smul (a : ℂ) (b : ℂᵐᵒᵖ) (x : matrixBimod n) :
    ofMatrix.symm ((a ⊗ₜ[ℂ] b) • x) = (a * b.unop) • ofMatrix.symm x := by
  rw [algBimod.equiv_symm_smul, Algebra.ofId_apply, Algebra.ofId_apply, ← Algebra.commutes,
    ← mul_assoc, ← map_mul, ← Algebra.smul_def, mul_comm]

/-- The inner product `⟨x, y⟩`, the trace of `x⋆ y`, on the `n × n` matrices. -/
noncomputable def traceForm : BimodPairing (matrixBimod n) := by
  refine ⟨fun x y => Matrix.trace (star (ofMatrix.symm x) * ofMatrix.symm y), fun x y z => ?_,
    fun x y a => ?_, fun x y => ?_, fun a x y => ?_, Fin n × Fin n, inferInstance,
    fun p => ofMatrix (Matrix.single p.1 p.2 1), fun x => ofMatrix.symm.injective ?_⟩
  · dsimp only
    rw [map_add, mul_add, Matrix.trace_add]
  · dsimp only
    rw [ofMatrix_symm_smul, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, one_mul, mul_comm,
      MulOpposite.unop_op]
  · rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_mul, star_star]
  · dsimp only
    rw [ofMatrix_symm_smul, ofMatrix_symm_smul, star_smul, smul_mul_assoc, mul_smul_comm]
    simp
  · rw [map_sum]
    simp only [ofMatrix_symm_smul]
    conv_rhs => rw [Matrix.matrix_eq_sum_single (ofMatrix.symm x)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ext
    simp [Matrix.star_eq_conjTranspose, Matrix.trace_single_mul, Matrix.single_apply]

/-- The multiplication by the matrix `c` on the left. -/
noncomputable def mulLeft (c : Matrix (Fin n) (Fin n) ℂ) : matrixBimod n ⟶ matrixBimod n :=
  bimodTensor.homOfPure
    (AddMonoidHom.mk' (fun x => ofMatrix (c * ofMatrix.symm x))
      (fun x y => by rw [map_add, mul_add, map_add]))
    (fun a b x => ofMatrix.symm.injective (by
      simp only [AddMonoidHom.mk'_apply]
      rw [ofMatrix_symm_smul, ofMatrix_symm_smul, AddEquiv.symm_apply_apply,
        AddEquiv.symm_apply_apply, mul_smul_comm]))

/-- Example. On the `n × n` matrices with the inner product given by the trace of `x⋆ y`, the adjoint
of the multiplication by a matrix is the multiplication by its conjugate transpose. -/
theorem adjoint_mulLeft (c : Matrix (Fin n) (Fin n) ℂ) :
    adjoint traceForm traceForm (mulLeft c) = mulLeft (star c) := by
  refine (adjoint_eq_iff _ _ _ _).2 fun y x => ?_
  change Matrix.trace (star (star c * ofMatrix.symm y) * ofMatrix.symm x) =
    Matrix.trace (star (ofMatrix.symm y) * (c * ofMatrix.symm x))
  rw [star_mul, star_star, mul_assoc]

end Matrix

end Published2.BimoduleAdjointTests
