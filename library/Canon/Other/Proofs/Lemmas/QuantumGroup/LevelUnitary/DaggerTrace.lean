import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.Dagger
import Mathlib.LinearAlgebra.Trace

/-!
# The trace of an adjoint

The trace of the adjoint of an endomorphism for a non-degenerate sesquilinear form is the
conjugate of its trace. So when the categorical trace is the trace after an element `g` whose
star has the same traces, the adjoint conjugates categorical traces and preserves negligible
morphisms.

## Main statements

* `Canon.FinDimModule.FormObject.catTrace_dagger`
* `Canon.FinDimModule.FormObject.isNegligible_dagger`
-/

open CategoryTheory MonoidalCategory ComplexConjugate
open scoped TensorProduct

noncomputable section

namespace Canon.FinDimModule

universe v

/-- Conjugating by a conjugate linear equivalence conjugates the trace. -/
theorem trace_eq_conj_trace {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ V] (e : V ≃ₗ⋆[ℂ] W) {M : Module.End ℂ V}
    {N : Module.End ℂ W} (h : ∀ x, e (M x) = N (e x)) :
    LinearMap.trace ℂ W N = conj (LinearMap.trace ℂ V M) := by
  classical
  let b := Module.finBasis ℂ V
  let b' : Module.Basis (Fin (Module.finrank ℂ V)) ℂ W := Module.Basis.ofEquivFun
    { toFun := fun φ i => conj (b.repr (e.symm φ) i)
      map_add' := fun φ ψ => funext fun i => by simp
      map_smul' := fun c φ => funext fun i => by
        simp [LinearEquiv.map_smulₛₗ]
      invFun := fun v => e (b.equivFun.symm fun i => conj (v i))
      left_inv := fun φ => by
        show e (b.equivFun.symm fun i => conj (conj (b.repr (e.symm φ) i))) = φ
        simp only [Complex.conj_conj]
        exact (congrArg e (b.equivFun.symm_apply_apply _)).trans (e.apply_symm_apply φ)
      right_inv := fun v => funext fun i => by
        show conj (b.equivFun (e.symm (e (b.equivFun.symm fun j => conj (v j)))) i) = v i
        rw [e.symm_apply_apply, LinearEquiv.apply_symm_apply, Complex.conj_conj] }
  have hb : ∀ i, b' i = e (b i) := fun i => by
    refine b'.repr.injective (Finsupp.ext fun j => ?_)
    rw [b'.repr_self]
    show _ = conj (b.repr (e.symm (e (b i))) j)
    rw [e.symm_apply_apply, b.repr_self, Finsupp.single_apply]
    split <;> simp
  rw [LinearMap.trace_eq_matrix_trace ℂ b' N, LinearMap.trace_eq_matrix_trace ℂ b M,
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hb, ← h]
  show conj (b.repr (e.symm (e (M (b i)))) i) = _
  rw [e.symm_apply_apply]

variable {H : Type v} [Ring H] [HopfAlgebra ℂ H] {P : ObjectProperty (FinDimModule ℂ H)}
  [P.IsMonoidal] [BraidedCategory P.FullSubcategory] [RightRigidCategory P.FullSubcategory]
  [RibbonCategory P.FullSubcategory] {σ : H → H}

namespace FormObject

/-- The trace of the adjoint map is the conjugate trace. -/
theorem trace_of_adjoint (A : FormObject P σ) {M M' : Module.End ℂ A.obj.obj}
    (h : ∀ x y, A.form x (M' y) = A.form (M x) y) :
    LinearMap.trace ℂ A.obj.obj M' = conj (LinearMap.trace ℂ A.obj.obj M) := by
  rw [← LinearMap.trace_transpose']
  exact trace_eq_conj_trace (formEquiv A) fun x => LinearMap.ext fun y => (h x y).symm

variable {g : H}
  (htr : ∀ (X : P.FullSubcategory) (f : X ⟶ X),
    (show ℂ →ₗ[ℂ] ℂ from lin (catTrace f)) 1 =
      LinearMap.trace ℂ X.obj (X.obj.action g ∘ₗ lin f))
  (hstar : ∀ (X : P.FullSubcategory) (f : X ⟶ X),
    LinearMap.trace ℂ X.obj (X.obj.action (σ g) ∘ₗ lin f) =
      LinearMap.trace ℂ X.obj (X.obj.action g ∘ₗ lin f))

include htr hstar in
/-- The adjoint conjugates categorical traces. -/
theorem catTrace_dagger {A : FormObject P σ} (f : A.obj ⟶ A.obj) :
    (show ℂ →ₗ[ℂ] ℂ from lin (catTrace (dagger f))) 1 =
      conj ((show ℂ →ₗ[ℂ] ℂ from lin (catTrace f)) 1) := by
  refine (htr _ _).trans (Eq.trans ?_ (congrArg conj (htr _ _)).symm)
  rw [← hstar A.obj f]
  refine trace_of_adjoint A fun x y => ?_
  show A.form x (A.obj.obj.action g (lin (dagger f) y)) =
    A.form (A.obj.obj.action (σ g) (lin f x)) y
  rw [← lin_comm (dagger f), form_dagger, A.invariant]

include htr hstar in
/-- The adjoint of a negligible morphism is negligible. -/
theorem isNegligible_dagger {A B : FormObject P σ} {f : A.obj ⟶ B.obj} (hf : IsNegligible f) :
    IsNegligible (dagger f) := fun g' => by
  refine lin_injective (show (show ℂ →ₗ[ℂ] ℂ from lin (catTrace (g' ≫ dagger f))) = 0 from
    LinearMap.ext_ring ?_)
  have e : g' ≫ dagger f = dagger (f ≫ dagger g') := by
    rw [dagger_comp, dagger_dagger]
  refine (congrArg (fun a => (show ℂ →ₗ[ℂ] ℂ from lin (catTrace a)) 1) e).trans
    ((catTrace_dagger htr hstar _).trans ?_)
  rw [catTrace_comp_comm, hf (dagger g')]
  exact map_zero (starRingEnd ℂ)

end FormObject

end Canon.FinDimModule

end
