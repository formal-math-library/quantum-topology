/-
Tests for the monoidal functor of the one-dimensional weight modules of the unrolled quantum group
of `sl(2)`.
-/
import Canon.Published3.QuantumGroup.UnrolledOneDim
import Canon.Lemmas.QuantumGroup.UnrolledSimplicity

/-!
# Tests for `Published3.UnrolledSl2.oneDimFunctor`

* Values: on the module of the integer `n` the generators `E` and `F` act by zero, `H` acts by `n r`
  and `K` by `(-1) ^ n`; the structure isomorphism `ℂ^H_(m r) ⊗ ℂ^H_(n r) ≅ ℂ^H_((m + n) r)` is the
  multiplication of numbers, and `𝟙 ≅ ℂ^H_0` the identity.
* The modules are invertible, and different integers have modules that are not isomorphic.
* Tensoring the module `V_α` with the module of `n` gives the module `V_(α + n r)`.
-/

namespace Published3

namespace UnrolledSl2

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2
open scoped TensorProduct

variable {r : ℕ} [NeZero r]

/-- `H` acts on the module of the integer `n` by `n r`. -/
theorem oneDimFunctor_obj_H (n : ℤ) (v : Fin 1 → ℂ) :
    ((oneDimFunctor r).obj ⟨n⟩).obj.ρ H v = ((n : ℂ) * r) • v := by
  refine funext fun i => (highestWeightRep_H_apply _ v i).trans ?_
  rw [Subsingleton.elim i 0]
  simp

/-- `K` acts on the module of the integer `n` by `(-1) ^ n`. -/
theorem oneDimFunctor_obj_K (n : ℤ) (v : Fin 1 → ℂ) :
    ((oneDimFunctor r).obj ⟨n⟩).obj.ρ K v = ((-1 : ℂ) ^ n) • v := by
  refine funext fun i => (highestWeightRep_K_apply _ v i).trans ?_
  rw [Subsingleton.elim i 0, ← qPow_intCast_mul_cast_self (NeZero.ne r)]
  simp

/-- `E` acts by zero on the module of an integer. -/
theorem oneDimFunctor_obj_E (n : ℤ) (v : Fin 1 → ℂ) :
    ((oneDimFunctor r).obj ⟨n⟩).obj.ρ E v = 0 := by
  refine funext fun i => (highestWeightRep_E_apply _ v i).trans ?_
  rw [dif_neg (by omega)]
  rfl

/-- `F` acts by zero on the module of an integer. -/
theorem oneDimFunctor_obj_F (n : ℤ) (v : Fin 1 → ℂ) :
    ((oneDimFunctor r).obj ⟨n⟩).obj.ρ F v = 0 := by
  refine funext fun i => (highestWeightRep_F_apply _ v i).trans ?_
  rw [if_neg (by omega)]
  rfl

/-- The structure isomorphism of the monoidal functor at two integers is the multiplication of
numbers. -/
theorem oneDimFunctor_mu_apply (m n : ℤ) (a b : ℂ) :
    (Functor.LaxMonoidal.μ (oneDimFunctor r) ⟨m⟩ ⟨n⟩).hom.1
      ((fun _ : Fin 1 => a) ⊗ₜ[ℂ] fun _ : Fin 1 => b) = fun _ : Fin 1 => a * b :=
  (oneDimTensorIso_hom_apply m n _ _).trans (funext fun _ => mul_comm b a)

/-- The structure isomorphism `𝟙 ≅ ℂ^H_0` of the monoidal functor is the identity of numbers. -/
theorem oneDimFunctor_epsilon_apply (c : ℂ) :
    (Functor.LaxMonoidal.ε (oneDimFunctor r)).hom.1 c = fun _ : Fin 1 => c :=
  oneDimUnitIso_hom_apply c

/-- The module of `-n` is inverse to the module of `n`. -/
theorem nonempty_oneDimFunctor_tensor_neg (n : ℤ) :
    Nonempty ((oneDimFunctor r).obj ⟨n⟩ ⊗ (oneDimFunctor r).obj ⟨-n⟩ ≅ 𝟙_ (WeightModuleB r)) :=
  ⟨Functor.Monoidal.μIso (oneDimFunctor r) ⟨n⟩ ⟨-n⟩ ≪≫
    (oneDimFunctor r).mapIso (Discrete.eqToIso (add_neg_cancel n)) ≪≫
      (Functor.Monoidal.εIso (oneDimFunctor r)).symm⟩

/-- Different integers have modules that are not isomorphic. -/
theorem eq_of_oneDimFunctor_iso {m n : ℤ}
    (e : (oneDimFunctor r).obj ⟨m⟩ ≅ (oneDimFunctor r).obj ⟨n⟩) : m = n := by
  have h₀ : e.inv.hom.1 (e.hom.hom.1 fun _ : Fin 1 => (1 : ℂ)) = fun _ : Fin 1 => (1 : ℂ) :=
    congrArg (fun f : (oneDimFunctor r).obj ⟨m⟩ ⟶ (oneDimFunctor r).obj ⟨m⟩ =>
      f.hom.1 fun _ : Fin 1 => (1 : ℂ)) e.hom_inv_id
  have h₁ : ((m : ℂ) * r) • e.hom.hom.1 (fun _ : Fin 1 => (1 : ℂ)) =
      ((n : ℂ) * r) • e.hom.hom.1 (fun _ : Fin 1 => (1 : ℂ)) := by
    have h := e.hom.hom.2.apply H (fun _ : Fin 1 => (1 : ℂ))
    rw [oneDimFunctor_obj_H] at h
    exact (map_smul e.hom.hom.1 _ _).symm.trans (h.trans (oneDimFunctor_obj_H n _))
  have h₂ : e.hom.hom.1 (fun _ : Fin 1 => (1 : ℂ)) ≠ 0 := fun h => by
    rw [h, map_zero] at h₀
    exact zero_ne_one (congrFun h₀ 0)
  have h₃ := mul_right_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne r)) (smul_left_injective ℂ h₂ h₁)
  exact_mod_cast h₃

/-- Tensoring `V_α` with the module of `n` gives `V_(α + n r)`. -/
theorem nonempty_typicalModule_tensor (α : ℂ) (n : ℤ) :
    Nonempty (typicalModule r α ⊗ (oneDimFunctor r).obj ⟨n⟩ ≅ typicalModule r (α + n * r)) :=
  ⟨(isWeightModule r).isoMk (Hopf.FDRep.isoOfLinearEquiv
    (WeightModuleB.tensorOneDimEquiv (Fin r → ℂ))
    (WeightModuleB.isRepHom_tensorOneDimEquiv _ n _ (by ring) _))⟩

end UnrolledSl2

end Published3
