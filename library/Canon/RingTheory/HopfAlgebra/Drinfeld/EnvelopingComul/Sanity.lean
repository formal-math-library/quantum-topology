import Canon.RingTheory.HopfAlgebra.Drinfeld.EnvelopingComul
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Abel

/-!
# Tests for the comultiplication and counit of a universal enveloping algebra
-/

noncomputable section

universe u

open TensorProduct

namespace UniversalEnvelopingAlgebra

variable (R : Type u) [CommRing R] (L : Type u) [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The comultiplication of `U(L)` makes every element of `L` primitive. -/
theorem comulAlgHom_ι (x : L) : comulAlgHom R L (ι R x) = ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R x := by
  rw [comulAlgHom, lift_ι_apply]
  rfl

/-- The comultiplication of a product of two elements of `L`:
`Δ(xy) = xy ⊗ 1 + x ⊗ y + y ⊗ x + 1 ⊗ xy`. -/
theorem comulAlgHom_ι_mul_ι (x y : L) :
    comulAlgHom R L (ι R x * ι R y) = (ι R x * ι R y) ⊗ₜ[R] 1 + ι R x ⊗ₜ[R] ι R y +
      ι R y ⊗ₜ[R] ι R x + 1 ⊗ₜ[R] (ι R x * ι R y) := by
  rw [map_mul, comulAlgHom_ι, comulAlgHom_ι]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

/-- The comultiplication is the only algebra map `U(L) → U(L) ⊗ U(L)` for which the elements of
`L` are primitive. -/
theorem eq_comulAlgHom_iff (Δ' : UniversalEnvelopingAlgebra R L →ₐ[R]
    UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :
    Δ' = comulAlgHom R L ↔ ∀ x : L, Δ' (ι R x) = ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R x := by
  refine ⟨fun h x => h ▸ comulAlgHom_ι R L x, fun h => hom_ext R <| LieHom.ext fun x => ?_⟩
  simpa [-ι_apply, comulAlgHom_ι] using h x

/-- The comultiplication is cocommutative. -/
theorem comm_comp_comulAlgHom :
    (Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
      (UniversalEnvelopingAlgebra R L)).toAlgHom.comp (comulAlgHom R L) = comulAlgHom R L :=
  (eq_comulAlgHom_iff R L _).2 fun x => by simp [-ι_apply, comulAlgHom_ι, add_comm]

/-- The comultiplication is coassociative. -/
theorem comulAlgHom_coassoc :
    (Algebra.TensorProduct.assoc R R R (UniversalEnvelopingAlgebra R L)
        (UniversalEnvelopingAlgebra R L) (UniversalEnvelopingAlgebra R L)).toAlgHom.comp
        ((Algebra.TensorProduct.map (comulAlgHom R L) (AlgHom.id R _)).comp (comulAlgHom R L)) =
      (Algebra.TensorProduct.map (AlgHom.id R _) (comulAlgHom R L)).comp (comulAlgHom R L) :=
  hom_ext R <| LieHom.ext fun x => by
    simp [-ι_apply, comulAlgHom_ι, add_tmul, tmul_add, Algebra.TensorProduct.one_def, add_assoc]

/-- The counit of `U(L)` vanishes on `L`. -/
theorem counitAlgHom_ι (x : L) : counitAlgHom R L (ι R x) = 0 := by
  rw [counitAlgHom, lift_ι_apply]
  rfl

/-- The counit reads off the constant term: `ε(xy + r) = r`. -/
theorem counitAlgHom_ι_mul_ι_add (x y : L) (r : R) :
    counitAlgHom R L (ι R x * ι R y + algebraMap R (UniversalEnvelopingAlgebra R L) r) = r := by
  simp [-ι_apply, counitAlgHom_ι]

/-- The counit maps onto the ground ring: it is the identity on the scalars of `U(L)`. -/
theorem counitAlgHom_surjective : Function.Surjective (counitAlgHom R L) :=
  fun r => ⟨algebraMap R (UniversalEnvelopingAlgebra R L) r, by simp⟩

/-- The counit is the only algebra map `U(L) → R` that vanishes on `L`. -/
theorem eq_counitAlgHom_iff (ε' : UniversalEnvelopingAlgebra R L →ₐ[R] R) :
    ε' = counitAlgHom R L ↔ ∀ x : L, ε' (ι R x) = 0 := by
  refine ⟨fun h x => h ▸ counitAlgHom_ι R L x, fun h => hom_ext R <| LieHom.ext fun x => ?_⟩
  simpa [-ι_apply, counitAlgHom_ι] using h x

/-- The counit is a left counit of the comultiplication: `(ε ⊗ id) ∘ Δ = id`. -/
theorem counitAlgHom_rTensor_comulAlgHom :
    (Algebra.TensorProduct.lid R (UniversalEnvelopingAlgebra R L)).toAlgHom.comp
        ((Algebra.TensorProduct.map (counitAlgHom R L)
          (AlgHom.id R (UniversalEnvelopingAlgebra R L))).comp (comulAlgHom R L)) =
      AlgHom.id R (UniversalEnvelopingAlgebra R L) :=
  hom_ext R <| LieHom.ext fun x => by simp [-ι_apply, comulAlgHom_ι, counitAlgHom_ι]

/-- The counit is a right counit of the comultiplication: `(id ⊗ ε) ∘ Δ = id`. -/
theorem counitAlgHom_lTensor_comulAlgHom :
    (Algebra.TensorProduct.rid R R (UniversalEnvelopingAlgebra R L)).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id R (UniversalEnvelopingAlgebra R L))
          (counitAlgHom R L)).comp (comulAlgHom R L)) =
      AlgHom.id R (UniversalEnvelopingAlgebra R L) :=
  hom_ext R <| LieHom.ext fun x => by simp [-ι_apply, comulAlgHom_ι, counitAlgHom_ι]

/-- Evaluation at `a` on the universal enveloping algebra of the one-dimensional abelian Lie
algebra `R`, which is the polynomial ring in the generator `ι 1`: the algebra map with
`ι x ↦ a x`. -/
def evalAbelian (a : R) : UniversalEnvelopingAlgebra R R →ₐ[R] R :=
  lift R
    { toLinearMap := a • (LinearMap.id : R →ₗ[R] R)
      map_lie' := by intro x y; simp [-ι_apply, Ring.lie_def, mul_comm] }

theorem evalAbelian_ι (a x : R) : evalAbelian R a (ι R x) = a * x := by
  rw [evalAbelian, lift_ι_apply]
  rfl

/-- The comultiplication of `U(R)` is the addition of the additive group: evaluating the two
tensor factors at `a` and at `b` evaluates at `a + b`. -/
theorem evalAbelian_tensor_comulAlgHom (a b : R) :
    (Algebra.TensorProduct.lmul' R).comp
        ((Algebra.TensorProduct.map (evalAbelian R a) (evalAbelian R b)).comp
          (comulAlgHom R R)) = evalAbelian R (a + b) :=
  hom_ext R <| LieHom.ext fun x => by simp [-ι_apply, comulAlgHom_ι, evalAbelian_ι, add_mul]

/-- The counit of `U(R)` is the evaluation at `0`, the unit of the additive group. -/
theorem counitAlgHom_eq_evalAbelian_zero : counitAlgHom R R = evalAbelian R 0 :=
  ((eq_counitAlgHom_iff R R _).2 fun x => by simp [-ι_apply, evalAbelian_ι]).symm

/-- The evaluation at `1` is an algebra map `U(ℚ) → ℚ` that is not the counit. -/
theorem evalAbelian_one_ne_counitAlgHom : evalAbelian ℚ 1 ≠ counitAlgHom ℚ ℚ := fun h => by
  have := congr($h (ι ℚ (1 : ℚ)))
  simp [-ι_apply, evalAbelian_ι, counitAlgHom_ι] at this

/-- The map `a ↦ a ⊗ 1` is an algebra map `U(ℚ) → U(ℚ) ⊗ U(ℚ)` that is not the
comultiplication: it has no left counit. -/
theorem includeLeft_ne_comulAlgHom :
    (Algebra.TensorProduct.includeLeft :
      UniversalEnvelopingAlgebra ℚ ℚ →ₐ[ℚ] UniversalEnvelopingAlgebra ℚ ℚ ⊗[ℚ]
        UniversalEnvelopingAlgebra ℚ ℚ) ≠ comulAlgHom ℚ ℚ := fun h => by
  have h1 := congr((Algebra.TensorProduct.lmul' ℚ).comp
    ((Algebra.TensorProduct.map (evalAbelian ℚ 0) (evalAbelian ℚ 1)).comp $h) (ι ℚ (1 : ℚ)))
  rw [evalAbelian_tensor_comulAlgHom] at h1
  simp [-ι_apply, evalAbelian_ι] at h1

end UniversalEnvelopingAlgebra

end
