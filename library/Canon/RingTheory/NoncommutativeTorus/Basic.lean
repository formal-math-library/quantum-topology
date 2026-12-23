import Canon.RingTheory.Center.Extension
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.StarSubalgebra


universe u

open scoped lp

namespace QuantumTorus

variable {k : Type u} [CommRing k]

def commScalar (t : kˣ) : kˣ := t ^ 2

variable (k) in
def rel (t : kˣ) (a b : MonoidAlgebra k (FreeGroup (Fin 2))) : Prop :=
  a = MonoidAlgebra.single (FreeGroup.of 0 * FreeGroup.of 1) 1 ∧
    b = MonoidAlgebra.single (FreeGroup.of 1 * FreeGroup.of 0) (commScalar t : k)

end QuantumTorus

def QuantumTorus (k : Type u) [CommRing k] (t : kˣ) : Type u := RingQuot (QuantumTorus.rel k t)

namespace QuantumTorus

variable {k : Type u} [CommRing k] (t : kˣ)

noncomputable instance instRing : Ring (QuantumTorus k t) :=
  inferInstanceAs (Ring (RingQuot (rel k t)))

noncomputable instance instAlgebra : Algebra k (QuantumTorus k t) :=
  inferInstanceAs (Algebra k (RingQuot (rel k t)))

noncomputable def unitOf : FreeGroup (Fin 2) →* (QuantumTorus k t)ˣ :=
  MonoidHom.toHomUnits ((MonoidHomClass.toMonoidHom
    (F := MonoidAlgebra k (FreeGroup (Fin 2)) →ₐ[k] QuantumTorus k t)
      (RingQuot.mkAlgHom k (rel k t))).comp (MonoidAlgebra.of k _))

noncomputable def l : (QuantumTorus k t)ˣ := unitOf t (FreeGroup.of 0)

noncomputable def m : (QuantumTorus k t)ˣ := unitOf t (FreeGroup.of 1)

noncomputable def lift {A : Type*} [Ring A] [Algebra k A] (u v : Aˣ)
    (h : (u * v : A) = (commScalar t : k) • (v * u : A)) : QuantumTorus k t →ₐ[k] A :=
  RingQuot.liftAlgHom k (s := rel k t) (B := A)
    ⟨MonoidAlgebra.lift k A _ ((Units.coeHom A).comp (FreeGroup.lift ![u, v])),
      by
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Fin.isValue, MonoidAlgebra.lift_single, MonoidHom.coe_comp,
          Function.comp_apply, map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Units.coeHom_apply, h, one_smul]⟩

noncomputable def rieffelGen (p q : ℤ) : QuantumTorus k t :=
  ((t ^ (-(p * q)) : kˣ) : k) • ((l t ^ p * m t ^ q : (QuantumTorus k t)ˣ) : QuantumTorus k t)

noncomputable def theta : QuantumTorus k t →ₐ[k] QuantumTorus k t :=
  lift t (l t)⁻¹ (m t)⁻¹ (by
    have h : (l t * m t : QuantumTorus k t) =
        (commScalar t : k) • (m t * l t : QuantumTorus k t) := by
      simp only [l, m, unitOf, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply,
        MonoidAlgebra.of_apply, ← map_mul, MonoidAlgebra.single_mul_single, mul_one]
      have hs := map_smul (RingQuot.mkAlgHom k (rel k t)) (commScalar t : k)
        (MonoidAlgebra.single (FreeGroup.of 1 * FreeGroup.of 0) (1 : k))
      rw [MonoidAlgebra.smul_single', mul_one] at hs
      exact (RingQuot.mkAlgHom_rel k (s := rel k t) ⟨rfl, rfl⟩).trans hs
    calc ((l t)⁻¹ * (m t)⁻¹ : QuantumTorus k t)
        = (l t)⁻¹ * (m t)⁻¹ * ((l t * m t) * ((m t)⁻¹ * (l t)⁻¹)) := by
          simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
      _ = (commScalar t : k) • ((m t)⁻¹ * (l t)⁻¹ : QuantumTorus k t) := by
        rw [h]
        simp only [Algebra.smul_mul_assoc, mul_assoc, Algebra.mul_smul_comm,
          Units.inv_mul_cancel_left])

noncomputable def invariantSubalgebra : Subalgebra k (QuantumTorus k t) :=
  AlgHom.equalizer (theta t) (AlgHom.id k _)

noncomputable def quantumPlane : Subalgebra k (QuantumTorus k t) :=
  Algebra.adjoin k {(l t : QuantumTorus k t), (m t : QuantumTorus k t)}

open Classical in
noncomputable def rightDiv (u w : quantumPlane t) : quantumPlane t :=
  if h : w ≠ 0 ∧ MulOpposite.op w ∣ MulOpposite.op u then (Classical.choose h.2).unop else 0

end QuantumTorus

namespace RotationAlgebra

noncomputable def phaseShift (a : ℤ × ℤ) (w : ℤ × ℤ → Circle) :
    ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ) :=
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => (w x : ℂ) * f (x - a), (memℓp_gen_iff hp).2 (by
        simpa only [Complex.norm_mul, Circle.norm_coe, one_mul, ENNReal.toReal_ofNat,
          Real.rpow_ofNat, Function.comp_def, Equiv.subRight_apply] using
          ((Equiv.subRight a).summable_iff (f := fun y => ‖f y‖ ^ (2 : ENNReal).toReal)).2
            ((memℓp_gen_iff hp).1 (lp.memℓp f)))⟩
      map_add' := fun f g => lp.ext <| funext fun x => by
        simp only [AddSubgroup.coe_add, PreLp.add_apply, mul_add]; rfl
      map_smul' := fun c f => lp.ext <| funext fun x => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, RingHom.id_apply] }
    1 fun f => le_of_eq <| by
      rw [one_mul, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
      congr 1
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Complex.norm_mul, Circle.norm_coe, one_mul,
        ENNReal.toReal_ofNat, Real.rpow_ofNat, Equiv.subRight_apply] using
        (Equiv.subRight a).tsum_eq (fun y => ‖f y‖ ^ (2 : ENNReal).toReal)

noncomputable def regularUnitary (θ : ℝ) (p q : ℤ) : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ) :=
  phaseShift (p, q) fun x => Circle.exp (Real.pi * θ) ^ (p * x.2 - q * x.1)

end RotationAlgebra

noncomputable def regularRotationAlgebra (θ : ℝ) :
    StarSubalgebra ℂ (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) :=
  (StarAlgebra.adjoin ℂ
    (Set.range fun pq : ℤ × ℤ => RotationAlgebra.regularUnitary θ pq.1 pq.2)).topologicalClosure
