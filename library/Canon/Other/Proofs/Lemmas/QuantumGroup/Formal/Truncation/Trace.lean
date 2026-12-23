import Canon.Other.Proofs.Lemmas.HopfAlgebra.AdInvariant
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Representation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Invariant

/-!
# Quantum traces on the truncated quantum group

The quantum trace `x ↦ tr (ρ (K_{-2ρ} x))` of a representation of `U_ℏ` by series of matrices is
ad-invariant on every truncation, and an element that acts by a scalar multiplies it by the scalar.

## Main definitions

* `Canon.FormalQuantumGroup.MatrixRep.balancedTrace`: the quantum trace on `U_ℏ`.

## Main statements

* `Canon.FormalQuantumGroup.MatrixRep.isAdInvariant_truncFunctional_balancedTrace`.
* `Canon.FormalQuantumGroup.MatrixRep.truncFunctional_balancedTrace_mul`: the scalar.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] {k : Type*} [CommRing k] [Algebra ℚ k] {D : CartanDatum I}
  {d : I → kˣ} {w : List I} {N n : ℕ}

namespace MatrixRep

variable (φ : MatrixRep D.a d n)

/-- The trace of a representation on `U_ℏ`. -/
def plainTrace : FormalQuantumGroup D.a d →ₗ[PowerSeries k] PowerSeries k where
  toFun x := ∑ a, matrixEntry a a (φ.toHom x)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ PowerSeries.ext fun m ↦ by simp
  map_smul' r x := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ PowerSeries.ext fun m ↦ ?_
    rw [Algebra.smul_def, map_mul]
    change coeff m (matrixEntry a a (HAdic.extend φ.action (scalarSeries r) * _)) = _
    rw [HAdic.extend_scalarSeries, coeff_matrixEntry, coeff_scalarSeries_mul, smul_eq_mul,
      PowerSeries.coeff_mul, Matrix.sum_apply]
    simp

omit [Fintype I] in
theorem plainTrace_apply (x : FormalQuantumGroup D.a d) :
    φ.plainTrace x = ∑ a, matrixEntry a a (φ.toHom x) := rfl

variable (w) in
/-- The quantum trace of a representation on `U_ℏ`, with pivot the balanced element. -/
def balancedTrace : FormalQuantumGroup D.a d →ₗ[PowerSeries k] PowerSeries k :=
  φ.plainTrace ∘ₗ LinearMap.mulLeft (PowerSeries k) (FormalQuantumGroup.mk D.a d
    (balancedSeries D d w 1))

theorem balancedTrace_apply (x : FormalQuantumGroup D.a d) :
    φ.balancedTrace w x = ∑ a, matrixEntry a a (φ.toHom (FormalQuantumGroup.mk D.a d
      (balancedSeries D d w 1) * x)) :=
  rfl

omit [Algebra ℚ k] in
/-- The sum of the diagonal entries of a product does not depend on the order. -/
theorem sum_matrixEntry_mul_comm (u v : PowerSeries (Matrix (Fin n) (Fin n) k)) :
    ∑ a, matrixEntry a a (u * v) = ∑ a, matrixEntry a a (v * u) := by
  simp only [matrixEntry_mul]
  rw [Finset.sum_comm]
  simp [mul_comm]

variable [DecidableEq I] [IsSymmetrisedCartan D.a d]

/-- The quantum trace is ad-invariant on every truncation. -/
theorem isAdInvariant_truncFunctional_balancedTrace (h : IsStandardData D d w) :
    IsAdInvariant (truncFunctional (N := N) (φ.balancedTrace w)) := by
  refine isAdInvariant_of_mul_comm fun x y ↦ ?_
  rw [antipode_antipode_truncation h]
  -- the plain trace is cyclic, and the balanced one is its twist
  set τ := truncFunctional (N := N) φ.plainTrace
  have hcyc : ∀ p q : Truncation D.a d N, τ (p * q) = τ (q * p) := fun p q ↦ by
    obtain ⟨p, rfl⟩ := truncMk_surjective p
    obtain ⟨q, rfl⟩ := truncMk_surjective q
    simp only [τ, ← map_mul, truncFunctional_truncMk]
    congr 1
    simp only [plainTrace_apply, map_mul]
    exact sum_matrixEntry_mul_comm _ _
  have htwist : ∀ p : Truncation D.a d N, truncFunctional (φ.balancedTrace w) p =
      τ (truncBalanced D d w N 1 * p) := fun p ↦ by
    obtain ⟨p, rfl⟩ := truncMk_surjective p
    simp only [τ, truncBalanced, ← map_mul, truncFunctional_truncMk]
    simp [balancedTrace]
  rw [htwist, htwist]
  set g := truncBalanced D d w N 1
  set g' := truncBalanced D d w N (-1)
  rw [← mul_assoc, hcyc (g * x) y, show g * (y * (g * x * g')) = (g * (y * (g * x))) * g' by
    simp only [mul_assoc], hcyc _ g', ← mul_assoc g', show g' * g =
      1 from truncBalanced_neg_mul N 1,
    one_mul]

omit [DecidableEq I] [IsSymmetrisedCartan D.a d] in
/-- An element acting by a scalar multiplies the quantum trace by the scalar. -/
theorem truncFunctional_balancedTrace_mul {z : PowerSeries (Free I k)} {θ : PowerSeries k}
    (hz : ∀ a b, (X : PowerSeries k) ^ N ∣
      matrixEntry a b (φ.toHom (FormalQuantumGroup.mk D.a d z)) - if a = b then θ else 0)
    (hcomm : ∀ x : Truncation D.a d N, Commute (truncMk D.a d N z) x)
    (x : Truncation D.a d N) :
    truncFunctional (φ.balancedTrace w) (truncMk D.a d N z * x) =
      Ideal.Quotient.mk _ θ * truncFunctional (φ.balancedTrace w) x := by
  obtain ⟨u, rfl⟩ := truncMk_surjective x
  have hcm := hcomm (truncMk D.a d N u)
  rw [hcm.eq, ← map_mul, truncFunctional_truncMk, truncFunctional_truncMk, ← map_mul,
    Ideal.Quotient.eq, Ideal.mem_span_singleton, balancedTrace_apply, balancedTrace_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun a _ ↦ ?_
  rw [map_mul (FormalQuantumGroup.mk D.a d) u z, ← mul_assoc, map_mul φ.toHom _
    (FormalQuantumGroup.mk D.a d z), matrixEntry_mul]
  set U := φ.toHom (FormalQuantumGroup.mk D.a d (balancedSeries D d w 1) * FormalQuantumGroup.mk
    D.a d u)
  have e : ∑ b, matrixEntry a b U * matrixEntry b a (φ.toHom (FormalQuantumGroup.mk D.a d z)) -
      θ * matrixEntry a a U = ∑ b, matrixEntry a b U *
        (matrixEntry b a (φ.toHom (FormalQuantumGroup.mk D.a d z)) - if b = a then θ else 0) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, mul_comm θ]
  rw [e]
  exact Finset.dvd_sum fun b _ ↦ (hz b a).mul_left _

end MatrixRep

end Canon.FormalQuantumGroup

end
