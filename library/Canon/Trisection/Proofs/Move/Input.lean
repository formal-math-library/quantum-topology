/-
Normalised integrals as input of the value of curves.
-/
import Canon.Lemmas.HandleCalculus.TripletBracket.Cotraces
import Canon.Trisection.Proofs.Loose.Value

/-!
# Normalised integrals

In a semisimple Hopf algebra over an algebraically closed field of characteristic zero the
integral of counit one is a multiple of the regular element, so it has the properties of a
cotrace.  With the three integrals of a semisimple triplet the value of loose systems is defined
and every colour has the factor one.

## Main results

* `HandleCalculus.IsCotrace.smul`, `HandleCalculus.isCotrace_integral`.
* `HandleCalculus.isBracketInput_integral`, `HandleCalculus.colourFactor_integral`.
-/

open Coalgebra HopfAlgebra WithConv

noncomputable section

namespace HandleCalculus

universe u

section Smul

variable {k : Type*} [Field k] {A : Type*} [Ring A] [HopfAlgebra k A]

/-- A multiple of an element with the properties of a cotrace has them. -/
theorem IsCotrace.smul {Λ : A} (h : IsCotrace k Λ) (c : k) : IsCotrace k (c • Λ) where
  left x := by rw [mul_smul_comm, h.left x, smul_comm]
  right x := by rw [smul_mul_assoc, h.right x, smul_comm]
  comm φ ψ := by rw [map_smul, map_smul, h.comm]
  antipode_eq := by rw [map_smul, h.antipode_eq]

end Smul

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {A : Type u} [Ring A]
  [HopfAlgebra k A] [FiniteDimensional k A] [IsSemisimpleRing A]

/-- The integral of counit one has the properties of a cotrace. -/
theorem isCotrace_integral {Λ : A} (hr : Hopf.IsRightIntegral k Λ)
    (hε : counit (R := k) Λ = 1) : IsCotrace k Λ := by
  have hS := Hopf.isInvolutory_of_isSemisimpleRing k A
  have h := regularElement_eq_of_isRightIntegral hS (e := (Module.finrank k A : k) • Λ)
    (fun x => by rw [smul_mul_assoc, hr x, smul_comm]) (by rw [map_smul, hε, smul_eq_mul, mul_one])
  rw [← inv_smul_smul₀ (finrank_ne_zero k A) Λ, ← h]
  exact (isCotrace_regularElement hS).smul _

variable {B C : Type u} [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [IsSemisimpleRing B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C] [IsSemisimpleRing C]
  {ΛA : A} {ΛB : B} {ΛC : C}

/-- The integrals of counit one of a semisimple triplet are an input of the value. -/
theorem isBracketInput_integral {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
    {R : C →ₗ[k] A →ₗ[k] k} (h : Hopf.IsTriplet P Q R) (hA : Hopf.IsRightIntegral k ΛA)
    (hA' : counit (R := k) ΛA = 1) (hB : Hopf.IsRightIntegral k ΛB)
    (hB' : counit (R := k) ΛB = 1) (hC : Hopf.IsRightIntegral k ΛC)
    (hC' : counit (R := k) ΛC = 1) : IsBracketInput P Q R ΛA ΛB ΛC where
  isTriplet := h
  involutoryA := Hopf.isInvolutory_of_isSemisimpleRing k A
  involutoryB := Hopf.isInvolutory_of_isSemisimpleRing k B
  involutoryC := Hopf.isInvolutory_of_isSemisimpleRing k C
  cotraceA := isCotrace_integral hA hA'
  cotraceB := isCotrace_integral hB hB'
  cotraceC := isCotrace_integral hC hC'

omit [CharZero k] [IsAlgClosed k] [IsSemisimpleRing A] [FiniteDimensional k A]
  [IsSemisimpleRing B] [FiniteDimensional k B] [IsSemisimpleRing C] [FiniteDimensional k C] in
/-- With integrals of counit one every colour has the factor one. -/
theorem colourFactor_integral (hA' : counit (R := k) ΛA = 1) (hB' : counit (R := k) ΛB = 1)
    (hC' : counit (R := k) ΛC = 1) (c : Fin 3) : colourFactor (k := k) ΛA ΛB ΛC c = 1 := by
  fin_cases c
  exacts [hA', hB', hC']

end HandleCalculus

end
