/-
The regular elements as input of the value of loose systems.
-/
import Canon.Lemmas.HandleCalculus.TripletBracket.Cotraces
import Canon.Trisection.Proofs.Loose.Value

/-!
# Regular elements of a semisimple triplet

The regular elements of a triplet of semisimple Hopf algebras over an algebraically closed field
of characteristic zero are an input of the value of loose systems, with factors not zero.

## Main results

* `HandleCalculus.isBracketInput_regularElement`.
* `HandleCalculus.colourFactor_regularElement_ne_zero`.
-/

noncomputable section

namespace HandleCalculus

universe u

variable {k A B C : Type u} [Field k] [CharZero k] [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]

/-- The counit of a regular element is the dimension, hence not zero. -/
theorem counit_regularElement_ne_zero (hS : Hopf.IsInvolutory k A) :
    Coalgebra.counit (R := k) (Hopf.regularElement k A) ≠ 0 := by
  rw [show Hopf.regularElement k A = Hopf.traceElement k A from
      Hopf.eq_of_forall_dual_apply_eq fun φ => by
        rw [Hopf.apply_regularElement, Hopf.apply_traceElement,
          Hopf.antipode_comp_antipode_of_involutive hS, LinearMap.comp_id],
    Hopf.counit_traceElement_of_involutive hS]
  exact finrank_ne_zero k A

/-- With regular elements no factor of a colour is zero. -/
theorem colourFactor_regularElement_ne_zero (hA : Hopf.IsInvolutory k A)
    (hB : Hopf.IsInvolutory k B) (hC : Hopf.IsInvolutory k C) (c : Fin 3) :
    colourFactor (k := k) (Hopf.regularElement k A) (Hopf.regularElement k B)
      (Hopf.regularElement k C) c ≠ 0 := by
  fin_cases c
  exacts [counit_regularElement_ne_zero hA, counit_regularElement_ne_zero hB,
    counit_regularElement_ne_zero hC]

variable [IsAlgClosed k] [IsSemisimpleRing A] [IsSemisimpleRing B] [IsSemisimpleRing C]

/-- The regular elements of a semisimple triplet are an input of the value. -/
theorem isBracketInput_regularElement {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
    {R : C →ₗ[k] A →ₗ[k] k} (h : Hopf.IsTriplet P Q R) :
    IsBracketInput P Q R (Hopf.regularElement k A) (Hopf.regularElement k B)
      (Hopf.regularElement k C) where
  isTriplet := h
  involutoryA := Hopf.isInvolutory_of_isSemisimpleRing k A
  involutoryB := Hopf.isInvolutory_of_isSemisimpleRing k B
  involutoryC := Hopf.isInvolutory_of_isSemisimpleRing k C
  cotraceA := isCotrace_regularElement (Hopf.isInvolutory_of_isSemisimpleRing k A)
  cotraceB := isCotrace_regularElement (Hopf.isInvolutory_of_isSemisimpleRing k B)
  cotraceC := isCotrace_regularElement (Hopf.isInvolutory_of_isSemisimpleRing k C)

end HandleCalculus

end
