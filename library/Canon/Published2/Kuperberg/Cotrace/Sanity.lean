/-
Tests for the cotrace of a Hopf algebra.
-/
import Canon.Lemmas.Links2.Kuperberg.Cotrace
import Canon.Published2.Kuperberg.Cotrace
import Canon.Published3.Hopf.Cotrace
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for `Published2.Kuperberg.cotrace`

* Link: the cotrace is the element that the trisection bracket feeds to the curves.
* Value: for the algebra of a finite group it is the sum of the elements of the group.
* Properties: for an involutory Hopf algebra of dimension not zero in the field it is a two-sided
  integral fixed by the antipode, and the integrals are its multiples; in a convolution product at
  the cotrace the factors may be turned cyclically.
-/

namespace Published2.Kuperberg.CotraceSanity

open Coalgebra HopfAlgebra WithConv

section

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Link. The cotrace is the element at which each linear form `f` takes the value of the trace of
the map `a ↦ ∑ f a₁ • a₂`. -/
theorem cotrace_eq : cotrace k H = _root_.Hopf.regularElement k H :=
  cotrace_eq_regularElement

/-- Link. The cotrace is the one that the trisection bracket takes from each Hopf algebra. -/
theorem eq_cotrace : cotrace k H = Published3.cotrace k H :=
  cotrace_eq_regularElement

/-- Property. The cotrace of an involutory Hopf algebra of dimension not zero in the field is a
two-sided integral with the dimension as counit, and the antipode fixes it. -/
theorem isLeftIntegral_and (hS : _root_.Hopf.IsInvolutory k H) (hd : (Module.finrank k H : k) ≠ 0) :
    _root_.Hopf.IsLeftIntegral k (cotrace k H) ∧ _root_.Hopf.IsRightIntegral k (cotrace k H) ∧
      counit (R := k) (cotrace k H) = (Module.finrank k H : k) ∧
        antipode k (cotrace k H) = cotrace k H :=
  ⟨isLeftIntegral_cotrace hS, isRightIntegral_cotrace hS hd, counit_cotrace hS, antipode_cotrace hS hd⟩

/-- Property. The integrals of an involutory Hopf algebra of dimension not zero in the field are the
multiples of the cotrace. -/
theorem isLeftIntegral_iff (hS : _root_.Hopf.IsInvolutory k H) (hd : (Module.finrank k H : k) ≠ 0)
    (C : H) : _root_.Hopf.IsLeftIntegral k C ↔ ∃ c : k, C = c • cotrace k H :=
  isLeftIntegral_iff_exists_eq_smul_cotrace hS hd C

/-- Property. In a convolution product at the cotrace the factors may be turned cyclically. -/
theorem prod_isRotated {l l' : List (WithConv (H →ₗ[k] k))} (hl : l ~r l') :
    l.prod (cotrace k H) = l'.prod (cotrace k H) := by
  obtain ⟨n, rfl⟩ := hl
  induction n with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    rw [ih, ← List.rotate_rotate]
    cases l.rotate n with
    | nil => rfl
    | cons a t =>
      rw [List.rotate_cons_succ, List.rotate_zero, List.prod_append, List.prod_cons,
        List.prod_singleton, convMul_comm_cotrace]

end

/-- Value. The cotrace of the algebra of a finite group is the sum of the elements of the group. -/
theorem cotrace_monoidAlgebra {k G : Type*} [Field k] [Group G] [Fintype G] :
    cotrace k (MonoidAlgebra k G) = ∑ g : G, MonoidAlgebra.single g 1 := by
  classical
  refine _root_.Hopf.eq_of_forall_dual_apply_eq (k := k) fun f => ?_
  rw [cotrace_eq, _root_.Hopf.apply_regularElement,
    LinearMap.trace_eq_matrix_trace k (MonoidAlgebra.basis G k), map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply, _root_.Hopf.evalLeft_apply]
  simp [MonoidAlgebra.basis]

end Published2.Kuperberg.CotraceSanity
