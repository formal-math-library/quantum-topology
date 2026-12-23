/-
Tests for the left and right integrals of an algebra with a counit.
-/
import Canon.RingTheory.HopfAlgebra.Integral.Basic
import Canon.Hopf.Integral
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Algebra.Pi

namespace AlgHom

namespace IntegralsSanity

open MonoidAlgebra

section General

variable {R : Type*} {A : Type*} [CommRing R] [Ring A] [Algebra R A] (ε : A →ₐ[R] R)

/-- The left integrals are closed under multiplication on the right by any element. -/
theorem mul_mem_leftIntegrals {I : A} (hI : I ∈ ε.leftIntegrals) (y : A) :
    I * y ∈ ε.leftIntegrals := fun x => by
  rw [← mul_assoc, hI x, smul_mul_assoc]

/-- The right integrals are closed under multiplication on the left by any element. -/
theorem mul_mem_rightIntegrals {I : A} (hI : I ∈ ε.rightIntegrals) (y : A) :
    y * I ∈ ε.rightIntegrals := fun x => by
  rw [mul_assoc, hI x, mul_smul_comm]

/-- A left integral `L` and a right integral `T` are proportional: `ε(T) L = ε(L) T`, both being
the product `T L`. -/
theorem counit_smul_eq_counit_smul {L T : A} (hL : L ∈ ε.leftIntegrals)
    (hT : T ∈ ε.rightIntegrals) : ε T • L = ε L • T := by
  rw [← hL T, hT L]

/-- A left integral on which the counit is `1` is an idempotent. -/
theorem mul_self_of_counit_eq_one {I : A} (hI : I ∈ ε.leftIntegrals) (h : ε I = 1) :
    I * I = I := by
  rw [hI I, h, one_smul]

/-- In a commutative algebra the left and the right integrals are the same elements. -/
theorem leftIntegrals_eq_rightIntegrals_of_comm {B : Type*} [CommRing B] [Algebra R B]
    (η : B →ₐ[R] R) : η.leftIntegrals = η.rightIntegrals := by
  ext I
  exact forall_congr' fun x => by rw [mul_comm]

/-- Over a field, the setting of the source, a left integral is an element `I` with
`x I = ε(x) I` for every `x`. -/
theorem mem_leftIntegrals_field_iff {k H : Type*} [Field k] [Ring H] [Algebra k H]
    (η : H →ₐ[k] k) (I : H) : I ∈ η.leftIntegrals ↔ ∀ x : H, x * I = η x • I :=
  Iff.rfl

/-- Over a field, the setting of the source, a right integral is an element `I` with
`I x = ε(x) I` for every `x`. -/
theorem mem_rightIntegrals_field_iff {k H : Type*} [Field k] [Ring H] [Algebra k H]
    (η : H →ₐ[k] k) (I : H) : I ∈ η.rightIntegrals ↔ ∀ x : H, I * x = η x • I :=
  Iff.rfl

end General

section GroupAlgebra

variable {k : Type*} {G : Type*} [CommRing k] [Group G]

/-- In a group algebra the left integrals are the elements all of whose coefficients are
equal. -/
theorem mem_leftIntegrals_groupAlgebra_iff (I : MonoidAlgebra k G) :
    I ∈ (Bialgebra.counitAlgHom k (MonoidAlgebra k G)).leftIntegrals ↔
      ∀ g : G, I.coeff g = I.coeff 1 := by
  rw [AlgHom.mem_leftIntegrals]
  constructor
  · intro h g
    have hg := congrArg (fun y : MonoidAlgebra k G => y.coeff g) (h (single g 1))
    simpa [coeff_single_mul_apply, counit_single] using hg.symm
  · intro h x
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, map_zero, zero_smul]
    | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
    | single g r =>
      ext m
      simp [coeff_single_mul_apply, counit_single, h (g⁻¹ * m), h m]

/-- In a group algebra the right integrals are the elements all of whose coefficients are
equal. -/
theorem mem_rightIntegrals_groupAlgebra_iff (I : MonoidAlgebra k G) :
    I ∈ (Bialgebra.counitAlgHom k (MonoidAlgebra k G)).rightIntegrals ↔
      ∀ g : G, I.coeff g = I.coeff 1 := by
  rw [AlgHom.mem_rightIntegrals]
  constructor
  · intro h g
    have hg := congrArg (fun y : MonoidAlgebra k G => y.coeff g) (h (single g 1))
    simpa [coeff_mul_single_apply, counit_single] using hg.symm
  · intro h x
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, map_zero, zero_smul]
    | add x y hx hy => rw [mul_add, hx, hy, map_add, add_smul]
    | single g r =>
      ext m
      simp [coeff_mul_single_apply, counit_single, h (m * g⁻¹), h m, mul_comm]

/-- The sum of all the elements of a finite group is a left integral of its group algebra. -/
theorem sum_single_mem_leftIntegrals [Fintype G] :
    (∑ g : G, single g (1 : k)) ∈
      (Bialgebra.counitAlgHom k (MonoidAlgebra k G)).leftIntegrals := by
  classical
  rw [mem_leftIntegrals_groupAlgebra_iff]
  intro g
  simp [coeff_sum]

/-- The sum of all the elements of a finite group is a right integral of its group algebra. -/
theorem sum_single_mem_rightIntegrals [Fintype G] :
    (∑ g : G, single g (1 : k)) ∈
      (Bialgebra.counitAlgHom k (MonoidAlgebra k G)).rightIntegrals := by
  classical
  rw [mem_rightIntegrals_groupAlgebra_iff]
  intro g
  simp [coeff_sum]

/-- The group algebra of an infinite group has no left integral but `0`. -/
theorem leftIntegrals_groupAlgebra_eq_bot [Infinite G] :
    (Bialgebra.counitAlgHom k (MonoidAlgebra k G)).leftIntegrals = ⊥ := by
  rw [eq_bot_iff]
  intro I hI
  rw [mem_leftIntegrals_groupAlgebra_iff] at hI
  obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset I.coeff.support
  rw [Submodule.mem_bot]
  ext m
  rw [hI m, ← hI g, Finsupp.notMem_support_iff.mp hg]
  rfl

/-- An element of the group of order two that is not a multiple of the sum `1 + g`: the unit of
the group algebra is no left integral. -/
theorem one_notMem_leftIntegrals_groupAlgebra_perm :
    (1 : MonoidAlgebra ℚ (Equiv.Perm (Fin 2))) ∉
      (Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 2)))).leftIntegrals := by
  rw [mem_leftIntegrals_groupAlgebra_iff]
  intro h
  have h1 := h (Equiv.swap 0 1)
  rw [MonoidAlgebra.one_def, coeff_single, Finsupp.single_apply, Finsupp.single_apply,
    if_neg (by decide), if_pos rfl] at h1
  exact zero_ne_one h1

end GroupAlgebra

section Bialgebra

variable {R : Type*} {A : Type*} [CommRing R] [Ring A] [Bialgebra R A]

/-- For the counit of a bialgebra the left integrals are the elements that satisfy
`Hopf.IsLeftIntegral`. -/
theorem mem_leftIntegrals_counitAlgHom_iff (I : A) :
    I ∈ (Bialgebra.counitAlgHom R A).leftIntegrals ↔ Hopf.IsLeftIntegral R I :=
  Iff.rfl

/-- For the counit of a bialgebra the right integrals are the elements that satisfy
`Hopf.IsRightIntegral`. -/
theorem mem_rightIntegrals_counitAlgHom_iff (I : A) :
    I ∈ (Bialgebra.counitAlgHom R A).rightIntegrals ↔ Hopf.IsRightIntegral R I :=
  Iff.rfl

end Bialgebra

section FunctionAlgebra

variable {k : Type*} {ι : Type*} [CommRing k] [DecidableEq ι]

/-- In the algebra of functions on a set, with evaluation at a point `e` for counit, the left
integrals are the functions that vanish away from `e`. -/
theorem mem_leftIntegrals_evalAlgHom_iff (e : ι) (I : ι → k) :
    I ∈ (Pi.evalAlgHom k (fun _ : ι => k) e).leftIntegrals ↔ ∀ g, g ≠ e → I g = 0 := by
  rw [AlgHom.mem_leftIntegrals]
  constructor
  · intro h g hg
    have := congrFun (h (Pi.single g 1)) g
    simpa [Pi.single_apply, hg.symm] using this
  · intro h x
    ext g
    by_cases hg : g = e
    · subst hg
      simp
    · simp [h g hg]

/-- The function `δ_e`, equal to `1` at `e` and to `0` elsewhere, is a left integral of the
algebra of functions with evaluation at `e` for counit. -/
theorem single_mem_leftIntegrals_evalAlgHom (e : ι) :
    (Pi.single e 1 : ι → k) ∈ (Pi.evalAlgHom k (fun _ : ι => k) e).leftIntegrals := by
  rw [mem_leftIntegrals_evalAlgHom_iff]
  intro g hg
  rw [Pi.single_apply, if_neg hg]

/-- The function `δ_e` is a right integral too, the algebra of functions being commutative. -/
theorem single_mem_rightIntegrals_evalAlgHom (e : ι) :
    (Pi.single e 1 : ι → k) ∈ (Pi.evalAlgHom k (fun _ : ι => k) e).rightIntegrals := by
  rw [← leftIntegrals_eq_rightIntegrals_of_comm]
  exact single_mem_leftIntegrals_evalAlgHom e

/-- The function `δ_g` at another point `g` is no left integral for evaluation at `e`. -/
theorem single_notMem_leftIntegrals_evalAlgHom [Nontrivial k] {e g : ι} (hg : g ≠ e) :
    (Pi.single g 1 : ι → k) ∉ (Pi.evalAlgHom k (fun _ : ι => k) e).leftIntegrals := by
  rw [mem_leftIntegrals_evalAlgHom_iff]
  intro h
  have := h g hg
  rw [Pi.single_eq_same] at this
  exact one_ne_zero this

/-- For a finite group `G`, the function `δ_1` at the unit element is a left and a right
integral of the algebra of functions on `G`, whose counit is the value at the unit element. -/
theorem single_one_mem_integrals_functionAlgebra (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] :
    (Pi.single 1 1 : G → k) ∈ (Pi.evalAlgHom k (fun _ : G => k) 1).leftIntegrals ∧
      (Pi.single 1 1 : G → k) ∈ (Pi.evalAlgHom k (fun _ : G => k) 1).rightIntegrals :=
  ⟨single_mem_leftIntegrals_evalAlgHom 1, single_mem_rightIntegrals_evalAlgHom 1⟩

end FunctionAlgebra

section Polynomial

open Polynomial

/-- The polynomial ring over a field, with evaluation at `0` for counit, has no left integral
but `0`: a left integral is killed by `X`. -/
theorem leftIntegrals_aeval_zero_eq_bot (k : Type*) [Field k] :
    (aeval (0 : k) : k[X] →ₐ[k] k).leftIntegrals = ⊥ := by
  rw [eq_bot_iff]
  intro I hI
  have h := hI X
  rw [aeval_X, zero_smul] at h
  rw [Submodule.mem_bot]
  exact (mul_eq_zero.mp h).resolve_left X_ne_zero

/-- The polynomial ring over a field, with evaluation at `0` for counit, has no right integral
but `0`. -/
theorem rightIntegrals_aeval_zero_eq_bot (k : Type*) [Field k] :
    (aeval (0 : k) : k[X] →ₐ[k] k).rightIntegrals = ⊥ := by
  rw [← leftIntegrals_eq_rightIntegrals_of_comm, leftIntegrals_aeval_zero_eq_bot]

end Polynomial

section SelfMaps

/-- The constant map with value `i`, an element of the monoid of all maps of a set of two elements
to itself, whose product is composition. -/
def constEnd (i : Fin 2) : Function.End (Fin 2) := fun _ => i

theorem constEnd_mul (i : Fin 2) (m : Function.End (Fin 2)) : constEnd i * m = constEnd i := rfl

/-- In the monoid algebra of the monoid of all maps of a set of two elements to itself, a
constant map is a right integral: composed with any map on the right it is itself. -/
theorem single_constEnd_mem_rightIntegrals :
    single (constEnd 0) (1 : ℚ) ∈
      (Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ (Function.End (Fin 2)))).rightIntegrals := by
  rw [AlgHom.mem_rightIntegrals]
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, map_zero, zero_smul]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, add_smul]
  | single m r =>
    rw [single_mul_single, one_mul, constEnd_mul]
    simp [counit_single]

/-- The same constant map is not a left integral: composed with the other constant map on the
left it becomes that one. -/
theorem single_constEnd_notMem_leftIntegrals :
    single (constEnd 0) (1 : ℚ) ∉
      (Bialgebra.counitAlgHom ℚ (MonoidAlgebra ℚ (Function.End (Fin 2)))).leftIntegrals := by
  rw [AlgHom.mem_leftIntegrals]
  intro h
  have h1 := h (single (constEnd 1) (1 : ℚ))
  rw [single_mul_single, one_mul, constEnd_mul] at h1
  simp at h1
  have h2 := congrFun ((single_left_inj one_ne_zero).mp h1) 0
  exact absurd h2 (by decide)

end SelfMaps

end IntegralsSanity

end AlgHom
