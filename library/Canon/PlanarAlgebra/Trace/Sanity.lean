/-
Tests for the loop parameters and the normalised trace of a planar algebra.
-/
import Canon.PlanarAlgebra.Trace
import Canon.PlanarAlgebra.Basic.Sanity
import Canon.PlanarAlgebra.Operations.Sanity
import Canon.Lemmas.PlanarAlgebra.ClosureCyclic

/-!
# Tests for the loop parameters and the normalised trace

The loop parameters of a planar algebra are non-zero, agree for a spherical one, and are the
scalars by which a free closed loop may be removed from a tangle.  The normalised trace is
linear, takes the same value on the two products of two elements, takes the value one on the
unit and is compatible with the inclusions of a spherical planar algebra.  In the planar algebra of tensors the loop parameters are the number of
colours and the trace is the normalised matrix trace; a planar algebra with two different loop
parameters shows which loop and which closure the definitions use.
-/

namespace PlanarAlgebraB

namespace TraceSanity

open BasicSanity OperationsSanity

universe u v w

/-! ### Loop parameters -/

section Loop

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The two loop parameters of a planar algebra are not zero. -/
theorem loopParameter_ne_zero {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (s : Bool) :
    Φ.loopParameter s ≠ 0 :=
  IsPlanar.partitionFunction_loop_ne_zero hΦ s

/-- The two loop parameters of a spherical presentation agree. -/
theorem IsSpherical.loopParameter_eq {Φ : Presentation K L P incl} (h : Φ.IsSpherical) :
    Φ.loopParameter false = Φ.loopParameter true :=
  IsSpherical.loop_eq h

/-- In a planar algebra the closed loop with unshaded outer region presents its loop parameter
times the unit. -/
theorem toFun_loop {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) :
    Φ.toFun 0 (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) =
      Φ.loopParameter false • 1 := by
  rw [IsPlanar.toFun_zero hΦ, Algebra.algebraMap_eq_smul_one]
  rfl

/-- In a planar algebra the closed loop with shaded outer region, on the right of a straight
string, presents the other loop parameter times the unit. -/
theorem toFun_loop_shaded {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) :
    Φ.toFun 1 (MonoidAlgebra.of K _
        (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB L true 1 1)))) =
      Φ.loopParameter true • 1 := by
  have h := IsPlanar.toFun_one hΦ (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L true 1 1)))
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single] at h
  rw [MonoidAlgebra.of_apply, h, Algebra.algebraMap_eq_smul_one]
  rfl

/-- In a planar algebra a free closed loop on the right of `k` straight strings presents the
loop parameter of the shading of the region that holds it, times the unit. -/
theorem toFun_closeRight_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) :
    Φ.toFun k (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false (k + 1) (k + 1)))) =
      Φ.loopParameter (shade false k) • 1 := by
  cases h : shade false k with
  | false =>
    let A : AnnularTangle L 0 k :=
      AnnularTangle.ofWord [(k, Sum.inr ⟨0, none⟩)] ⟨⟨⟨Nat.le_refl k, h⟩, rfl⟩, rfl⟩
    have e := IsPlanar.toFun_act_network hΦ A
      (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1)))
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single] at e
    have e1 : A.act (TangleB.closeRight (1 : TangleB L false 1 1)) =
        TangleB.closeRight (1 : TangleB L false (k + 1) (k + 1)) := rfl
    have e2 : A.act 1 = 1 := rfl
    rw [e1, e2] at e
    rw [MonoidAlgebra.of_apply, e, MonoidAlgebra.of_apply, ← MonoidAlgebra.one_def, map_one]
    rfl
  | true =>
    obtain _ | j := k
    · exact absurd h (by decide)
    have hj : shade false j = false := by
      have h' : (!shade false j) = true := h
      simpa using h'
    let A : AnnularTangle L 1 (j + 1) :=
      AnnularTangle.ofWord [(j, Sum.inr ⟨1, none⟩)] ⟨⟨⟨Nat.le_refl (j + 1), hj⟩, rfl⟩, rfl⟩
    have e := IsPlanar.toFun_act_network_shaded hΦ A
      (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L true 1 1)))
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]
      at e
    have e1 : A.act (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB L true 1 1))) =
        TangleB.closeRight (1 : TangleB L false (j + 1 + 1) (j + 1 + 1)) := rfl
    have e2 : A.act 1 = 1 := rfl
    rw [e1, e2] at e
    rw [MonoidAlgebra.of_apply, e, MonoidAlgebra.of_apply, ← MonoidAlgebra.one_def, map_one]
    rfl

/-- In a planar algebra a free closed loop may be removed from the right of a tangle at the
price of a loop parameter: the one of the shading of the region on the right of the tangle. -/
theorem toFun_closeRight_addStrand {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ)
    (T : TangleB L false k k) :
    Φ.toFun k (MonoidAlgebra.of K _ T.addStrand.closeRight) =
      Φ.loopParameter (shade false k) • Φ.toFun k (MonoidAlgebra.of K _ T) := by
  have v : Valid (L := L) false k [Slice.cap k, Slice.cup k] k :=
    ⟨Nat.le_refl k, Nat.le_refl (k + 2), rfl⟩
  have e : T.addStrand.closeRight = T * TangleB.closeRight (1 : TangleB L false (k + 1) (k + 1)) :=
    closeRight_addStrand T v
  rw [e, map_mul, map_mul, toFun_closeRight_one hΦ k, mul_smul_comm, mul_one]

end Loop

/-! ### The normalised trace -/

section Trace

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The normalised trace of the image of a tangle is the partition function of its closure
around the right, divided by the power of the loop parameter. -/
theorem trace_toFun_of (Φ : Presentation K L P incl) (k : ℕ) (T : TangleB L false k k) :
    Φ.trace k (Φ.toFun k (MonoidAlgebra.of K _ T)) =
      (Φ.loopParameter false)⁻¹ ^ k *
        Φ.partitionFunction false (MonoidAlgebra.of K _ (TangleB.closure k T)) := by
  rw [Presentation.trace_toFun, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
  rfl

/-- The normalised trace of an element does not depend on the combination of tangles that
presents it. -/
theorem trace_eq_of_toFun_eq (Φ : Presentation K L P incl) (k : ℕ)
    (y : MonoidAlgebra K (TangleB L false k k)) (x : P k) (h : Φ.toFun k y = x) :
    Φ.trace k x = (Φ.loopParameter false)⁻¹ ^ k *
      Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closure k) y) :=
  h ▸ Presentation.trace_toFun Φ k y

/-- In a spherical presentation the normalised trace is also given by the closure around the
left: the left and the right trace agree. -/
theorem IsSpherical.trace_toFun_of {Φ : Presentation K L P incl} (hs : Φ.IsSpherical) (k : ℕ)
    (T : TangleB L false k k) :
    Φ.trace k (Φ.toFun k (MonoidAlgebra.of K _ T)) =
      (Φ.loopParameter false)⁻¹ ^ k *
        Φ.partitionFunction (shade false k) (MonoidAlgebra.of K _ (TangleB.closureLeft k T)) := by
  rw [TraceSanity.trace_toFun_of, IsSpherical.partitionFunction_closure_eq_closureLeft hs]

/-- The normalised trace of a planar algebra is additive. -/
theorem trace_add {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) (x y : P k) :
    Φ.trace k (x + y) = Φ.trace k x + Φ.trace k y := by
  obtain ⟨a, rfl⟩ := Φ.surjective k x
  obtain ⟨b, rfl⟩ := Φ.surjective k y
  rw [← map_add, Presentation.trace_toFun, Presentation.trace_toFun, Presentation.trace_toFun,
    MonoidAlgebra.mapDomain_add, IsPlanar.partitionFunction_add hΦ, mul_add]

/-- The normalised trace of a planar algebra commutes with multiplication by scalars. -/
theorem trace_smul {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) (c : K) (x : P k) :
    Φ.trace k (c • x) = c * Φ.trace k x := by
  obtain ⟨a, rfl⟩ := Φ.surjective k x
  rw [← map_smul, Presentation.trace_toFun, Presentation.trace_toFun,
    MonoidAlgebra.mapDomain_smul, IsPlanar.partitionFunction_smul hΦ, mul_left_comm]

/-- The normalised trace is a trace: it takes the same value on `x * y` and on `y * x`, in every
presentation, because closing all the strings of a product of two tangles does not depend on
the order of the factors. -/
theorem trace_mul_comm (Φ : Presentation K L P incl) (k : ℕ) (x y : P k) :
    Φ.trace k (x * y) = Φ.trace k (y * x) :=
  Presentation.trace_mul_comm Φ k x y

/-- In a planar algebra the partition function of the closure of a combination of tangles
depends only on the element that the combination presents. -/
theorem partitionFunction_closure_congr {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ)
    {y y' : MonoidAlgebra K (TangleB L false k k)} (h : Φ.toFun k y = Φ.toFun k y') :
    Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closure k) y) =
      Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closure k) y') := by
  have h1 := Presentation.trace_toFun Φ k y
  have h2 := Presentation.trace_toFun Φ k y'
  rw [h] at h1
  exact mul_left_cancel₀ (pow_ne_zero k (inv_ne_zero (loopParameter_ne_zero hΦ false)))
    (h1.symm.trans h2)

/-- Closing the new string of a combination of tangles with one more string on the right
multiplies its image by a loop parameter. -/
theorem toFun_mapDomain_closeRight_addStrand {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (k : ℕ) (y : MonoidAlgebra K (TangleB L false k k)) :
    Φ.toFun k (MonoidAlgebra.mapDomain (fun T => T.addStrand.closeRight) y) =
      Φ.loopParameter (shade false k) • Φ.toFun k y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [MonoidAlgebra.mapDomain_zero, map_zero, smul_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hf, hg, smul_add]
  | single T c =>
    have e : ∀ S : TangleB L false k k,
        MonoidAlgebra.single S c = c • MonoidAlgebra.of K (TangleB L false k k) S := by
      intro S
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [MonoidAlgebra.mapDomain_single, e, e, map_smul, map_smul,
      toFun_closeRight_addStrand hΦ k T, smul_comm]

/-- The normalised trace of a planar algebra on the image of the inclusion: the trace of the
element, times the loop parameter of the region on the right of `k` strings, divided by the
loop parameter that normalises. -/
theorem trace_incl {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) (x : P k) :
    Φ.trace (k + 1) (incl k x) =
      (Φ.loopParameter false)⁻¹ * Φ.loopParameter (shade false k) * Φ.trace k x := by
  obtain ⟨y, rfl⟩ := Φ.surjective k x
  have e1 : MonoidAlgebra.mapDomain (TangleB.closure (k + 1)) (MonoidAlgebra.mapDomain TangleB.addStrand y) =
      MonoidAlgebra.mapDomain (TangleB.closure k)
        (MonoidAlgebra.mapDomain (fun T => T.addStrand.closeRight) y) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp only [MonoidAlgebra.mapDomain_zero]
    | add f g hf hg => simp only [MonoidAlgebra.mapDomain_add, hf, hg]
    | single T c =>
      simp only [MonoidAlgebra.mapDomain_single]
      rfl
  have e2 : Φ.toFun k (MonoidAlgebra.mapDomain (fun T => T.addStrand.closeRight) y) =
      Φ.toFun k (Φ.loopParameter (shade false k) • y) := by
    rw [toFun_mapDomain_closeRight_addStrand hΦ, map_smul]
  rw [← toFun_mapDomain_addStrand, Presentation.trace_toFun, Presentation.trace_toFun, e1,
    partitionFunction_closure_congr hΦ k e2, MonoidAlgebra.mapDomain_smul,
    IsPlanar.partitionFunction_smul hΦ, pow_succ]
  ring

/-- The normalised trace of a spherical planar algebra is compatible with the inclusions. -/
theorem IsSpherical.trace_incl {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (hs : Φ.IsSpherical) (k : ℕ) (x : P k) : Φ.trace (k + 1) (incl k x) = Φ.trace k x := by
  have h0 := loopParameter_ne_zero hΦ false
  have e : Φ.loopParameter (shade false k) = Φ.loopParameter false := by
    cases shade false k
    · rfl
    · exact (IsSpherical.loopParameter_eq hs).symm
  rw [TraceSanity.trace_incl hΦ, e, inv_mul_cancel₀ h0, one_mul]

/-- The normalised trace of a planar algebra takes the value one on the unit of the closed
networks and on the unit of the level of one string. -/
theorem trace_zero_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) :
    Φ.trace 0 1 = 1 ∧ Φ.trace 1 1 = 1 := by
  have h0 : Φ.trace 0 1 = 1 := by
    have e : MonoidAlgebra.mapDomain (TangleB.closure 0)
        (1 : MonoidAlgebra K (TangleB L false 0 0)) = 1 := by
      rw [MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single]
      rfl
    rw [← map_one (Φ.toFun 0), Presentation.trace_toFun, e, IsPlanar.partitionFunction_one hΦ,
      pow_zero, one_mul]
  refine ⟨h0, ?_⟩
  rw [← map_one (incl 0), TraceSanity.trace_incl hΦ, h0, mul_one]
  exact inv_mul_cancel₀ (loopParameter_ne_zero hΦ false)

/-- The normalised trace of a spherical planar algebra takes the value one on every unit. -/
theorem IsSpherical.trace_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (hs : Φ.IsSpherical) (k : ℕ) : Φ.trace k 1 = 1 := by
  induction k with
  | zero => exact (trace_zero_one hΦ).1
  | succ k ih => rw [← map_one (incl k), IsSpherical.trace_incl hΦ hs, ih]

/-- Without sphericity the normalisation is off by the quotient of the two loop parameters on
the level of two strings. -/
theorem trace_two_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) :
    Φ.trace 2 1 = (Φ.loopParameter false)⁻¹ * Φ.loopParameter true := by
  rw [← map_one (incl 1), TraceSanity.trace_incl hΦ, (trace_zero_one hΦ).2, mul_one]
  rfl

/-- Outside planar algebras the loop parameter may vanish; then the normalised trace is zero
on every level with at least one string. -/
theorem trace_succ_eq_zero_of_loopParameter_eq_zero (Φ : Presentation K L P incl)
    (h : Φ.loopParameter false = 0) (k : ℕ) (x : P (k + 1)) : Φ.trace (k + 1) x = 0 := by
  unfold Presentation.trace
  rw [h, inv_zero, zero_pow (Nat.succ_ne_zero k), zero_mul]

end Trace

/-! ### The planar algebra of tensors -/

section Tensor

variable (K : Type*) [Field K] (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

/-- Both loop parameters of the planar algebra of tensors are the number of colours. -/
theorem tensor_loopParameter (s : Bool) : (tensor K I).loopParameter s = Fintype.card I :=
  tensor_partitionFunction_loop K I s

/-- The normalised trace of the planar algebra of tensors is the matrix trace divided by the
power of the number of colours. -/
theorem tensor_trace (k : ℕ) (x : Matrix (Fin k → I) (Fin k → I) K) :
    (tensor K I).trace k x = (Fintype.card I : K)⁻¹ ^ k * Matrix.trace x := by
  have e := trace_toFun_of (tensor K I) k (TangleB.box x)
  rw [tensor_toFun_box] at e
  rw [e, tensor_loopParameter, tensor_partitionFunction_closure, tensor_toFun_box]

/-- The normalised trace of the planar algebra of tensors is a trace. -/
theorem tensor_trace_mul_comm (k : ℕ) (x y : Matrix (Fin k → I) (Fin k → I) K) :
    (tensor K I).trace k (x * y) = (tensor K I).trace k (y * x) := by
  rw [tensor_trace, tensor_trace, Matrix.trace_mul_comm]

/-- The normalised trace of a diagonal matrix unit on `k` points is the inverse of the number
of colourings of `k` points. -/
theorem tensor_trace_single (k : ℕ) (α : Fin k → I) :
    (tensor K I).trace k (Matrix.single α α 1) = (Fintype.card I : K)⁻¹ ^ k := by
  rw [tensor_trace, Matrix.trace_single_eq_same, mul_one]

/-- In characteristic zero the normalised trace of the planar algebra of tensors takes the value
one on the identity matrices. -/
theorem tensor_trace_one [CharZero K] (k : ℕ) : (tensor K I).trace k 1 = 1 :=
  IsSpherical.trace_one (tensor_isPlanar K I) (tensor_isSpherical K I) k

/-- With two colours over the rational numbers, the normalised trace of a diagonal matrix unit
on two points is one quarter. -/
theorem tensor_trace_single_bool (α : Fin 2 → Bool) :
    (tensor ℚ Bool).trace 2 (Matrix.single α α 1) = 1 / 4 := by
  rw [tensor_trace_single, Fintype.card_bool]
  norm_num

end Tensor

/-! ### A planar algebra with two different loop parameters -/

section Charged

variable {K : Type*} [Field K] (L : ℕ → Type u) (c : Kˣ)

/-- The loop parameters of the planar algebra of charges: the unit for the loop with unshaded
outer region and its inverse for the loop with shaded outer region. -/
theorem charged_loopParameter :
    (charged L c).loopParameter false = c ∧ (charged L c).loopParameter true = (c : K)⁻¹ := by
  refine ⟨(charged_partitionFunction_loop L c).1, ?_⟩
  rw [← Units.val_inv_eq_inv_val]
  exact (charged_partitionFunction_loop L c).2

/-- In the planar algebra of charges the normalised trace of the unit on the level of two
strings is the inverse square of the unit: it is one only in the spherical case. -/
theorem charged_trace_two_one : (charged L c).trace 2 1 = (c : K)⁻¹ ^ 2 := by
  rw [trace_two_one (charged_isPlanar L c), (charged_loopParameter L c).1,
    (charged_loopParameter L c).2, sq]

/-- Over the rational numbers with the unit two, the loop parameters are two and one half, and
the normalised trace of the unit on the level of two strings is one quarter. -/
theorem charged_two :
    (charged L (Units.mk0 (2 : ℚ) two_ne_zero)).loopParameter false = 2 ∧
      (charged L (Units.mk0 (2 : ℚ) two_ne_zero)).loopParameter true = 1 / 2 ∧
      (charged L (Units.mk0 (2 : ℚ) two_ne_zero)).trace 2 1 = 1 / 4 := by
  refine ⟨(charged_loopParameter L _).1, ?_, ?_⟩
  · rw [(charged_loopParameter L _).2, Units.val_mk0]
    norm_num
  · rw [charged_trace_two_one, Units.val_mk0]
    norm_num

end Charged

end TraceSanity

end PlanarAlgebraB
