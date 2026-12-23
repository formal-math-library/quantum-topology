/-
Tests for the traces of a planar algebra.
-/
import Canon.PlanarAlgebra.Traces
import Canon.PlanarAlgebra.RightTrace
import Canon.PlanarAlgebra.Trace.Sanity
import Canon.Lemmas.PlanarAlgebra.LeftClosure
import Canon.Lemmas.PlanarAlgebra.ChargePresentation
import Canon.Lemmas.PlanarAlgebra.RightTrace
import Canon.Lemmas.PlanarAlgebra.TraceBasics

/-!
# Tests for the traces of a planar algebra

The tests check `PlanarAlgebraB.Presentation.traces` against the four traces of the source.

* The choices in the definition are harmless: the left and the right trace of the image of a
  combination of tangles are the partition functions of its closures around the left and around
  the right, whatever combination presents the element.
* Values: at level zero there is no string to close and all four traces are the partition
  function; the left trace of the unit of level one is the loop parameter of the closed string
  with shaded outer region, and its right trace the loop parameter of the closed string with
  unshaded outer region.
* On a spherical planar algebra the left trace is the right trace on every element, so that
  `Tr` is their common value; the normalised trace is compatible with the inclusions and takes
  the value one on the units, as the source states.
* Example: in the planar algebra of tensors the left trace, the right trace and `Tr` of a matrix
  are its matrix trace, and the normalised trace divides it by the number of colourings.
* The two traces differ in general: in the presentation by the charges of tangles, for the
  unit `c`, the left trace of the scalar `x` of level one is `x / c`, and its right trace is
  `c * x`.
* The normalised trace is `Presentation.trace`, which is computed from closures of tangles.
-/

namespace PlanarAlgebraB

namespace TracesSanity

open BasicSanity TraceSanity

universe u v w

variable {L : ℕ → Type u} {K : Type w} {P : ℕ → Type v}

section Field

variable [Field K] [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-! ### The choice of a presenting combination is harmless -/

/-- The left trace of the image of a combination of tangles is the partition function of the
closure around the left of that combination. -/
theorem left_toFun (Φ : Presentation K L P incl) (k : ℕ)
    (y : MonoidAlgebra K (TangleB L false k k)) :
    (Φ.traces k (Φ.toFun k y)).1 =
      Φ.partitionFunction (shade false k) (MonoidAlgebra.mapDomain (TangleB.closureLeft k) y) :=
  Φ.partitionFunction_closureLeft_congr k (Function.surjInv_eq (Φ.surjective k) _)

/-- The right trace of the image of a combination of tangles is the partition function of the
closure around the right of that combination. -/
theorem right_toFun (Φ : Presentation K L P incl) (k : ℕ)
    (y : MonoidAlgebra K (TangleB L false k k)) :
    (Φ.traces k (Φ.toFun k y)).2.1 =
      Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closure k) y) :=
  Φ.rightTrace_toFun_eq_closure k y

/-- The left trace of the image of a tangle is the partition function of its closure around the
left. -/
theorem left_toFun_of (Φ : Presentation K L P incl) (k : ℕ) (T : TangleB L false k k) :
    (Φ.traces k (Φ.toFun k (MonoidAlgebra.of K _ T))).1 =
      Φ.partitionFunction (shade false k) (MonoidAlgebra.of K _ (TangleB.closureLeft k T)) := by
  rw [left_toFun, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
  rfl

/-- The right trace of the image of a tangle is the partition function of its closure around
the right. -/
theorem right_toFun_of (Φ : Presentation K L P incl) (k : ℕ) (T : TangleB L false k k) :
    (Φ.traces k (Φ.toFun k (MonoidAlgebra.of K _ T))).2.1 =
      Φ.partitionFunction false (MonoidAlgebra.of K _ (TangleB.closure k T)) := by
  rw [right_toFun, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
  rfl

/-! ### The trace and the normalised trace -/

/-- The normalised trace is the trace `Tr` divided by the power of the loop parameter. -/
theorem tr_eq (Φ : Presentation K L P incl) (k : ℕ) (x : P k) :
    (Φ.traces k x).2.2.2 = (Φ.loopParameter false)⁻¹ ^ k * (Φ.traces k x).2.2.1 :=
  rfl

/-- The normalised trace of the traces is the closure-based `Presentation.trace`. -/
theorem tr_eq_trace (Φ : Presentation K L P incl) (k : ℕ) (x : P k) :
    (Φ.traces k x).2.2.2 = Φ.trace k x :=
  Φ.normalizedTrace_eq_trace k x

/-- The right trace is a trace: it takes the same value on `x * y` and on `y * x`. -/
theorem right_mul_comm (Φ : Presentation K L P incl) (k : ℕ) (x y : P k) :
    (Φ.traces k (x * y)).2.1 = (Φ.traces k (y * x)).2.1 := by
  obtain ⟨a, rfl⟩ := Φ.surjective k x
  obtain ⟨b, rfl⟩ := Φ.surjective k y
  rw [← map_mul, ← map_mul, right_toFun, right_toFun]
  exact Φ.closureValue_mul_comm k a b

/-! ### Values -/

/-- The left trace of the unit of level one is the loop parameter of the closed string whose
outer region is shaded, and its right trace the loop parameter of the closed string whose outer
region is unshaded. -/
theorem traces_one_one (Φ : Presentation K L P incl) :
    (Φ.traces 1 1).1 = Φ.loopParameter true ∧ (Φ.traces 1 1).2.1 = Φ.loopParameter false := by
  rw [← Φ.toFun_of_one 1, left_toFun_of, right_toFun_of]
  exact ⟨rfl, rfl⟩

/-- At level zero there is no string to close: the left trace, the right trace, the trace and
the normalised trace of the image of a closed network are its partition function. -/
theorem traces_zero_toFun_of (Φ : Presentation K L P incl) (N : TangleB L false 0 0) :
    Φ.traces 0 (Φ.toFun 0 (MonoidAlgebra.of K _ N)) =
      (Φ.partitionFunction false (MonoidAlgebra.of K _ N),
        Φ.partitionFunction false (MonoidAlgebra.of K _ N),
        Φ.partitionFunction false (MonoidAlgebra.of K _ N),
        Φ.partitionFunction false (MonoidAlgebra.of K _ N)) := by
  have hr := right_toFun_of Φ 0 N
  have hl := left_toFun_of Φ 0 N
  have e' : TangleB.closureLeft 0 N = N := by
    obtain ⟨w, hw, rfl⟩ := N.exists_ofWord
    have e : w.map (Slice.shift 0) = w := by
      rw [List.map_congr_left (g := id) fun g _ => ?_, List.map_id]
      rcases g with ⟨i, t⟩
      show (0 + i, t) = (i, t)
      rw [Nat.zero_add]
    exact TangleB.ofWord_congr (by simp [e]) _ _
  rw [e'] at hl
  have hr' : (Φ.traces 0 (Φ.toFun 0 (MonoidAlgebra.of K _ N))).2.1 =
      Φ.partitionFunction false (MonoidAlgebra.of K _ N) := hr
  have ht := tr_eq Φ 0 (Φ.toFun 0 (MonoidAlgebra.of K _ N))
  rw [pow_zero, one_mul] at ht
  exact Prod.ext hl (Prod.ext hr' (Prod.ext hr' (ht.trans hr')))

/-! ### Spherical planar algebras -/

/-- On a spherical planar algebra the left trace is the right trace: their common value is the
trace `Tr` of the source. -/
theorem left_eq_right {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (hs : Φ.IsSpherical)
    (k : ℕ) (x : P k) :
    (Φ.traces k x).1 = (Φ.traces k x).2.1 ∧ (Φ.traces k x).2.2.1 = (Φ.traces k x).1 := by
  suffices h : (Φ.traces k x).1 = (Φ.traces k x).2.1 from ⟨h, h.symm⟩
  obtain ⟨y, rfl⟩ := Φ.surjective k x
  rw [left_toFun, right_toFun]
  have hz : ∀ s : Bool, Φ.partitionFunction s (0 : MonoidAlgebra K (TangleB L s 0 0)) = 0 := by
    intro s
    have h := hΦ.partitionFunction_smul s 0 0
    rwa [zero_smul, zero_mul] at h
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [MonoidAlgebra.mapDomain_zero, MonoidAlgebra.mapDomain_zero, hz, hz]
  | add f g hf hg =>
    rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, hΦ.partitionFunction_add,
      hΦ.partitionFunction_add, hf, hg]
  | single T a =>
    have e : ∀ (s : Bool) (N : TangleB L s 0 0),
        MonoidAlgebra.single N a = a • MonoidAlgebra.of K (TangleB L s 0 0) N := by
      intro s N
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, e, e,
      hΦ.partitionFunction_smul, hΦ.partitionFunction_smul]
    exact congrArg _ (hs.partitionFunction_closure_eq_closureLeft k false T).symm

/-- The normalised trace of a spherical planar algebra takes the value one on every unit. -/
theorem tr_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (hs : Φ.IsSpherical) (k : ℕ) :
    (Φ.traces k 1).2.2.2 = 1 :=
  (tr_eq_trace Φ k 1).trans (Presentation.IsSpherical.trace_one hs hΦ k)

/-- The normalised trace of a spherical planar algebra is compatible with the inclusions: it is
one trace on the union of the levels. -/
theorem tr_incl {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (hs : Φ.IsSpherical) (k : ℕ)
    (x : P k) : (Φ.traces (k + 1) (incl k x)).2.2.2 = (Φ.traces k x).2.2.2 :=
  (tr_eq_trace Φ (k + 1) (incl k x)).trans
    ((Presentation.IsSpherical.trace_incl hs hΦ k x).trans (tr_eq_trace Φ k x).symm)

end Field

/-! ### The planar algebra of tensors -/

section Tensor

variable (K : Type*) [Field K] (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

/-- In the planar algebra of tensors the left trace, the right trace and the trace `Tr` of a
matrix on the colourings of `k` points are its matrix trace, and its normalised trace is the
matrix trace divided by the number of colourings. -/
theorem tensor_traces (k : ℕ) (x : Matrix (Fin k → I) (Fin k → I) K) :
    (tensor K I).traces k x =
      (Matrix.trace x, Matrix.trace x, Matrix.trace x,
        (Fintype.card I : K)⁻¹ ^ k * Matrix.trace x) := by
  have hl := left_toFun_of (tensor K I) k (TangleB.box x)
  have hr := right_toFun_of (tensor K I) k (TangleB.box x)
  rw [tensor_partitionFunction_closureLeft, tensor_toFun_box] at hl
  rw [tensor_partitionFunction_closure, tensor_toFun_box] at hr
  have ht := tr_eq (tensor K I) k x
  rw [tensor_loopParameter] at ht
  exact Prod.ext hl (Prod.ext hr (Prod.ext hr (ht.trans (congrArg _ hr))))

/-- With two colours over the rational numbers, a diagonal matrix unit on two points has left
trace, right trace and trace one, and normalised trace one quarter. -/
theorem tensor_traces_single_bool (α : Fin 2 → Bool) :
    (tensor ℚ Bool).traces 2 (Matrix.single α α 1) = (1, 1, 1, 1 / 4) := by
  rw [tensor_traces, Matrix.trace_single_eq_same, Fintype.card_bool]
  norm_num

end Tensor

/-! ### The presentation by charges: the two traces differ -/

section Charge

variable [Field K]

/-- In the presentation by the charges of tangles, for the unit `c`, the scalar `x` of level
one has left trace `x / c` and right trace `c * x`; the trace `Tr` is the right trace, and the
normalised trace is `x`. -/
theorem ofCharge_traces_one (c : Kˣ) (x : K) :
    (Presentation.ofCharge L c).traces 1 x =
      (((c⁻¹ : Kˣ) : K) * x, (c : K) * x, (c : K) * x, x) := by
  have hx := Function.surjInv_eq ((Presentation.ofCharge L c).surjective 1) x
  have hl : ((Presentation.ofCharge L c).traces 1 x).1 = ((c⁻¹ : Kˣ) : K) * x := by
    show Presentation.traces.left (Presentation.ofCharge L c) 1 x = _
    unfold Presentation.traces.left
    rw [Presentation.ofCharge_partitionFunction_closureLeft_one]
    exact congrArg _ hx
  have hr : ((Presentation.ofCharge L c).traces 1 x).2.1 = (c : K) * x := by
    show Presentation.rightTrace (Presentation.ofCharge L c) 1 x = _
    unfold Presentation.rightTrace
    rw [TangleB.closureRight_eq, Presentation.ofCharge_partitionFunction_closure_one]
    exact congrArg _ hx
  have hδ : (Presentation.ofCharge L c).loopParameter false = c := by
    unfold Presentation.loopParameter
    rw [Presentation.ofCharge_partitionFunction_false, chargeFun_of, TangleB.charge_closeRight,
      TangleB.charge_one, zero_add]
    simp
  have ht := tr_eq (Presentation.ofCharge L c) 1 x
  rw [hδ, pow_one] at ht
  refine Prod.ext hl (Prod.ext hr (Prod.ext hr (ht.trans ?_)))
  show (c : K)⁻¹ * ((Presentation.ofCharge L c).traces 1 x).2.1 = x
  rw [hr, inv_mul_cancel_left₀ c.ne_zero]

end Charge

/-- For the unit `2` of the rationals, the unit of level one has left trace `1 / 2`, right
trace and trace `2`, and normalised trace `1`: the left trace is not the right trace in
general. -/
theorem ofCharge_traces_one_one :
    (Presentation.ofCharge (fun _ => PEmpty.{1}) (Units.mk0 (2 : ℚ) two_ne_zero)).traces 1 1 =
      (2⁻¹, 2, 2, 1) := by
  rw [ofCharge_traces_one, Units.val_inv_eq_inv_val, Units.val_mk0, mul_one, mul_one]

/-- For the unit `2` of the rationals, the scalar `3` of level one has left trace `3 / 2`,
right trace and trace `6`, and normalised trace `3`: the traces are taken of the element. -/
theorem ofCharge_traces_one_three :
    (Presentation.ofCharge (fun _ => PEmpty.{1}) (Units.mk0 (2 : ℚ) two_ne_zero)).traces 1 3 =
      (3 / 2, 6, 6, 3) := by
  rw [ofCharge_traces_one, Units.val_inv_eq_inv_val, Units.val_mk0]
  norm_num

end TracesSanity

end PlanarAlgebraB
