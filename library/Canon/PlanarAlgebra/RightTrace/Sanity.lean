/-
Tests for the right trace and the normalised trace of a planar algebra.
-/
import Canon.PlanarAlgebra.RightTrace
import Canon.PlanarAlgebra.Trace.Sanity
import Canon.Lemmas.PlanarAlgebra.RightTrace

/-!
# Tests for the right trace and the normalised trace

The right trace is the partition function on the closed networks and closes the last string
first, which determines it; it does not depend on the tangles that present an element, is
linear on a planar algebra, takes the same value on the two products of two elements, and on
the image of the inclusion it is the trace of the element times a loop parameter.  Its values
on the units are products of loop parameters, and on the tangle `E 1` with two strings it is
one loop parameter.  On a spherical presentation the closure around the left gives the same
function, and a spherical planar algebra is non-degenerate exactly when the right trace is a
non-degenerate form on every level.

The normalised trace is linear, takes the same value on the two products of two elements, takes
the value one on the unit and is compatible with the inclusions of a spherical planar algebra.

In the planar algebra of tensors the right trace is the matrix trace and the normalised trace is
the normalised matrix trace; a planar algebra with two different loop parameters shows which
loop and which closure the definitions use.

The closing tangle is the operation `TangleB.closure`, and the normalised trace is the function
`Presentation.trace`.
-/

namespace PlanarAlgebraB

namespace RightTraceSanity

open BasicSanity OperationsSanity

universe u v w

/-! ### The closing tangle -/

section Closure

variable {L : ℕ → Type u}

/-- Closing all the strings around the right, the last one first, is the operation
`TangleB.closure`. -/
theorem closureRight_eq_closure {s : Bool} (k : ℕ) (T : TangleB L s k k) :
    TangleB.closureRight k T = TangleB.closure k T :=
  TangleB.closureRight_eq_closure k T

end Closure

/-! ### The right trace -/

section RightTraceRing

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- On the closed networks the right trace of the image of a combination is the partition
function of the combination: nothing is left to close. -/
theorem rightTrace_zero_toFun (Φ : Presentation K L P incl)
    (y : MonoidAlgebra K (TangleB L false 0 0)) :
    Φ.rightTrace 0 (Φ.toFun 0 y) = Φ.partitionFunction false y := by
  rw [Presentation.rightTrace_toFun]
  have e : MonoidAlgebra.mapDomain (TangleB.closureRight 0) y = y := by
    ext
    simp [show (TangleB.closureRight 0 : TangleB L false 0 0 → TangleB L false 0 0) = id from rfl]
  rw [e]

/-- The right trace closes the last string first: on the image of a combination of tangles with
one more string it is the right trace, one level below, of the image of the combination with
its last string closed around the right.  With its value on the closed networks this determines
the right trace. -/
theorem rightTrace_succ_toFun (Φ : Presentation K L P incl) (k : ℕ)
    (y : MonoidAlgebra K (TangleB L false (k + 1) (k + 1))) :
    Φ.rightTrace (k + 1) (Φ.toFun (k + 1) y) =
      Φ.rightTrace k (Φ.toFun k (MonoidAlgebra.mapDomain TangleB.closeRight y)) := by
  rw [Presentation.rightTrace_toFun, Presentation.rightTrace_toFun]
  have e : MonoidAlgebra.mapDomain (TangleB.closureRight (k + 1)) y =
      MonoidAlgebra.mapDomain (TangleB.closureRight k)
        (MonoidAlgebra.mapDomain TangleB.closeRight y) := by
    ext
    simp [show (TangleB.closureRight (k + 1) :
      TangleB L false (k + 1) (k + 1) → TangleB L false 0 0) =
        TangleB.closureRight k ∘ TangleB.closeRight from rfl, Finsupp.mapDomain_comp]
  rw [e]

/-- The right trace of an element does not depend on the combination of tangles that presents
it: it is the partition function of the closure around the right of any of them. -/
theorem rightTrace_eq_of_toFun_eq (Φ : Presentation K L P incl) (k : ℕ)
    (y : MonoidAlgebra K (TangleB L false k k)) (x : P k) (h : Φ.toFun k y = x) :
    Φ.rightTrace k x =
      Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closureRight k) y) :=
  h ▸ Presentation.rightTrace_toFun Φ k y

/-- The right trace of the image of a tangle with two strings is the partition function of the
closed network in which the closing strings are nested, the one of the last string
innermost. -/
theorem rightTrace_two_toFun_ofWord (Φ : Presentation K L P incl) (w : List (Slice L))
    (h : Valid false 2 w 2)
    (h' : Valid false 0 (Slice.cap 0 :: Slice.cap 1 :: (w ++ [Slice.cup 1, Slice.cup 0])) 0) :
    Φ.rightTrace 2 (Φ.toFun 2 (MonoidAlgebra.of K _ (TangleB.ofWord w h))) =
      Φ.partitionFunction false (MonoidAlgebra.of K _
        (TangleB.ofWord (Slice.cap 0 :: Slice.cap 1 :: (w ++ [Slice.cup 1, Slice.cup 0])) h')) := by
  rw [Presentation.rightTrace_toFun_of, closure_two_ofWord w h h']

/-- The right trace takes the same value on `x * y` and on `y * x`, in every presentation:
closing all the strings of a product of two tangles does not depend on the order of the
factors. -/
theorem rightTrace_mul_comm (Φ : Presentation K L P incl) (k : ℕ) (x y : P k) :
    Φ.rightTrace k (x * y) = Φ.rightTrace k (y * x) := by
  obtain ⟨a, rfl⟩ := Φ.surjective k x
  obtain ⟨b, rfl⟩ := Φ.surjective k y
  rw [← map_mul, ← map_mul, Presentation.rightTrace_toFun_eq_closure,
    Presentation.rightTrace_toFun_eq_closure, TangleB.mapDomain_closure_mul_comm]

end RightTraceRing

section RightTrace

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- On the closed networks of a planar algebra the right trace is the inverse of the embedding
of the scalars. -/
theorem algebraMap_rightTrace_zero {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (x : P 0) :
    algebraMap K (P 0) (Φ.rightTrace 0 x) = x := by
  obtain ⟨y, rfl⟩ := Φ.surjective 0 x
  rw [rightTrace_zero_toFun, ← IsPlanar.toFun_zero hΦ]

/-- The right trace of a scalar on the level of the closed networks of a planar algebra is that
scalar. -/
theorem rightTrace_zero_algebraMap {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (c : K) :
    Φ.rightTrace 0 (algebraMap K (P 0) c) = c :=
  IsPlanar.algebraMap_injective_zero hΦ (algebraMap_rightTrace_zero hΦ _)

/-- The right trace of a planar algebra is additive. -/
theorem rightTrace_add {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) (x y : P k) :
    Φ.rightTrace k (x + y) = Φ.rightTrace k x + Φ.rightTrace k y := by
  obtain ⟨a, rfl⟩ := Φ.surjective k x
  obtain ⟨b, rfl⟩ := Φ.surjective k y
  rw [← map_add, Presentation.rightTrace_toFun, Presentation.rightTrace_toFun,
    Presentation.rightTrace_toFun, MonoidAlgebra.mapDomain_add,
    IsPlanar.partitionFunction_add hΦ]

/-- The right trace of a planar algebra commutes with multiplication by scalars. -/
theorem rightTrace_smul {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) (c : K)
    (x : P k) : Φ.rightTrace k (c • x) = c * Φ.rightTrace k x := by
  obtain ⟨a, rfl⟩ := Φ.surjective k x
  rw [← map_smul, Presentation.rightTrace_toFun, Presentation.rightTrace_toFun,
    MonoidAlgebra.mapDomain_smul, IsPlanar.partitionFunction_smul hΦ]

/-- The right trace of a planar algebra on the image of the inclusion: the right trace of the
element, times the loop parameter of the region on the right of `k` strings, in which the
closing string of the new string is a free closed loop. -/
theorem rightTrace_incl {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) (x : P k) :
    Φ.rightTrace (k + 1) (incl k x) = Φ.loopParameter (shade false k) * Φ.rightTrace k x := by
  obtain ⟨y, rfl⟩ := Φ.surjective k x
  have e : MonoidAlgebra.mapDomain TangleB.closeRight
      (MonoidAlgebra.mapDomain TangleB.addStrand y) =
      MonoidAlgebra.mapDomain (fun T => T.addStrand.closeRight) y := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp only [MonoidAlgebra.mapDomain_zero]
    | add f g hf hg => simp only [MonoidAlgebra.mapDomain_add, hf, hg]
    | single T c => simp only [MonoidAlgebra.mapDomain_single]
  rw [← toFun_mapDomain_addStrand, rightTrace_succ_toFun, e,
    TraceSanity.toFun_mapDomain_closeRight_addStrand hΦ, rightTrace_smul hΦ]

/-- The right trace of the units of a planar algebra on the first three levels: one on the
closed networks, the loop parameter of the loop with unshaded outer region on one string, and
the product of the two loop parameters on two strings, where the closing strings are two nested
loops, the inner one in a shaded region. -/
theorem rightTrace_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) :
    Φ.rightTrace 0 1 = 1 ∧ Φ.rightTrace 1 1 = Φ.loopParameter false ∧
      Φ.rightTrace 2 1 = Φ.loopParameter false * Φ.loopParameter true := by
  have h0 : Φ.rightTrace 0 1 = 1 := by
    rw [← map_one (Φ.toFun 0), rightTrace_zero_toFun, IsPlanar.partitionFunction_one hΦ]
  have h1 : Φ.rightTrace 1 1 = Φ.loopParameter false := by
    rw [← map_one (incl 0), rightTrace_incl hΦ, h0, mul_one]
    rfl
  refine ⟨h0, h1, ?_⟩
  rw [← map_one (incl 1), rightTrace_incl hΦ, h1, mul_comm]
  rfl

/-- In a spherical planar algebra the right trace of the unit on `k` strings is the `k`-th
power of the loop parameter: the closure of the identity tangle is `k` nested loops. -/
theorem IsSpherical.rightTrace_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (hs : Φ.IsSpherical) (k : ℕ) : Φ.rightTrace k 1 = Φ.loopParameter false ^ k := by
  induction k with
  | zero => rw [(RightTraceSanity.rightTrace_one hΦ).1, pow_zero]
  | succ k ih =>
    have e : Φ.loopParameter (shade false k) = Φ.loopParameter false := by
      cases shade false k
      · rfl
      · exact (TraceSanity.IsSpherical.loopParameter_eq hs).symm
    rw [← map_one (incl k), rightTrace_incl hΦ, ih, e, pow_succ, mul_comm]

/-- In a spherical presentation the right trace is also given by the closure around the left:
the left and the right trace agree. -/
theorem IsSpherical.rightTrace_toFun_of {Φ : Presentation K L P incl} (hs : Φ.IsSpherical)
    (k : ℕ) (T : TangleB L false k k) :
    Φ.rightTrace k (Φ.toFun k (MonoidAlgebra.of K _ T)) =
      Φ.partitionFunction (shade false k) (MonoidAlgebra.of K _ (TangleB.closureLeft k T)) := by
  rw [Presentation.rightTrace_toFun_of, IsSpherical.partitionFunction_closure_eq_closureLeft hs]

/-- A spherical planar algebra is non-degenerate if and only if the right trace defines a
non-degenerate bilinear form on every level: an element is zero as soon as the right trace of
its product with every element is zero. -/
theorem IsSpherical.isNondegenerate_iff_rightTrace {Φ : Presentation K L P incl}
    (hs : Φ.IsSpherical) (hΦ : Φ.IsPlanar) :
    Φ.IsNondegenerate ↔
      ∀ (k : ℕ) (x : P k), (∀ y : P k, Φ.rightTrace k (x * y) = 0) → x = 0 := by
  refine (IsSpherical.nondegenerate_iff hs hΦ).trans ⟨fun h k x hx => ?_, fun h k x hx => ?_⟩
  · obtain ⟨a, rfl⟩ := Φ.surjective k x
    refine h k a fun b => ?_
    rw [← Presentation.rightTrace_toFun_eq_closure, map_mul]
    exact hx _
  · refine h k _ fun y => ?_
    obtain ⟨b, rfl⟩ := Φ.surjective k y
    rw [← map_mul, Presentation.rightTrace_toFun_eq_closure]
    exact hx b

/-- The right trace of the image of the tangle `E 1` on two strings is the loop parameter: its
closure is one closed loop, while the closure of the identity tangle is two. -/
theorem rightTrace_jonesE (Φ : Presentation K L P incl) :
    Φ.rightTrace 2 (Φ.toFun 2 (MonoidAlgebra.of K _ (TangleB.jonesE 2 1))) =
      Φ.loopParameter false := by
  have h : Valid (L := L) false 0 [Slice.cap 0, Slice.cup 0] 0 :=
    ⟨Nat.le_refl 0, Nat.le_refl 2, rfl⟩
  rw [Presentation.rightTrace_toFun_of, closure_jonesE h]
  rfl

end RightTrace

/-! ### The normalised trace -/

section NormalizedTrace

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The normalised trace is the function `Presentation.trace`. -/
theorem normalizedTrace_eq_trace (Φ : Presentation K L P incl) (k : ℕ) (x : P k) :
    Φ.normalizedTrace k x = Φ.trace k x :=
  Presentation.normalizedTrace_eq_trace Φ k x

/-- The normalised trace of the image of a tangle is the partition function of its closure
around the right, divided by the power of the loop parameter. -/
theorem normalizedTrace_toFun_of (Φ : Presentation K L P incl) (k : ℕ) (T : TangleB L false k k) :
    Φ.normalizedTrace k (Φ.toFun k (MonoidAlgebra.of K _ T)) =
      (Φ.loopParameter false)⁻¹ ^ k *
        Φ.partitionFunction false (MonoidAlgebra.of K _ (TangleB.closureRight k T)) := by
  rw [Presentation.normalizedTrace_toFun, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
  rfl

/-- The normalised trace of an element does not depend on the combination of tangles that
presents it. -/
theorem normalizedTrace_eq_of_toFun_eq (Φ : Presentation K L P incl) (k : ℕ)
    (y : MonoidAlgebra K (TangleB L false k k)) (x : P k) (h : Φ.toFun k y = x) :
    Φ.normalizedTrace k x = (Φ.loopParameter false)⁻¹ ^ k *
      Φ.partitionFunction false (MonoidAlgebra.mapDomain (TangleB.closureRight k) y) :=
  h ▸ Presentation.normalizedTrace_toFun Φ k y

/-- In a planar algebra the right trace is the normalised trace times the power of the loop
parameter. -/
theorem rightTrace_eq_pow_mul_normalizedTrace {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (k : ℕ) (x : P k) : Φ.rightTrace k x = Φ.loopParameter false ^ k * Φ.normalizedTrace k x := by
  unfold Presentation.normalizedTrace
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (TraceSanity.loopParameter_ne_zero hΦ false),
    one_pow, one_mul]

/-- In a spherical presentation the normalised trace is also given by the closure around the
left: the left and the right trace agree. -/
theorem IsSpherical.normalizedTrace_toFun_of {Φ : Presentation K L P incl} (hs : Φ.IsSpherical)
    (k : ℕ) (T : TangleB L false k k) :
    Φ.normalizedTrace k (Φ.toFun k (MonoidAlgebra.of K _ T)) =
      (Φ.loopParameter false)⁻¹ ^ k *
        Φ.partitionFunction (shade false k) (MonoidAlgebra.of K _ (TangleB.closureLeft k T)) := by
  rw [Presentation.normalizedTrace_eq_trace]
  exact TraceSanity.IsSpherical.trace_toFun_of hs k T

/-- The normalised trace of a planar algebra is additive. -/
theorem normalizedTrace_add {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) (x y : P k) :
    Φ.normalizedTrace k (x + y) = Φ.normalizedTrace k x + Φ.normalizedTrace k y := by
  unfold Presentation.normalizedTrace
  rw [rightTrace_add hΦ, mul_add]

/-- The normalised trace of a planar algebra commutes with multiplication by scalars. -/
theorem normalizedTrace_smul {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) (c : K)
    (x : P k) : Φ.normalizedTrace k (c • x) = c * Φ.normalizedTrace k x := by
  unfold Presentation.normalizedTrace
  rw [rightTrace_smul hΦ, mul_left_comm]

/-- The normalised trace is a trace: it takes the same value on `x * y` and on `y * x`, in every
presentation, because closing all the strings of a product of two tangles does not depend on
the order of the factors. -/
theorem normalizedTrace_mul_comm (Φ : Presentation K L P incl) (k : ℕ) (x y : P k) :
    Φ.normalizedTrace k (x * y) = Φ.normalizedTrace k (y * x) := by
  unfold Presentation.normalizedTrace
  rw [rightTrace_mul_comm]

/-- The normalised trace of a planar algebra on the image of the inclusion: the trace of the
element, times the loop parameter of the region on the right of `k` strings, divided by the
loop parameter that normalises. -/
theorem normalizedTrace_incl {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) (x : P k) :
    Φ.normalizedTrace (k + 1) (incl k x) =
      (Φ.loopParameter false)⁻¹ * Φ.loopParameter (shade false k) * Φ.normalizedTrace k x := by
  unfold Presentation.normalizedTrace
  rw [rightTrace_incl hΦ, pow_succ]
  ring

/-- The normalised trace of a spherical planar algebra is compatible with the inclusions. -/
theorem IsSpherical.normalizedTrace_incl {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (hs : Φ.IsSpherical) (k : ℕ) (x : P k) :
    Φ.normalizedTrace (k + 1) (incl k x) = Φ.normalizedTrace k x := by
  have h0 := TraceSanity.loopParameter_ne_zero hΦ false
  have e : Φ.loopParameter (shade false k) = Φ.loopParameter false := by
    cases shade false k
    · rfl
    · exact (TraceSanity.IsSpherical.loopParameter_eq hs).symm
  rw [RightTraceSanity.normalizedTrace_incl hΦ, e, inv_mul_cancel₀ h0, one_mul]

/-- The normalised trace of a planar algebra takes the value one on the unit of the closed
networks and on the unit of the level of one string. -/
theorem normalizedTrace_zero_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) :
    Φ.normalizedTrace 0 1 = 1 ∧ Φ.normalizedTrace 1 1 = 1 := by
  unfold Presentation.normalizedTrace
  rw [(rightTrace_one hΦ).1, (rightTrace_one hΦ).2.1, pow_zero, one_mul, pow_one]
  exact ⟨rfl, inv_mul_cancel₀ (TraceSanity.loopParameter_ne_zero hΦ false)⟩

/-- The normalised trace of a spherical planar algebra takes the value one on every unit. -/
theorem IsSpherical.normalizedTrace_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (hs : Φ.IsSpherical) (k : ℕ) : Φ.normalizedTrace k 1 = 1 := by
  unfold Presentation.normalizedTrace
  rw [RightTraceSanity.IsSpherical.rightTrace_one hΦ hs, ← mul_pow,
    inv_mul_cancel₀ (TraceSanity.loopParameter_ne_zero hΦ false), one_pow]

/-- Without sphericity the normalisation is off by the quotient of the two loop parameters on
the level of two strings. -/
theorem normalizedTrace_two_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) :
    Φ.normalizedTrace 2 1 = (Φ.loopParameter false)⁻¹ * Φ.loopParameter true := by
  have h0 := TraceSanity.loopParameter_ne_zero hΦ false
  unfold Presentation.normalizedTrace
  rw [(rightTrace_one hΦ).2.2]
  field_simp

/-- Outside planar algebras the loop parameter may vanish; then the normalised trace is zero
on every level with at least one string. -/
theorem normalizedTrace_succ_eq_zero_of_loopParameter_eq_zero (Φ : Presentation K L P incl)
    (h : Φ.loopParameter false = 0) (k : ℕ) (x : P (k + 1)) : Φ.normalizedTrace (k + 1) x = 0 := by
  unfold Presentation.normalizedTrace
  rw [h, inv_zero, zero_pow (Nat.succ_ne_zero k), zero_mul]

end NormalizedTrace

/-! ### The planar algebra of tensors -/

section Tensor

variable (K : Type*) [Field K] (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]

/-- The right trace of the planar algebra of tensors is the matrix trace. -/
theorem tensor_rightTrace (k : ℕ) (x : Matrix (Fin k → I) (Fin k → I) K) :
    (tensor K I).rightTrace k x = Matrix.trace x := by
  have e := Presentation.rightTrace_toFun_of (tensor K I) k (TangleB.box x)
  rw [tensor_toFun_box, tensor_partitionFunction_closure, tensor_toFun_box] at e
  exact e

/-- The right trace of a matrix unit is one on the diagonal and zero off it. -/
theorem tensor_rightTrace_single (k : ℕ) (α β : Fin k → I) :
    (tensor K I).rightTrace k (Matrix.single α β 1) = if α = β then 1 else 0 := by
  rw [tensor_rightTrace]
  split_ifs with h
  · rw [h, Matrix.trace_single_eq_same]
  · rw [Matrix.trace_single_eq_of_ne α β 1 h]

/-- The right trace of the identity matrix on `k` points is the number of colourings of `k`
points. -/
theorem tensor_rightTrace_one (k : ℕ) :
    (tensor K I).rightTrace k 1 = (Fintype.card I : K) ^ k := by
  rw [tensor_rightTrace, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- The normalised trace of the planar algebra of tensors is the matrix trace divided by the
power of the number of colours. -/
theorem tensor_normalizedTrace (k : ℕ) (x : Matrix (Fin k → I) (Fin k → I) K) :
    (tensor K I).normalizedTrace k x = (Fintype.card I : K)⁻¹ ^ k * Matrix.trace x := by
  unfold Presentation.normalizedTrace
  rw [tensor_rightTrace, TraceSanity.tensor_loopParameter]

/-- The normalised trace of the planar algebra of tensors is a trace. -/
theorem tensor_normalizedTrace_mul_comm (k : ℕ) (x y : Matrix (Fin k → I) (Fin k → I) K) :
    (tensor K I).normalizedTrace k (x * y) = (tensor K I).normalizedTrace k (y * x) := by
  rw [tensor_normalizedTrace, tensor_normalizedTrace, Matrix.trace_mul_comm]

/-- The normalised trace of a diagonal matrix unit on `k` points is the inverse of the number
of colourings of `k` points. -/
theorem tensor_normalizedTrace_single (k : ℕ) (α : Fin k → I) :
    (tensor K I).normalizedTrace k (Matrix.single α α 1) = (Fintype.card I : K)⁻¹ ^ k := by
  rw [tensor_normalizedTrace, Matrix.trace_single_eq_same, mul_one]

/-- In characteristic zero the normalised trace of the planar algebra of tensors takes the value
one on the identity matrices. -/
theorem tensor_normalizedTrace_one [CharZero K] (k : ℕ) : (tensor K I).normalizedTrace k 1 = 1 :=
  IsSpherical.normalizedTrace_one (tensor_isPlanar K I) (tensor_isSpherical K I) k

/-- With two colours over the rational numbers, the normalised trace of a diagonal matrix unit
on two points is one quarter. -/
theorem tensor_normalizedTrace_single_bool (α : Fin 2 → Bool) :
    (tensor ℚ Bool).normalizedTrace 2 (Matrix.single α α 1) = 1 / 4 := by
  rw [tensor_normalizedTrace_single, Fintype.card_bool]
  norm_num

end Tensor

/-! ### A planar algebra with two different loop parameters -/

section Charged

variable {K : Type*} [Field K] (L : ℕ → Type u) (c : Kˣ)

/-- In the planar algebra of charges the right trace of the unit on one string is the unit `c`:
the closing string is a loop with unshaded outer region.  The identity tangle with one string
closed around the left has the value `c⁻¹`: the trace that closes around the left is another
function unless `c` is its own inverse. -/
theorem charged_rightTrace_one_one :
    (charged L c).rightTrace 1 1 = c ∧
      (charged L c).partitionFunction true
        (MonoidAlgebra.of K _ (TangleB.closureLeft 1 (1 : TangleB L false 1 1))) = (c : K)⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [(rightTrace_one (charged_isPlanar L c)).2.1, (TraceSanity.charged_loopParameter L c).1]
  · have e : TangleB.closureLeft 1 (1 : TangleB L false 1 1) =
        (1 : TangleB L false 1 1).closeLeft := rfl
    rw [e, charged_partitionFunction_of, TangleB.charge_closeLeft, TangleB.charge_one]
    simp

/-- In the planar algebra of charges the right trace of the unit on two strings is one: the two
nested closing loops have the values `c` and `c⁻¹`. -/
theorem charged_rightTrace_two_one : (charged L c).rightTrace 2 1 = 1 := by
  rw [(rightTrace_one (charged_isPlanar L c)).2.2, (TraceSanity.charged_loopParameter L c).1,
    (TraceSanity.charged_loopParameter L c).2, mul_inv_cancel₀ c.ne_zero]

/-- In the planar algebra of charges the normalised trace of the unit on the level of two
strings is the inverse square of the unit: it is one only in the spherical case. -/
theorem charged_normalizedTrace_two_one : (charged L c).normalizedTrace 2 1 = (c : K)⁻¹ ^ 2 := by
  rw [normalizedTrace_two_one (charged_isPlanar L c), (TraceSanity.charged_loopParameter L c).1,
    (TraceSanity.charged_loopParameter L c).2, sq]

/-- Over the rational numbers with the unit two, the right trace of the unit on one string is
two and the normalised trace of the unit on the level of two strings is one quarter. -/
theorem charged_two :
    (charged L (Units.mk0 (2 : ℚ) two_ne_zero)).rightTrace 1 1 = 2 ∧
      (charged L (Units.mk0 (2 : ℚ) two_ne_zero)).normalizedTrace 2 1 = 1 / 4 := by
  refine ⟨(charged_rightTrace_one_one L _).1, ?_⟩
  rw [charged_normalizedTrace_two_one, Units.val_mk0]
  norm_num

end Charged

end RightTraceSanity

end PlanarAlgebraB
