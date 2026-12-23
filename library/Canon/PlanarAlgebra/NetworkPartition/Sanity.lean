/-
Tests for the partition function of a planar algebra on networks.
-/
import Canon.PlanarAlgebra.NetworkPartition
import Canon.PlanarAlgebra.Basic.Sanity

/-!
# Tests for the partition function on networks

* The value at a network is the value of the partition function of formal combinations at that
  network, and in a planar algebra the latter is the linear extension of the former.
* In a planar algebra the two defining properties hold, and they determine the value: a
  network with unshaded outer region is presented by its value times the unit of `P_0`, and one
  with shaded outer region, put on the right of a straight string, by its value times the unit
  of `P_1`.
* The empty network has the value one, a closed loop a value that is not zero, and two networks
  one above the other the product of their values.
* In the planar algebra of tensors a closed loop has the number of colours as its value, and
  the closure of a tangle the trace of the matrix that the tangle presents.
* In the planar algebra in which a tangle is presented by a unit raised to its charge, the two
  closed loops have the unit and its inverse as values: the value depends on the shading of the
  outer region.
* When the scalars do not embed into the algebra of closed networks the value is zero.
-/

namespace Planar

namespace PartitionFunctionSanity

open PlanarAlgebraB PlanarAlgebraB.BasicSanity PlanarAlgebraB.WordCalc

section General

universe u v w

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

open Classical in
/-- The value at a network is the value of the partition function of formal combinations of
networks at that network. -/
theorem partitionFunction_eq (Φ : Presentation K L P incl) {s : Bool} (N : TangleB L s 0 0) :
    partitionFunction Φ N = Φ.partitionFunction s (MonoidAlgebra.of K _ N) := by
  cases s
  · rfl
  · have key : ∀ x y : MonoidAlgebra K (TangleB L false 1 1), x = y →
        (if h : ∃! c : K, algebraMap K (P 1) c = Φ.toFun 1 x then h.exists.choose else 0) =
          if h : ∃! c : K, algebraMap K (P 1) c = Φ.toFun 1 y then h.exists.choose else 0 := by
      rintro x _ rfl
      rfl
    refine key (MonoidAlgebra.of K _ N.addStrandLeft)
      (MonoidAlgebra.mapDomain TangleB.addStrandLeft (MonoidAlgebra.of K _ N)) ?_
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]

/-- A network with unshaded outer region that is presented by the scalar `c` has the value `c`,
when the scalars embed into the closed networks: the scalar is unique. -/
theorem partitionFunction_eq_of_toFun_zero (Φ : Presentation K L P incl)
    (hinj : Function.Injective (algebraMap K (P 0))) (N : TangleB L false 0 0) (c : K)
    (h : Φ.toFun 0 (MonoidAlgebra.of K _ N) = algebraMap K (P 0) c) :
    partitionFunction Φ N = c := by
  rw [partitionFunction_eq]
  exact partitionFunction_false_eq Φ hinj _ c h

/-- A network with shaded outer region that, on the right of a straight string, is presented by
the scalar `c` has the value `c`, when the scalars embed into the level of one string. -/
theorem partitionFunction_eq_of_toFun_one (Φ : Presentation K L P incl)
    (hinj : Function.Injective (algebraMap K (P 1))) (N : TangleB L true 0 0) (c : K)
    (h : Φ.toFun 1 (MonoidAlgebra.of K _ N.addStrandLeft) = algebraMap K (P 1) c) :
    partitionFunction Φ N = c := by
  rw [partitionFunction_eq]
  refine partitionFunction_true_eq Φ hinj _ c ?_
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
  exact h

/-- When the scalars do not embed into the closed networks no scalar is singled out, and the
value of every network with unshaded outer region is zero. -/
theorem partitionFunction_eq_zero (Φ : Presentation K L P incl)
    (hinj : ¬ Function.Injective (algebraMap K (P 0))) (N : TangleB L false 0 0) :
    partitionFunction Φ N = 0 := by
  rw [partitionFunction_eq]
  exact partitionFunction_false_eq_zero Φ hinj _

end General

section Field

universe u v w

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- In a planar algebra a network with unshaded outer region is presented by its value times
the unit of `P_0`. -/
theorem IsPlanar.toFun_zero_of {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (N : TangleB L false 0 0) :
    Φ.toFun 0 (MonoidAlgebra.of K _ N) = algebraMap K (P 0) (partitionFunction Φ N) := by
  rw [partitionFunction_eq]
  exact PlanarAlgebraB.BasicSanity.IsPlanar.toFun_zero hΦ _

/-- In a planar algebra a network with shaded outer region, put on the right of a straight
string, is presented by its value times the unit of `P_1`. -/
theorem IsPlanar.toFun_one_of {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (N : TangleB L true 0 0) :
    Φ.toFun 1 (MonoidAlgebra.of K _ N.addStrandLeft) =
      algebraMap K (P 1) (partitionFunction Φ N) := by
  have h := PlanarAlgebraB.BasicSanity.IsPlanar.toFun_one hΦ (MonoidAlgebra.of K _ N)
  rw [partitionFunction_eq]
  rwa [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single] at h

/-- In a planar algebra the empty network has the value one, for both shadings. -/
theorem IsPlanar.partitionFunction_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (s : Bool) : partitionFunction Φ (1 : TangleB L s 0 0) = 1 := by
  rw [partitionFunction_eq]
  exact PlanarAlgebraB.BasicSanity.IsPlanar.partitionFunction_one hΦ s

/-- In a planar algebra two networks one above the other have the product of their values. -/
theorem IsPlanar.partitionFunction_mul {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    {s : Bool} (N N' : TangleB L s 0 0) :
    partitionFunction Φ (N * N') = partitionFunction Φ N * partitionFunction Φ N' := by
  rw [partitionFunction_eq, partitionFunction_eq, partitionFunction_eq, map_mul]
  exact PlanarAlgebraB.BasicSanity.IsPlanar.partitionFunction_mul hΦ s _ _

/-- In a planar algebra the closed loops, the two loop parameters, have values that are not
zero. -/
theorem IsPlanar.partitionFunction_loop_ne_zero {Φ : Presentation K L P incl}
    (hΦ : Φ.IsPlanar) (s : Bool) :
    partitionFunction Φ (TangleB.closeRight (1 : TangleB L s 1 1)) ≠ 0 := by
  rw [partitionFunction_eq]
  exact PlanarAlgebraB.BasicSanity.IsPlanar.partitionFunction_loop_ne_zero hΦ s

/-- In a planar algebra the partition function of formal combinations of networks is the linear
extension of the values of the networks. -/
theorem IsPlanar.partitionFunction_eq_sum {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (s : Bool) (x : MonoidAlgebra K (TangleB L s 0 0)) :
    Φ.partitionFunction s x = x.coeff.sum fun N c => c * partitionFunction Φ N := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    have h := PlanarAlgebraB.BasicSanity.IsPlanar.partitionFunction_smul hΦ s 0 0
    rw [zero_smul, zero_mul] at h
    rw [h]
    exact Finsupp.sum_zero_index.symm
  | add f g hf hg =>
    rw [PlanarAlgebraB.BasicSanity.IsPlanar.partitionFunction_add hΦ, hf, hg]
    exact (Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm
  | single N c =>
    have e : MonoidAlgebra.single N c = c • MonoidAlgebra.of K (TangleB L s 0 0) N := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [e, PlanarAlgebraB.BasicSanity.IsPlanar.partitionFunction_smul hΦ, ← e,
      ← partitionFunction_eq]
    exact (Finsupp.sum_single_index (h := fun N c => c * partitionFunction Φ N)
      (zero_mul _)).symm

end Field

section Tensor

/-- In the planar algebra of tensors a closed loop has the number of colours as its value, for
both shadings of the outer region. -/
theorem partitionFunction_tensor_loop :
    ∀ (K : Type) [CommRing K] (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (s : Bool),
      partitionFunction
        ({ toFun := Tensor.toFun fun _ x => x
           surjective := Tensor.toFun_surjective _ fun _ => Function.surjective_id
           incl_injective := inclMat_injective
           map_addStrand := Tensor.toFun_addStrand _
           annular := fun _ _ A x h => Tensor.toFun_annular _ A x h } :
          Presentation K (fun k => Matrix (Fin k → I) (Fin k → I) K)
            (fun k => Matrix (Fin k → I) (Fin k → I) K) (inclMat K I))
        (TangleB.closeRight (1 : TangleB _ s 1 1)) = (Fintype.card I : K) :=
  fun K _ I _ _ _ s => (partitionFunction_eq _ _).trans (tensor_partitionFunction_loop K I s)

/-- In the planar algebra of tensors the closure of a tangle around the right has the trace of
the matrix that the tangle presents as its value. -/
theorem partitionFunction_tensor_closure (K : Type*) [CommRing K] (I : Type*) [Fintype I]
    [DecidableEq I] [Nonempty I] (k : ℕ)
    (T : TangleB (fun k => Matrix (Fin k → I) (Fin k → I) K) false k k) :
    partitionFunction (tensor K I) (TangleB.closure k T) =
      Matrix.trace ((tensor K I).toFun k (MonoidAlgebra.of K _ T)) :=
  (partitionFunction_eq _ _).trans (tensor_partitionFunction_closure K I k T)

end Tensor

section Charged

universe u

/-- In the planar algebra in which a tangle is presented by the unit `c` raised to its charge,
the closed loop with unshaded outer region has the value `c` and the closed loop with shaded
outer region the value `c⁻¹`. -/
theorem partitionFunction_charged_loop {K : Type*} [CommRing K] (L : ℕ → Type u) (c : Kˣ) :
    partitionFunction (charged L c) (TangleB.closeRight (1 : TangleB L false 1 1)) = c ∧
      partitionFunction (charged L c) (TangleB.closeRight (1 : TangleB L true 1 1)) =
        ((c⁻¹ : Kˣ) : K) := by
  rw [partitionFunction_eq, partitionFunction_eq]
  exact charged_partitionFunction_loop L c

end Charged

end PartitionFunctionSanity

end Planar
