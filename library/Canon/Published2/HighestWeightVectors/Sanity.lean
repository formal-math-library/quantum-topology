import Canon.Lemmas.KacMoody.HighestWeightVectors
import Canon.Lemmas.KacMoody.StandardSl2
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.TensorProduct

/-!
# Tests for tensor products of representations and highest weight vectors
-/

namespace Published2.HighestWeightVectors.Sanity

open scoped TensorProduct
open QuantumGroup.ReductiveDatum.lieAlgebra KacMoody.StandardSl2

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Leibniz rule on a pure tensor. -/
theorem tensorProduct_tprod {J : Type*} [Fintype J] [DecidableEq J] {V : J → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module R (V j)] (ρ : ∀ j, L →ₗ⁅R⁆ Module.End R (V j)) (x : L)
    (v : ∀ j, V j) :
    tensorProduct ρ x (PiTensorProduct.tprod R v) =
      ∑ j, PiTensorProduct.tprod R (Function.update v j (ρ j x (v j))) := by
  change (∑ j, onFactor j (ρ j x)) _ = _
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change PiTensorProduct.map _ _ = _
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- For two factors it is the action of the Lie algebra on the tensor product of two modules. -/
theorem tensorProduct_two {V : Type*} [AddCommGroup V] [Module R V] [LieRingModule L V]
    [LieModule R L V] (f : V ⊗[R] V →ₗ[R] ⨂[R] _ : Fin 2, V)
    (hf : ∀ v w, f (v ⊗ₜ w) = PiTensorProduct.tprod R ![v, w]) (x : L) (t : V ⊗[R] V) :
    tensorProduct (fun _ : Fin 2 => LieModule.toEnd R L V) x (f t) = f ⁅x, t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, hs, ht, lie_add, map_add]
  | tmul v w =>
    rw [hf, tensorProduct_tprod, TensorProduct.LieModule.lie_tmul_right, map_add, hf, hf,
      Fin.sum_univ_two]
    congr 2 <;> funext i <;> fin_cases i <;> rfl

variable {K I : Type*} [Field K] [DecidableEq I] {A : Matrix I I ℤ}

/-- The tensor product of highest weight vectors is one, and the weights add up. -/
theorem tprod_mem {J : Type*} [Fintype J] [DecidableEq J] {V : J → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    (ρ : ∀ j, A.ToLieAlgebra K →ₗ⁅K⁆ Module.End K (V j)) (μ : J → I → K) (v : ∀ j, V j)
    (hv : ∀ j, v j ∈ highestWeightVectors (ρ j) (μ j)) :
    PiTensorProduct.tprod K v ∈ highestWeightVectors (tensorProduct ρ) (∑ j, μ j) := by
  refine ⟨fun x hx => ?_, fun i => ?_⟩
  · rw [tensorProduct_tprod]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(hv j).1 x hx]
    exact (PiTensorProduct.tprod K).map_coord_zero j (Function.update_self j 0 v)
  · simp only [tensorProduct_tprod, (hv _).2 i, MultilinearMap.map_update_smul,
      Function.update_eq_self, Finset.sum_apply, Finset.sum_smul]

/-- A weight vector is a highest weight vector when the generators `e i` kill it. -/
theorem mem_iff {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : A.ToLieAlgebra K →ₗ⁅K⁆ Module.End K V) (μ : I → K) (v : V) :
    v ∈ highestWeightVectors ρ μ ↔
      ∀ i, ρ (serreE K A i) v = 0 ∧ ρ (serreH K A i) v = μ i • v :=
  mem_highestWeightVectors

/-- For `sl₂` the nonzero vectors of the space are Mathlib's primitive vectors. -/
theorem hasPrimitiveVectorWith_iff {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule ((CartanMatrix.A 1).ToLieAlgebra K) V]
    [LieModule K ((CartanMatrix.A 1).ToLieAlgebra K) V]
    (t : IsSl2Triple (serreH K (CartanMatrix.A 1) 0) (serreE K _ 0) (serreF K _ 0)) (v : V)
    (μ : K) :
    t.HasPrimitiveVectorWith v μ ↔ v ≠ 0 ∧
      v ∈ highestWeightVectors (LieModule.toEnd K ((CartanMatrix.A 1).ToLieAlgebra K) V)
        fun _ => μ := by
  rw [mem_iff, Fin.forall_fin_one]
  exact ⟨fun H => ⟨H.ne_zero, H.lie_e, H.lie_h⟩, fun H => ⟨H.1, H.2.2, H.2.1⟩⟩

/-- The first basis vector of the standard representation of `sl₂` is a highest weight vector of
weight `1`. -/
theorem standard_mem : ![1, 0] ∈ highestWeightVectors standard fun _ => 1 :=
  (mem_iff _ _ _).2 fun i => by simp [standard_e_apply, standard_h_apply]

/-- The second one is not a highest weight vector of any weight. -/
theorem standard_notMem (μ : ℚ) : ![0, 1] ∉ highestWeightVectors standard fun _ => μ := by
  intro h
  have h0 := ((mem_iff _ _ _).1 h 0).1
  rw [standard_e_apply] at h0
  simpa using congrFun h0 0

/-- The square of the standard representation of `sl₂`. -/
noncomputable abbrev square :
    (CartanMatrix.A 1).ToLieAlgebra ℚ →ₗ⁅ℚ⁆ Module.End ℚ (⨂[ℚ] _ : Fin 2, (Fin 2 → ℚ)) :=
  tensorProduct fun _ => standard

theorem square_tprod (x : (CartanMatrix.A 1).ToLieAlgebra ℚ) (v w : Fin 2 → ℚ) :
    square x (PiTensorProduct.tprod ℚ ![v, w]) =
      PiTensorProduct.tprod ℚ ![standard x v, w] + PiTensorProduct.tprod ℚ ![v, standard x w] := by
  rw [tensorProduct_tprod, Fin.sum_univ_two]
  congr 2 <;> funext i <;> fin_cases i <;> rfl

/-- In the square of the standard representation of `sl₂` the antisymmetric tensor is a highest
weight vector of weight `0`. -/
theorem antisymmetric_mem :
    PiTensorProduct.tprod ℚ ![![1, 0], ![0, 1]] - PiTensorProduct.tprod ℚ ![![0, 1], ![1, 0]] ∈
      highestWeightVectors square 0 := by
  have hz : ∀ v : Fin 2 → ℚ, PiTensorProduct.tprod ℚ ![![0, 0], v] = 0 ∧
      PiTensorProduct.tprod ℚ ![v, ![0, 0]] = 0 := fun v =>
    ⟨(PiTensorProduct.tprod ℚ).map_coord_zero 0 (by simp),
      (PiTensorProduct.tprod ℚ).map_coord_zero 1 (by simp)⟩
  have hn : ∀ v : Fin 2 → ℚ,
      PiTensorProduct.tprod ℚ ![![0, -1], v] = -PiTensorProduct.tprod ℚ ![![0, 1], v] ∧
        PiTensorProduct.tprod ℚ ![v, ![0, -1]] = -PiTensorProduct.tprod ℚ ![v, ![0, 1]] :=
    fun v => by
    have h0 := (PiTensorProduct.tprod ℚ).map_update_neg ![![0, 1], v] 0 ![0, 1]
    have h1 := (PiTensorProduct.tprod ℚ).map_update_neg ![v, ![0, 1]] 1 ![0, 1]
    have hu : ∀ x y z : Fin 2 → ℚ, Function.update ![x, y] 0 z = ![z, y] ∧
        Function.update ![x, y] 1 z = ![x, z] := fun x y z => by
      constructor <;> funext i <;> fin_cases i <;> rfl
    have h2 : -(![0, 1] : Fin 2 → ℚ) = ![0, -1] := by simp
    rw [(hu _ _ _).1, (hu _ _ _).1, h2] at h0
    rw [(hu _ _ _).2, (hu _ _ _).2, h2] at h1
    exact ⟨h0, h1⟩
  refine (mem_iff _ _ _).2 fun i => ?_
  simp only [map_sub, square_tprod, standard_e_apply, standard_h_apply]
  simp [hz, hn]

/-- But neither of its two terms is one. -/
theorem tprod_notMem (μ : ℚ) :
    PiTensorProduct.tprod ℚ ![![1, 0], ![0, 1]] ∉ highestWeightVectors square fun _ => μ := by
  intro H
  have h := ((mem_iff _ _ _).1 H 0).1
  rw [square_tprod, standard_e_apply, standard_e_apply,
    (PiTensorProduct.tprod ℚ).map_coord_zero 0 (by simp), zero_add] at h
  have h3 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
    fun _ => LinearMap.proj (0 : Fin 2))) h
  simp at h3

end Published2.HighestWeightVectors.Sanity
