import Canon.QuantumGroup.OqSL.VectorComodule
import Canon.QuantumGroup.OqSL.Sanity
import Canon.Lemmas.Comodule.Simple
import Mathlib

/-!
# Tests for the vector comodule of `O_q(SL_n)`

* It has dimension `n`, and its coaction on the standard basis is `e j ↦ ∑ i, e i ⊗ x i j`; on a
  general vector it is `v ↦ ∑ j, ∑ i, (v j • e i) ⊗ x i j`.
* The generators are its matrix coefficients, with the row index on the basis vector of the
  result.
* The standard basis vectors are weight vectors for the diagonal torus, `e j` of weight `d j`;
  so the coaction is not trivial for `n = 2`.
* For `n = 1` the coaction is trivial.
* For `q = 1` it is the vector representation of `SL_n`: a matrix `A` of determinant `1`, as a
  point of `O_1(SL_n)`, acts through the coaction by `v ↦ A v`.
* For every `q`, a linear functional `φ` on `O_q(SL_n)` acts through the coaction by the matrix
  `(φ (x i j))`. For `q = 1` and `n ≥ 1` the vector comodule is a simple object.
* Its character is `∑ i, x i i`: a linear functional `φ` acts with trace `φ (∑ i, x i i)`, and a
  point of the diagonal torus with trace `∑ j, d j`. A trace does not depend on the basis, so
  these two tests hold for every comodule isomorphic to the vector comodule, such as the one
  with the basis counted from the other end.
-/

namespace QuantumGroup.OqSL.VectorComoduleSanity

universe u

open QuantumGroup
open scoped TensorProduct

section General

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- The vector comodule has dimension `n`. -/
theorem finrank_vectorComodule : Module.finrank k (vectorComodule q n) = n := by
  show Module.finrank k (Fin n → k) = n
  simp

/-- The coaction on the standard basis: `e j ↦ ∑ i, e i ⊗ x i j`. -/
theorem coact_single (j : Fin n) :
    (vectorComodule q n).coact (Pi.single j 1) = ∑ i, Pi.single i (1 : k) ⊗ₜ[k] x i j :=
  vectorCoact_single q n j

theorem vectorCoact_apply (v : Fin n → k) :
    vectorCoact q n v = ∑ j, ∑ i, (v j • Pi.single i (1 : k)) ⊗ₜ[k] x i j := by
  have hv : v = ∑ j, v j • Pi.single j (1 : k) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, vectorCoact_single, Finset.smul_sum, TensorProduct.smul_tmul']

/-- The coaction on a vector with coordinates `v j`. -/
theorem coact_apply (v : Fin n → k) :
    (vectorComodule q n).coact v = ∑ j, ∑ i, (v j • Pi.single i (1 : k)) ⊗ₜ[k] x i j :=
  vectorCoact_apply q n v

/-- The generators are the matrix coefficients: the coefficient of `e i` in the coaction of
`e j` is `x i j`. -/
theorem coefficient_coact (i j : Fin n) :
    TensorProduct.lid k (OqSL k q n).1
        (LinearMap.rTensor (OqSL k q n).1 (LinearMap.proj i : (Fin n → k) →ₗ[k] k)
          ((vectorComodule q n).coact (Pi.single j 1))) = x i j := by
  rw [coact_single]
  simp [Pi.single_apply]

/-- The standard basis vector `e j` is a weight vector for the diagonal torus: under the point
`x i j ↦ δ i j * d i` given by a diagonal matrix of product `1`, the coaction multiplies `e j`
by `d j`. -/
theorem weight_single (d : Fin n → k) (hd : (List.ofFn d).prod = 1) (j : Fin n) :
    LinearMap.lTensor (Fin n → k)
        (lift (q := q) (fun i j => if i = j then d i else 0)
          (rel_diagonal q d (fun _ _ => mul_comm _ _) hd)).toLinearMap
        ((vectorComodule q n).coact (Pi.single j 1)) = Pi.single j 1 ⊗ₜ[k] d j := by
  rw [coact_single]
  simp [TensorProduct.tmul_ite]

end General

/-- For `n = 2` over `ℚ` the coaction is not the trivial one `v ↦ v ⊗ 1`. -/
theorem coact_ne_trivial (q : ℚˣ) :
    (vectorComodule q 2).coact (Pi.single 0 1) ≠ Pi.single 0 (1 : ℚ) ⊗ₜ[ℚ] 1 := by
  intro h
  have hd : (List.ofFn (![2, 2⁻¹] : Fin 2 → ℚ)).prod = 1 := by simp
  have h1 := weight_single q 2 _ hd 0
  rw [h] at h1
  have h2 := congrArg (fun t => TensorProduct.lid ℚ ℚ
    (LinearMap.rTensor ℚ (LinearMap.proj 0 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) t)) h1
  simp at h2

/-- For `n = 1` the coaction is trivial: `v ↦ v ⊗ 1`. -/
theorem coact_one {k : Type u} [Field k] (q : kˣ) (v : Fin 1 → k) :
    (vectorComodule q 1).coact v = v ⊗ₜ[k] 1 := by
  have hx : (x 0 0 : (OqSL k q 1).1) = 1 := by
    have h : qdet q (x : Fin 1 → Fin 1 → (OqSL k q 1).1) = 1 := qdet_x
    have h0 : inversions (id : Fin 1 → Fin 1) = 0 := by decide
    simpa [qdet, h0] using h
  have hv : v = v 0 • Pi.single 0 (1 : k) := by
    funext i
    rw [Subsingleton.elim i 0]
    simp
  rw [coact_apply]
  simp only [Fin.sum_univ_one, hx]
  rw [← hv]

/-- At `q = 1` the comodule is the vector representation of `SL_n`: a matrix `A` of determinant
`1`, read as the point `x i j ↦ A i j` of `O_1(SL_n)`, acts through the coaction by
`v ↦ A v`. -/
theorem lTensor_lift_coact_one {k : Type u} [Field k] (n : ℕ)
    (A : Matrix.SpecialLinearGroup (Fin n) k) (v : Fin n → k) :
    LinearMap.lTensor (Fin n → k)
        (lift (q := (1 : kˣ)) (fun i j => A i j)
          fun a b h => (Sanity.rel_one_iff_det (R := k) _).2 A.2 a b h).toLinearMap
        ((vectorComodule (1 : kˣ) n).coact v) = (A.1.mulVec v) ⊗ₜ[k] 1 := by
  rw [coact_apply]
  simp only [map_sum, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, lift_x]
  have hA : A.1.mulVec v = ∑ j, ∑ i, (A i j * v j) • Pi.single i (1 : k) := by
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
  rw [hA, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul, TensorProduct.smul_tmul (A.1 i j), smul_eq_mul, mul_one]

section Simple

open CategoryTheory

variable {k : Type u} [Field k]

/-- A linear functional `φ` on `O_q(SL_n)` acts on the vector comodule, through the coaction, by
the matrix with the entries `φ (x i j)`: `(id ⊗ φ) (coact v) = (φ (x i j)) v`. -/
theorem rid_lTensor_coact (q : kˣ) (n : ℕ) (φ : (OqSL k q n).1 →ₗ[k] k) (v : Fin n → k) :
    TensorProduct.rid k (Fin n → k)
        (φ.lTensor (Fin n → k) ((vectorComodule q n).coact v)) =
      (Matrix.of fun i j => φ (x i j)).mulVec v := by
  rw [coact_apply]
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_comm]

/-- The character of the vector comodule is `∑ i, x i i`: a linear functional `φ` on
`O_q(SL_n)` acts through the coaction by an endomorphism of trace `φ (∑ i, x i i)`. A trace does
not depend on a basis, so isomorphic comodules have the same character. -/
theorem trace_rid_lTensor_coact (q : kˣ) (n : ℕ) (φ : (OqSL k q n).1 →ₗ[k] k) :
    LinearMap.trace k (Fin n → k)
        ((TensorProduct.rid k (Fin n → k)).toLinearMap ∘ₗ φ.lTensor (Fin n → k) ∘ₗ
          (vectorComodule q n).coact) = φ (∑ i, x i i) := by
  have h : (TensorProduct.rid k (Fin n → k)).toLinearMap ∘ₗ φ.lTensor (Fin n → k) ∘ₗ
      (vectorComodule q n).coact = Matrix.toLin' (Matrix.of fun i j => φ (x i j)) :=
    LinearMap.ext fun v => rid_lTensor_coact q n φ v
  rw [h, Matrix.trace_toLin'_eq, Matrix.trace, map_sum]
  rfl

/-- The character of the vector comodule on the diagonal torus: the point `x i j ↦ δ i j * d i`
given by a diagonal matrix of product `1` acts through the coaction with trace `∑ j, d j`. -/
theorem trace_weight (q : kˣ) (n : ℕ) (d : Fin n → k) (hd : (List.ofFn d).prod = 1) :
    LinearMap.trace k (Fin n → k)
        ((TensorProduct.rid k (Fin n → k)).toLinearMap ∘ₗ
          (lift (q := q) (fun i j => if i = j then d i else 0)
            (rel_diagonal q d (fun _ _ => mul_comm _ _) hd)).toLinearMap.lTensor (Fin n → k) ∘ₗ
          (vectorComodule q n).coact) = ∑ j, d j := by
  rw [trace_rid_lTensor_coact, map_sum]
  simp

/-- At `q = 1` the vector comodule, the vector representation of `SL_n`, is a simple object of
the category of finite-dimensional comodules, for `n ≥ 1`: a subspace of `kⁿ` that is not zero
and is stable under the points `1 + E i j`, `i ≠ j`, of `SL_n` is the whole space. -/
theorem simple_one (n : ℕ) [NeZero n] : Simple (vectorComodule (1 : kˣ) n) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  have : Nontrivial (vectorComodule (1 : kˣ) n) :=
    (inferInstance : Nontrivial (Fin n → k))
  refine FDComod.simple_of_forall_act_stable _ fun W hW => ?_
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  refine Or.inr ?_
  obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).1 hbot
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := Function.ne_iff.1 hw0
  have hne : ∀ i, i ≠ j → (Pi.single i 1 : Fin n → k) ∈ W := by
    intro i hij
    have hdet : Matrix.det (Matrix.of fun a b => Matrix.transvection i j (1 : k) a b) = 1 :=
      Matrix.det_transvection_of_ne i j hij 1
    have h1 := hW (lift (q := (1 : kˣ)) (fun a b => Matrix.transvection i j (1 : k) a b)
      (fun a b h => (Sanity.rel_one_iff_det (R := k) _).2 hdet a b h)).toLinearMap w hwW
    rw [FDComod.act_apply] at h1
    have h2 := rid_lTensor_coact (1 : kˣ) n
      (lift (q := (1 : kˣ)) (fun a b => Matrix.transvection i j (1 : k) a b)
        (fun a b h => (Sanity.rel_one_iff_det (R := k) _).2 hdet a b h)).toLinearMap w
    have h3 : (Matrix.of fun a b =>
        (lift (q := (1 : kˣ)) (fun a b => Matrix.transvection i j (1 : k) a b)
          (fun a b h => (Sanity.rel_one_iff_det (R := k) _).2 hdet a b h)).toLinearMap
            (x a b)) = Matrix.transvection i j (1 : k) := by
      ext a b
      simp
    have h7 : (Matrix.transvection i j (1 : k)).mulVec w =
        w + w j • (Pi.single i 1 : Fin n → k) := by
      rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec_eq,
        one_mul]
    rw [h3, h7] at h2
    have h4 : w j • (Pi.single i 1 : Fin n → k) ∈ W := by
      have h5 := W.sub_mem h1 hwW
      rw [h2] at h5
      rwa [add_sub_cancel_left] at h5
    have h6 := W.smul_mem (w j)⁻¹ h4
    rwa [smul_smul, inv_mul_cancel₀ hj, one_smul] at h6
  have hself : (Pi.single j 1 : Fin n → k) ∈ W := by
    have h1 : w j • (Pi.single j 1 : Fin n → k) =
        w - ∑ i ∈ Finset.univ.erase j, w i • (Pi.single i 1 : Fin n → k) := by
      rw [eq_sub_iff_add_eq,
        Finset.add_sum_erase _ (fun i => w i • (Pi.single i 1 : Fin n → k)) (Finset.mem_univ j)]
      ext a
      simp [Finset.sum_apply, Pi.single_apply]
    have h2 : w j • (Pi.single j 1 : Fin n → k) ∈ W := by
      rw [h1]
      exact W.sub_mem hwW (W.sum_mem fun i hi => W.smul_mem _ (hne i (Finset.ne_of_mem_erase hi)))
    have h3 := W.smul_mem (w j)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hj, one_smul] at h3
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i, v i • (Pi.single i 1 : Fin n → k) := by
    ext a
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  refine W.sum_mem fun i _ => W.smul_mem _ ?_
  by_cases hij : i = j
  · rw [hij]
    exact hself
  · exact hne i hij

end Simple

end QuantumGroup.OqSL.VectorComoduleSanity
