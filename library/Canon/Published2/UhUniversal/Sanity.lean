import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Published2.UhUniversal

/-!
# Tests for the universal property of the h-adic quantum group
-/

namespace Published2.UhUniversal.Sanity

open QuantumGroup QuantumGroup.UhB PowerSeries

variable {I k B : Type*} [CommRing k] [Algebra ℚ k] [Ring B] [Algebra k⟦X⟧ B]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] {C : CartanDatum I} {t : k⟦X⟧} {e f h : I → B}

/-- The homomorphism has the given values at the generators. -/
theorem lift_generators (H' : SatisfiesRelations C t e f h) (i : I) :
    lift C t H' (E k C t i) = e i ∧ lift C t H' (F k C t i) = f i ∧ lift C t H' (H k C t i) = h i :=
  ⟨UhB.lift_E _ _ _ _ i, UhB.lift_F _ _ _ _ i, UhB.lift_H _ _ _ _ i⟩

/-- It is the only homomorphism with these values. -/
theorem eq_lift (H' : SatisfiesRelations C t e f h) (φ : UhB k C t →ₐ[k⟦X⟧] B)
    (hE : ∀ i, φ (E k C t i) = e i) (hF : ∀ i, φ (F k C t i) = f i)
    (hH : ∀ i, φ (H k C t i) = h i) : φ = lift C t H' :=
  hom_ext (fun i => (hE i).trans (lift_generators H' i).1.symm)
    (fun i => (hF i).trans (lift_generators H' i).2.1.symm)
    fun i => (hH i).trans (lift_generators H' i).2.2.symm

/-- The images of the generators under every homomorphism satisfy the relations. -/
theorem satisfiesRelations_algHom (φ : UhB k C t →ₐ[k⟦X⟧] B) :
    SatisfiesRelations C t (fun i => φ (E k C t i)) (fun i => φ (F k C t i))
      (fun i => φ (H k C t i)) where
  h_mul_h i j := by rw [← map_mul, H_mul_H, map_mul]
  h_e i j := by rw [← map_mul, ← map_mul, ← map_sub, H_mul_E_sub, map_zsmul]
  h_f i j := by rw [← map_mul, ← map_mul, ← map_sub, H_mul_F_sub, map_neg, map_zsmul]
  e_f i := by rw [← map_mul, ← map_mul, ← map_sub, E_mul_F_sub, map_cartan]
  e_f_of_ne i j hij := by rw [← map_mul, E_mul_F_of_ne k C t hij, map_mul]
  serre_e i j hij := by rw [← map_qSerre, qSerre_E k C t hij, map_zero]
  serre_f i j hij := by rw [← map_qSerre, qSerre_F k C t hij, map_zero]

/-- The relations hold when the evaluation of power series with coefficients in the free algebra
kills the relators of the quantum group. -/
theorem satisfiesRelations_iff :
    SatisfiesRelations C t e f h ↔ ∀ r ∈ relators k t C, preEval k e f h r = 0 := by
  refine ⟨fun H' => preEval_eq_zero_of_relations e f h H'.h_mul_h H'.h_e H'.h_f H'.e_f H'.e_f_of_ne
    H'.serre_e H'.serre_f, fun hr => ?_⟩
  have h1 := satisfiesRelations_algHom (UhB.lift k C t e f h hr)
  simpa only [UhB.lift_E, UhB.lift_F, UhB.lift_H] using h1

/-- The `2 × 2` matrices `E₁₂`, `E₂₁` and `diag(1, -1)` satisfy the relations of `𝔰𝔩₂`. -/
theorem satisfiesRelations_matrix (t : k⟦X⟧) :
    SatisfiesRelations (CartanDatum.typeA 1) t (fun _ => !![0, 1; 0, 0])
      (fun _ => !![0, 0; 1, 0]) fun _ => (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) :=
  satisfiesRelations_iff.2 (rankOne_relations k _ t)

/-- The homomorphism given by these matrices is the vector representation of `U_h(𝔰𝔩₂)`. It sends
the exponential `K = q ^ H` to `diag(q, q⁻¹)`. -/
theorem lift_matrix_K (t : k⟦X⟧) :
    lift (CartanDatum.typeA 1) t (satisfiesRelations_matrix t) (K k (CartanDatum.typeA 1) t 0).val =
      !![(q k t).val, 0; 0, (q k t)⁻¹.val] := by
  have h1 := rankOneRep_K k (CartanDatum.typeA 1) t 0
  rwa [show (CartanDatum.typeA 1).d 0 = 1 from rfl, pow_one] at h1

/-- The elements `0` satisfy the relations; the homomorphism is the counit. -/
theorem satisfiesRelations_zero :
    SatisfiesRelations C t (fun _ => 0) (fun _ => 0) (fun _ => (0 : B)) where
  h_mul_h i j := rfl
  h_e i j := by simp
  h_f i j := by simp
  e_f i := by
    rw [cartanSeries, map_mul, map_mul, cartanEval, Hadic.seriesEval_C, polyHom_X]
    simp only [zero_mul, sub_zero]
  e_f_of_ne i j _ := rfl
  serre_e i j _ := by simp [qSerre]
  serre_f i j _ := by simp [qSerre]

/-- The elements `1`, `0` and `0` do not: `e i` has not the weight `α_i`. -/
theorem not_satisfiesRelations [Nontrivial B] [Nonempty I] :
    ¬ SatisfiesRelations C t (fun _ => 1) (fun _ => 0) (fun _ => (0 : B)) := by
  intro H'
  obtain ⟨i⟩ := ‹Nonempty I›
  have h1 := H'.h_e i i
  rw [zero_mul, mul_zero, sub_zero, C.cartan_diag, zsmul_one] at h1
  have h2 : (PowerSeries.C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) * 2 = 1 := by
    rw [← map_ofNat (PowerSeries.C (R := k)) 2, ← map_mul, ← map_ofNat (algebraMap ℚ k) 2,
      ← map_mul]
    norm_num
  have h3 := congrArg (algebraMap k⟦X⟧ B) h2
  rw [map_mul, map_ofNat, map_one, show (2 : B) = 0 by exact_mod_cast h1.symm, mul_zero] at h3
  exact zero_ne_one h3

end Published2.UhUniversal.Sanity
