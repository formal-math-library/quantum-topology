/-
Tests for the automorphisms of an enveloping algebra over the simple reflections.
-/
import Canon.Published3.QuantumGroup.ReflectionAutomorphism

/-!
# Tests for the lifts of the simple reflections

* The automorphisms `exp (ad e_i)` and `exp (-ad f_i)` are given by their series (`expAdE_apply`,
  `expAdF_symm_apply`).
* The values of the automorphism on `e_i`, on `f_i` and on the `h_j`, where it is the simple
  reflection (`reflectionAutomorphism_generators`), and on `e_j` for a neighbour `j` of `i` in the
  simply laced case (`reflectionAutomorphism_neighbour`).
* The example of `𝔰𝔩₂` (`reflectionAutomorphism_vectorRep`).
-/

noncomputable section

namespace Published3

open QuantumGroup QuantumGroup.ReductiveDatum.lieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k : Type*) [Field k] [CharZero k] {I : Type*} [DecidableEq I] (C : CartanDatum I) (i : I)

/-- The series of `exp (ad e_i)`. -/
theorem expAdE_apply {y : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan)} {N : ℕ}
    (hN : (LieAlgebra.ad k _ (UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i)) ^ N) y = 0) :
    expAdE k C i y = ∑ n ∈ Finset.range N, (n.factorial : k)⁻¹ •
      (LieAlgebra.ad k _ (UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i)) ^ n) y :=
  expAd_apply k _ hN

/-- The series of `exp (-ad f_i)`. -/
theorem expAdF_symm_apply {y : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan)}
    {N : ℕ}
    (hN : (LieAlgebra.ad k _ (UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i)) ^ N) y = 0) :
    (expAdF k C i).symm y = ∑ n ∈ Finset.range N, ((-1) ^ n * (n.factorial : k)⁻¹) •
      (LieAlgebra.ad k _ (UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i)) ^ n) y :=
  expAd_symm_apply k _ hN

/-- The values of the automorphism on the Chevalley generators of the index `i` and on the `h_j`. -/
theorem reflectionAutomorphism_generators :
    reflectionAutomorphism k C i (UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i)) =
        -UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i) ∧
      reflectionAutomorphism k C i (UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i)) =
        -UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i) ∧
      ∀ j, reflectionAutomorphism k C i (UniversalEnvelopingAlgebra.ι k (serreH k C.cartan j)) =
        UniversalEnvelopingAlgebra.ι k (serreH k C.cartan j) -
          C.cartan j i • UniversalEnvelopingAlgebra.ι k (serreH k C.cartan i) :=
  exp_exp_exp_generators k (ChevalleySerre.isChevalleyFamily k C) i _ _

/-- For neighbours `i` and `j` in the simply laced case the value at `e_j` is `[e_i, e_j]`. -/
theorem reflectionAutomorphism_neighbour {i j : I} (hij : C.cartan i j = -1) :
    reflectionAutomorphism k C i (UniversalEnvelopingAlgebra.ι k (serreE k C.cartan j)) =
      UniversalEnvelopingAlgebra.ι k ⁅serreE k C.cartan i, serreE k C.cartan j⁆ :=
  (exp_exp_exp_apply_e k (ChevalleySerre.isChevalleyFamily k C) hij _ _).trans
    ((LieHom.map_lie _ _ _).trans (LieRing.of_associative_ring_bracket _ _)).symm

/-- **The example of `𝔰𝔩₂`**: in the vector representation the automorphism is the conjugation by
the matrix `exp e · exp (-f) · exp e` with the rows `(0, 1)` and `(-1, 0)`. -/
theorem reflectionAutomorphism_vectorRep :
    ∃ (C : CartanDatum Unit)
      (φ : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k]
        Matrix (Fin 2) (Fin 2) k),
      φ (UniversalEnvelopingAlgebra.ι k (serreE k C.cartan ())) = !![0, 1; 0, 0] ∧
      φ (UniversalEnvelopingAlgebra.ι k (serreF k C.cartan ())) = !![0, 0; 1, 0] ∧
      ∀ u, φ (reflectionAutomorphism k C () u) * !![0, 1; -1, 0] = !![0, 1; -1, 0] * φ u := by
  obtain ⟨C, φ, hE, hF, hH⟩ := ChevalleySerre.exists_vectorRep k
  refine ⟨C, φ, hE, hF, fun u => ?_⟩
  obtain ⟨h1, h2, h3⟩ := reflectionAutomorphism_generators k C ()
  have hu : u ∈ Algebra.adjoin k _ := ChevalleySerre.adjoin_eq_top k C ▸ Algebra.mem_top
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · change φ (reflectionAutomorphism k C () (UniversalEnvelopingAlgebra.ι k _)) * _ =
        _ * φ (UniversalEnvelopingAlgebra.ι k _)
      rw [h1, map_neg, hE, hF]
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    · change φ (reflectionAutomorphism k C () (UniversalEnvelopingAlgebra.ι k _)) * _ =
        _ * φ (UniversalEnvelopingAlgebra.ι k _)
      rw [h2, map_neg, hE, hF]
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    · change φ (reflectionAutomorphism k C () (UniversalEnvelopingAlgebra.ι k _)) * _ =
        _ * φ (UniversalEnvelopingAlgebra.ι k _)
      rw [h3, C.cartan_diag, map_sub, map_zsmul, hH]
      ext a b
      fin_cases a <;> fin_cases b <;> simp
      all_goals norm_num
  | algebraMap r => rw [AlgEquiv.commutes, AlgHom.commutes, Algebra.commutes]
  | add u v _ _ hu hv => rw [map_add, map_add, map_add, add_mul, hu, hv, mul_add]
  | mul u v _ _ hu hv => rw [map_mul, map_mul, map_mul, mul_assoc, hv, ← mul_assoc, hu, mul_assoc]

end Published3

end
