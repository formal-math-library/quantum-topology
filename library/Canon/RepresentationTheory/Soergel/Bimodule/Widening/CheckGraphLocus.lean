import Canon.RepresentationTheory.Soergel.Bimodule


namespace CoxeterMatrix.Realization

open Module TensorProduct

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

theorem ker_productMap_polyAction (x : W) :
    RingHom.ker (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs x)) =
      Ideal.span (Set.range fun g : 𝓡 ↦ P.polyAction cs x g ⊗ₜ[k] (1 : 𝓡) - (1 : 𝓡) ⊗ₜ[k] g) := by
  set I := Ideal.span (Set.range fun g : 𝓡 ↦ P.polyAction cs x g ⊗ₜ[k] (1 : 𝓡) - (1 : 𝓡) ⊗ₜ[k] g)
  set φ := Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs x)
  have key : ∀ r : 𝓡 ⊗[k] 𝓡, r - φ r ⊗ₜ[k] (1 : 𝓡) ∈ I := fun r ↦ by
    induction r using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_tmul, sub_zero, zero_mem]
    | tmul f g =>
      have hg : P.polyAction cs x g ⊗ₜ[k] (1 : 𝓡) - (1 : 𝓡) ⊗ₜ[k] g ∈ I :=
        Ideal.subset_span ⟨g, rfl⟩
      have hg' : (1 : 𝓡) ⊗ₜ[k] g - P.polyAction cs x g ⊗ₜ[k] (1 : 𝓡) ∈ I := by
        rw [← neg_sub]
        exact I.neg_mem hg
      have e : f ⊗ₜ[k] (1 : 𝓡) * ((1 : 𝓡) ⊗ₜ[k] g - P.polyAction cs x g ⊗ₜ[k] (1 : 𝓡)) =
          f ⊗ₜ[k] g - (f * P.polyAction cs x g) ⊗ₜ[k] (1 : 𝓡) := by
        rw [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, mul_one]
      have hφ : φ (f ⊗ₜ[k] g) = f * P.polyAction cs x g :=
        Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
      rw [hφ, ← e]
      exact I.mul_mem_left _ hg'
    | add a b ha hb =>
      convert add_mem ha hb using 1
      rw [map_add, add_tmul]
      abel
  refine le_antisymm (fun r hr ↦ ?_) (Ideal.span_le.2 ?_)
  · rw [RingHom.mem_ker] at hr
    have := key r
    rwa [show φ r = 0 from hr, zero_tmul, sub_zero] at this
  · rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.id_apply, map_one,
      mul_one, one_mul, sub_self]

theorem graphLocus_eq_iUnion_zeroLocus (A : Set W) :
    P.graphLocus cs A = ⋃ x ∈ A, PrimeSpectrum.zeroLocus
      (Set.range fun g : 𝓡 ↦ P.polyAction cs x g ⊗ₜ[k] (1 : 𝓡) - (1 : 𝓡) ⊗ₜ[k] g) := by
  simp only [graphLocus, ker_productMap_polyAction, PrimeSpectrum.zeroLocus_span]

end CoxeterMatrix.Realization
