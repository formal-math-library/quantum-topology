/-
A braid word read on one more strand, and the closure of the added strand.
-/
import Canon.Lemmas.YangBaxter.OpenStrand
import Canon.Models.TuraevBraid.Markov

/-!
# A strand added on the right of a braid word

A braid word on `n + 1` strands is also a word on `n + 2` strands, in the same generators.  On
the tensor power `V^{⊗(n+2)}` it then acts by its operator on the first `n + 1` factors and by
the identity on the last one, and the partial trace over the last factor closes the added
strand.

* `AkutsuDeguchiOhtsukiFreeStrand.braidWordHom_map_castSucc`: the operator of the word on `n + 2` strands.
* `AkutsuDeguchiOhtsukiFreeStrand.partialTrace_braidWordHom_map_castSucc`: the partial trace over the last factor of
  this operator composed with a tensor product of endomorphisms.
-/

open TensorProduct

namespace AkutsuDeguchiOhtsukiFreeStrand

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A braid word on `n + 1` strands, read on `n + 2` strands, acts on `V^{⊗(n+2)}` by its
operator on the first `n + 1` tensor factors and by the identity on the last one. -/
theorem braidWordHom_map_castSucc (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (n : ℕ)
    (x : FreeGroup (Fin n)) :
    QuantumGroup.braidWordHom c (n + 2) (FreeGroup.map Fin.castSucc x) =
      TuraevBraid.extendRight n (QuantumGroup.braidWordHom c (n + 1) x) := by
  have h : (QuantumGroup.braidWordHom c (n + 2)).comp (FreeGroup.map Fin.castSucc) =
      (TuraevBraid.extendRight n).comp (QuantumGroup.braidWordHom c (n + 1)) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    show QuantumGroup.braidGeneratorAction c (n + 2) (i.castSucc : Fin (n + 2 - 1)) =
      TuraevBraid.extendRight n (QuantumGroup.braidGeneratorAction c (n + 1) i)
    refine LinearEquiv.ext fun v => ?_
    obtain ⟨u, rfl⟩ := (TensorPower.mulEquiv (R := K) (M := V) (n := n + 1) (m := 1)).surjective v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul y z =>
      rw [TuraevBraid.extendRight_mulEquiv]
      exact TuraevBraid.braidGeneratorAction_castSucc_mulEquiv c i y z
  exact DFunLike.congr_fun h x

/-- The operator `e ⊗ id` on `V^{⊗(n+2)}`, for an automorphism `e` of `V^{⊗(n+1)}`, is `e ⊗ id`
on `V^{⊗(n+1)} ⊗ V` carried along the splitting of the last factor. -/
theorem extendRight_toLinearMap (n : ℕ) (e : ⨂[K]^(n + 1) V ≃ₗ[K] ⨂[K]^(n + 1) V) :
    (TuraevBraid.extendRight n e).toLinearMap =
      (TuraevBraid.lastSplit (n + 1)).conj (e.toLinearMap.rTensor V) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := (TuraevBraid.lastSplit (K := K) (V := V) (n + 1)).surjective v
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul y z =>
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, TuraevBraid.lastSplit_tmul, TuraevBraid.lastSplit_tmul,
      TuraevBraid.extendRight_mulEquiv]
    rfl

variable [FiniteDimensional K V]

/-- Closing the last strand of a braid word that does not touch it: the partial trace over the
last tensor factor of the operator of the word on `n + 2` strands composed with
`F_0 ⊗ ⋯ ⊗ F_(n+1)` is `tr F_(n+1)` times the operator of the word on `n + 1` strands composed
with `F_0 ⊗ ⋯ ⊗ F_n`. -/
theorem partialTrace_braidWordHom_map_castSucc (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (n : ℕ)
    (x : FreeGroup (Fin n)) (F : Fin (n + 2) → Module.End K V) :
    TensorPower.partialTrace (n + 1)
        ((QuantumGroup.braidWordHom c (n + 2) (FreeGroup.map Fin.castSucc x)).toLinearMap ∘ₗ
          PiTensorProduct.map F) =
      LinearMap.trace K V (F (Fin.last (n + 1))) •
        ((QuantumGroup.braidWordHom c (n + 1) x).toLinearMap ∘ₗ
          PiTensorProduct.map fun i : Fin (n + 1) => F i.castSucc) := by
  rw [braidWordHom_map_castSucc, extendRight_toLinearMap, ← Module.End.mul_eq_comp,
    TuraevBraid.tensorPower_partialTrace_rTensor_mul, OpenStrand.tensorPower_partialTrace_map,
    mul_smul_comm]
  rfl

end AkutsuDeguchiOhtsukiFreeStrand
