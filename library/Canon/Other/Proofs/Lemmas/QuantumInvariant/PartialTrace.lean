import Canon.Other.Proofs.QuantumInvariant.PartialTrace

/-!
# Properties of the partial trace

The partial trace of `p ⊗ q` is `tr q • p`; the whole trace is the trace of the partial trace; the
partial trace commutes with what acts on the remaining factor alone.
-/

open TensorProduct

namespace Canon

variable {k M M' N : Type*} [CommRing k]
  [AddCommGroup M] [Module k M] [Module.Free k M] [Module.Finite k M]
  [AddCommGroup M'] [Module k M'] [Module.Free k M'] [Module.Finite k M']
  [AddCommGroup N] [Module k N] [Module.Free k N] [Module.Finite k N]

@[simp]
theorem partialTraceRight_map (p : Module.End k M) (q : Module.End k N) :
    partialTraceRight (TensorProduct.map p q) = LinearMap.trace k N q • p := by
  have h : (homTensorHomEquiv k M N M N).symm (TensorProduct.map p q) = p ⊗ₜ q := by
    rw [LinearEquiv.symm_apply_eq]
    simp [homTensorHomMap_apply]
  simp [partialTraceRight, h]

/-- To prove a property, closed under sums, of every endomorphism of `M ⊗ N` it is enough to
prove it of the maps `p ⊗ q`. -/
theorem endTensor_induction {C : Module.End k (M ⊗[k] N) → Prop} (G : Module.End k (M ⊗[k] N))
    (zero : C 0) (map : ∀ p q, C (TensorProduct.map p q))
    (add : ∀ F G, C F → C G → C (F + G)) : C G := by
  obtain ⟨x, rfl⟩ := (homTensorHomEquiv k M N M N).surjective G
  induction x with
  | zero => simpa using zero
  | tmul p q => simpa [homTensorHomMap_apply] using map p q
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

theorem partialTraceRight_mul_rTensor (G : Module.End k (M ⊗[k] N)) (F : Module.End k M) :
    partialTraceRight (G * LinearMap.rTensor N F) = partialTraceRight G * F := by
  induction G using endTensor_induction with
  | zero => simp
  | map p q =>
    rw [show TensorProduct.map p q * LinearMap.rTensor N F = TensorProduct.map (p * F) q from
      TensorProduct.ext' fun x y => by simp, partialTraceRight_map, partialTraceRight_map,
      smul_mul_assoc]
  | add G H hG hH => simp [add_mul, hG, hH]

theorem trace_rTensor_mul (F : Module.End k M) (G : Module.End k (M ⊗[k] N)) :
    LinearMap.trace k (M ⊗[k] N) (LinearMap.rTensor N F * G) =
      LinearMap.trace k M (F * partialTraceRight G) := by
  induction G using endTensor_induction with
  | zero => simp
  | map p q =>
    rw [show LinearMap.rTensor N F * TensorProduct.map p q = TensorProduct.map (F * p) q from
      TensorProduct.ext' fun x y => by simp, LinearMap.trace_tensorProduct']
    simp [mul_comm]
  | add G H hG hH => simp [mul_add, hG, hH]

theorem trace_eq_trace_partialTraceRight (G : Module.End k (M ⊗[k] N)) :
    LinearMap.trace k (M ⊗[k] N) G = LinearMap.trace k M (partialTraceRight G) := by
  have h := trace_rTensor_mul (1 : Module.End k M) G
  rwa [Module.End.one_eq_id, LinearMap.rTensor_id, ← Module.End.one_eq_id, ← Module.End.one_eq_id,
    one_mul, one_mul] at h

theorem partialTraceRight_congr_left (e : M ≃ₗ[k] M') (G : Module.End k (M ⊗[k] N)) :
    partialTraceRight ((TensorProduct.congr e (LinearEquiv.refl k N)).conj G) =
      e.conj (partialTraceRight G) := by
  induction G using endTensor_induction with
  | zero => simp
  | map p q =>
    have : (TensorProduct.congr e (LinearEquiv.refl k N)).conj (TensorProduct.map p q) =
        TensorProduct.map (e.conj p) q := by
      refine TensorProduct.ext' fun x y => ?_
      simp [LinearEquiv.conj_apply_apply]
    simp [this]
  | add G H hG hH => simp [hG, hH]

theorem partialTraceRight_assoc_lTensor (K : Module.End k (M' ⊗[k] N)) :
    partialTraceRight ((TensorProduct.assoc k M M' N).symm.conj (LinearMap.lTensor M K)) =
      LinearMap.lTensor M (partialTraceRight K) := by
  induction K using endTensor_induction with
  | zero => simp
  | map p q =>
    have : (TensorProduct.assoc k M M' N).symm.conj
        (LinearMap.lTensor M (TensorProduct.map p q)) =
        TensorProduct.map (LinearMap.lTensor M p) q := by
      refine TensorProduct.ext' fun x y => ?_
      induction x with
      | zero => simp
      | tmul a b => simp [LinearEquiv.conj_apply_apply]
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    simp [this]
  | add G H hG hH => simp [hG, hH]

end Canon
