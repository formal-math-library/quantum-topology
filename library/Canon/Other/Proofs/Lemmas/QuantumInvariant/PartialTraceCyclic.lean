import Canon.Other.Proofs.Lemmas.QuantumInvariant.PartialTrace

/-!
# Cyclicity and coordinates of the partial trace

What acts on the remaining factor alone comes out of a partial trace, what acts on the traced
factor alone moves around it, and in a basis of the traced factor the partial trace is the sum of
the diagonal blocks.
-/

open TensorProduct

namespace Canon

variable {k M N : Type*} [CommRing k]
  [AddCommGroup M] [Module k M] [Module.Free k M] [Module.Finite k M]
  [AddCommGroup N] [Module k N] [Module.Free k N] [Module.Finite k N]

/-- What acts last on the remaining factor comes out on the left. -/
theorem partialTraceRight_rTensor_mul (F : Module.End k M) (G : Module.End k (M ⊗[k] N)) :
    partialTraceRight (LinearMap.rTensor N F * G) = F * partialTraceRight G := by
  induction G using endTensor_induction with
  | zero => simp
  | map p q =>
    rw [show LinearMap.rTensor N F * TensorProduct.map p q = TensorProduct.map (F * p) q from
      TensorProduct.ext' fun x y => by simp, partialTraceRight_map, partialTraceRight_map,
      mul_smul_comm]
  | add G H hG hH => simp [mul_add, hG, hH]

/-- What acts on the traced factor alone moves around the partial trace. -/
theorem partialTraceRight_lTensor_comm (q : Module.End k N) (G : Module.End k (M ⊗[k] N)) :
    partialTraceRight (LinearMap.lTensor M q * G) =
      partialTraceRight (G * LinearMap.lTensor M q) := by
  induction G using endTensor_induction with
  | zero => simp
  | map p r =>
    rw [show LinearMap.lTensor M q * TensorProduct.map p r = TensorProduct.map p (q * r) from
        TensorProduct.ext' fun x y => by simp,
      show TensorProduct.map p r * LinearMap.lTensor M q = TensorProduct.map p (r * q) from
        TensorProduct.ext' fun x y => by simp,
      partialTraceRight_map, partialTraceRight_map, LinearMap.trace_mul_comm]
  | add G H hG hH => simp [mul_add, add_mul, hG, hH]

/-- The partial trace is the sum of the diagonal blocks in a basis of the traced factor. -/
theorem partialTraceRight_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι k N)
    (G : Module.End k (M ⊗[k] N)) (v : M) :
    partialTraceRight G v =
      ∑ j, TensorProduct.rid k M ((b.coord j).lTensor M (G (v ⊗ₜ b j))) := by
  classical
  induction G using endTensor_induction with
  | map p q =>
    rw [partialTraceRight_map, LinearMap.smul_apply, LinearMap.trace_eq_matrix_trace k b,
      Matrix.trace, Finset.sum_smul]
    simp [LinearMap.toMatrix_apply]
  | add f g hf hg => simp [map_add, Finset.sum_add_distrib, hf, hg]
  | zero => simp

end Canon
