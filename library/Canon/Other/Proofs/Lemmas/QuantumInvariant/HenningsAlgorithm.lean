import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadCalculus
import Canon.Other.Proofs.QuantumInvariant.Hennings.BasePointEvaluation
import Canon.Other.Proofs.QuantumInvariant.Hennings.Basic

/-!
# The Hennings algorithm through ad-invariant evaluations

For an ad-invariant functional the evaluation from any base points is the evaluation on the
coinvariants, so the algorithm with a right integral `λ` gives the values of the left integral
`λ ∘ S` in the reverse structure.

## Main results

* `Canon.henningsBasePointEvaluation_eq_adInvariantEvaluation`: base points do not matter.
* `Canon.isHenningsAlgorithmValue_iff`: the algorithm as an ad-invariant evaluation.
* `Canon.henningsNormalisation_reverse`: the normalising factors agree.
-/

noncomputable section

open scoped TensorProduct
open HopfAlgebra

namespace Canon

open BeadCalculus

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

private theorem lift_readFrom (hv : IsRibbonElement R v) {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ)
    {n : ℕ} (b : Fin n → ℕ) (w : ⨂[k] _ : Fin n, TensorAlgebra k H) :
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap fun i =>
        χ ∘ₗ LinearMap.mulLeft k (antipode k (balancedElement hv)) ∘ₗ readFrom (b i)) w =
      PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap fun _ =>
          hχ.onCoinvariants)
        (PiTensorProduct.map (fun i => universalQuantumTrace k H ∘ₗ
          LinearMap.mulLeft k (antipode k (balancedElement hv)) ∘ₗ readFrom (b i)) w) := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r f => simp [IsAdInvariant.onCoinvariants_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For an ad-invariant functional the base points do not matter. -/
theorem henningsBasePointEvaluation_eq_adInvariantEvaluation (hv : IsRibbonElement R v)
    {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ) {κ : Type*}
    (d : SlicedTangle κ (SlicedTangle.NoCoupon κ) [] []) (b : Fin d.numComponents → ℕ) :
    henningsBasePointEvaluation hv χ d b = adInvariantEvaluation hv χ hχ d := by
  rw [adInvariantEvaluation, componentTensor_eq_readFrom hv d b, henningsBasePointEvaluation]
  exact lift_readFrom hv hχ b _

/-- Where `λ ∘ S` is ad-invariant, the values of the algorithm with the right integral `λ` are the
evaluations by `λ ∘ S` of the diagrams of the link in the reverse structure. -/
theorem isHenningsAlgorithmValue_iff (hv : IsRibbonElement R v) {lam : H →ₗ[k] k}
    (hχ : IsAdInvariant (lam ∘ₗ antipode k)) (L : SpatialFramedLink) (t : k) :
    IsHenningsAlgorithmValue hv lam L t ↔ IsRightIntegral lam ∧
      ∃ d : SlicedTangle Unit (SlicedTangle.NoCoupon Unit) [] [],
        d.linkDiagram.toUnorientedDiagram.RepresentsFramed L ∧
          adInvariantEvaluation hv.reverse (lam ∘ₗ antipode k) hχ d = t :=
  ⟨fun ⟨h, d, b, hd, e⟩ =>
    ⟨h, d, hd, (henningsBasePointEvaluation_eq_adInvariantEvaluation _ hχ d b).symm.trans e⟩,
    fun ⟨h, d, hd, e⟩ => ⟨h, d, fun _ => 0, hd,
      (henningsBasePointEvaluation_eq_adInvariantEvaluation _ hχ d _).trans e⟩⟩

/-- The normalising factor of `λ ∘ S` in the reverse structure is `λ(v) ^ σ₊ · λ(v⁻¹) ^ σ₋`. -/
theorem henningsNormalisation_reverse (hv : IsRibbonElement R v) (lam : H →ₗ[k] k)
    (L : SpatialFramedLink) :
    henningsNormalisation hv.reverse (lam ∘ₗ antipode k) L =
      lam v ^ L.sigmaPos * lam ((hv.isUnit.unit⁻¹ : Hˣ) : H) ^ L.sigmaNeg := by
  have e : ((hv.reverse.isUnit.unit⁻¹ : Hˣ) : H) = v :=
    Units.inv_eq_of_mul_eq_one_right hv.isUnit.val_inv_mul
  rw [henningsNormalisation, LinearMap.comp_apply, LinearMap.comp_apply, e, hv.antipode_eq,
    hv.reverse.antipode_eq]

end Canon

end
