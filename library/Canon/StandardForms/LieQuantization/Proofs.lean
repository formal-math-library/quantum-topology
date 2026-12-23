import Canon.StandardForms.LieQuantization.Statements
import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.Quantization.QuasitriangularBialgebra
import Canon.Lemmas.Quantization.TwistElement
import Canon.Lemmas.StandardForms.LieQuantization.Limit
import Canon.Lemmas.StandardForms.LieQuantization.Triangular

/-!
# Quantisation of quasitriangular Lie bialgebras: proof

A Drinfeld associator over the ground field gives a twist `G` of `U(g)⟦h⟧`; the twisted
coproduct with the undeformed multiplication and the series `R = G₂₁ exp(h t / 2) G⁻¹`, for
`t = r + r₂₁`, is the quantisation, and for `t = 0` its flip is the inverse of `R`.
-/

noncomputable section

universe u v

open scoped TensorProduct

namespace StandardForms

namespace LieQuantization

/-- Proof of `exists_quasitriangular_quantization`.

Route: the Lie bialgebra is `LieAlgebra.exists_lieBialgebra_coboundaryCobracket`, the associator
`Associator.exists_isDrinfeldAssociator_one_of_algebra`, the twist `LieBialgebra.exists_twist`
(dimodules in place of the double and its Verma modules, so no finiteness of `g` is used), the
quantisation `UniversalEnvelopingAlgebra.exists_queAlgebra_comul` with
`UniversalEnvelopingAlgebra.twistComulSeries_one_sub`, the R-matrix
`UniversalEnvelopingAlgebra.isQuasitriangular_twistRSeries`. Added: the antipode modulo `h` is
`antipode_zero`, the limit at any lift `coeff_one_comul_sub_comm`, and triangularity
`seriesProd_comm_twistRSeries_zero`. -/
theorem exists_quasitriangular_quantization_proved (k : Type u) [Field k] [CharZero k]
    (g : Type v) [LieRing g] [LieAlgebra k g] (r : g ⊗[k] g)
    (hr : LieAlgebra.IsClassicalYangBaxter k r)
    (hinv : ∀ x : g, ⁅x, r + TensorProduct.comm k g g r⁆ = 0) :
    ∃ B : LieBialgebra k g, (∀ x : g, B.cobracket x = ⁅x, r⁆) ∧
      let U := UniversalEnvelopingAlgebra k g
      ∃ j : g →ₗ[k] U, (∀ x : g, j x = UniversalEnvelopingAlgebra.ι k x) ∧
        ∃ (A : QUEAlgebra k g) (R : ℕ → U ⊗[k] U),
        (A.mul = Pi.single 0 (LinearMap.mul' k U) ∧
          A.unit = Pi.single 0 (Algebra.linearMap k U) ∧
          ∀ x : g, A.antipode 0 (j x) = -j x) ∧
        (A.IsQuantization B.cobracket ∧
          ∀ (x : g) (X : ℕ → U), X 0 = j x →
            let D : ℕ → U ⊗[k] U := fun n =>
              (∑ p ∈ Finset.antidiagonal n, A.comul p.1 (X p.2)) -
                TensorProduct.comm k U U (∑ p ∈ Finset.antidiagonal n, A.comul p.1 (X p.2))
            D 0 = 0 ∧ D 1 = TensorProduct.map j j (B.cobracket x)) ∧
        A.IsQuasitriangular R ∧
        (R 0 = 1 ∧ R 1 = TensorProduct.map j j r) ∧
        (r + TensorProduct.comm k g g r = 0 → IsTriangular A R) := by
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  obtain ⟨B, hB⟩ := LieAlgebra.exists_lieBialgebra_coboundaryCobracket r hr hinv
  have ht : LieAlgebra.IsSymmInvariantTensor k (r + TensorProduct.comm k g g r) :=
    ⟨by rw [map_add, ← LinearEquiv.trans_apply, TensorProduct.comm_trans_comm,
      LinearEquiv.refl_apply, add_comm], hinv⟩
  obtain ⟨Φ, hΦ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra k
  obtain ⟨G, htw, hG, hl, hr', hR⟩ := LieBialgebra.exists_twist hB hr hinv ⟨Φ, hΦ⟩
  have hassoc := hΦ.isAlgAssociator_eval ht
  obtain ⟨A, hA1, hA2, hA3⟩ :=
    UniversalEnvelopingAlgebra.exists_queAlgebra_comul G hG hl hr' hassoc.invariant htw
  have hU := UniversalEnvelopingAlgebra.isQuasitriangular_twistRSeries G ht hassoc htw hG A
    hA1 hA2 hA3
  have hq : A.IsQuantization B.cobracket := by
    refine LinearMap.ext fun x => ?_
    simp only [QUEAlgebra.cobracket, hA3, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearEquiv.coe_coe, LieHom.coe_toLinearMap, hB]
    exact UniversalEnvelopingAlgebra.twistComulSeries_one_sub G hG ht.2 hR x
  refine ⟨B, hB, _, fun x => rfl, A, fun n => PowerSeries.coeff n
    (UniversalEnvelopingAlgebra.twistRSeries G (r + TensorProduct.comm k g g r)),
    ⟨hA1, hA2, fun x => ?_⟩, ⟨hq, fun x X hX => ⟨?_, ?_⟩⟩, hU, ⟨hU.apply_zero, hR⟩, fun h => ?_⟩
  · rw [antipode_zero]
    change UniversalEnvelopingAlgebra.antipode k g _ = _
    simp [UniversalEnvelopingAlgebra.antipode, UniversalEnvelopingAlgebra.antipodeLieHom]
  · simp [comm_comul_zero]
  · exact (coeff_one_comul_sub_comm A X x hX).trans (congrArg (fun f => f x) hq)
  · refine ⟨hU, ?_⟩
    rw [h]
    exact seriesProd_comm_twistRSeries_zero G A hA1 hA2

end LieQuantization

end StandardForms

end
