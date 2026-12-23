/-
The comparison of trisection and dichromatic invariants from its topological input.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Hopf.FDRep.InductionOpmonoidal
import Canon.Lemmas.HandleCalculus.CCC.AlgebraRoot
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.QuantumInvariant.Dichromatic
import Canon.Trisection.Manifold

/-!
# The manifold-free clauses of the comparison

The comparison of the two invariants in `Trisection.invariantValue_doubleTriplet_eq_dichromatic`
is reduced to facts about diagrams: they have codes and the expected Euler characteristic, and
the bracket of every code is the normalised multiple of every value of the dichromatic invariant.

## Main results

* `HandleCalculus.invariantValue_eq_of_bracket`: the scaling, for one morphism and one diagram.
* `HandleCalculus.dichromatic_comparison_of_bracket`: the clause about one manifold.
* `HandleCalculus.rpow_eq_one_of_mulTrace_eq_one`: the factor of a universal R-matrix is one.
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff TensorProduct

namespace HandleCalculus

/-- If the bracket of every code of `T` is `D^(g + j) d^(g - j) m^j` times `z'`, then the trisection
invariant is `(D m / d)^((3 j - g) / 3)` times `z'`. -/
theorem invariantValue_eq_of_bracket {H K : Type} [Ring H] [HopfAlgebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] [Ring K] [HopfAlgebra ℂ K]
    [FiniteDimensional ℂ K] [IsSemisimpleRing K] (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K) {e : H}
    (hl : Hopf.IsLeftIntegral ℂ e) (hr : Hopf.IsRightIntegral ℂ e)
    (hε : Coalgebra.counit (R := ℂ) e = 1) {m : ℕ} (hm : 0 < m)
    (hmc : LinearMap.trace ℂ K (LinearMap.mulLeft ℂ ((Module.finrank ℂ H : ℂ)⁻¹ •
      φ (Hopf.DrinfeldDouble.dualInclusion ℂ H (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H) *
        Hopf.DrinfeldDouble.inrBialgHom ℂ H e))) = (m : ℂ))
    (T : Trisection.Diagram) {j : ℕ} (hj : j ≤ T.genus) {z z' : ℂ}
    (hb : ∀ C : Trisection.Code T.genus, Trisection.IsCode T C →
      C.bracket (Hopf.doubleTriplet φ).pairAB (Hopf.doubleTriplet φ).pairBC
          (Hopf.doubleTriplet φ).pairCA =
        (Module.finrank ℂ H : ℂ) ^ (T.genus + j) * (Module.finrank ℂ K : ℂ) ^ (T.genus - j) *
          (m : ℂ) ^ j * z')
    (hz : Trisection.IsInvariantValue (Hopf.doubleTriplet φ).pairAB (Hopf.doubleTriplet φ).pairBC
      (Hopf.doubleTriplet φ).pairCA T z) :
    z = ((((Module.finrank ℂ H : ℝ) * (m : ℝ) / (Module.finrank ℂ K : ℝ)) ^
      ((3 * (j : ℝ) - T.genus) / 3) : ℝ) : ℂ) * z' := by
  obtain ⟨C, hC, rfl⟩ := (isInvariantValue_doubleTriplet_iff φ hl hr hε hm hmc T hj z).1 hz
  rw [hb C hC, mul_div_cancel_left₀]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (finrank_ne_zero ℂ H))
    (pow_ne_zero _ (finrank_ne_zero ℂ K))) (pow_ne_zero _ (Nat.cast_ne_zero.2 hm.ne'))

/-- The manifold-dependent clauses of the comparison for one morphism and one manifold follow
from the existence of a balanced diagram and of a dichromatic value, the codes and Euler
characteristic of the diagrams, and the values of the brackets. -/
theorem dichromatic_comparison_of_bracket {H K : Type} [Ring H] [HopfAlgebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] [Ring K] [HopfAlgebra ℂ K]
    [FiniteDimensional ℂ K] [IsSemisimpleRing K] (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K)
    (hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
      (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)))
    (hK : Hopf.IsPivotalElem ℂ (1 : K)) {e : H} (hl : Hopf.IsLeftIntegral ℂ e)
    (hr : Hopf.IsRightIntegral ℂ e) (hε : Coalgebra.counit (R := ℂ) e = 1) {r : ℝ}
    (hrc : (r : ℂ) = (Module.finrank ℂ H : ℂ) *
      LinearMap.trace ℂ K (LinearMap.mulLeft ℂ ((Module.finrank ℂ H : ℂ)⁻¹ •
        φ (Hopf.DrinfeldDouble.dualInclusion ℂ H (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H) *
          Hopf.DrinfeldDouble.inrBialgHom ℂ H e))) / (Module.finrank ℂ K : ℂ))
    (X : Manifold.OrientedManifold.{0} (𝓡 4))
    (hT : ∀ T : Trisection.Diagram, Trisection.IsDiagramOf T X →
        T.k 0 ≤ T.genus ∧ (∃ C : Trisection.Code T.genus, Trisection.IsCode T C) ∧
          AlgebraicTopology.eulerCharacteristic X.carrier =
            2 + (T.genus : ℤ) - T.k 0 - T.k 1 - T.k 2)
    (hV : letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
        (Hopf.FDRep.ribbonCategory hv).1.1
      letI : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
      ∀ (T : Trisection.Diagram) (C : Trisection.Code T.genus) (z : ℂ),
        Trisection.IsDiagramOf T X → Trisection.IsCode T C →
        Dichromatic.IsInvariant ℂ (Hopf.FDRep.ribbonCategory hv).1.2
          (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K)) X.carrier X.orientation z →
        C.bracket (Hopf.doubleTriplet φ).pairAB (Hopf.doubleTriplet φ).pairBC
            (Hopf.doubleTriplet φ).pairCA =
          (Module.finrank ℂ H : ℂ) ^ (T.genus + T.k 0) *
            (Module.finrank ℂ K : ℂ) ^ (T.genus - T.k 0) *
              LinearMap.trace ℂ K (LinearMap.mulLeft ℂ ((Module.finrank ℂ H : ℂ)⁻¹ •
                φ (Hopf.DrinfeldDouble.dualInclusion ℂ H
                    (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H) *
                  Hopf.DrinfeldDouble.inrBialgHom ℂ H e))) ^ T.k 0 * z)
    (T : Trisection.Diagram) (h01 : T.k 0 = T.k 1) (h12 : T.k 1 = T.k 2)
    (hTX : Trisection.IsDiagramOf T X) :
    letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
      (Hopf.FDRep.ribbonCategory hv).1.1
    letI : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
    (∃ z : ℂ, Trisection.IsInvariantValue (Hopf.doubleTriplet φ).pairAB
      (Hopf.doubleTriplet φ).pairBC (Hopf.doubleTriplet φ).pairCA T z) ∧
    ∀ z z' : ℂ, Trisection.IsInvariantValue (Hopf.doubleTriplet φ).pairAB
        (Hopf.doubleTriplet φ).pairBC (Hopf.doubleTriplet φ).pairCA T z →
      Dichromatic.IsInvariant ℂ (Hopf.FDRep.ribbonCategory hv).1.2
          (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K))
          X.carrier X.orientation z' →
        z = ((r ^ (((2 - AlgebraicTopology.eulerCharacteristic X.carrier : ℤ) : ℝ) / 3)
          : ℝ) : ℂ) * z' := by
  obtain ⟨m, hm, hmc⟩ := exists_pos_natCast_eq_mulTrace_map φ hl hε
  have hr' : r = (Module.finrank ℂ H : ℝ) * (m : ℝ) / (Module.finrank ℂ K : ℝ) := by
    apply Complex.ofReal_injective
    rw [hrc, hmc]
    norm_num
  obtain ⟨hj, ⟨C, hC⟩, hχ⟩ := hT T hTX
  refine ⟨⟨_, (isInvariantValue_doubleTriplet_iff φ hl hr hε hm hmc T hj _).2
    ⟨C, hC, rfl⟩⟩,
    fun z z' hz hz' => ?_⟩
  rw [invariantValue_eq_of_bracket φ hl hr hε hm hmc T hj
    (fun C' hC' => (hV T C' z' hTX hC' hz').trans (by rw [hmc])) hz, hr']
  congr 4
  rw [hχ, ← h12, ← h01]
  push_cast
  ring

/-- The number of the comparison is one when the trace form is one at the image of the integral of
the double, as it is for the morphism of a universal R-matrix; so the factor is one. -/
theorem rpow_eq_one_of_mulTrace_eq_one {H : Type} [Ring H] [HopfAlgebra ℂ H]
    [FiniteDimensional ℂ H] {r : ℝ}
    (hrc : (r : ℂ) = (Module.finrank ℂ H : ℂ) * 1 / (Module.finrank ℂ H : ℂ)) (x : ℝ) :
    ((r ^ x : ℝ) : ℂ) = 1 := by
  rw [mul_one, div_self (finrank_ne_zero ℂ H)] at hrc
  rw [Complex.ofReal_eq_one.1 hrc, Real.one_rpow, Complex.ofReal_one]

end HandleCalculus
