/-
Proof of the theorem on the spectra of twisted transfer matrices.
-/
import Canon.Lemmas.FurtherTheory.TransferNaturality.Naturality
import Canon.Lemmas.GarsideBaxter.Transfer.SpectraAssembly
import Canon.Lemmas.GarsideBaxter.Transfer.SpectraSimple
import Canon.Lemmas.QuantumAffine.Borel.QuasiRMatrix
import Canon.Lemmas.QuantumAffine.Borel.RMatrixFamily
import Canon.QuantumGroup.TransferMatrixSpectra.Statements

/-!
# Spectra of transfer matrices

At a general point of the torus the eigenvalues of the transfer matrices of finite-dimensional
modules are the q-characters with `Y_{i,a}` replaced by ratios of Baxter's polynomials.

## Main results

* `QuantumGroup.QuantumAffine.transferMatrixSpectra_proved`.
-/

namespace QuantumGroup

open GarsideBaxter.Transfer
open scoped ModuleCat

namespace QuantumAffine

/-- **The spectra of transfer matrices (Frenkel–Hernandez).**

Route: Frenkel–Hernandez's deduction from Baxter's relation and polynomiality, with these lemmas
and departures.  The R-matrix exists and is unique by Lusztig's characterisation
(`existsUnique_quasiRMatrix`,
`existsUnique_isRMatrixFamily`).  Commutativity from q-characters is
`commute_transferMatrix_restrict`, and the highest ℓ-weight is `existsUnique_isHighestMonomial`.
Baxter's relation holds between q-characters by `Baxter.qCharacter_baxter`, fed by the shape
`Prefundamental.exists_eq_mul_constantLWeight` of the ℓ-weights of `L^+_{i,a}`, hence between
transfer coefficients, as these are additive and multiplicative (`transferCoefficient_eq_sum`,
`transferCoefficient_tensor`); read between eigenvalues on a common eigenvector it is `tq_eigen`,
and the factor `q_i^{ht_i} a_i u_i` is `exp_weightPairing_single_eq`.  Polynomiality is
`exists_polynomial_eigen_prefundamental`, by cyclicity of the highest tensor in place of the
grading of `L^+_{i,a}`, with `f_i` identified by `thetaMode_prefundamental_top`.  The degree comes
from the behaviour at infinity on fundamental modules (`natDegree_eq_height`) in place of that
grading, so polynomiality is used on simple modules only
(`exists_baxterPolynomials_simple`): systems of eigenvalues descend to composition factors
(`exists_factor_isEigenSystem`), whose monomials are `m ∏ A^{-1}` by Frenkel–Mukhin
(`exists_isHighestMonomial_factor`, `baxterSeries_sub_aProduct`).  The source keeps `u` formal; the
passage to numeric `u` off a hypersurface is added
(`exists_mvPolynomial_forall_spectrum`, by integral extensions and the Nullstellensatz).

Catalogue: qt-thm-w-frenkelreshetikhin-conjecture-on-transfer-matrix -/
theorem transferMatrixSpectra_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (q : ℂˣ)
    (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q) (h : ℂ) (hh : Complex.exp h = q) :
    (∃! Θ, IsQuasiRMatrix C q Θ) ∧ (∃! R, IsRMatrixFamily C q h R) ∧
    ∀ W : TypeOneModule C q, IsTensorOfSimples C q W →
      (∀ (u : I → ℂˣ) (V V' : TypeOneModule C q) (m m' : ℕ),
        Commute ((transferMatrix C q hh (Borel.restrict C q V) u m).1 W)
          ((transferMatrix C q hh (Borel.restrict C q V') u m').1 W) ∧
        ∀ (y : I → ℤ), ∀ w ∈ weightSpace C q W y,
          (transferMatrix C q hh (Borel.restrict C q V) u m).1 W w ∈ weightSpace C q W y) ∧
      (∃! top : (I → ℤ) × (I × ℂˣ →₀ ℤ), IsHighestMonomial C q W top.1 top.2) ∧
      ∀ (ω : I → ℤ) (top : I × ℂˣ →₀ ℤ), IsHighestMonomial C q W ω top →
        ∃ P : MvPolynomial I ℂ, P ≠ 0 ∧ ∀ u : I → ℂˣ,
          MvPolynomial.eval (fun i => (u i : ℂ)) P ≠ 0 →
          ∀ (y : I → ℤ) (ht : I → ℕ), (∀ j, ω j - y j = ∑ i, C.cartan j i * (ht i : ℤ)) →
          ∀ (μ : TypeOneModule C q → ℕ → ℂ) (w : W), w ≠ 0 → w ∈ weightSpace C q W y →
            (∀ V m, w ∈ Module.End.maxGenEigenspace
              ((transferMatrix C q hh (Borel.restrict C q V) u m).1 W) (μ V m)) →
            ∃ Q : I → Polynomial ℂ, (∀ i, (Q i).coeff 0 = 1 ∧ (Q i).natDegree = ht i) ∧
              ∀ V : TypeOneModule C q,
                HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk (μ V)) =
                  (qCharacter C q V).coeff.sum fun mon c => (c : LaurentSeries ℂ) *
                    mon.prod fun x e =>
                      (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C
                          (((q : ℂ) ^ C.d x.1) ^ ht x.1 *
                            Complex.exp (-h * (weightPairing C (Pi.single x.1 1) ω : ℂ)) *
                            (u x.1 : ℂ))) *
                        HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale
                          ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹)
                          ((Q x.1 : PowerSeries ℂ) * baxterSeries C q top x.1)) /
                        HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.rescale
                          ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)
                          ((Q x.1 : PowerSeries ℂ) * baxterSeries C q top x.1))) ^ e := by
  obtain ⟨hfin, hsimple, i₁, hi₁⟩ := hC
  have hcoprime : Finset.univ.gcd C.d = 1 :=
    Nat.dvd_one.1 (hi₁ ▸ Finset.gcd_dvd (Finset.mem_univ i₁))
  obtain ⟨e₀, f₀, hΘ⟩ := exists_isRaisingIntertwiner_quasiRMatrix
    (existsUnique_quasiRMatrix hfin hsimple hq).exists
  simp only [FurtherTheory.TransferNaturality.transferMatrix_eq_torusSum]
  refine ⟨existsUnique_quasiRMatrix hfin hsimple hq,
    existsUnique_isRMatrixFamily hfin hsimple hq hh, fun W hW =>
    ⟨fun u V V' m m' => ⟨commute_transferMatrix_restrict hfin hsimple hq hΘ h W V V' u m m',
      fun _ _ hw => transferMatrix_restrict_mem_weightSpace V hq hΘ h W u m hw⟩,
    existsUnique_isHighestMonomial hfin hsimple hq hW, fun ω top htop => ?_⟩⟩
  let Ω := AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))
  obtain ⟨v, hvinj, hv⟩ := exists_genericPoint_seriesField hfin
    (IsScalarTower.toAlgHom ℂ (MvPowerSeries I ℂ) Ω) (by
      rw [IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_eq (MvPowerSeries I ℂ)
        (FractionRing (MvPowerSeries I ℂ)) Ω, RingHom.coe_comp]
      exact (RingHom.injective _).comp (IsFractionRing.injective _ _))
  choose L hL _ using fun i a =>
    GarsideBaxter.Prefundamental.exists_prefundamental hfin hsimple hq i a 1
  obtain ⟨P, hP, hPu⟩ := exists_mvPolynomial_forall_spectrum_of_simple hfin hsimple hq hcoprime hh
    hΘ (IsScalarTower.toAlgHom ℂ (MvPowerSeries I ℂ) Ω) hvinj hv L hL
    (fun _ hS _ _ htop' _ _ hht _ b _ bz => exists_baxterPolynomials_simple hfin hsimple hcoprime hq
      hh hΘ _ hvinj hv L hL hS htop' hht b bz) hW htop
  refine ⟨P, hP, fun u hu y ht hht μ w hw0 hw hμ => ?_⟩
  obtain ⟨Q, hQ, hid⟩ := hPu u hu y ht hht μ w hw0 hw hμ
  exact ⟨Q, hQ, fun V => (hid V).trans (spectrumSeries_complex ht (fun i => (u i : ℂ)) Q V)⟩

end QuantumAffine

end QuantumGroup
