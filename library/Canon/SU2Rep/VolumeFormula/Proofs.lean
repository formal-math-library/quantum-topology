/-
The symplectic volume of the SU(2) character variety of a closed surface: proof.
-/
import Canon.SU2Rep.VolumeFormula.Statements
import Canon.Lemmas.SU2Rep.TangentMap
import Canon.Lemmas.WittenVolume.SU2Mass

/-!
# The volume of the moduli space of flat `SU(2)`-connections

Proof of `SU2Rep.liouvilleMeasure_univ_eq_zeta`.
-/

namespace SU2Rep

/-- The series of the degrees of `SU(2)` is the value of ζ at `2 g - 2`. -/
theorem tsum_sq_div_pow_eq_re_riemannZeta {g : ℕ} (hg : 2 ≤ g) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (2 * g) =
      (riemannZeta ((2 * g - 2 : ℕ) : ℂ)).re := by
  have hs : 1 < ((2 * g - 2 : ℕ) : ℂ).re := by
    rw [Complex.natCast_re, Nat.one_lt_cast]
    omega
  have hterm : ∀ n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ ((2 * g - 2 : ℕ) : ℂ) =
      ((((n + 1 : ℕ) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (2 * g) : ℝ) : ℂ) := by
    intro n
    have hne : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [Complex.cpow_natCast, show 2 * g = (2 * g - 2) + 2 by omega, pow_add]
    push_cast
    field_simp
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, funext hterm, ← Complex.ofReal_tsum,
    Complex.ofReal_re]

/-- **Witten's volume formula for `SU(2)`**: the symplectic volume of the moduli space of flat
`SU(2)`-connections on a closed surface of genus `g ≥ 2` is `2 ζ(2g-2) / (2π²)^(g-1)`.

Route: Witten, *On quantum gauge theories in two dimensions*, §4, in the finite dimensional form of
Liu, *Heat kernel and moduli space*: the push-forward of Haar measure under the product of
commutators is evaluated at the identity in two ways
(`SU2Rep.IsStandardGenerators.liouvilleMeasure_univ`).  By characters: Schur orthogonality gives
their averages, `WittenVolume.MatrixIrrep.integral_trace_commutatorMap`, which add up to the series
of `WittenVolume.tendsto_integral_approxUnit_commutatorMap`, a value of ζ by
`SU2Rep.tsum_sq_div_pow_eq_re_riemannZeta`; the theorem of Peter and Weyl is used in the form
`WittenVolume.functional_eq_zero_of_charMap`, and the irreducible representations of `SU(2)` are
`WittenVolume.isIrrepSystem_binaryForms`.  By local slices for conjugation:
`WittenVolume.Slice.tendsto_integral`, where the density is that of the symplectic form by Witten's
identity of torsion and symplectic volume, `SymplecticVolume.sq_det_frame_eq_abs_det_cupPairing`.
The irreducible classes form a manifold of dimension `6 g - 6` by
`SU2Rep.IsStandardGenerators.hasTraceCharts`.  Departures: approximate units of class functions take
the place of the heat kernel, and the reducible locus is excluded by showing that commuting pairs
carry no mass, `SU2Rep.measure_commute_eq_zero`. -/
theorem liouvilleMeasure_univ_eq_zeta_proved {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
    [MeasurableSpace (RepSpace (FundamentalGroup S x))]
    [BorelSpace (RepSpace (FundamentalGroup S x))] :
    IsOpen (irreducibleLocus (FundamentalGroup S x)) ∧
      Dense (irreducibleLocus (FundamentalGroup S x)) ∧
      (∃ _ : HasTraceCharts (FundamentalGroup S x) (6 * g - 6),
        ∀ ρ : FundamentalGroup S x →* Matrix.specialUnitaryGroup (Fin 2) ℂ, IsIrreducible ρ →
          ∃ (y : irreducibleLocus (FundamentalGroup S x))
            (Φ : FirstCohomology ρ ≃ₗ[ℝ] TangentSpace (modelWithCornersSelf ℝ
              (EuclideanSpace ℝ (Fin (6 * g - 6)))) y),
            IsTangentMap y Φ) ∧
      (∀ ρ : FundamentalGroup S x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
        IsIrreducible ρ → h1 ρ = 6 * g - 6) ∧
      liouvilleMeasure g (FundamentalGroup S x) (irreducibleLocus (FundamentalGroup S x))ᶜ = 0 ∧
      liouvilleMeasure g (FundamentalGroup S x) Set.univ =
        ENNReal.ofReal (2 * (riemannZeta ((2 * g - 2 : ℕ) : ℂ)).re /
          (2 * Real.pi ^ 2) ^ (g - 1)) := by
  obtain ⟨a, b, hab⟩ := hS.exists_isStandardGenerators x
  have : HasTraceCharts (FundamentalGroup S x) (6 * g - 6) := hab.hasTraceCharts
  exact ⟨hab.isOpen_irreducibleLocus, hab.dense_irreducibleLocus hg,
    ⟨this, fun ρ hρ => ⟨⟨RepSpace.mk ρ, ρ, rfl, hρ⟩,
        let ⟨Φ, hΦ⟩ := hab.hasTangentCharts.exists_linearEquiv_tangentSpace ⟨ρ, rfl, hρ⟩
        ⟨Φ, rfl, hΦ⟩⟩⟩,
        fun _ hρ => hab.h1_eq hρ, hab.isLiouvilleMeasure_liouvilleMeasure.2.1,
    tsum_sq_div_pow_eq_re_riemannZeta hg ▸ hab.liouvilleMeasure_univ hg⟩

end SU2Rep
