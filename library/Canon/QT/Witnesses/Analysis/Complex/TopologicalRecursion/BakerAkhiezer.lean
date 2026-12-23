import Canon.Analysis.Complex.TopologicalRecursion.BakerAkhiezer
import Canon.Analysis.Complex.TopologicalRecursion.BakerAkhiezer.Sanity

noncomputable section

open Filter Topology Polynomial

namespace QT.Witnesses.Analysis.Complex.TopologicalRecursion.BakerAkhiezer

open _root_.TopologicalRecursion _root_.TopologicalRecursion.SpectralCurveChart

/-- The Airy curve `x = z²`, `y = z` in the coordinate `w = 1/z` at its pole: `U = ℂ`,
`x = w⁻²`, `y dx = -2 w⁻⁴ dw`, prime form `p - q`. -/
def airyChartAtInfinity : SpectralCurveChart where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  isSimplyConnected_domain := TopologicalRecursion.Sanity.isSimplyConnected_univ
  x w := w⁻¹ ^ 2
  meromorphicOn_x z _ := ((MeromorphicAt.id z).inv).pow 2
  ydx w := -2 * w⁻¹ ^ 4
  meromorphicOn_ydx z _ := (MeromorphicAt.const (-2) z).mul (((MeromorphicAt.id z).inv).pow 4)
  primeForm p q := p - q
  analyticOnNhd_primeForm _ _ := analyticOnNhd_id.sub analyticOnNhd_const
  primeForm_swap p _ q _ := (neg_sub p q).symm
  primeForm_eq_zero_iff _ _ _ _ := sub_eq_zero
  hasDerivAt_primeForm q _ := (hasDerivAt_id' q).sub_const q

/-- `d/dw ((2/3) w⁻³) = -2 w⁻⁴` off `w = 0`. -/
theorem hasDerivAt_airyPotential {p : ℂ} (hp : p ≠ 0) :
    HasDerivAt (fun q : ℂ => (2 / 3 : ℂ) * q⁻¹ ^ 3) (-2 * p⁻¹ ^ 4) p := by
  refine (((hasDerivAt_pow 3 p⁻¹).comp p (hasDerivAt_inv hp)).const_mul
    (2 / 3 : ℂ)).congr_deriv ?_
  rw [← inv_pow]
  push_cast
  ring

/-- On the Airy chart at infinity, `y dx - dV_α + t_α dz_α/z_α = 0` off the pole, for
`ζ_α = w`, `V_α = (2/3) z_α³`, `t_α = 0`. -/
theorem regularizedForm_airy {p : ℂ} (hp : p ≠ 0) :
    airyChartAtInfinity.regularizedForm id (C (2 / 3) * X ^ 3) 0 p = 0 := by
  have hV : (fun q : ℂ => (C (2 / 3) * X ^ 3 : ℂ[X]).eval (id q)⁻¹) =
      fun q : ℂ => (2 / 3 : ℂ) * q⁻¹ ^ 3 := by
    funext q; simp
  simp only [regularizedForm, hV, (hasDerivAt_airyPotential hp).deriv, zero_mul, sub_zero]
  show -2 * p⁻¹ ^ 4 - -2 * p⁻¹ ^ 4 = 0
  ring

/-- The pole `α = ∞` of the Airy curve (`w = 0`): `ζ_α = w`, `V_α = (2/3) z_α³`, `t_α = 0`;
`y dx = 2 z² dz = dV_α` exactly, so the regularised form is `0` near `α`. -/
def airyPoleAtInfinity : airyChartAtInfinity.PoleData where
  point := ⟨0, Set.mem_univ 0⟩
  localParam := id
  analyticAt_localParam := analyticAt_id
  localParam_point := rfl
  deriv_localParam_ne_zero := by simp
  potential := C (2 / 3) * X ^ 3
  coeff_potential_zero := by simp
  temperature := 0
  regular := ⟨fun _ => 0, analyticAt_const, eventually_nhdsWithin_of_forall fun _ hp =>
    regularizedForm_airy hp⟩

/-- The pole is genuine: `y dx` is unbounded near `w = 0` (`y dx (w) = -2 w⁻⁴`). -/
theorem airyChartAtInfinity_ydx (w : ℂ) : airyChartAtInfinity.ydx w = -2 * w⁻¹ ^ 4 := rfl

end QT.Witnesses.Analysis.Complex.TopologicalRecursion.BakerAkhiezer

