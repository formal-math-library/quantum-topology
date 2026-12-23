/-
Ohtsuki's asymptotics from the lattice sum, the volume and the Chern–Simons invariant.
-/
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Assembly
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Hyperbolic

/-!
# Ohtsuki's asymptotics from its three inputs

For a surgery with `5 ≤ |p|` the asymptotics of the normalised invariant follow from the asymptotics
of the lattice sum at the saddle for positive slopes, the volume and one value of the Chern–Simons
invariant.

## Main results

* `WRT.FigureEightAsymptotics.exists_asymptotics`
-/

noncomputable section

open Complex Filter Asymptotics
open scoped Real Topology ComplexConjugate Manifold ContDiff

namespace WRT.FigureEightAsymptotics

/-- A Chern–Simons invariant is one up to multiples of `π²`. -/
theorem isChernSimonsInvariant_add_mul_sq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {c : ℝ} (h : Hyperbolic.IsChernSimonsInvariant o c) (k : ℤ) :
    Hyperbolic.IsChernSimonsInvariant o (c + k * π ^ 2) := by
  refine ⟨h.1, fun S g F h1 h2 h3 h4 => ?_⟩
  rw [← h.2 S g F h1 h2 h3 h4, AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
  exact ⟨k, zsmul_eq_mul _ _⟩

/-- The lattice asymptotics of the positive slopes give those of every slope with `5 ≤ |p|`. -/
theorem hasLatticeAsymptotic_of_abs
    (hpos : ∀ q : ℤ, 5 ≤ q → ∀ α β, IsSaddle q α β → HasLatticeAsymptotic q (potential q α β))
    {p : ℤ} (hp : 5 ≤ |p|) {α β : ℂ} (h : IsSaddle p α β) :
    HasLatticeAsymptotic p (potential p α β) := by
  rcases le_total 0 p with h0 | h0
  · exact hpos p (by rwa [abs_of_nonneg h0] at hp) α β h
  have hn := (hpos (-p) (by rwa [abs_of_nonpos h0] at hp) _ _ h.mirror).neg
  obtain ⟨ha, ha'⟩ := h.re_mem_left
  obtain ⟨hb, hb'⟩ := h.re_mem_right
  rwa [potential_conj ha (by linarith [Real.pi_pos]) hb (by linarith [Real.pi_pos]), conj_conj,
    neg_neg] at hn

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- The three parts of Ohtsuki's theorem at a hyperbolic slope from the value at the saddle. -/
theorem exists_asymptotics (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) {α β : ℂ}
    (hL : HasLatticeAsymptotic p (potential p α β))
    (hvol : (Hyperbolic.volume M).toReal = (potential p α β).re)
    (hcs : Hyperbolic.IsChernSimonsInvariant oM (-(potential p α β).im))
    (τ : ℕ → ℂ)
    (hτ : ∀ r : ℕ, Odd r → 3 ≤ r → ∃ z : ℂ, IsSO3Value r M oM z ∧
      τ r = conj z / ((2 * Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)) :
    (∃ (w : ℂ) (c : ℝ), w ≠ 0 ∧ Hyperbolic.IsChernSimonsInvariant oM c ∧
      (fun r : ℕ => τ r / (w * ((r : ℝ) ^ (3 / 2 : ℝ) : ℝ) *
          Complex.exp (r * ((Hyperbolic.volume M).toReal + Complex.I * c) / (4 * π))) - 1)
        =O[atTop ⊓ 𝓟 {r : ℕ | Odd r}] fun r : ℕ => (r : ℝ)⁻¹) ∧
    (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, τ r ≠ 0) ∧
    Tendsto (fun r : ℕ => 4 * π / r * Real.log ‖τ r‖) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
      (𝓝 (Hyperbolic.volume M).toReal) := by
  obtain ⟨w, k, hw, hO⟩ := hL.exists_isBigO τ fun r hr h3 => by
    obtain ⟨z, hz, e⟩ := hτ r hr h3
    rwa [eq_surgeryValue hK hM hz] at e
  rw [hvol]
  exact ⟨⟨w, _, hw, isChernSimonsInvariant_add_mul_sq hcs k, hO⟩,
    ne_zero_and_tendsto_log_norm hw hO⟩

end WRT.FigureEightAsymptotics

end
