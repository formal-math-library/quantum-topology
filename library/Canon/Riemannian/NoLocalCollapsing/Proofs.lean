/-
Perelman's theorem of no local collapsing, proved.
-/
import Canon.Lemmas.Riemannian.Entropy.EntropyLe
import Canon.Lemmas.Riemannian.Entropy.LowerBound
import Canon.Lemmas.Riemannian.Entropy.NoncollapsingOfBounds
import Canon.Lemmas.Riemannian.Entropy.UpperBound
import Canon.Riemannian.NoLocalCollapsing.Statements

/-!
# No local collapsing: the proof
-/

open scoped Manifold ContDiff
open Bundle Set

namespace Riemannian

/-- Perelman's theorem of no local collapsing, proved.

Route: Perelman's monotone entropy `W`. `Global.exists_le_entropy` bounds the entropy of the
initial metric below at bounded scales by a logarithmic Sobolev inequality, which it derives from
the Gagliardo–Nirenberg–Sobolev inequality and Jensen's inequality; `Global.exists_entropy_le`
moves a test density back to time `0` without increasing `W`, along a positive smooth solution of
the conjugate heat equation (`Global.exists_conjugateHeat`, `Global.entropy_le_of_conjugateHeat`);
`Global.exists_entropy_le_log` bounds `W` above, for a smooth cutoff of a ball with `|Rm| ≤ r⁻²`,
by the logarithm of the volume ratio. Departures: the proof is direct, no minimiser of `W` is
used, halving the radius replaces volume comparison, and dimension `0` is proved apart. -/
theorem ricciFlow_noLocalCollapsing_proved {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    {T ρ : ℝ} (hg : IsRicciFlowOn g (Ico 0 T)) (hρ : 0 < ρ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Ico 0 T, ∀ (x : M) (r : ℝ), 0 < r → r < ρ →
      (∀ y ∈ ball (g t) x r, curvatureNorm (g t) y ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ n) ≤ Riemannian.volumeMeasure (g t) (ball (g t) x r) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    obtain ⟨κ, hκ, h⟩ := exists_kappa_of_dim_zero g
    exact ⟨κ, hκ, fun t _ x r hr _ _ => h t x r hr⟩
  obtain ⟨C₀, hlow⟩ := Global.exists_le_entropy (g 0) hn (T + ρ ^ 2)
  exact exists_kappa_of_entropy_bounds g hlow
    (fun t ht τ hτ φ hφ hpos h1 =>
      Global.exists_entropy_le hg (Icc_subset_Ico_right ht.2) ht.1 hτ hφ hpos h1)
    fun t _ x r hr hRm => Global.exists_entropy_le_log (g t) x r hr hRm

end Riemannian
