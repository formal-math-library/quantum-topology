/-
The volume conjecture for closed manifolds and its version for the Turaev–Viro invariants.
-/
import Canon.TuraevViro.ChenYang.Proofs.ConjectureProofs.Closed
import Canon.WRT.ClosedVolume.Proofs.ConjectureProofs.Reduction

/-!
# The two conjectures of Chen and Yang on closed manifolds

For a closed connected oriented 3-manifold the SO(3) invariants grow at a given rate exactly when the
Turaev–Viro invariants of any one triangulation do.  So the volume conjecture for the
Reshetikhin–Turaev invariants of a closed hyperbolic manifold implies the one for its Turaev–Viro
invariants.  The latter says nothing about the Chern–Simons invariant.

## Main results

* `ConjectureProofs.ChenYang.growth_of_turaevViro`: the growth of the SO(3) invariants from that
  of the state sums.
* `ConjectureProofs.ChenYang.growth_iff_turaevViro`: the equivalence of the two.
* `ConjectureProofs.ChenYang.turaevViro_of_closedVolume`: one conjecture implies the other.
-/

noncomputable section

open Filter Hyperbolic
open scoped Manifold ContDiff Real Topology

namespace ConjectureProofs.ChenYang

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- If the state sums of a triangulation of a closed manifold are eventually not `0` and grow at
the rate `V`, then so are and do its SO(3) invariants. -/
theorem growth_of_turaevViro (oM : Manifold.Orientation (𝓡 3) M)
    (T : TuraevViro.GluedTetrahedra M) {R : ℕ → ℂ} {V : ℝ}
    (hR : ∀ r : ℕ, Odd r → 3 ≤ r → WRT.IsSO3Value r M oM (R r))
    (hne : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r},
      T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) ≠ 0)
    (hlim : Tendsto
      (fun r : ℕ => 2 * π / r * Real.log
        ‖T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _))‖)
      (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 V)) :
    (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, R r ≠ 0) ∧
      Tendsto (fun r : ℕ => 4 * π / r * Real.log ‖R r‖) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 V) := by
  obtain ⟨C, e, hC, heq⟩ := exists_pos_invariant_eq_closed oM T
  let N : ℕ → ℝ := fun r => 2 * Real.sin (2 * π / r) / Real.sqrt r
  have hev : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, Odd r ∧ 3 ≤ r :=
    (eventually_principal.2 fun r hr => hr).filter_mono inf_le_right |>.and
      ((eventually_ge_atTop 3).filter_mono inf_le_left)
  have hN : ∀ r : ℕ, 3 ≤ r → 0 < N r := fun r hr => by
    have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
    refine div_pos (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_))
      (Real.sqrt_pos.2 (by linarith))
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hne' : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, R r ≠ 0 := by
    filter_upwards [hev, hne] with r hr h0 hz
    exact h0 (by rw [heq r hr.1 hr.2 _ (hR r hr.1 hr.2), hz]; simp)
  have hsum := hlim.sub (((tendsto_const_div_atTop_nhds_zero_nat (2 * π * Real.log C)).mono_left
      (inf_le_left (b := 𝓟 {r : ℕ | Odd r}))).add
    ((tendsto_log_normalisation.mono_left inf_le_left).const_mul ((e : ℝ) / 2)))
  simp only [mul_zero, add_zero, sub_zero] at hsum
  refine ⟨hne', hsum.congr' ?_⟩
  filter_upwards [hev, hne'] with r hr h0
  rw [heq r hr.1 hr.2 _ (hR r hr.1 hr.2), Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  have hR0 : ‖R r‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hN0 : (2 * Real.sin (2 * π / r) / Real.sqrt r) ^ e ≠ 0 := (zpow_pos (hN r hr.2) e).ne'
  rw [Real.log_mul (mul_ne_zero hC.ne' hN0) (pow_ne_zero _ hR0), Real.log_mul hC.ne' hN0,
    Real.log_zpow, Real.log_pow]
  ring

/-- **The growth of the two invariants agrees on closed manifolds**: for a closed connected oriented
3-manifold with a triangulation `T` the SO(3) invariants are eventually not `0` and grow at the rate
`V` exactly when the state sums of `T` are and do. -/
theorem growth_iff_turaevViro (oM : Manifold.Orientation (𝓡 3) M)
    (T : TuraevViro.GluedTetrahedra M) (V : ℝ) :
    (∀ R : ℕ → ℂ, (∀ r : ℕ, Odd r → 3 ≤ r → WRT.IsSO3Value r M oM (R r)) →
      (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, R r ≠ 0) ∧
        Tendsto (fun r : ℕ => 4 * π / r * Real.log ‖R r‖) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 V)) ↔
      (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r},
        T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) ≠ 0) ∧
      Tendsto
        (fun r : ℕ => 2 * π / r * Real.log
          ‖T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _))‖)
        (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 V) := by
  refine ⟨fun h => ?_, fun h R hR => growth_of_turaevViro oM T hR h.1 h.2⟩
  choose R hR _ using fun (r : ℕ) (h1 : Odd r) (h3 : 3 ≤ r) => existsUnique_isSO3Value oM h1 h3
  let R' : ℕ → ℂ := fun r => if h : Odd r ∧ 3 ≤ r then R r h.1 h.2 else 1
  have hR' : ∀ r : ℕ, Odd r → 3 ≤ r → WRT.IsSO3Value r M oM (R' r) := fun r h1 h3 => by
    simp only [R', dif_pos (And.intro h1 h3)]
    exact hR r h1 h3
  exact turaevViro_closed_of_growth oM T hR' (h R' hR').1 (h R' hR').2

/-- **The conjecture for the Reshetikhin–Turaev invariants implies the one for the Turaev–Viro
invariants**: if all that `WRT.chenYangClosedVolumeConjecture` claims holds for a closed connected
oriented 3-manifold with a triangulation `T`, then so does the claim of
`TuraevViro.chenYangVolumeConjecture` for `T`. -/
theorem turaevViro_of_closedVolume (oM : Manifold.Orientation (𝓡 3) M)
    (T : TuraevViro.GluedTetrahedra M)
    (h : (∀ r : ℕ, Odd r → 3 ≤ r → ∃! z : ℂ, WRT.IsSO3Value r M oM z) ∧
      ∀ R : ℕ → ℂ, (∀ r : ℕ, Odd r → 3 ≤ r → WRT.IsSO3Value r M oM (R r)) →
        (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, R r ≠ 0) ∧
          (∃ (ℓ : ℕ → ℂ) (c : ℝ), IsChernSimonsInvariant oM c ∧
            (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, Complex.exp (ℓ r) = R r) ∧
            Tendsto (fun r : ℕ => 4 * π * Complex.I / r * ℓ r) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
              (𝓝 ((c : ℂ) + (Hyperbolic.volume M).toReal * Complex.I))) ∧
          Tendsto (fun r : ℕ => 4 * π / r * Real.log ‖R r‖) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
            (𝓝 (Hyperbolic.volume M).toReal)) :
    (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r},
        T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) ≠ 0) ∧
      Tendsto
        (fun r : ℕ => 2 * π / r * Real.log
          ‖T.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _))‖)
        (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 (Hyperbolic.volume M).toReal) :=
  (growth_iff_turaevViro oM T _).1 fun R hR => ⟨(h.2 R hR).1, (h.2 R hR).2.2⟩

end ConjectureProofs.ChenYang
