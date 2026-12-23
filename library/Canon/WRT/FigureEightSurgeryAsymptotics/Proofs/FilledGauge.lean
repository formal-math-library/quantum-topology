/-
Gauges of the hyperbolic surgeries on the figure-eight knot.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.FillingLift
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeOfFiniteVolume
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.FilledHolonomy
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripLift

/-!
# Gauges of the filled structures

The lift of the holonomy of the filling shapes sends the slope to the identity and not to `-1`:
its eigenvalue there is `-exp (-πi)`.  So it descends to the group of the filled structure, and
every structure on the surgery has a lift to `SL(2, ℂ)` and a gauge.

## Main results

* `WRT.FigureEightAsymptotics.stripLift_slope`: the slope goes to the identity.
* `WRT.FigureEightAsymptotics.exists_lift`: the lift of the group of a structure on the surgery.
* `WRT.FigureEightAsymptotics.exists_isGauge`: its gauge.
-/

noncomputable section

open Set Topology Matrix
open scoped Manifold ContDiff MatrixGroups

namespace WRT.FigureEightAsymptotics

open Canon.UpperHalfSpace3 Canon.UpperHalfSpace3.FigureEight
open Canon.UpperHalfSpace3.FigureEight.Surgery (strip)
open VolumeConjecture.Expansion

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- The slope of the filling goes to the identity under the lift. -/
theorem stripLift_slope {v : ℂ} (hv : v ∈ strip)
    (heq : -(p : ℂ) * Surgery.meridian v + 2 * v = 2 * Real.pi * Complex.I) :
    stripLift v (toGroup (cuspShift p (-1))) = 1 := by
  have h0 : v ≠ 0 := fun h => by simp [h, Surgery.meridian_zero, Real.pi_ne_zero] at heq
  obtain ⟨h10, h00⟩ := stripLift_cuspShift hv p (-1)
  rw [_root_.zpow_neg_one, ← neg_inv, mul_neg, ← Complex.exp_neg, ← Complex.exp_add,
    show (p : ℂ) * Surgery.meridian v / 2 + -v = -(Real.pi * Complex.I) by
      linear_combination (-1 / 2 : ℂ) * heq,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, neg_neg] at h00
  set g := stripLift v (toGroup (cuspShift p (-1)))
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, h00, h10, one_mul, mul_zero, sub_zero] at hdet
  -- it commutes with the meridian, whose eigenvalues differ
  have hne : Complex.exp (Surgery.meridian v / 2) - (Complex.exp (Surgery.meridian v / 2))⁻¹ ≠
      0 := fun e => by
    refine Parameters.exp_meridian_ne_one hv h0 ?_
    rw [← add_halves (Surgery.meridian v), Complex.exp_add]
    conv_lhs => arg 2; rw [sub_eq_zero.1 e]
    exact mul_inv_cancel₀ (Complex.exp_ne_zero _)
  have hcomm : stripLift v (toGroup (cuspShift 1 0)) * g =
      g * stripLift v (toGroup (cuspShift 1 0)) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← cuspShift_add, ← cuspShift_add,
      add_comm 1 p, add_comm 0 (-1 : ℤ)]
  have h01 := congrArg (fun A : SL(2, ℂ) => A 0 1) hcomm
  simp [Matrix.mul_apply, Fin.sum_univ_two, stripLift_meridian hv, h00, hdet] at h01
  have hg01 : g 0 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hne
    linear_combination h01
  refine Matrix.SpecialLinearGroup.ext _ _ fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [h00, h10, hdet, hg01]

/-- **The lift.**  The group of every complete structure on the surgery with the slope `p`,
`5 ≤ |p|`, lifts to `SL(2, ℂ)`. -/
theorem exists_lift (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) (hp : 5 ≤ |p|)
    (S : Hyperbolic.CompleteStructure M) :
    ∃ L : S.Γ →* SL(2, ℂ), ∀ γ, Hyperbolic.moebius (L γ) = γ.1 := by
  obtain ⟨v, hv, heq, S₁, hS₁, h₁⟩ := exists_filledStructure hK hM hp
  have := compactSpace_surgery hK hM
  set φ := (Parameters.ofStrip v).holonomy
  let L : φ.range →* SL(2, ℂ) :=
    φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective
      ⟨stripLift v, by
        rw [MonoidHom.ker_rangeRestrict]
        exact ker_ofStrip_holonomy_le hv heq (stripLift v) (stripLift_slope hv heq)⟩
  have hL : ∀ e, toIsometryEquiv (L e) = e.1 := fun e => by
    obtain ⟨γ, rfl⟩ := φ.rangeRestrict_surjective e
    rw [MonoidHom.liftOfRightInverse_comp_apply, toIsometryEquiv_stripLift hv]
    rfl
  -- the two groups are isomorphic, so conjugate
  obtain ⟨θ⟩ := S₁.isUniformizingGroup.nonempty_mulEquiv S.isUniformizingGroup
  let ρ₁ : figureEightGroup →* S₁.Γ := (Hyperbolic.otherGroupEquiv S₁.Γ).symm.toMonoidHom.comp
    ((MulEquiv.subgroupCongr hS₁.symm).toMonoidHom.comp φ.rangeRestrict)
  have hρ₁ : Function.Surjective ρ₁ := (Hyperbolic.otherGroupEquiv S₁.Γ).symm.surjective.comp
    ((MulEquiv.subgroupCongr hS₁.symm).surjective.comp φ.rangeRestrict_surjective)
  let η : S₁.Γ ≃* S.Γ := ((Hyperbolic.otherGroupEquiv S₁.Γ).trans θ).trans
    (Hyperbolic.otherGroupEquiv S.Γ).symm
  have := fg_figureEightGroup
  obtain ⟨h, hh⟩ := exists_conj_of_ker_le S S₁ (volume_ne_top_of_compactSpace S)
    (volume_ne_top_of_compactSpace S₁) h₁ (η.toMonoidHom.comp ρ₁) (η.surjective.comp hρ₁) ρ₁ hρ₁
    (fun γ hγ => by simp [MonoidHom.mem_ker.1 hγ])
  refine exists_lift_of_conj L hL (Hyperbolic.isometryGroupEquiv h) fun γ => ?_
  obtain ⟨x, rfl⟩ := (η.surjective.comp hρ₁) γ
  rw [show (((⇑η ∘ ⇑ρ₁) x : S.Γ) : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) =
      h * (ρ₁ x).1 * h⁻¹ from hh x, map_mul, map_mul, map_inv, ← mul_assoc, inv_mul_cancel_left,
    inv_mul_cancel_right,
    ← hS₁]
  exact Subgroup.mem_map_of_mem _ (ρ₁ x).2

/-- **The gauge.**  Every complete structure on the surgery with the slope `p`, `5 ≤ |p|`, has a
gauge. -/
theorem exists_isGauge (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) (hp : 5 ≤ |p|)
    (S : Hyperbolic.CompleteStructure M) : ∃ g, S.IsGauge g := by
  obtain ⟨L, hL⟩ := exists_lift hK hM hp S
  have := compactSpace_surgery hK hM
  exact exists_isGauge_of_volume_lt_top (volume_ne_top_of_compactSpace S).lt_top L hL

end WRT.FigureEightAsymptotics

end
