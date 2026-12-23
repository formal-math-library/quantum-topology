import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Algebra
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.RadialCoupon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.StrandOff
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Value

/-!
# Sums along a sphere crossed by a typical pair and a power of `σ`

A sum along a sphere crossed by `V_a` and `σ^n` downward and `V_a` upward has invariant zero unless
`n = 0`, so the factor `q^(-2 r' n β)` of a shift fixes it. A piece that shows a coupon with
radial legs has a strand of each colour of the coupon's ends that leaves the ball.

## Main results

* `Canon.ColouredTriple.IsBallChart.exists_strand_off_couponPicture`
* `Canon.ColouredTriple.IsSphereSum.qPow_mul_eq_of_bundle`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Metric
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon.ColouredTriple

open Skein UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X Y₁ Y₂ : ColouredTriple r} {φ₁ : E3 → Y₁.manifold.carrier}
  {φ₂ : E3 → Y₂.manifold.carrier} {e₁ : Y₁.manifold.carrier → X.manifold.carrier}
  {e₂ : Y₂.manifold.carrier → X.manifold.carrier}

/-- A piece that shows a coupon with radial legs has for each of its ends a strand of that colour
with an inner point outside the ball. -/
theorem IsBallChart.exists_strand_off_couponPicture (h : Y₁.IsBallChart φ₁)
    (l : CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))
    (hP : (RibbonPicture.ofGraph Y₁.graph).restrict (φ₁ '' closedBall 0 4) =
      (couponPicture l).map φ₁) (p : l.Port) :
    ∃ e, Y₁.graph.strandColour e = (l.portEnd p).1 ∧
      ∃ s ∈ interior (Y₁.graph.domain e), Y₁.graph.curve e s ∉ φ₁ '' closedBall 0 4 := by
  obtain ⟨d, hd, hn, hcol, c, hc, hdir⟩ := exists_mem_couponPicture l p
    (R := 4) ⟨by norm_num, le_rfl⟩
  have hproj : d.direction.proj = d.framed.proj := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hd
    rfl
  rw [← hcol]
  refine h.exists_strand_off hP (fun k hk q ↦ ?_) hd hproj hn ?_
  · obtain rfl := mem_singleton_iff.1 hk
    exact (norm_radialCoupon_lt q.2).trans (by norm_num)
  · rw [hdir, inner_smul_right, real_inner_self_eq_norm_sq, hn]
    exact mul_ne_zero hc (by norm_num)

/-- **The shift fixes sums.** Along a sphere crossed by `V_a` and `σ^n` downward and `V_a` upward
the invariant of a sum is fixed by `q^(-2 r' n β)`: it is zero unless `n = 0`. -/
theorem IsSphereSum.qPow_mul_eq_of_bundle {a : ℂ} (ha : a ∈ typicalParameters r) {n : ℤ}
    {x : Fin [(highestWeightModule r a, false), ((periodicity r).obj ⟨n⟩, false),
      (highestWeightModule r a, true)].length → ℝ}
    (h : X.IsSphereSum Y₁ Y₂ φ₁ φ₂ e₁ e₂ [(highestWeightModule r a, false),
      ((periodicity r).obj ⟨n⟩, false), (highestWeightModule r a, true)] x)
    (hc₁ : ConnectedSpace Y₁.manifold.carrier) (hc₂ : ConnectedSpace Y₂.manifold.carrier)
    (hY₁ : Y₁.IsCompatible) (hY₂ : Y₂.IsCompatible)
    (hp₁ : ∃ e, Projective (Y₁.graph.strandColour e) ∧
      ∃ s ∈ interior (Y₁.graph.domain e), Y₁.graph.curve e s ∉ φ₁ '' closedBall 0 4)
    (hp₂ : ∃ e, Projective (Y₂.graph.strandColour e) ∧
      ∃ s ∈ interior (Y₂.graph.domain e), Y₂.graph.curve e s ∉ φ₂ '' closedBall 0 4)
    {v : ℂ} (hv : X.IsExtendedCGPInvariant v) (β : ℂ) :
    qPow r (-2 * (halfOrder r : ℂ) * n * β) * v = v := by
  rcases eq_or_ne n 0 with hn | hn
  · simp [hn, qPow]
  have hh : (halfOrder r : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (halfOrder_pos (r := r)).ne'
  obtain ⟨E⟩ := nonempty_endsObject_periodicity_down (r := r) a a n
  rw [h.value_eq_zero_of_projective hc₁ hc₂ hY₁ hY₂
    ⟨_, List.mem_cons_self, projective_of_iso_typical ha (Iso.refl _)⟩ hp₁ hp₂
    (fun c ↦ (cancel_epi E.inv).1
      ((hom_periodicity_dualPair_unit_eq_zero ha (fun e ↦ hn ?_) _).trans
        Limits.comp_zero.symm)) hv, mul_zero]
  have h0 : 2 * (halfOrder r : ℂ) * ((-n : ℤ) : ℂ) = 0 := left_eq_add.1 e
  simpa [hh] using h0

end Canon.ColouredTriple

end
