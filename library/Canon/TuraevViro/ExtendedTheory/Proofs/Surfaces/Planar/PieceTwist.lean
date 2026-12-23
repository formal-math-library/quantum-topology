/-
The Dehn twist of the cylinder as a motion of its planar model.
-/
import Canon.Lemmas.Bordism.CircleTwistProfile
import Canon.Lemmas.Bordism.DehnTwistClass
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceAnnulus

/-!
# The twist in the annulus

A class of the Dehn twist of a product of the circle with the segment is the class of an
isomorphism which turns the levels.  Followed by an isotopy which fixes both circles it is the
Dehn twist of the annulus with linear angle, which carries the one arc of the twist to the other.

## Main definitions

* `ShortProofs.TuraevViroExtended.levelRotation`: turning the levels of a product.

## Main results

* `ShortProofs.TuraevViroExtended.preserves_levelRotation`: it preserves the orientation.
* `ShortProofs.TuraevViroExtended.exists_annulusTwist`: the motion of a twist class to the linear
  twist of the annulus.
-/

open Function Set Filter BordismB TuraevViro TuraevViro.Surfaces
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

open TwoBordism (Class)

variable {S : BordismB circle circle} {f : circle.carrier → circle.carrier}
  {c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier}

/-- The circle at height `u` turned by the angle `2π g u`. -/
def levelRotation (c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯
    S.carrier) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    S.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ S.carrier :=
  let e : (Icc (0 : ℝ) 1 × Circle) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), (𝓡∂ 1).prod (𝓡 1)⟯
      (Icc (0 : ℝ) 1 × Circle) :=
    { toFun := fun p => (p.1, Circle.exp (2 * Real.pi * g p.1) * p.2)
      invFun := fun p => (p.1, Circle.exp (2 * Real.pi * -g p.1) * p.2)
      left_inv := fun p => Prod.ext rfl (by
        simp only [← mul_assoc, ← Circle.exp_add, mul_neg, neg_add_cancel, Circle.exp_zero,
          one_mul])
      right_inv := fun p => Prod.ext rfl (by
        simp only [← mul_assoc, ← Circle.exp_add, mul_neg, add_neg_cancel, Circle.exp_zero,
          one_mul])
      contMDiff_toFun := contMDiff_rotateLevels hg
      contMDiff_invFun := contMDiff_rotateLevels hg.neg }
  c.symm.trans (e.trans c)

theorem levelRotation_apply {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (u : Icc (0 : ℝ) 1) (w : Circle) :
    levelRotation c hg (c (u, w)) = c (u, Circle.exp (2 * Real.pi * g u) * w) :=
  congrArg (fun z : Icc (0 : ℝ) 1 × Circle =>
    c (z.1, Circle.exp (2 * Real.pi * g z.1) * z.2)) (c.symm_apply_apply (u, w))

theorem annulusModel_apply (u : Icc (0 : ℝ) 1) (w : Circle) :
    annulusModel c (c (u, w)) = ((1 + u : ℝ) : ℂ) * (w : ℂ) :=
  congrArg annulusPoint (c.symm_apply_apply (u, w))

theorem connectedSpace_product (c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1),
    𝓡∂ (1 + 1)⟯ S.carrier) : ConnectedSpace S.carrier := by
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  have : ConnectedSpace (Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  exact c.toHomeomorph.surjective.connectedSpace c.continuous

/-- **Turning the levels preserves the orientation**: some turn is the identity near the incoming
circle and agrees with the given one near a middle level. -/
theorem preserves_levelRotation {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    S.orientation.Preserves S.orientation (levelRotation c hg) := by
  have : ConnectedSpace S.carrier := connectedSpace_product c
  have key : ∀ {g' : ℝ → ℝ} (hg' : ContDiff ℝ ∞ g') (y : S.carrier),
      S.orientation.PreservesAt S.orientation (levelRotation c hg') y →
      S.orientation.Preserves S.orientation (levelRotation c hg') := fun hg' y hy z =>
    Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) isPreconnected_univ (fun y _ => (levelRotation c hg').isLocalDiffeomorph y)
      (mem_univ y) hy (mem_univ z)
  set g' : ℝ → ℝ := fun u => g u * Real.smoothTransition (8 * u - 1) with hg'def
  have hg' : ContDiff ℝ ∞ g' := hg.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have near : ∀ {g₁ g₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ g₁) (h₂ : ContDiff ℝ ∞ g₂)
      (x : Icc (0 : ℝ) 1 × Circle), (∀ᶠ t in 𝓝 (x.1 : ℝ), g₁ t = g₂ t) →
      levelRotation c h₁ =ᶠ[𝓝 (c x)] levelRotation c h₂ := fun h₁ h₂ x hx => by
    have ht : Tendsto (fun y : S.carrier => ((c.symm y).1 : ℝ)) (𝓝 (c x)) (𝓝 (x.1 : ℝ)) := by
      have hcont : Continuous fun y : S.carrier => ((c.symm y).1 : ℝ) :=
        (continuous_subtype_val.comp continuous_fst).comp c.symm.continuous
      have := hcont.tendsto (c x)
      rwa [show (c.symm (c x)) = x from c.symm_apply_apply x] at this
    filter_upwards [ht.eventually hx] with y hy
    exact congrArg (fun a : ℝ => (fun z : Icc (0 : ℝ) 1 × Circle =>
      c (z.1, Circle.exp (2 * Real.pi * a) * z.2)) (c.symm y)) hy
  have h0 : S.orientation.Preserves S.orientation (levelRotation c hg') := by
    refine key hg' (c (⟨0, by norm_num⟩, (1 : Circle))) ?_
    refine ((Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_)
    have e0 : levelRotation c (contDiff_const (c := (0 : ℝ))) =
        (id : S.carrier → S.carrier) := funext fun y => by
      obtain ⟨⟨u, w⟩, rfl⟩ : ∃ p : Icc (0 : ℝ) 1 × Circle, c p = y := c.surjective y
      refine (levelRotation_apply _ u w).trans (congrArg (fun v : Circle => c (u, v)) ?_)
      rw [mul_zero, Circle.exp_zero, one_mul]
    rw [← e0]
    refine near _ hg' _ ?_
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)] with t (ht : t < 1 / 8)
    simp [g', Real.smoothTransition.zero_of_nonpos (by linarith : 8 * t - 1 ≤ 0)]
  refine key hg (c (⟨1 / 2, by norm_num⟩, (1 : Circle))) ((h0 _).congr_of_eventuallyEq ?_)
  refine near hg' hg _ ?_
  filter_upwards [Ioi_mem_nhds (show (1 / 4 : ℝ) < 1 / 2 by norm_num)] with t (ht : 1 / 4 < t)
  simp [g', Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8 * t - 1)]

/-- A profile whose turns fix both ends fixes the boundary of a product. -/
theorem levelRotation_boundary (h : IsProduct S f c) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h0 : Circle.exp (2 * Real.pi * g 0) = 1) (h1 : Circle.exp (2 * Real.pi * g 1) = 1)
    (y : (circle.sum circle.reverse).carrier) :
    levelRotation c hg (S.bendIn.outCollar (⟨0, le_rfl⟩, y)) =
      S.bendIn.outCollar (⟨0, le_rfl⟩, y) := by
  let z : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩
  rcases (y : Circle ⊕ Circle) with x | x
  · obtain ⟨w, rfl⟩ := h.surjective_map x
    show levelRotation c hg (S.outCollar (z, f w)) = S.outCollar (z, f w)
    rw [h.2.2 z w ⟨1, by norm_num⟩ (by simp [z])]
    refine (levelRotation_apply hg _ w).trans (congrArg (fun v : Circle => c (_, v)) ?_)
    exact (congrArg (fun a : Circle => a * (show Circle from w)) h1).trans (one_mul _)
  · show levelRotation c hg (S.inCollar (z, x)) = S.inCollar (z, x)
    rw [h.2.1 z x ⟨0, by norm_num⟩ (by simp [z])]
    refine (levelRotation_apply hg _ x).trans (congrArg (fun v : Circle => c (_, v)) ?_)
    exact (congrArg (fun a : Circle => a * (show Circle from x)) h0).trans (one_mul _)

/-- The profile of the Dehn twist with linear angle. -/
def linearProfile (u : ℝ) : ℝ := ((1 + u) ^ 2 - 1) / 3

theorem contDiff_linearProfile : ContDiff ℝ ∞ linearProfile :=
  (((contDiff_const.add contDiff_id).pow 2).sub contDiff_const).div_const _

/-- Turning by the linear profile is the linear twist of the annulus. -/
theorem annulusModel_levelRotation_linearProfile (x : S.carrier) :
    annulusModel c (levelRotation c contDiff_linearProfile x) =
      linearDehnTwist (annulusModel c x) := by
  obtain ⟨⟨u, w⟩, rfl⟩ : ∃ p : Icc (0 : ℝ) 1 × Circle, c p = x := c.surjective x
  refine ((congrArg (annulusModel c) (levelRotation_apply _ u w)).trans
    (annulusModel_apply u _)).trans ?_
  refine Eq.trans ?_ (congrArg linearDehnTwist (annulusModel_apply (c := c) u w)).symm
  rw [linearDehnTwist_apply,
    Circle.coe_mul, Circle.coe_exp, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [u.2.1] : (0 : ℝ) ≤ 1 + u)]
  simp only [dehnAngle, linearProfile]
  ring

/-- **A class of the Dehn twist, moved to the linear twist of the annulus.**  The class is that of
an isomorphism `q`; an isotopy which fixes the two circles carries `q` to a diffeomorphism `L`
which is the linear twist in the annulus, so carries the arc `twistArc 0` to `twistArc 1`. -/
theorem exists_annulusTwist (h : IsProduct S f c) {a : Class S S} (ha : a.IsDehnTwist) :
    ∃ (q : CollarDiffeo S S) (L : S.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ S.carrier)
      (G : I → S.carrier → S.carrier), a = Class.ofDiffeo q ∧
      S.orientation.Preserves S.orientation L ∧
      (∀ x, annulusModel c (L x) = linearDehnTwist (annulusModel c x)) ∧
      (∀ y, L (S.bendIn.outCollar (⟨0, le_rfl⟩, y)) = S.bendIn.outCollar (⟨0, le_rfl⟩, y)) ∧
      Continuous (fun p : I × S.carrier => G p.1 p.2) ∧ (∀ t, Bijective (G t)) ∧
      (∀ x, G 0 x = x) ∧
      (∀ t y, G t (S.bendIn.outCollar (⟨0, le_rfl⟩, y)) = S.bendIn.outCollar (⟨0, le_rfl⟩, y)) ∧
      ∀ x, G 1 (q x) = L x := by
  obtain ⟨ψ, ⟨P, hP, hPi, hPo, hPψ, rfl⟩, r, f', c', g, ⟨-, hr⟩, hc, hg, g0, g1, hψ⟩ := ha
  obtain rfl := eq_of_heq hr
  obtain rfl := h.map_eq hc
  obtain rfl := h.chart_eq hc
  set F : ℝ → ℝ := fun u => linearProfile u - g u with hFdef
  have hF : ContDiff ℝ ∞ F := contDiff_linearProfile.sub hg
  have hF0 : F 0 = 0 := by simp [F, g0.self_of_nhds, linearProfile]
  have hF1 : F 1 = 0 := by norm_num [F, g1.self_of_nhds, linearProfile]
  have hFt : ∀ t : ℝ, ContDiff ℝ ∞ fun u => t * F u := fun t => contDiff_const.mul hF
  refine ⟨⟨P, hP, hPi, hPo⟩, levelRotation c contDiff_linearProfile,
    fun t => levelRotation c (hFt t), rfl, preserves_levelRotation _,
    annulusModel_levelRotation_linearProfile, levelRotation_boundary h _ ?_ ?_, ?_,
    fun t => (levelRotation c (hFt t)).bijective, fun x => ?_,
    fun t => levelRotation_boundary h _ ?_ ?_, fun x => ?_⟩
  · simp [linearProfile]
  · norm_num [linearProfile, Circle.exp_two_pi]
  · have hp : Continuous fun p : I × S.carrier => (c.symm p.2 : Icc (0 : ℝ) 1 × Circle) :=
      c.symm.continuous.comp continuous_snd
    have hc' : Continuous fun q : Icc (0 : ℝ) 1 × Circle => c q := c.continuous
    exact hc'.comp ((continuous_fst.comp hp).prodMk ((Circle.exp.continuous.comp
      (continuous_const.mul ((continuous_subtype_val.comp continuous_fst).mul (hF.continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp hp)))))).mul (continuous_snd.comp hp)))
  · obtain ⟨⟨u, w⟩, rfl⟩ : ∃ p : Icc (0 : ℝ) 1 × Circle, c p = x := c.surjective x
    refine (levelRotation_apply _ u w).trans (congrArg (fun v : Circle => c (u, v)) ?_)
    rw [Set.Icc.coe_zero, zero_mul, mul_zero, Circle.exp_zero, one_mul]
  · rw [hF0, mul_zero, mul_zero, Circle.exp_zero]
  · rw [hF1, mul_zero, mul_zero, Circle.exp_zero]
  · obtain ⟨⟨u, w⟩, rfl⟩ : ∃ p : Icc (0 : ℝ) 1 × Circle, c p = x := c.surjective x
    show levelRotation c (hFt 1) (P (c (u, w))) = _
    rw [hPψ, hψ u w]
    refine ((levelRotation_apply (hFt 1) u (Circle.exp (2 * Real.pi * g u) * w)).trans
      (congrArg (fun v : Circle => c (u, v)) ?_)).trans (levelRotation_apply _ u w).symm
    rw [← mul_assoc, ← Circle.exp_add]
    refine congrArg (fun a => Circle.exp a * w) ?_
    simp only [F]
    ring

end ShortProofs.TuraevViroExtended
