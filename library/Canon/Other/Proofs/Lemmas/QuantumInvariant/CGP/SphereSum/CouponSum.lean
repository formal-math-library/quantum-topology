import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Algebra
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.RadialCoupon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.UnitValue

/-!
# Sums along a sphere between two coupons with radial legs

Let the two balls of a sum show a coupon with radial legs out of the ends across the sphere and one
into them. These pictures meet the conditions of the product form, so if the ends map to the unit
by the multiples of the first coupon only, the invariants of the pieces multiply to one multiple
of that of the sum. A downward and an upward end coloured by the same `V_a` map to the unit by
the multiples of any nonzero morphism.

## Main results

* `Canon.UnrolledWeightModule.exists_eq_smul_of_ne_zero_pair`
* `Canon.ColouredTriple.IsSphereSum.mul_eq_mul_value_couponPicture`,
  `Canon.ColouredTriple.IsSphereSum.mul_eq_mul_of_forall_value`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Metric
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon

open Skein UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace Skein

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (l : CouponLabel κ Coupon)

/-- A leg of the coupon picture starts inside the unit ball. -/
lemma exists_norm_lt_one_couponPicture (p : l.Port) :
    ∃ d ∈ (couponPicture l).ribbons, ‖d.framed.proj‖ < 1 ∧ d.colour = (l.portEnd p).1 := by
  have hn : ‖(22 / 25 : ℝ) • legDirection (l.portPoint p)‖ < 1 := by
    rw [← radialCoupon_eq_smul (portPoint_snd_eq l p)]
    exact norm_radialCoupon_lt (l.portPoint_mem p)
  refine ⟨_, ⟨p, 22 / 25, (2 * (l.portPoint p).2 - 1) * -leftSign (l.portEnd p).2, le_rfl,
    hn.le.trans (by norm_num), ?_, rfl⟩, hn, rfl⟩
  rw [mul_assoc]
  exact mul_self_pos.2 (mul_ne_zero (by rcases portPoint_snd_eq l p with h | h <;> norm_num [h])
    (neg_ne_zero.2 (leftSign_ne_zero _)))

/-- From the unit sphere to the radius four the coupon picture runs along the radii. -/
lemma smul_mem_couponPicture {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ (couponPicture l).points)
    (h1 : ‖v‖ = 1) {s : ℝ} (hs : s ∈ Ioo (1 : ℝ) 4) : s • v ∈ (couponPicture l).points := by
  rw [mem_points_couponPicture] at hv ⊢
  rcases hv with ⟨q, hq, rfl⟩ | ⟨p, c, hc, -, rfl⟩
  · exact absurd h1 (norm_radialCoupon_lt hq).ne
  · refine Or.inr ⟨p, s * c, by nlinarith [hs.1], ?_, smul_smul _ _ _⟩
    rw [mul_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.1]), h1, mul_one]
    exact hs.2.le

/-- Below a coupon the legs fall to the height `-22/25` of the lower side of the square. -/
lemma exists_height_couponPicture {t : List (TangleEnd κ)} (f : Coupon t []) :
    ∃ h₀ : ℝ, ∀ d ∈ (couponPicture ⟨t, [], f⟩).ribbons, coord 1 d.direction ≠ 0 ∧
      ((∃ c ∈ (couponPicture ⟨t, [], f⟩).coupons, d.framed.proj ∈ range c.1) →
        d.framed.proj 1 = h₀) := by
  refine ⟨-(22 / 25), ?_⟩
  rintro _ ⟨p, s, c, hs, -, hc, rfl⟩
  obtain j | j := p
  swap
  · exact j.elim0
  have h1 : (legDirection (CouponLabel.portPoint (⟨t, [], f⟩ : CouponLabel κ Coupon)
      (.inl j))) 1 = -1 := by
    simp [legDirection, CouponLabel.portPoint]
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  refine ⟨?_, ?_⟩
  · simp [coord, h1, hc0]
  · rintro ⟨k, hk, q, hq⟩
    obtain rfl := mem_singleton_iff.1 hk
    have he := congrArg (fun v : E3 => v 1) hq
    show (s • legDirection _ : E3) 1 = _
    simp only [PiLp.smul_apply, smul_eq_mul, h1] at he ⊢
    rw [radialCoupon_eq] at he
    simp [ballBox] at he
    have h0 : (0 : ℝ) ≤ q.1.2 := q.2.1.2
    linarith

end Skein

namespace UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {a : ℂ}

/-- The ends `V_a` downward and upward map to the unit by the multiples of any nonzero morphism. -/
theorem exists_eq_smul_of_ne_zero_pair
    {f : endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)] ⟶
      endsObject id ([] : List (TangleEnd (UnrolledWeightModule r)))} (hf : f ≠ 0)
    (c : endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)] ⟶
      endsObject id ([] : List (TangleEnd (UnrolledWeightModule r)))) : ∃ z : ℂ, c = z • f := by
  let E : endsObject id [(highestWeightModule r a, false), (highestWeightModule r a, true)] ≅
      dualPair r a a := whiskerLeftIso _ (ρ_ _) ≪≫ β_ _ _
  obtain ⟨z, hz⟩ := exists_eq_smul_pivotalEvaluation (E.inv ≫ c)
  obtain ⟨w, hw⟩ := exists_eq_smul_pivotalEvaluation (E.inv ≫ f)
  have hw0 : w ≠ 0 := fun h => hf ((cancel_epi E.inv).1
    (hw.trans (by rw [h, zero_smul, Limits.comp_zero]; rfl)))
  refine ⟨z / w, (cancel_epi E.inv).1 (hz.trans ?_)⟩
  refine Eq.trans ?_ (Linear.comp_smul _ _ _ E.inv (z / w) f).symm
  refine Eq.trans ?_ (congrArg ((z / w) • ·) hw.symm)
  exact ((smul_smul _ _ _).trans (by rw [div_mul_cancel₀ _ hw0])).symm

end UnrolledWeightModule

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] {t : List (TangleEnd (UnrolledWeightModule r))}
  {x : Fin t.length → ℝ} {f : CouponColour (UnrolledWeightModule r) t []}
  {g : CouponColour (UnrolledWeightModule r) [] t}

/-- The coupon picture of ends with a projective one has radial legs, its coupon in the unit
ball and a projective leg both inside the unit ball and across the sphere of radius four. -/
lemma couponPicture_conditions (ht : ∃ e ∈ t, Projective e.1)
    (l : CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))
    (hl : ∀ e ∈ t, ∃ p : l.Port, l.portEnd p = e) :
    (∀ q ∈ (couponPicture l).ribbons, q.direction.proj = q.framed.proj) ∧
      (∀ c ∈ (couponPicture l).coupons, ∀ p, ‖c.1 p‖ < 1) ∧
      (∃ q ∈ (couponPicture l).ribbons, Projective q.colour ∧ ‖q.framed.proj‖ = 4 ∧
        ⟪q.framed.proj, (q.direction.2 : E3)⟫ ≠ 0) ∧
      ∃ q ∈ (couponPicture l).ribbons, Projective q.colour ∧ ‖q.framed.proj‖ < 1 := by
  obtain ⟨e, he, hproj⟩ := ht
  obtain ⟨p, hp⟩ := hl e he
  obtain ⟨d, hd, hn, hcol, c, hc, hdir⟩ := exists_mem_couponPicture l p (R := 4)
    ⟨by norm_num, le_rfl⟩
  obtain ⟨d', hd', hn', hcol'⟩ := exists_norm_lt_one_couponPicture l p
  refine ⟨?_, fun k hk q => ?_, ⟨d, hd, by rw [hcol, hp]; exact hproj, hn, ?_⟩,
    d', hd', by rw [hcol', hp]; exact hproj, hn'⟩
  · rintro _ ⟨_, _, _, _, _, _, rfl⟩
    rfl
  · obtain rfl := mem_singleton_iff.1 hk
    exact norm_radialCoupon_lt q.2
  · rw [hdir, inner_smul_right, real_inner_self_eq_norm_sq, hn]
    exact mul_ne_zero hc (by norm_num)

private lemma exists_port_inl (e : TangleEnd (UnrolledWeightModule r)) (he : e ∈ t) :
    ∃ p : CouponLabel.Port (⟨t, [], f⟩ : CouponLabel _ (CouponColour (UnrolledWeightModule r))),
      CouponLabel.portEnd _ p = e := by
  obtain ⟨j, rfl⟩ := List.get_of_mem he
  exact ⟨.inl j, rfl⟩

private lemma exists_port_inr (e : TangleEnd (UnrolledWeightModule r)) (he : e ∈ t) :
    ∃ p : CouponLabel.Port (⟨[], t, g⟩ : CouponLabel _ (CouponColour (UnrolledWeightModule r))),
      CouponLabel.portEnd _ p = e := by
  obtain ⟨j, rfl⟩ := List.get_of_mem he
  exact ⟨.inr j, rfl⟩

variable (ht : ∃ e ∈ t, Projective e.1)
  (hf : ∀ c : endsObject id t ⟶ endsObject id ([] : List (TangleEnd (UnrolledWeightModule r))),
    ∃ z : ℂ, c = z • f)

include ht hf

/-- **The product form for coupons.** When the balls of a sum show the coupons `f` and `g` with
radial legs and every morphism from the ends to the unit is a multiple of `f`, the invariants of
the pieces multiply to that of the sum times the value `u` of the sphere with the two coupons. -/
theorem IsSphereSum.mul_eq_mul_value_couponPicture {X Y₁ Y₂ : ColouredTriple r}
    {ψ₁ : E3 → Y₁.manifold.carrier} {ψ₂ : E3 → Y₂.manifold.carrier}
    {e₁ : Y₁.manifold.carrier → X.manifold.carrier} {e₂ : Y₂.manifold.carrier → X.manifold.carrier}
    (h : X.IsSphereSum Y₁ Y₂ ψ₁ ψ₂ e₁ e₂ t x)
    (h₁ : (RibbonPicture.ofGraph Y₁.graph).restrict (ψ₁ '' closedBall 0 4) =
      (couponPicture ⟨t, [], f⟩).map ψ₁)
    (h₂ : (RibbonPicture.ofGraph Y₂.graph).restrict (ψ₂ '' closedBall 0 4) =
      (couponPicture ⟨[], t, g⟩).map ψ₂)
    {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) SphereThree} (hT : T.numEnds = 0)
    (hin : (RibbonPicture.ofGraph T).restrict (toSphereThree '' ball 0 4) =
      ((couponPicture ⟨t, [], f⟩).restrict (ball 0 4)).map toSphereThree)
    (hout : (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
      ((couponPicture ⟨[], t, g⟩).restrict (ball 0 4)).map turnChart)
    {u : ℂ} (hu : ∀ θ : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      IsCompatible ⟨GreatCircle.sphereManifold, T, hT, θ⟩ →
        IsCGPInvariant ⟨GreatCircle.sphereManifold, T, hT, θ⟩ u)
    {v v₁ v₂ : ℂ} (hv : X.IsExtendedCGPInvariant v) (hv₁ : Y₁.IsExtendedCGPInvariant v₁)
    (hv₂ : Y₂.IsExtendedCGPInvariant v₂) : v₁ * v₂ = u * v := by
  obtain ⟨hd₁, hc₁, hexit₁, -⟩ := couponPicture_conditions ht ⟨t, [], f⟩ exists_port_inl
  obtain ⟨hd₂, hc₂, hexit₂, hin₂⟩ := couponPicture_conditions ht ⟨[], t, g⟩ exists_port_inr
  obtain ⟨Q, hQ, hbox⟩ := exists_isDrawing_couponPicture
    (⟨t, [], f⟩ : CouponLabel _ (CouponColour (UnrolledWeightModule r)))
  obtain ⟨h₀, hlow⟩ := exists_height_couponPicture f
  exact h.mul_eq_mul_value hd₁ hd₂ hc₁ hc₂ hexit₁ hexit₂ h₁ h₂ ht hin₂
    (fun v hv h1 s hs => smul_mem_couponPicture _ hv h1 hs)
    ⟨h₀, fun q hq _ => hlow q hq⟩ hf hQ hbox (eval_couponDiagram f) hT hin hout hu hv hv₁ hv₂

/-- When all spheres with the two coupons have no value but `u`, the invariants of the pieces
multiply to `u` times that of the sum. -/
theorem IsSphereSum.mul_eq_mul_of_forall_value {X Y₁ Y₂ : ColouredTriple r}
    {ψ₁ : E3 → Y₁.manifold.carrier} {ψ₂ : E3 → Y₂.manifold.carrier}
    {e₁ : Y₁.manifold.carrier → X.manifold.carrier} {e₂ : Y₂.manifold.carrier → X.manifold.carrier}
    (h : X.IsSphereSum Y₁ Y₂ ψ₁ ψ₂ e₁ e₂ t x)
    (h₁ : (RibbonPicture.ofGraph Y₁.graph).restrict (ψ₁ '' closedBall 0 4) =
      (couponPicture ⟨t, [], f⟩).map ψ₁)
    (h₂ : (RibbonPicture.ofGraph Y₂.graph).restrict (ψ₂ '' closedBall 0 4) =
      (couponPicture ⟨[], t, g⟩).map ψ₂)
    {u : ℂ} (hu : ∀ {T : EmbeddedRibbonGraph (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (𝓡 3) SphereThree} (hT : T.numEnds = 0),
      (RibbonPicture.ofGraph T).restrict (toSphereThree '' ball 0 4) =
          ((couponPicture ⟨t, [], f⟩).restrict (ball 0 4)).map toSphereThree →
        (RibbonPicture.ofGraph T).restrict (turnChart '' ball 0 4) =
            ((couponPicture ⟨[], t, g⟩).restrict (ball 0 4)).map turnChart →
          ∀ θ w, IsCGPInvariant ⟨GreatCircle.sphereManifold, T, hT, θ⟩ w → w = u)
    {v v₁ v₂ : ℂ} (hv : X.IsExtendedCGPInvariant v) (hv₁ : Y₁.IsExtendedCGPInvariant v₁)
    (hv₂ : Y₂.IsExtendedCGPInvariant v₂) : v₁ * v₂ = u * v := by
  obtain ⟨hd₁, hc₁, hexit₁, -⟩ := couponPicture_conditions ht ⟨t, [], f⟩ exists_port_inl
  obtain ⟨hd₂, hc₂, hexit₂, hin₂⟩ := couponPicture_conditions ht ⟨[], t, g⟩ exists_port_inr
  obtain ⟨T, hT, hin, hout⟩ := h.exists_unitGraph hd₁ hd₂ hc₁ hc₂ hexit₁ hexit₂ h₁ h₂
    hv₁.1 hv₁.2.1.1 hv₂.1 hv₂.2.1.1
  obtain ⟨e, he, -⟩ := exists_unitGraph_strand hout hin₂
  obtain ⟨w, hw⟩ := exists_isCGPInvariant_sphere hv₁.not_four_dvd T hT ⟨e, he⟩
  exact h.mul_eq_mul_value_couponPicture ht hf h₁ h₂ hT hin hout
    (fun θ hθ => hu hT hin hout θ w (hw θ hθ) ▸ hw θ hθ) hv hv₁ hv₂

end ColouredTriple

end Canon

end
