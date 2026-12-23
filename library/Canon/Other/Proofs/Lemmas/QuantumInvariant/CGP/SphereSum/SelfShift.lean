import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.BundleShift
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CrossingWinding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfModified
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumBase
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSumValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.WindingShift

/-!
# Shifted self-sums

A self-sum of a piece with a non-integral class is read beside the unit circle, and a shift along
its crossing function only changes the degree of that circle. So where a change of the degree of a
circle round the ends multiplies its value by a factor, so does the shift multiply the invariant;
by a modification off the balls this holds for the extended invariant and every self-sum.

## Main results

* `Canon.ColouredTriple.IsSelfSum.exists_strand_off_couponPicture`
* `Canon.ColouredTriple.IsSelfSum.exists_windShift_factor`
* `Canon.ColouredTriple.IsSelfSum.eq_mul_of_windShift`
-/

noncomputable section

open CategoryTheory Set Function Metric Filter
open scoped Real Manifold ContDiff Topology RealInnerProductSpace

namespace Canon

open Skein UnrolledWeightModule CircleSurgery

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {G : C(X.manifold.carrier, {z : ℂ // z ≠ 0})} {Lf : C(Y.manifold.carrier, ℝ)}

/-- A self-sum that shows a coupon with radial legs in the first ball has for each of its ends a
projective strand off both balls, if that end is projective. -/
theorem IsSelfSum.exists_strand_off_couponPicture (h : X.IsSelfSum Y φ₁ φ₂ e t x)
    {l : CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hl : (RibbonPicture.ofGraph Y.graph).restrict (φ₁ '' closedBall 0 4) =
      (couponPicture l).map φ₁) (p : l.Port) (hp : Projective (l.portEnd p).1) :
    ∃ k, Projective (Y.graph.strandColour k) ∧ ∃ s ∈ interior (Y.graph.domain k),
      Y.graph.curve k s ∉ φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4 := by
  obtain ⟨d, hd, hn, hcol, c, hc, hdir⟩ := exists_mem_couponPicture l p
    (R := 4) ⟨by norm_num, le_rfl⟩
  refine h.exists_strand_off hl (fun q hq ↦ ?_) (fun k hk z ↦ ?_)
    ⟨d, hd, by rwa [hcol], hn, ?_⟩
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
    rfl
  · obtain rfl := mem_singleton_iff.1 hk
    exact norm_radialCoupon_lt z.2
  · rw [hdir, inner_smul_right, real_inner_self_eq_norm_sq, hn]
    exact mul_ne_zero hc (by norm_num)

/-- **Shifts of a piece with a non-integral class.** Along the crossing function the invariants
of the self-sum change by the factor of the circle round the ends. -/
theorem IsSelfSum.exists_windShift_factor (h : X.IsSelfSum Y φ₁ φ₂ e t x)
    (hc : ConnectedSpace Y.manifold.carrier) (hY : Y.IsCompatible)
    (hω : ∃ γ : C(Circle, ↥Y.graph.imageᶜ),
      ∀ m : ℤ, Y.omega (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ))
    {χ : E3 → Y.manifold.carrier} (hχ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ) (hχi : Injective χ)
    (hχd : Disjoint (range χ) (φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4))
    (hax : ∀ z, χ z ∈ Y.graph.image ↔ z 0 = 0 ∧ z 1 = 0)
    {μY : C(Circle, ↥Y.graph.imageᶜ)}
    (hμ : ∀ w : Circle, (μY w : Y.manifold.carrier) = χ !₂[(w : ℂ).re, (w : ℂ).im, 0])
    (hμS : Y.omega (loopHomologyClass μY) ∉ integralDegrees)
    (hP : ∃ w ∈ t, Projective w.1)
    (hG : ∀ y ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
      (G (e y) : ℂ) = Complex.exp (2 * π * Complex.I * Lf y))
    (hL₁ : ∀ v ∈ closedBall (0 : E3) 4, Lf (φ₁ v) = crossingStep ‖v‖ - 1)
    (hL₂ : ∀ w ∈ closedBall (0 : E3) 4, Lf (φ₂ w) = crossingStep (4 / max ‖w‖ 1))
    (hL₀ : ∀ y, y ∉ φ₁ '' closedBall 0 4 → y ∉ φ₂ '' closedBall 0 4 → Lf y = 0)
    {q : ℂ → ℂ}
    (hq : ∀ a β : ℂ, (∀ n : ℤ, a ≠ n) → (∀ n : ℤ, a + β ≠ n) →
      ((kirbyColour r (a + β)).sum fun U z ↦ z • (SlicedTangle.encircling true t U :
        SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t).eval id
          fun _ _ g ↦ g) =
      q β • ((kirbyColour r a).sum fun U z ↦ z • (SlicedTangle.encircling true t U :
        SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t).eval id
          fun _ _ g ↦ g)) :
    ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧
      ∀ β β' : ℂ, (∀ n : ℤ, α + β ≠ n) → (∀ n : ℤ, α + β' ≠ n) → ∀ v v' : ℂ,
      IsCGPInvariant (X.windShift G (CircleWinding.turnDegree (-β))) v →
      IsCGPInvariant (X.windShift G (CircleWinding.turnDegree (-β'))) v' →
      v' = q (β' - β) * v := by
  obtain ⟨L₀, τ₀, ψ₀, σ₀, hτ₀, hg₀, hcore, hclass, hk₁, hk₂⟩ :=
    h.exists_pieceCharts (fun X hX _ ↦ X.exists_surgery_isReadBy hX) hc hY hω
  obtain ⟨P₁, hP₁, -⟩ := h.row
  obtain ⟨f, hf, hf', hfx⟩ := exists_columnPlaces hP₁.strictMono
  obtain ⟨A, L, U, hap, hn, τ, ψ, σ, G₀, g, hU, hLc, ⟨hτ, hg, -, -⟩, ⟨hR, hGP, hgI⟩,
    ⟨hcoreX, hpole⟩, -, hwin, E, F, hF, rfl, hE, hσL, hσU, -, -⟩ :=
    h.exists_windowReading hg₀ hτ₀ hk₁ hk₂ hcore hclass hχ hχi hχd hax hμ hμS
  have hL : L.toLink.image ⊆ windowMap '' {v ∈ range boxShell | 3 < ‖v‖} := fun z hz ↦ by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
    exact ⟨_, (hLc i s).2, (hLc i s).1.symm⟩
  have hLbox : L.toLink.image ⊆ range boxSpace := fun z hz ↦ by
    obtain ⟨_, ⟨⟨y, rfl⟩, -⟩, rfl⟩ := hL hz
    exact ⟨y, (windowMap_boxShell y).symm⟩
  have hS := disjoint_window_sphere (φ₁ := φ₁) (e := e) hg hF hU.1 hU.2.1 hL
    (fun k s ↦ (hσU k s).2) fun v hv ↦ by
      have hv4 : v ∈ closedBall (0 : E3) 4 := mem_closedBall_zero_iff.2 (by linarith)
      rw [(hE v (by linarith) (by linarith [seven_lt_exp_two_pi])
        fun hm ↦ (hk₁ v hv4).1 (mem_image_of_mem _ hm)).2, (hk₁ v hv4).2]
  obtain ⟨B, G₁, ΩL, W, k, μ, γ, -, hBmem, hBgerm, hG₁, hrow, -, -, -, hμU, hγ, hγg, hγV, hval⟩ :=
    h.exists_columnFunctional hP hf hf' hfx hU hLbox hτ hg hR hGP hgI hcoreX hpole
      (fun v hv h3 ↦ (hwin v hv h3).2) hS
  -- the curve of the circle winds once backwards
  have hJU : ∀ s, U.curve k (-s) = (Link.unlink 1).curve ⟨0, Nat.zero_lt_one⟩ s := fun s ↦ by
    rw [hU.2.1, curve_unlink_one]
    ext i
    fin_cases i <;> simp [HopfPair.horizontalCircle]
  have hK : (Link.unlink 1).image ⊆ (L.join U hap).toLink.image ∪
      (G₀.1.image ∪ (boxSpace ∘ windowColumn f) '' columnBox 2 4) := fun z hz ↦ by
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
    refine .inl (mem_iUnion.2 ⟨Fin.natAdd L.numComponents k, -s, ?_⟩)
    rw [SpatialFramedLink.join_curve_right, hJU]
    congr 1
    exact Subsingleton.elim (α := Fin 1) _ _
  have hoff : ∀ w, F (flatExterior (toSphereThree (μ w))) ∉ shellProj '' L₀.toLink.image := by
    rintro w ⟨v, hv, hve⟩
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hv
    have hi : L₀.curve j s = L₀.curve (Fin.cast hn (Fin.cast hn.symm j)) s := by simp
    rw [hi, ← (hσL (Fin.cast hn.symm j) s).2.2] at hve
    have hflat := (hF.bijective.1 hve).symm
    obtain ⟨hLi, hr, -⟩ := hLc (Fin.cast hn.symm j) s
    rw [← flatExterior_windowMap hr, ← hLi] at hflat
    have hy : L.curve (Fin.cast hn.symm j) s ∈ (L.join U hap).toLink.image :=
      mem_iUnion.2 ⟨Fin.castAdd U.numComponents (Fin.cast hn.symm j), s,
        by rw [SpatialFramedLink.join_curve_left]⟩
    have hout : ∀ z : E3, z ∉ (Link.unlink 1).image →
        toSphereThree z ∉ (Link.unlink 1).sphereImage := fun z hz hm ↦
      hz (toSphereThree_injective.mem_set_image.1 hm)
    have h1 : L.curve (Fin.cast hn.symm j) s ∉ (Link.unlink 1).image := by
      obtain ⟨y, hy'⟩ := hLbox (mem_iUnion.2 ⟨_, s, rfl⟩)
      exact hy' ▸ boxSpace_notMem_unlink y
    exact (μ w).2 (.inl (toSphereThree_injective (isSurgeryGluing_flat.exterior_injective
      (hout _ fun hm ↦ (μ w).2 (hK hm)) (hout _ h1) hflat) ▸ hy))
  have hinc : CircleWinding.increment
      ((G.comp ⟨Subtype.val, continuous_subtype_val⟩).comp γ) = -(2 * π * Complex.I) :=
    h.increment_windowMeridian (γ := ⟨fun w ↦ (γ w : X.manifold.carrier), by fun_prop⟩) hG hL₁ hL₂
      hL₀ (fun a ha b hb ↦ hg₀.exterior_injective ha hb) hk₁ hk₂ hF hE hK
      (a := (L.join U hap).curve (Fin.natAdd L.numComponents k))
      (fun s ↦ by rw [SpatialFramedLink.join_curve_right, hU.2.1]) hμU hoff fun w ↦ hγ w
  obtain ⟨P, hPd, hPX⟩ := exists_isDrawing_id_of_windowReading hf hf' hg hR hGP
    (fun v hv h3 ↦ (hwin v hv h3).2) hBmem hBgerm hG₁ hrow
  -- the value
  obtain ⟨α, hα⟩ := QuotientAddGroup.mk_surjective (g (Fin.natAdd L.numComponents k))
  set D := (deltaPlus r ^ (L.join U hap).sigmaPos * deltaMinus r ^ (L.join U hap).sigmaNeg)⁻¹
  set S := fun a : ℂ ↦ (kirbyColour r a).sum fun U z ↦ z • (SlicedTangle.encircling true t U :
    SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t).eval id
      fun _ _ g ↦ g
  have hv : ∀ β : ℂ, (∀ n : ℤ, α + β ≠ n) → ∀ v,
      IsCGPInvariant (X.windShift G (CircleWinding.turnDegree (-β))) v →
      v = D * W (S (α + β)) := fun β hβ v hv ↦ by
    refine eq_encircled_of_columnFunctional (γ := γ) hPd hPX hval
      (θ := (X.windShift G (CircleWinding.turnDegree (-β))).omega) (fun c hc' ↦ ?_) ?_ hβ hv
    · refine (windShift_omega G _ c).trans ?_
      rw [ContinuousMap.comp_assoc, h.increment_eq_zero_of_off_sphere hG
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥X.graph.imageᶜ, _)).comp c)
        fun u hu ↦ hc' u (.inr hu), map_zero, add_zero]
    · refine (windShift_omega G _ γ).trans ?_
      rw [hγg, ← hα, hinc, show -(2 * π * Complex.I) = ((-1 : ℤ) : ℂ) * (2 * π * Complex.I) by
        push_cast; ring, CircleWinding.turnDegree_int_mul, neg_one_zsmul,
        ← QuotientAddGroup.mk_neg, neg_neg, ← QuotientAddGroup.mk_add]
  refine ⟨α, fun n hn ↦ notMem_integralDegrees.1 (hgI (Fin.natAdd L.numComponents k)) n
      (by rw [← hα, hn]),
    fun β β' hβ hβ' v v' hv₁ hv₂ ↦ ?_⟩
  rw [hv β hβ v hv₁, hv β' hβ' v' hv₂, show α + β' = α + β + (β' - β) by ring]
  simp only [S]
  rw [hq (α + β) (β' - β) hβ (by rwa [show α + β + (β' - β) = α + β' by ring]), map_smul,
    smul_eq_mul]
  ring

/-- **Shifted self-sums.** If a change of the degree of a circle round the ends multiplies its
value by a multiplicative factor `q`, the shift by `β` along the crossing function multiplies the
extended invariant of a self-sum by `q β`, where a projective strand leaves the balls. -/
theorem IsSelfSum.eq_mul_of_windShift (h : X.IsSelfSum Y φ₁ φ₂ e t x)
    (hc : ConnectedSpace Y.manifold.carrier) (hY : Y.IsCompatible)
    (hoff : ∃ k, Projective (Y.graph.strandColour k) ∧
      ∃ s ∈ interior (Y.graph.domain k),
        Y.graph.curve k s ∉ φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4)
    (hP : ∃ w ∈ t, Projective w.1)
    (hG : ∀ y ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
      (G (e y) : ℂ) = Complex.exp (2 * π * Complex.I * Lf y))
    (hL₁ : ∀ v ∈ closedBall (0 : E3) 4, Lf (φ₁ v) = crossingStep ‖v‖ - 1)
    (hL₂ : ∀ w ∈ closedBall (0 : E3) 4, Lf (φ₂ w) = crossingStep (4 / max ‖w‖ 1))
    (hL₀ : ∀ y, y ∉ φ₁ '' closedBall 0 4 → y ∉ φ₂ '' closedBall 0 4 → Lf y = 0)
    {q : ℂ → ℂ} (hq₀ : q 0 = 1) (hmul : ∀ a b, q (a + b) = q a * q b)
    (hq : ∀ a β : ℂ, (∀ n : ℤ, a ≠ n) → (∀ n : ℤ, a + β ≠ n) →
      ((kirbyColour r (a + β)).sum fun U z ↦ z • (SlicedTangle.encircling true t U :
        SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t).eval id
          fun _ _ g ↦ g) =
      q β • ((kirbyColour r a).sum fun U z ↦ z • (SlicedTangle.encircling true t U :
        SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t).eval id
          fun _ _ g ↦ g))
    {β v v' : ℂ} (hv : X.IsExtendedCGPInvariant v)
    (hv' : IsExtendedCGPInvariant (X.windShift G (CircleWinding.turnDegree (-β))) v') :
    v' = q β * v := by
  obtain ⟨G₂, hG₂, θ, G', hG', θ', hs, hX', hY', hmod, -, hω, -, -, -, χ, μ, hχ, hχi, hχd, hax,
    hμ, hμS⟩ := h.exists_modified hv.2.1.1 hY hoff
  set Z : ColouredTriple r := ⟨X.manifold, G', hG', θ'⟩
  obtain ⟨α, hα, hfac⟩ := hs.exists_windShift_factor hc hY' hω hχ hχi hχd hax hμ hμS hP hG hL₁
    hL₂ hL₀ hq
  -- the shifts have invariants with non-integral classes
  have hval : ∀ b, ∃ y, IsCGPInvariant (Z.windShift G (CircleWinding.turnDegree (-b))) y := fun b ↦
    exists_isCGPInvariant hv.not_four_dvd _ hv.1 (IsCompatible.windShift (X := Z) G _ hX')
      (by
        exact IsLocalModification.exists_omega_ne_int
          (X := X.windShift G (CircleWinding.turnDegree (-b)))
          (IsLocalModification.windShift G (CircleWinding.turnDegree (-b)) (hG := hG') hmod))
  have hext : ∀ (b u y : ℂ),
      IsExtendedCGPInvariant (X.windShift G (CircleWinding.turnDegree (-b))) u →
      IsCGPInvariant (Z.windShift G (CircleWinding.turnDegree (-b))) y → u = y := fun b u y hu hy ↦
    IsExtendedCGPInvariant.eq_of_isLocalModification hu
      (IsLocalModification.windShift G (CircleWinding.turnDegree (-b)) (hG := hG') hmod) hy
  have h0 : X.windShift G (CircleWinding.turnDegree (-(0 : ℂ))) = X := by
    rw [show CircleWinding.turnDegree (-(0 : ℂ)) = 0 from AddMonoidHom.ext fun z ↦ by
      simp [CircleWinding.turnDegree]]
    exact windShift_zero G
  obtain ⟨y₀, hy₀⟩ := hval 0
  obtain ⟨y₁, hy₁⟩ := hval β
  rw [hext β v' y₁ hv' hy₁, hext 0 v y₀ (by rw [h0]; exact hv) hy₀]
  -- a step through a shift far from the integers
  set Z' := Z.windShift G (CircleWinding.turnDegree (-β))
  have hs' : Z'.IsSelfSum ⟨Y.manifold, G₂, hG₂, θ⟩ φ₁ φ₂ e t x :=
    IsSelfSum.windShift (X := Z) G _ hs ⟨fun y ↦ 2 * π * Complex.I * Lf y, by fun_prop⟩ hG
  obtain ⟨α', hα', hfac'⟩ := hs'.exists_windShift_factor hc hY' hω hχ hχi hχd hax hμ hμS hP hG
    hL₁ hL₂ hL₀ hq
  set T : ℝ := |α.im| + |α'.im| + |β.im| + 1 with hT
  have hαT : α.im + T ≠ 0 := fun h0 ↦ by
    linarith [neg_abs_le α.im, abs_nonneg α'.im, abs_nonneg β.im]
  have hαT' : α'.im + T - β.im ≠ 0 := fun h0 ↦ by
    linarith [neg_abs_le α'.im, le_abs_self β.im, abs_nonneg α.im]
  set b : ℂ := T * Complex.I with hb
  obtain ⟨y, hy⟩ := hval b
  have h₁ : y = q (b - 0) * y₀ := hfac 0 b (by simpa using hα)
    (fun n e ↦ hαT (by simpa [hb] using congrArg Complex.im e)) y₀ y hy₀ hy
  have hturn : ∀ c c' : ℂ, CircleWinding.turnDegree c + CircleWinding.turnDegree c' =
      CircleWinding.turnDegree (c + c') := fun c c' ↦ AddMonoidHom.ext fun z ↦ by
    simp [CircleWinding.turnDegree, add_div, add_mul]
  have hshift : ∀ c : ℂ, Z'.windShift G (CircleWinding.turnDegree (-c)) =
      Z.windShift G (CircleWinding.turnDegree (-(β + c))) := fun c ↦ by
    rw [neg_add, ← hturn]
    exact windShift_windShift (X := Z) G _ _
  have h₂ : y = q (b - β - 0) * y₁ := hfac' 0 (b - β) (by simpa using hα')
    (fun n e ↦ hαT' (by simpa [hb, add_sub] using congrArg Complex.im e)) y₁ y
    (by rw [hshift, add_zero]; exact hy₁) (by rw [hshift, add_sub_cancel]; exact hy)
  simp only [sub_zero] at h₁ h₂
  have hq0 : q (b - β) ≠ 0 := left_ne_zero_of_mul_eq_one
    (b := q (β - b)) (by rw [← hmul, show b - β + (β - b) = 0 by ring, hq₀])
  refine mul_left_cancel₀ hq0 ?_
  rw [← h₂, h₁, ← mul_assoc, ← hmul, sub_add_cancel]

end ColouredTriple

end Canon

end
