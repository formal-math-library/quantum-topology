import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotMeridian
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Crossing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.IsotopyComparison
import Canon.Other.Proofs.Lemmas.Topology.LogClassLift

/-!
# The windings of the crossing function

The crossing function of a self-sum has a logarithm off the glued sphere. Read in the period of
the dilation it is a function of the radius that gains one turn over the period, so on a meridian
of the unit circle run clockwise it winds once backwards.

## Main results

* `Canon.ColouredTriple.IsSelfSum.increment_eq_zero_of_off_sphere`
* `Canon.ColouredTriple.IsSelfSum.increment_windowMeridian`
-/

noncomputable section

open Set Function Metric Filter
open scoped Real Manifold ContDiff Topology

namespace Canon.ColouredTriple

open CircleSurgery

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {G : C(X.manifold.carrier, {z : ℂ // z ≠ 0})} {Lf : C(Y.manifold.carrier, ℝ)}

/-- A curve off the glued sphere does not wind under the crossing function, as there the piece
gives it a logarithm. -/
theorem IsSelfSum.increment_eq_zero_of_off_sphere (h : X.IsSelfSum Y φ₁ φ₂ e t x)
    (hG : ∀ y ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
      (G (e y) : ℂ) = Complex.exp (2 * π * Complex.I * Lf y))
    (c : C(Circle, X.manifold.carrier)) (hc : ∀ w, c w ∉ e '' (φ₁ '' sphere 0 2)) :
    CircleWinding.increment (G.comp c) = 0 := by
  set B := φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1
  set U := (φ₁ '' closedBall 0 2 ∪ φ₂ '' closedBall 0 2)ᶜ with hU
  have hUB : U ⊆ Bᶜ := compl_subset_compl.2 (union_subset_union
    (image_mono (closedBall_subset_closedBall one_le_two))
    (image_mono (closedBall_subset_closedBall one_le_two)))
  have hUo : IsOpen U :=
    ((h.chart₁.isClosed_image 2).union (h.chart₂.isClosed_image 2)).isOpen_compl
  have hbig : ∀ {v : E3}, φ₁ v ∈ U → 2 < ‖v‖ := fun {v} hv ↦
    not_le.1 fun hle ↦ hv (.inl ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩)
  have hbig' : ∀ {w : E3}, φ₂ w ∈ U → 2 < ‖w‖ := fun {w} hw ↦
    not_le.1 fun hle ↦ hw (.inr ⟨w, mem_closedBall_zero_iff.2 hle, rfl⟩)
  have hpair : ∀ v ∈ collarShell, φ₁ v ∈ U → φ₂ (sphereTurn v) ∈ U → False := fun v _ h1 h2 ↦ by
    have ha := hbig h1
    have hb := hbig' h2
    rw [norm_sphereTurn, lt_div_iff₀ (by linarith)] at hb
    linarith
  have hinj : InjOn e U := fun p hp q hq he ↦ by
    rcases h.eq_iff p (hUB hp) q (hUB hq) he with rfl | ⟨v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [rfl, (hpair v hv hp hq).elim, (hpair v hv hq hp).elim]
  have hex : ∀ w, ∃ y ∈ U, e y = c w := fun w ↦ by
    obtain ⟨y, hy, hye⟩ := h.surjective.ge (mem_univ (c w))
    by_cases hyU : y ∈ U
    · exact ⟨y, hyU, hye⟩
    rcases not_notMem.1 hyU with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · have h2 : ‖v‖ < 2 := (mem_closedBall_zero_iff.1 hv).lt_of_ne fun he ↦
        hc w ⟨φ₁ v, ⟨v, mem_sphere_zero_iff_norm.2 he, rfl⟩, hye⟩
      have h1 : 1 < ‖v‖ := not_le.1 fun hle ↦ hy (.inl ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩)
      have hs : v ∈ collarShell := ⟨h1, by linarith⟩
      have hn : 2 < ‖sphereTurn v‖ := by
        rw [norm_sphereTurn, lt_div_iff₀ (by linarith)]
        linarith
      refine ⟨φ₂ (sphereTurn v), ?_, (h.turn v hs).symm.trans hye⟩
      rintro (hm | ⟨u, hu, hue⟩)
      · exact disjoint_left.1 h.disjoint (image_mono (closedBall_subset_closedBall (by norm_num))
          hm) ⟨_, mem_closedBall_zero_iff.2 (sphereTurn_mem_collarShell hs).2.le, rfl⟩
      · rw [h.chart₂.injective hue] at hu
        linarith [mem_closedBall_zero_iff.1 hu]
    · have h1 : 1 < ‖v‖ := not_le.1 fun hle ↦ hy (.inr ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩)
      have hs : v ∈ collarShell := ⟨h1, by linarith [mem_closedBall_zero_iff.1 hv]⟩
      have hs' := sphereTurn_mem_collarShell hs
      have he : e (φ₁ (sphereTurn v)) = c w := by
        rw [h.turn _ hs', sphereTurn_sphereTurn, hye]
      have hn : 2 < ‖sphereTurn v‖ := by
        refine lt_of_le_of_ne ?_ fun hn ↦
          hc w ⟨_, ⟨_, mem_sphere_zero_iff_norm.2 hn.symm, rfl⟩, he⟩
        rw [norm_sphereTurn, le_div_iff₀ (by linarith)]
        linarith [mem_closedBall_zero_iff.1 hv]
      refine ⟨φ₁ (sphereTurn v), ?_, he⟩
      rintro (⟨u, hu, hue⟩ | hm)
      · rw [h.chart₁.injective hue] at hu
        linarith [mem_closedBall_zero_iff.1 hu]
      · exact disjoint_left.1 h.disjoint ⟨_, mem_closedBall_zero_iff.2 hs'.2.le, rfl⟩
          (image_mono (closedBall_subset_closedBall (by norm_num)) hm)
  choose y hy hye using hex
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun w ↦ by
    obtain ⟨Φ, hΦ, hΦe⟩ := h.exterior.isLocalDiffeomorphAt (y w) (hUB (hy w))
    have hw : c w ∈ Φ.target := hye w ▸ hΦe hΦ ▸ Φ.map_source hΦ
    have hc' : ContinuousAt (fun u ↦ Φ.symm (c u)) w :=
      (Φ.symm.contMDiffOn_toFun.continuousOn.continuousAt
        (Φ.open_target.mem_nhds hw)).comp c.continuous.continuousAt
    have hy0 : Φ.symm (c w) = y w := by
      rw [← hye w, hΦe hΦ]
      exact Φ.left_inv hΦ
    refine hc'.congr ?_
    filter_upwards [c.continuous.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hw),
      hc'.preimage_mem_nhds (hUo.mem_nhds (hy0.symm ▸ hy w))] with u hu huU
    refine hinj huU (hy u) ?_
    rw [hye u]
    exact (hΦe (Φ.map_target hu)).trans (Φ.right_inv hu)
  exact CircleWinding.increment_eq_zero_of_exp _
    ⟨fun w ↦ 2 * π * Complex.I * Lf (y w), by fun_prop⟩ fun w ↦
      (congrArg (fun p ↦ (G p : ℂ)) (hye w).symm).trans (hG _ (hUB (hy w)))

/-- The crossing function over one period of the dilation. -/
private def periodCrossing (u : ℝ) : ℝ :=
  crossingStep u + crossingStep (u / Real.exp (2 * π)) - 1

/-- A point of the period has under the crossing function of the piece the crossing function of
its radius. -/
private lemma crossing_eq
    {L : Link} {ψ : SphereThree → Y.manifold.carrier}
    (hψ : InjOn ψ L.sphereImageᶜ)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ w ∈ closedBall (0 : E3) 4,
      periodTurnChart w ∉ L.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w)
    (hL₁ : ∀ v ∈ closedBall (0 : E3) 4, Lf (φ₁ v) = crossingStep ‖v‖ - 1)
    (hL₂ : ∀ w ∈ closedBall (0 : E3) 4, Lf (φ₂ w) = crossingStep (4 / max ‖w‖ 1))
    (hL₀ : ∀ y, y ∉ φ₁ '' closedBall 0 4 → y ∉ φ₂ '' closedBall 0 4 → Lf y = 0)
    {v : E3} (h2 : 2 ≤ ‖v‖) (hΛ : ‖v‖ < 2 * Real.exp (2 * π)) (hv : v ∉ L.image) :
    Lf (ψ (toSphereThree v)) = periodCrossing ‖v‖ := by
  have h7 := seven_lt_exp_two_pi
  have hΛ0 : 0 < Real.exp (2 * π) := Real.exp_pos _
  by_cases h4 : ‖v‖ ≤ 4
  · have hb := mem_closedBall_zero_iff.2 h4
    rw [(hk₁ v hb).2, hL₁ v hb, periodCrossing,
      crossingStep_of_le (u := ‖v‖ / Real.exp (2 * π))
        (by rw [div_le_iff₀ hΛ0]; linarith), add_zero]
  have hbig : crossingStep ‖v‖ = 1 := crossingStep_of_ge (by linarith [not_le.1 h4])
  by_cases hhi : Real.exp (2 * π) ≤ ‖v‖
  · set w := sphereTurn ((Real.exp (2 * π))⁻¹ • v) with hw
    have hn : ‖w‖ = 4 * Real.exp (2 * π) / ‖v‖ := by
      rw [hw, norm_sphereTurn, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hΛ0.le)]
      field_simp
    have hv0 : 0 < ‖v‖ := by linarith
    have hw1 : 2 < ‖w‖ := by rw [hn, lt_div_iff₀ hv0]; linarith
    have hb : w ∈ closedBall (0 : E3) 4 := mem_closedBall_zero_iff.2 (by
      rw [hn, div_le_iff₀ hv0]; linarith)
    have he : periodTurnChart w = toSphereThree v := by
      rw [periodTurnChart_eq (norm_pos_iff.1 (by linarith)), hw, sphereTurn_sphereTurn, smul_smul,
        mul_inv_cancel₀ hΛ0.ne', one_smul]
    rw [← he, (hk₂ w hb).2, hL₂ w hb, max_eq_left (by linarith), hn, periodCrossing, hbig,
      add_sub_cancel_left]
    congr 1
    field_simp
  have hvS : toSphereThree v ∈ L.sphereImageᶜ := fun hm ↦
    hv (toSphereThree_injective.mem_set_image.1 hm)
  rw [hL₀, periodCrossing, hbig, add_sub_cancel_left, crossingStep_of_le]
  · rw [div_le_iff₀ hΛ0]; linarith [not_le.1 hhi]
  · rintro ⟨w, hw, hwe⟩
    rw [← (hk₁ w hw).2] at hwe
    rw [toSphereThree_injective (hψ (hk₁ w hw).1 hvS hwe)] at hw
    exact h4 (mem_closedBall_zero_iff.1 hw)
  · rintro ⟨w, hw, hwe⟩
    rw [← (hk₂ w hw).2] at hwe
    have he := hψ (hk₂ w hw).1 hvS hwe
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [periodTurnChart, smul_zero, turnChart_zero] at he
      exact toSphereThree_ne_northPole v he.symm
    rw [periodTurnChart_eq hw0] at he
    refine hhi ?_
    rw [← toSphereThree_injective he, norm_smul, Real.norm_of_nonneg hΛ0.le, norm_sphereTurn,
      le_mul_iff_one_le_right hΛ0, one_le_div (norm_pos_iff.2 hw0)]
    exact mem_closedBall_zero_iff.1 hw

/-- The circle coordinate of the projection of the shell is the angle of the logarithm of the
radius, turned by a quarter. -/
private lemma shellProj_fst {v : E3} (hv : v ≠ 0) :
    (((shellProj v).1 : Circle) : ℂ) =
      Complex.exp (((π / 2 + Real.log (‖v‖ / 2) : ℝ) : ℂ) * Complex.I) := by
  show ((Circle.exp (Real.log ‖shellEquiv v‖) : Circle) : ℂ) = _
  have hz : ‖Link.zReflection v‖ = ‖v‖ := by
    simp [Link.zReflection, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  rw [Circle.coe_exp, shellEquiv_apply, norm_smul, Real.norm_of_nonneg (by positivity), hz,
    show Real.exp (π / 2) / 2 * ‖v‖ = Real.exp (π / 2) * (‖v‖ / 2) by ring,
    Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]

/-- **The winding round the circle.** Where the exterior map reads the crossing function in the
period, an image of a meridian of the unit circle run clockwise winds once backwards. -/
theorem IsSelfSum.increment_windowMeridian (h : X.IsSelfSum Y φ₁ φ₂ e t x)
    (hG : ∀ y ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
      (G (e y) : ℂ) = Complex.exp (2 * π * Complex.I * Lf y))
    (hL₁ : ∀ v ∈ closedBall (0 : E3) 4, Lf (φ₁ v) = crossingStep ‖v‖ - 1)
    (hL₂ : ∀ w ∈ closedBall (0 : E3) 4, Lf (φ₂ w) = crossingStep (4 / max ‖w‖ 1))
    (hL₀ : ∀ y, y ∉ φ₁ '' closedBall 0 4 → y ∉ φ₂ '' closedBall 0 4 → Lf y = 0)
    {L : Link} {ψ : SphereThree → Y.manifold.carrier} (hψ : InjOn ψ L.sphereImageᶜ)
    (hk₁ : ∀ w ∈ closedBall (0 : E3) 4,
      toSphereThree w ∉ L.sphereImage ∧ ψ (toSphereThree w) = φ₁ w)
    (hk₂ : ∀ w ∈ closedBall (0 : E3) 4,
      periodTurnChart w ∉ L.sphereImage ∧ ψ (periodTurnChart w) = φ₂ w)
    {E : CircleTimesSphere → X.manifold.carrier} {f : CircleTimesSphere → CircleTimesSphere}
    {W : Set CircleTimesSphere} (hf : IsIsotopicToIdIn (𝓡 3) W f)
    (hE : ∀ v : E3, 1 < ‖v‖ → ‖v‖ < 4 * Real.exp (2 * π) → v ∉ L.image →
      ψ (toSphereThree v) ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 ∧
        E (shellProj v) = e (ψ (toSphereThree v)))
    {K : Set E3} (hK : (Link.unlink 1).image ⊆ K) {a : ℝ → E3}
    (ha : ∀ s, a s = !₂[Real.cos (2 * π * s), -Real.sin (2 * π * s), 0])
    {μ : C(Circle, ↥Kᶜ)} (hμ : IsMeridianLoop (standardOrientation 3) K a univ μ)
    (hoff : ∀ w, f (flatExterior (toSphereThree (μ w))) ∉ shellProj '' L.image)
    {γ : C(Circle, X.manifold.carrier)}
    (hγ : ∀ w, γ w = E (f (flatExterior (toSphereThree (μ w))))) :
    CircleWinding.increment (G.comp γ) = -(2 * π * Complex.I) := by
  have hμK : ∀ w, (μ w : E3) ∉ (Link.unlink 1).image := fun w hm ↦ (μ w).2 (hK hm)
  set q : Circle → CircleTimesSphere := fun w ↦ flatExterior (toSphereThree (μ w)) with hq
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun w ↦
    (isSurgeryGluing_flat.isLocalDiffeomorphAt_exterior
      (hμK w)).contMDiffAt.continuousAt.comp (f := fun w ↦ (μ w : E3))
        (continuous_subtype_val.comp μ.continuous).continuousAt
  -- the circle coordinate winds once backwards
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩ := id hf
  let g : ℝ → C(Circle, {z : ℂ // z ≠ 0}) := fun s ↦
    ⟨fun w ↦ ⟨((Φ s (q w)).1 : ℂ), Circle.coe_ne_zero _⟩,
      (continuous_subtype_val.comp (continuous_fst.comp
        ((Φ s).continuous.comp hqc))).subtype_mk _⟩
  have hhom : (g 0).Homotopic (g 1) := ⟨{
    toFun := fun p ↦ ⟨((Φ (p.1 : ℝ) (q p.2)).1 : ℂ), Circle.coe_ne_zero _⟩
    continuous_toFun := (continuous_subtype_val.comp (continuous_fst.comp (hΦ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (hqc.comp continuous_snd))))).subtype_mk
        _
    map_zero_left := fun w ↦ by simp [g]
    map_one_left := fun w ↦ by simp [g] }⟩
  set N : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun w ↦ ⟨circleNumerator (μ w), fun h0 ↦ hμK w ((circleNumerator_eq_zero_iff _).1 h0)⟩,
      (continuous_circleNumerator.comp (continuous_subtype_val.comp μ.continuous)).subtype_mk _⟩
    with hN
  have hNk : CircleWinding.increment N = ((-1 : ℤ) : ℂ) * (2 * π * Complex.I) := by
    refine CircleWinding.increment_eq_of_hasLogShift N ?_
    have hinv := hμ.inv.restrict hK (fun s _ ↦ ?_)
      ⟨fun p ↦ ⟨p.1, fun hm ↦ p.2 (hK hm)⟩, by fun_prop⟩ fun _ ↦ rfl
    · rw [show (fun s ↦ a (-s)) = (Link.unlink 1).curve ⟨0, Nat.zero_lt_one⟩ from funext fun s ↦ by
        rw [ha, curve_unlink_one]
        ext i
        fin_cases i <;> simp [HopfPair.horizontalCircle]] at hinv
      refine ((hasLogShift_circleNumerator hinv).comp_lift continuous_neg (σ := -1)
        fun s ↦ by push_cast; ring).congr fun s ↦ ?_
      show circleNumerator (μ (Circle.exp (2 * π * -s))⁻¹) = circleNumerator (μ _)
      rw [← Circle.exp_neg]
      congr 4
      ring
    · refine mem_iUnion.2 ⟨⟨0, Nat.zero_lt_one⟩, s, ?_⟩
      rw [ha, curve_unlink_one]
      ext i
      fin_cases i <;> simp [HopfPair.horizontalCircle]
  have hg0 : CircleWinding.increment (g 0) = CircleWinding.increment N := by
    refine CircleWinding.increment_eq_of_pos_mul (c := fun w ↦ ‖(N w : ℂ)‖⁻¹)
      (fun w ↦ inv_pos.2 (norm_pos_iff.2 (N w).2)) (Continuous.inv₀ (by fun_prop)
        fun w ↦ norm_ne_zero_iff.2 (N w).2) fun w ↦ ?_
    show ((Φ 0 (q w)).1 : ℂ) = ((‖circleNumerator (μ w)‖⁻¹ : ℝ) : ℂ) * circleNumerator (μ w)
    have h0 : circleNumerator (μ w) ≠ 0 := (N w).2
    rw [hΦ0]
    show (((stereoProd (-1) _).1 : Circle) : ℂ) = _
    rw [stereoProd_eq]
    show ((Circle.exp (2 * π * ((toSphereThree (μ w : E3)).wCoord.arg / (2 * π))) : Circle) : ℂ) = _
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', wCoord_toSphereThree_eq, Complex.real_smul,
      Complex.arg_real_mul _ (inv_pos.2 (sqLength_add_one_pos _)), Circle.coe_exp]
    push_cast
    rw [eq_inv_mul_iff_mul_eq₀ (by simpa using h0)]
    exact Complex.norm_mul_exp_arg_mul_I _
  -- a logarithm of the crossing function along the curve
  obtain ⟨k, hk⟩ := exists_hasLogShift (f := fun s ↦ (g 1 (Circle.exp (2 * π * s)) : ℂ))
    (by fun_prop) (fun s ↦ by simp [mul_add, Circle.exp_add]) fun s ↦ (g 1 _).2
  have hk1 : (k : ℂ) * (2 * π * Complex.I) = ((-1 : ℤ) : ℂ) * (2 * π * Complex.I) := by
    rw [← hNk, ← hg0, CircleWinding.increment_eq_of_homotopic hhom,
      CircleWinding.increment_eq_of_hasLogShift _ hk]
  have hk' : k = -1 := by
    exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero hk1
  obtain ⟨θ, hθ, hθe, hθp⟩ := hk
  set d : ℝ → ℂ := fun u ↦
    2 * π * Complex.I * ((periodCrossing (2 * Real.exp (2 * π * u)) - u : ℝ) : ℂ) with hd
  have hdf : Continuous (d ∘ Int.fract) := by
    refine ContinuousOn.comp_fract'' (Continuous.continuousOn ?_) ?_
    · simp only [hd]
      unfold periodCrossing
      fun_prop
    · have h7 := seven_lt_exp_two_pi
      simp only [hd, periodCrossing, mul_zero, Real.exp_zero, mul_one, mul_div_cancel_right₀ _
        (Real.exp_pos (2 * π)).ne', crossingStep_of_ge (u := 2 * Real.exp (2 * π)) (by linarith)]
      rw [crossingStep_of_le (u := 2 / Real.exp (2 * π)) (by
        rw [div_le_iff₀ (Real.exp_pos _)]; linarith)]
      push_cast
      ring
  set y : ℝ → ℝ := fun s ↦ (θ s).im / (2 * π) - 1 / 4 with hy
  have hlog : ∀ s, (G (γ (Circle.exp (2 * π * s))) : ℂ) =
      Complex.exp (d (Int.fract (y s)) + 2 * π * Complex.I * y s) := fun s ↦ by
    set w := Circle.exp (2 * π * s)
    obtain ⟨v, ⟨h2, hΛ⟩, hv⟩ := surjective_shellProj (f (q w))
    have hvL : v ∉ L.image := fun hm ↦ hoff w (hv ▸ mem_image_of_mem shellProj hm)
    obtain ⟨hB, hEv⟩ := hE v (by linarith) (by linarith [Real.exp_pos (2 * π)]) hvL
    have hv0 : v ≠ 0 := norm_pos_iff.1 (by linarith)
    set p := Real.log (‖v‖ / 2) / (2 * π) with hp
    have hp0 : 0 ≤ p := div_nonneg (Real.log_nonneg (by linarith)) Real.two_pi_pos.le
    have hp1 : p < 1 := by
      rw [hp, div_lt_one Real.two_pi_pos, Real.log_lt_iff_lt_exp (by linarith)]
      linarith
    have hexp : 2 * Real.exp (2 * π * p) = ‖v‖ := by
      rw [hp, mul_div_cancel₀ _ Real.two_pi_pos.ne', Real.exp_log (by linarith)]
      ring
    -- the angle is the logarithm of the radius up to whole turns
    have hne : Complex.exp (θ s) =
        Complex.exp (((π / 2 + Real.log (‖v‖ / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [hθe, ← shellProj_fst hv0, hv, ← hΦ1]
      rfl
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hne
    have him : (θ s).im = π / 2 + Real.log (‖v‖ / 2) + n * (2 * π) := by
      simp [hn]
    have hys : y s = p + n := by
      rw [hy, hp]
      simp only [him]
      field_simp
      ring
    have hfr : Int.fract (y s) = p := by
      rw [hys, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨hp0, hp1⟩]
    rw [show γ w = e (ψ (toSphereThree v)) by rw [hγ, ← hEv, hv], hG _ hB,
      crossing_eq hψ hk₁ hk₂ hL₁ hL₂ hL₀ h2 hΛ hvL, hfr, hys, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-n, ?_⟩
    simp only [hd, hexp]
    push_cast
    ring
  refine (CircleWinding.increment_eq_of_hasLogShift (G.comp γ) (k := k) ⟨fun s ↦
    d (Int.fract (y s)) + 2 * π * Complex.I * y s, ?_, fun s ↦ (hlog s).symm, fun s ↦ ?_⟩).trans ?_
  · exact (hdf.comp (by fun_prop : Continuous y)).add (by fun_prop)
  · have hys : y (s + 1) = y s + k := by
      simp only [hy, hθp s, Complex.add_im]
      simp
      field_simp
      ring
    simp only [hys, Int.fract_add_intCast]
    push_cast
    ring
  · rw [hk']
    push_cast
    ring

end Canon.ColouredTriple

end
