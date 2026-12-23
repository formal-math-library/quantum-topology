import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.Placement
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.Winding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereUnknot

/-!
# A circle in the sphere and its modification by two coupons

The round curve in the sphere with a colour `P` and the class of value `d` on its meridians, and
the same curve broken by coupons `f` and `g` through `V ⊗ W`, with the class of values `d'` round
`V` and `d - d'` round `W`. In a box of space the first is one vertical
strand and the second the diagram of the two coupons; outside they agree.

## Main results

* `Canon.ModifiedStrand.isCompatible_straightTriple`
* `Canon.ModifiedStrand.strandsAlong_broken_box`, `Canon.ModifiedStrand.exists_pullback_eq`
-/

noncomputable section

open Set Real Filter CategoryTheory Canon.SlicedTangle
open scoped Topology Manifold ContDiff

namespace Canon.ModifiedStrand

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- The circle in space. -/
def planeStraight (P : UnrolledWeightModule r) :=
  RibbonGraphExamples.loopGraph (planeBand 1 ovalLoop) isFramedLinkBand_ovalBand P

/-- The circle in the sphere. -/
def straightGraph (P : UnrolledWeightModule r) :=
  (planeStraight P).map contMDiff_toSphereThree toSphereThree_injective
    mfderiv_toSphereThree_injective

variable {P V W : UnrolledWeightModule r}
  (f : CouponColour (UnrolledWeightModule r) [(P, true)] [(V, true), (W, true)])
  (g : CouponColour (UnrolledWeightModule r) [(V, true), (W, true)] [(P, true)])

/-- The broken circle in space, framed by unit vectors. -/
def planeBroken := graph f g ⟨1, right_mem_Icc.2 zero_le_one⟩

/-- The broken circle in the sphere. -/
def brokenGraph :=
  (planeBroken f g).map contMDiff_toSphereThree toSphereThree_injective
    mfderiv_toSphereThree_injective

lemma velocity_planeStraight (i : Fin (planeStraight P).numLoops) (t : ℝ) :
    (planeStraight P).velocity (.inl i) t = deriv ovalLoop t :=
  RibbonGraphExamples.mfderivWithin_eq_deriv
    (isPlaneCurve_ovalLoop.smooth.differentiable (by simp)) uniqueDiffWithinAt_univ

lemma drawnStrands_planeStraight : (planeStraight P).drawnStrands = drawn P ovalLoop univ := by
  ext q
  constructor
  · rintro ⟨e | e, t, -, rfl⟩
    · exact ⟨t, mem_univ _, by rw [velocity_planeStraight]; rfl⟩
    · exact e.elim0
  · rintro ⟨t, -, rfl⟩
    exact ⟨.inl ⟨0, Nat.one_pos⟩, t, mem_univ _, by rw [velocity_planeStraight]; rfl⟩

/-! ### The zeros of the equations lie on the curves -/

lemma exists_angle {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (left : Bool) :
    ∃ θ, height θ = 2 - 5 / 4 * y ∧ if left then cos θ ≤ 0 else 0 ≤ cos θ := by
  cases left
  · exact ⟨arcsin y, by rw [height, sin_arcsin hy.1 hy.2], cos_arcsin_nonneg y⟩
  · exact ⟨π - arcsin y, by rw [height, sin_pi_sub, sin_arcsin hy.1 hy.2],
      by simp [cos_pi_sub, cos_arcsin_nonneg y]⟩

lemma bend_of_cos_eq_zero {θ : ℝ} (h : cos θ = 0) : bend (height θ) = 1 / 2 := by
  refine bend_eq_half fun hz => ?_
  simp only [height] at hz
  obtain ⟨h1, h2⟩ := hz
  nlinarith [sin_sq_add_cos_sq θ]

lemma oval_left {θ : ℝ} (h : cos θ ≤ 0) : oval θ = 1 + bend (height θ) := by
  rcases h.lt_or_eq with h | h
  · exact (leftward h).1
  · have hb := bend_of_cos_eq_zero h
    have hu : bulge (height θ - 1) = 0 := bulge_of_notMem fun hu => by
      have := hu.1
      have := hu.2
      simp only [height] at *
      nlinarith [sin_sq_add_cos_sq θ]
    rw [oval, side_eq, if_pos h.ge, hb, hu]
    norm_num

lemma oval_right {θ : ℝ} (h : 0 ≤ cos θ) : oval θ = rightSide (height θ) := by
  rw [oval, side_eq, if_pos h, rightSide]
  by_cases hz : height θ ∈ Icc (1 : ℝ) 3
  · rw [bend_of_mem hz]; ring
  · rw [bulge_of_notMem (u := height θ - 1)
      fun hu => hz ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    ring

lemma outer_eq_oval {θ : ℝ} (h : 0 ≤ cos θ) : outer θ = oval θ := by
  rcases h.lt_or_eq with h | h
  · exact (rightward h).2
  · rw [outer, dent_of_notMem fun hu => ?_, zero_mul, sub_zero]
    have := hu.1
    have := hu.2
    simp only [height] at *
    nlinarith [sin_sq_add_cos_sq θ]

lemma mem_image_straight (θ : ℝ) :
    toSphereThree (ovalCurve θ) ∈ (straightGraph P).image := by
  refine .inl (mem_iUnion.2 ⟨.inl ⟨0, Nat.one_pos⟩,
    (θ - (π + arcsin (4 / 5))) / (2 * π), mem_univ _, ?_⟩)
  show toSphereThree (ovalLoop _) = _
  rw [ovalLoop, mul_div_cancel₀ _ (by positivity), add_sub_cancel]

/-- The zeros of the equation at `0` lie on the circle. -/
lemma zero_mem_straight {b : Bool} (q : SphereThree) (h : sphereMap (equation b 0) q = 0) :
    q ∈ (straightGraph P).image := by
  obtain ⟨x, ⟨hx, hy⟩, rfl⟩ := (sphereMap_eq_zero_iff q).1 h
  obtain ⟨hz, hs⟩ := equation_eq_zero hy hx
  have hyv : 4 / 5 * (2 - x 2) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  rcases hs with hs | hs
  · obtain ⟨θ, hh, hc⟩ := exists_angle hyv true
    have e : x = ovalCurve θ := by
      ext i; fin_cases i
      · simp [ovalCurve, point, oval_left hc, hh, hs, leftSide]; ring_nf
      · simp [ovalCurve, point, hy]
      · simp [ovalCurve, point, hh]; ring
    exact e ▸ mem_image_straight θ
  · obtain ⟨θ, hh, hc⟩ := exists_angle hyv false
    have e : x = ovalCurve θ := by
      ext i; fin_cases i
      · simp [ovalCurve, point, oval_right hc, hh, hs]; ring_nf
      · simp [ovalCurve, point, hy]
      · simp [ovalCurve, point, hh]; ring
    exact e ▸ mem_image_straight θ

lemma mem_image_arc {i : Fin 3} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    toSphereThree (arc i t) ∈ (brokenGraph f g).image :=
  .inl (mem_iUnion.2 ⟨.inr i, t, ht, rfl⟩)

lemma mem_image_outer {θ : ℝ} (h : θ ∈ Icc firstAngle (firstAngle + arcLength)) :
    toSphereThree (outerCurve θ) ∈ (brokenGraph f g).image := by
  have := mem_image_arc f g (i := 0) (t := (θ - firstAngle) / arcLength)
    ⟨div_nonneg (by linarith [h.1]) arcLength_pos.le,
      (div_le_one arcLength_pos).2 (by linarith [h.2])⟩
  rwa [show arc 0 ((θ - firstAngle) / arcLength) = outerCurve θ by
    show outerCurve _ = _
    rw [mul_div_cancel₀ _ arcLength_pos.ne', add_sub_cancel]] at this

/-- The zeros of the equation at `1` lie on the broken circle. -/
lemma zero_mem_broken {b : Bool} (q : SphereThree) (h : sphereMap (equation b 1) q = 0) :
    q ∈ (brokenGraph f g).image := by
  obtain ⟨x, ⟨hx, hy⟩, rfl⟩ := (sphereMap_eq_zero_iff q).1 h
  obtain ⟨hz, hs⟩ := equation_eq_zero hy hx
  have hb0 : 0 ≤ arcsin (8 / 15) := arcsin_nonneg.2 (by norm_num)
  set y := 4 / 5 * (2 - x 2) with hydef
  have hy1 : -1 ≤ y := by linarith [hz.2]
  have hy2 : y ≤ 1 := by linarith [hz.1]
  have ha := arcsin_le_pi_div_two y
  have ha' := neg_pi_div_two_le_arcsin y
  have hb := arcsin_le_pi_div_two (8 / 15)
  have hmem : ∀ θ, sin θ = y → θ ∈ Icc firstAngle (firstAngle + arcLength) →
      x 0 = outer θ → toSphereThree x ∈ (brokenGraph f g).image := fun θ hs' hθ hx0 => by
    have e : x = outerCurve θ := by
      ext i; fin_cases i
      · simpa [outerCurve, point] using hx0
      · simp [outerCurve, point, hy]
      · simp [outerCurve, point, height, hs', hydef]; ring
    exact e ▸ mem_image_outer f g hθ
  rcases hs with hs | hs
  · rw [leftSide, one_mul] at hs
    by_cases hmid : x 2 ∈ Icc (5 / 3 : ℝ) (7 / 3)
    · rw [bend_of_mem ⟨by linarith [hmid.1], by linarith [hmid.2]⟩, push_of_mem hmid] at hs
      have h2 : 5 / 3 + 2 * ((3 * x 2 - 5) / 2) / 3 = x 2 := by ring
      have ht : (3 * x 2 - 5) / 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
      cases b
      · have e : x = shortRightCurve ((3 * x 2 - 5) / 2) := by
          simp only [short, cond_false] at hs
          ext i; fin_cases i <;> simp only [shortRightCurve, h2] <;> simp [hy]
          linarith
        exact e ▸ mem_image_arc f g (i := 2) ht
      · have e : x = shortLeftCurve ((3 * x 2 - 5) / 2) := by
          simp only [short, cond_true] at hs
          ext i; fin_cases i <;> simp only [shortLeftCurve, h2] <;> simp [hy]
          linarith
        exact e ▸ mem_image_arc f g (i := 1) ht
    by_cases hbox : x 2 ∈ Icc (4 / 3 : ℝ) (8 / 3)
    · have hr := ramp_mem (x 2)
      have hx0 : x 0 ∈ Icc (5 / 12 : ℝ) (7 / 12) := by
        rw [bend_of_mem ⟨by linarith [hbox.1], by linarith [hbox.2]⟩, push, dent_of_mem hbox,
          bulge_of_notMem (u := 3 * x 2 - 5)
            fun hu => hmid ⟨by linarith [hu.1], by linarith [hu.2]⟩] at hs
        cases b <;> simp at hs <;> constructor <;> linarith [hr.1, hr.2]
      obtain ⟨c, hc⟩ : ∃ c : Fin 2, 3 * (x 2 - (![1, 2] c : ℝ) - 1 / 3) ∈ Icc (0 : ℝ) 1 := by
        rcases le_or_gt (x 2) (5 / 3) with h | h
        · exact ⟨0, by simp; constructor <;> linarith [hbox.1]⟩
        · have : 7 / 3 < x 2 := not_le.1 fun h' => hmid ⟨h.le, h'⟩
          exact ⟨1, by simp; constructor <;> linarith [hbox.2]⟩
      refine .inr (mem_iUnion.2 ⟨c, (2 * (x 0 - 1 / 4), 3 * (x 2 - (![1, 2] c : ℝ) - 1 / 3)),
        ⟨⟨by simp; linarith [hx0.1], hc.1⟩, ⟨by simp; linarith [hx0.2], hc.2⟩⟩, ?_⟩)
      show toSphereThree (box c _) = _
      congr 1
      ext i; fin_cases i <;> simp [box, couponBox, hy]
    rw [push_of_notMem fun h' => hbox (Ioo_subset_Icc_self h')] at hs
    have hout : ∀ θ, sin θ = y → cos θ ≤ 0 → x 0 = outer θ := by
      intro θ hθ hc
      have hh : height θ = x 2 := by rw [height, hθ, hydef]; ring
      rcases hc.lt_or_eq with hc | hc
      · rw [(leftward hc).2, hh, hs]
      · rw [outer_eq_oval hc.ge, oval_left hc.le, hh, hs, dent_of_notMem fun hu => ?_, sub_zero]
        rw [← hh] at hu
        have := hu.1
        have := hu.2
        simp only [height] at *
        nlinarith [sin_sq_add_cos_sq θ]
    rcases le_total (x 2) 2 with h2 | h2
    · have hy8 : 8 / 15 ≤ y := by
        by_contra h'
        exact hbox ⟨by linarith, by linarith⟩
      have := monotone_arcsin hy8
      exact hmem (3 * π - arcsin y)
        (by rw [show 3 * π - arcsin y = π - arcsin y + 2 * π by ring, sin_add_two_pi, sin_pi_sub,
          sin_arcsin hy1 hy2])
        ⟨by unfold firstAngle; linarith [pi_pos], by unfold firstAngle arcLength; linarith⟩
        (hout _ (by rw [show 3 * π - arcsin y = π - arcsin y + 2 * π by ring, sin_add_two_pi,
            sin_pi_sub, sin_arcsin hy1 hy2])
          (by rw [show 3 * π - arcsin y = π - arcsin y + 2 * π by ring, cos_add_two_pi,
            cos_pi_sub]; linarith [cos_arcsin_nonneg y]))
    · have hy8 : y ≤ -(8 / 15) := by
        by_contra h'
        exact hbox ⟨by linarith, by linarith⟩
      have := monotone_arcsin hy8
      rw [arcsin_neg] at this
      exact hmem (π - arcsin y) (by rw [sin_pi_sub, sin_arcsin hy1 hy2])
        ⟨by unfold firstAngle; linarith, by unfold firstAngle arcLength; linarith⟩
        (hout _ (by rw [sin_pi_sub, sin_arcsin hy1 hy2])
          (by rw [cos_pi_sub]; linarith [cos_arcsin_nonneg y]))
  · have hc : 0 ≤ cos (arcsin y + 2 * π) := by rw [cos_add_two_pi]; exact cos_arcsin_nonneg y
    have hs' : sin (arcsin y + 2 * π) = y := by rw [sin_add_two_pi, sin_arcsin hy1 hy2]
    refine hmem _ hs' ⟨by unfold firstAngle; linarith, by unfold firstAngle arcLength; linarith⟩ ?_
    rw [outer_eq_oval hc, oval_right hc, height, hs', hs, hydef]
    ring_nf

/-! ### The triples -/

variable (d d' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

lemma equation_ne_straight {b : Bool} (q : SphereThree) (h : q ∉ (straightGraph P).image) :
    sphereMap (equation b 0) q ≠ 0 := fun e => h (zero_mem_straight q e)

lemma equation_ne_broken {b : Bool} (q : SphereThree) (h : q ∉ (brokenGraph f g).image) :
    sphereMap (equation b 1) q ≠ 0 := fun e => h (zero_mem_broken f g q e)

/-- The circle with the class of value `d` on its meridians. -/
def straightTriple (P : UnrolledWeightModule r) : ColouredTriple r where
  manifold := GreatCircle.sphereManifold
  graph := straightGraph P
  isClosed := rfl
  omega := windingClass (left_mem_Icc.2 zero_le_one) _ (equation_ne_straight (b := true)) d

/-- The broken circle with the class of values `d'` round `V` and `d - d'` round `W`. -/
def brokenTriple : ColouredTriple r where
  manifold := GreatCircle.sphereManifold
  graph := brokenGraph f g
  isClosed := rfl
  omega := windingClass (right_mem_Icc.2 zero_le_one) _ (equation_ne_broken f g (b := true)) d' +
    windingClass (right_mem_Icc.2 zero_le_one) _ (equation_ne_broken f g (b := false)) (d - d')

/-- An increasing parameter meets an angle whose cosine is not zero. -/
lemma exists_cos_ne {S : ℝ → ℝ} (hS : StrictMono S) (hSc : Continuous S) (n : ℝ) {m : ℝ}
    (hm : 0 < m) : ∃ z ∈ Icc (0 : ℝ) 1, cos (n + m * S z) ≠ 0 := by
  by_cases h : cos (n + m * S 0) = 0
  · set δ := min (m * (S 1 - S 0)) 1
    have hδ : 0 < δ := lt_min (mul_pos hm (sub_pos.2 (hS one_pos))) one_pos
    have hmem : S 0 + δ / m ∈ Icc (S 0) (S 1) := by
      refine ⟨by linarith [div_pos hδ hm], ?_⟩
      have : δ / m ≤ S 1 - S 0 := (div_le_iff₀ hm).2 (by linarith [min_le_left (m * (S 1 - S 0)) 1])
      linarith
    obtain ⟨z, hz, e⟩ := intermediate_value_Icc zero_le_one hSc.continuousOn hmem
    refine ⟨z, hz, ?_⟩
    rw [e, mul_add, mul_div_cancel₀ _ hm.ne', ← add_assoc, cos_add, h, zero_mul, zero_sub,
      neg_ne_zero]
    have hs : sin (n + m * S 0) ≠ 0 := fun e => by nlinarith [sin_sq_add_cos_sq (n + m * S 0)]
    exact mul_ne_zero hs
      (sin_pos_of_pos_of_lt_pi hδ (by linarith [min_le_right (m * (S 1 - S 0)) 1, two_le_pi])).ne'
  · exact ⟨0, left_mem_Icc.2 zero_le_one, h⟩

lemma deriv_affine {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Differentiable ℝ c) (n m t : ℝ) :
    deriv (fun u => c (n + m * u)) t = m • deriv c (n + m * t) :=
  (((hc _).hasDerivAt).scomp t
    ((((hasDerivAt_id' t).const_mul m).congr_deriv (mul_one m)).const_add n)).deriv

lemma eventually_mem_Ioo {S : ℝ → ℝ} (hS : StrictMono S) (h : ∀ z, S z ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    ∀ᶠ τ in 𝓝 (S z), τ ∈ Ioo (0 : ℝ) 1 :=
  isOpen_Ioo.mem_nhds ⟨(h (z - 1)).1.trans_lt (hS (by linarith)),
    (hS (show z < z + 1 by linarith)).trans_le (h (z + 1)).2⟩

/-- The circle is compatible when the colour has degree `d`. -/
theorem isCompatible_straightTriple (hP : weightDegree d P) :
    (straightTriple d P).IsCompatible := by
  rintro (e | e) γ hγ
  · suffices h : windingClass (left_mem_Icc.2 zero_le_one) _ (equation_ne_straight (b := true)) d
        (loopHomologyClass γ) = d by
      show weightDegree ((straightTriple d P).omega (loopHomologyClass γ)) P
      rw [show (straightTriple d P).omega (loopHomologyClass γ) = d from h]
      exact hP
    refine windingClass_meridian _ _ _ (c := ovalLoop) (D := univ) hγ
      (isPlaneCurve_ovalLoop.smooth.differentiable (by simp)) fun S hS hSc _ => ?_
    obtain ⟨z, -, hz⟩ := exists_cos_ne hS hSc (π + arcsin (4 / 5)) two_pi_pos
    refine ⟨z, ?_⟩
    have hne : ∀ᶠ τ in 𝓝 (S z), cos (π + arcsin (4 / 5) + 2 * π * τ) ≠ 0 :=
      (by fun_prop : Continuous fun τ => cos (π + arcsin (4 / 5) + 2 * π * τ)).continuousAt
        |>.eventually
        (isOpen_compl_singleton.mem_nhds hz)
    filter_upwards [hne] with τ hτ
    have hd : deriv ovalLoop τ 2 =
        2 * π * (-(5 / 4) * cos (π + arcsin (4 / 5) + 2 * π * τ)) := by
      show deriv (fun u => ovalCurve (π + arcsin (4 / 5) + 2 * π * u)) τ 2 = _
      rw [deriv_affine (contDiff_ovalCurve.differentiable (by simp)), ovalCurve,
        deriv_point contDiff_oval]
      simp
    refine ⟨by simp [ovalLoop, ovalCurve, point], ?_, ?_⟩
    · simpa [ovalLoop, ovalCurve, point] using height_mem_Ioo hτ
    rcases lt_or_gt_of_ne hτ with h | h
    · exact .inl ⟨by simp [ovalLoop, ovalCurve, point, leftSide, (leftward h).1],
        by rw [hd]; exact mul_pos two_pi_pos (by linarith)⟩
    · exact .inr ⟨by simp [ovalLoop, ovalCurve, point, oval_right h.le],
        by rw [hd]; exact mul_neg_of_pos_of_neg two_pi_pos (by linarith)⟩
  · exact e.elim0

/-- On a meridian of the arc of colour `P` each of the two classes takes its value. -/
lemma windingClass_meridian_outer {b : Bool} {K : Set SphereThree}
    (hK : ∀ q ∉ K, sphereMap (equation b 1) q ≠ 0) {γ : C(Circle, ↥Kᶜ)}
    (hγ : IsMeridianLoop (ManifoldOrientation.sphere 3) K (fun t => toSphereThree (arc 0 t))
      (Icc 0 1) γ) :
    windingClass (right_mem_Icc.2 zero_le_one) K hK d (loopHomologyClass γ) = d := by
  refine windingClass_meridian _ _ _ hγ ((isPlaneCurve_arc 0).smooth.differentiable (by simp))
    fun S hS hSc hSD => ?_
  obtain ⟨z, -, hz⟩ := exists_cos_ne hS hSc firstAngle arcLength_pos
  refine ⟨z, ?_⟩
  have hne : ∀ᶠ τ in 𝓝 (S z), cos (firstAngle + arcLength * τ) ≠ 0 :=
    (by fun_prop : Continuous fun τ => cos (firstAngle + arcLength * τ)).continuousAt.eventually
      (isOpen_compl_singleton.mem_nhds hz)
  filter_upwards [hne, eventually_mem_Ioo hS hSD z] with τ hτ hτ1
  set θ := firstAngle + arcLength * τ
  have hd : deriv (arc 0) τ 2 = arcLength * (-(5 / 4) * cos θ) := by
    show deriv (fun u => outerCurve (firstAngle + arcLength * u)) τ 2 = _
    rw [deriv_affine (contDiff_outerCurve.differentiable (by simp)), outerCurve,
      deriv_point contDiff_outer]
    simp [θ]
  refine ⟨by simp [arc, outerCurve, point], ?_, ?_⟩
  · simpa [arc, outerCurve, point] using height_mem_Ioo hτ
  rcases lt_or_gt_of_ne hτ with h | h
  · refine .inl ⟨?_, by rw [hd]; exact mul_pos arcLength_pos (by linarith)⟩
    have hs := (sin_outer (mem_arcInterval (Ioo_subset_Icc_self hτ1)) h.le).1
    have hp : push b (height θ) = dent (height θ) := push_of_notMem fun hu => by
      have := hu.1
      have := hu.2
      simp only [height] at *
      rcases abs_cases (sin θ) with ⟨a, -⟩ | ⟨a, -⟩ <;> linarith
    show arc 0 τ 0 = leftSide b 1 (arc 0 τ 2)
    simp [arc, outerCurve, point, leftSide, θ] at hp ⊢
    rw [(leftward h).2, hp]
  · refine .inr ⟨?_, by rw [hd]; exact mul_neg_of_pos_of_neg arcLength_pos (by linarith)⟩
    show arc 0 τ 0 = rightSide (arc 0 τ 2)
    simp [arc, outerCurve, point]
    rw [outer_eq_oval h.le, oval_right h.le]

/-- The short arc that the family `b` runs through. -/
def shortArc (b : Bool) : Fin 3 := bif b then 1 else 2

lemma arc_shortArc (b : Bool) (t : ℝ) :
    arc (shortArc b) t 0 = short b (5 / 3 + 2 * t / 3) ∧ arc (shortArc b) t 1 = 0 ∧
      arc (shortArc b) t 2 = 5 / 3 + 2 * t / 3 ∧ 0 < deriv (arc (shortArc b)) t 2 := by
  cases b
  · refine ⟨by simp [shortArc, short, arc, shortRightCurve],
      by simp [shortArc, arc, shortRightCurve], by simp [shortArc, arc, shortRightCurve], ?_⟩
    show 0 < deriv shortRightCurve t 2
    rw [shortRightCurve_eq, deriv_short_two (fun t => 7 / 12 + (2 - 7 / 12) * bulge (2 * t))
      (contDiff_const.add (contDiff_const.mul (contDiff_bulge.comp (by fun_prop))))]
    simp
  · refine ⟨by simp [shortArc, short, arc, shortLeftCurve],
      by simp [shortArc, arc, shortLeftCurve], by simp [shortArc, arc, shortLeftCurve], ?_⟩
    show 0 < deriv shortLeftCurve t 2
    rw [shortLeftCurve_eq, deriv_short_two (fun t => 5 / 12 + (1 - 5 / 12) * bulge (2 * t))
      (contDiff_const.add (contDiff_const.mul (contDiff_bulge.comp (by fun_prop))))]
    simp

/-- On a meridian of its short arc a class takes its value. -/
lemma windingClass_meridian_short {b : Bool} {K : Set SphereThree}
    (hK : ∀ q ∉ K, sphereMap (equation b 1) q ≠ 0) {γ : C(Circle, ↥Kᶜ)}
    (hγ : IsMeridianLoop (ManifoldOrientation.sphere 3) K
      (fun t => toSphereThree (arc (shortArc b) t)) (Icc 0 1) γ) :
    windingClass (right_mem_Icc.2 zero_le_one) K hK d (loopHomologyClass γ) = d := by
  refine windingClass_meridian _ _ _ hγ
    ((isPlaneCurve_arc (shortArc b)).smooth.differentiable (by simp))
    fun S hS _ hSD => ⟨0, ?_⟩
  filter_upwards [eventually_mem_Ioo hS hSD 0] with τ hτ
  obtain ⟨e0, e1, e2, hv⟩ := arc_shortArc b τ
  have hz : 5 / 3 + 2 * τ / 3 ∈ Icc (5 / 3 : ℝ) (7 / 3) :=
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨e1, e2 ▸ ⟨by linarith [hz.1], by linarith [hz.2]⟩, .inl ⟨?_, hv⟩⟩
  rw [e0, e2, leftSide, push_of_mem hz, bend_of_mem ⟨by linarith [hz.1], by linarith [hz.2]⟩]
  ring

/-- On a meridian of the other short arc it takes the value zero. -/
lemma windingClass_short_away {b : Bool} {K : Set SphereThree}
    (hK : ∀ q ∉ K, sphereMap (equation b 1) q ≠ 0) {γ : C(Circle, ↥Kᶜ)}
    (hγ : IsMeridianLoop (ManifoldOrientation.sphere 3) K
      (fun t => toSphereThree (arc (shortArc !b) t)) (Icc 0 1) γ) :
    windingClass (right_mem_Icc.2 zero_le_one) K hK d (loopHomologyClass γ) = 0 := by
  refine windingClass_away _ _ _ hγ fun t ht h0 => ?_
  rw [sphereMap_toSphereThree, planarMap_eq_zero_iff] at h0
  obtain ⟨-, hs⟩ := equation_eq_zero h0.2 h0.1
  obtain ⟨e0, -, e2, -⟩ := arc_shortArc (!b) t
  have hz : 5 / 3 + 2 * t / 3 ∈ Icc (5 / 3 : ℝ) (7 / 3) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [e0, e2, leftSide, rightSide, push_of_mem hz,
    bend_of_mem ⟨by linarith [hz.1], by linarith [hz.2]⟩] at hs
  have hlt := shortLeft_lt_shortRight (5 / 3 + 2 * t / 3)
  have hle := shortRight_le (z := 5 / 3 + 2 * t / 3)
  cases b <;> simp [short] at hs <;> rcases hs with hs | hs <;> linarith

/-- The broken circle is compatible when `P`, `V`, `W` have the degrees `d`, `d'`, `d - d'`. -/
theorem isCompatible_brokenTriple (hP : weightDegree d P) (hV : weightDegree d' V)
    (hW : weightDegree (d - d') W) : (brokenTriple f g d d').IsCompatible := by
  rintro (e | e) γ hγ
  · exact e.elim0
  show weightDegree (windingClass _ _ _ d' (loopHomologyClass γ) +
    windingClass _ _ _ (d - d') (loopHomologyClass γ))
      ((![P, V, W] : Fin 3 → UnrolledWeightModule r) e)
  change Fin 3 at e
  fin_cases e
  · exact (congrArg (weightDegree · P) ((congrArg₂ (· + ·)
      (windingClass_meridian_outer d' (b := true) (equation_ne_broken f g) hγ)
      (windingClass_meridian_outer (d - d') (b := false) (equation_ne_broken f g) hγ)).trans
        (add_sub_cancel d' d))).mpr hP
  · exact (congrArg (weightDegree · V) ((congrArg₂ (· + ·)
      (windingClass_meridian_short d' (b := true) (equation_ne_broken f g) hγ)
      (windingClass_short_away (d - d') (b := false) (equation_ne_broken f g) hγ)).trans
        (add_zero d'))).mpr hV
  · exact (congrArg (weightDegree · W) ((congrArg₂ (· + ·)
      (windingClass_short_away d' (b := true) (equation_ne_broken f g) hγ)
      (windingClass_meridian_short (d - d') (b := false) (equation_ne_broken f g) hγ)).trans
        (zero_add (d - d')))).mpr hW

lemma segment_mem_boxImage {z : ℝ} (hz : z ∈ Icc (1 : ℝ) 3) :
    toSphereThree (!₂[1, 0, z] : EuclideanSpace ℝ (Fin 3)) ∈ boxImage :=
  mem_boxImage (by simp) (by simp) (by simpa using hz) (by simp; linarith [(bulge_mem (z - 1)).1])

/-- The plane frames the straight circle by unit vectors. -/
lemma unit_planeStraight (P : UnrolledWeightModule r) : ∀ e, ∀ t ∈ (planeStraight P).domain e,
    (planeStraight P).velocity e t ≠ 0 ∧
      ((planeStraight P).band e t).2 = ‖(planeStraight P).velocity e t‖⁻¹ •
        planeFraming ((planeStraight P).velocity e t) := by
  rintro (e | e) t -
  · rw [velocity_planeStraight]
    refine ⟨isPlaneCurve_ovalLoop.deriv_ne_zero t, ?_⟩
    show factor 1 _ • _ = _
    rw [factor_one]
    rfl
  · exact e.elim0

/-- The plane frames the broken circle by unit vectors. -/
lemma unit_planeBroken : ∀ e, ∀ t ∈ (planeBroken f g).domain e,
    (planeBroken f g).velocity e t ≠ 0 ∧
      ((planeBroken f g).band e t).2 = ‖(planeBroken f g).velocity e t‖⁻¹ •
        planeFraming ((planeBroken f g).velocity e t) := by
  rintro (e | e) t ht
  · exact e.elim0
  · rw [show (planeBroken f g).velocity (Sum.inr e) t = deriv (arc e) t from
      velocity_graph f g _ e ht]
    refine ⟨(isPlaneCurve_arc e).deriv_ne_zero t, ?_⟩
    show factor 1 _ • _ = _
    rw [factor_one]
    rfl

/-- What the straight circle covers in the sphere. -/
lemma strandsAlong_straightGraph (P : UnrolledWeightModule r) (U : Set SphereThree) :
    (straightGraph P).strandsAlong (𝓡 3) id U =
      placeStrand toSphereThree '' {q | q ∈ closing P ∪
        (fun z => (P, (!₂[1, 0, z] : EuclideanSpace ℝ (Fin 3)), !₂[0, 0, 1])) '' Icc (1 : ℝ) 3 ∧
          toSphereThree q.2.1 ∈ U} := by
  rw [straightGraph, strandsAlong_map _ (unit_planeStraight P), drawnStrands_planeStraight,
    drawn_ovalLoop]

/-- What the broken circle covers in the sphere. -/
lemma strandsAlong_brokenGraph (U : Set SphereThree) :
    (brokenGraph f g).strandsAlong (𝓡 3) id U =
      placeStrand toSphereThree ''
        {q | q ∈ closing P ∪ legs P V W 1 ∧ toSphereThree q.2.1 ∈ U} := by
  rw [brokenGraph, strandsAlong_map _ (unit_planeBroken f g)]
  simp only [planeBroken, drawnStrands_graph, drawnStrands_closeUp_legs]

/-- Outside the box the two circles cover the same. -/
lemma strandsAlong_broken_outside :
    (brokenGraph f g).strandsAlong (𝓡 3) id boxImageᶜ =
      (straightGraph P).strandsAlong (𝓡 3) id boxImageᶜ := by
  rw [strandsAlong_straightGraph, strandsAlong_brokenGraph]
  congr 1
  ext q
  constructor <;> rintro ⟨hq | hq, hb⟩
  · exact ⟨.inl hq, hb⟩
  · exact absurd (legs_inter hq) hb
  · exact ⟨.inl hq, hb⟩
  · obtain ⟨z, hz, rfl⟩ := hq
    exact absurd (segment_mem_boxImage hz) hb

/-- In the box the straight circle is one vertical strand. -/
lemma strandsAlong_straight_box (P : UnrolledWeightModule r) :
    (straightGraph P).strandsAlong (𝓡 3) id boxImage =
      placeStrand chart '' {q | ∃ z ∈ Icc (0 : ℝ) 2, q = (P, !₂[1, 0, z], !₂[0, 0, 1])} := by
  rw [strandsAlong_straightGraph]
  ext q
  constructor
  · rintro ⟨p, ⟨hp, hb⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Icc (1 : ℝ) 3,
        p = (P, (!₂[1, 0, z] : EuclideanSpace ℝ (Fin 3)), !₂[0, 0, 1]) := by
      rcases hp with hp | ⟨z, hz, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := closing_inter hp hb
        exact ⟨z, by rcases hz with rfl | rfl <;> norm_num, rfl⟩
      · exact ⟨z, hz, rfl⟩
    refine ⟨(P, !₂[1, 0, z - 1], !₂[0, 0, 1]), ⟨z - 1, ⟨by linarith [hz.1], by linarith [hz.2]⟩,
      rfl⟩, ?_⟩
    refine ((placeStrand_raise (q := (P, !₂[1, 0, z - 1], !₂[0, 0, 1]))
      (by simp; linarith [(bulge_mem (z - 1)).1])).symm).trans
        (congrArg (placeStrand toSphereThree) ?_)
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext i; fin_cases i <;> simp [raise]
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨(P, !₂[1, 0, z + 1], !₂[0, 0, 1]),
      ⟨.inr ⟨z + 1, ⟨by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩,
        segment_mem_boxImage ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩, ?_⟩
    refine (congrArg (placeStrand toSphereThree) ?_).trans
      (placeStrand_raise (q := (P, !₂[1, 0, z], !₂[0, 0, 1]))
        (by simp; linarith [(bulge_mem z).1]))
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext i; fin_cases i <;> simp [raise]

/-- In the box the broken circle is the diagram of the two coupons. -/
lemma strandsAlong_broken_box :
    (brokenGraph f g).strandsAlong (𝓡 3) id boxImage =
      placeStrand chart '' (inserted f g).drawnStrands := by
  rw [strandsAlong_brokenGraph, drawnStrands_inserted]
  have : {q | q ∈ closing P ∪ legs P V W 1 ∧ toSphereThree q.2.1 ∈ boxImage} =
      raise '' legs P V W 0 := by
    rw [← raise_legs]
    refine Subset.antisymm ?_ fun q hq => ⟨.inr hq, legs_inter hq⟩
    rintro q ⟨hq | hq, hb⟩
    · obtain ⟨z, hz, rfl⟩ := closing_inter hq hb
      exact ends_mem_legs P V W hz
    · exact hq
  rw [this, image_image]
  exact image_congr fun q hq => placeStrand_raise (legs_zero_bounds hq).2.2.2

/-- The coupons of the broken circle are those of the diagram. -/
lemma couponsAlong_brokenGraph :
    (brokenGraph f g).couponsAlong id = (straightGraph P).couponsAlong id ∪
      (fun q => (q.1, chart ∘ q.2)) '' (inserted f g).drawnCoupons := by
  have hlift : ∀ k : ℝ, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, k ∈ ({0, 1} : Set ℝ) →
      chart (couponBox k 0 p) = toSphereThree (couponBox (k + 1) 0 p) := fun k p hp hk => by
    refine congrArg toSphereThree ((lift_of_le ?_).trans ?_)
    · have h1 : p.1 ≤ (1 : ℝ) := hp.2.1
      simp [couponBox]
      linarith [(bulge_mem (k + 3⁻¹ + p.2 / 3)).1]
    · ext i; fin_cases i <;> simp [couponBox]; ring
  ext ⟨a, B⟩
  constructor
  · rintro ⟨c, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    refine .inr ?_
    change Fin 2 at c
    fin_cases c
    · refine ⟨(⟨_, _, f⟩, fun p => couponBox 0 0 p), ⟨0, _, rfl, rfl, fun p => by simp⟩,
        Prod.ext rfl (funext fun p => ?_)⟩
      show chart (couponBox 0 0 p) = toSphereThree (box 0 p)
      rw [hlift 0 p p.2 (.inl rfl)]
      simp [box]
    · refine ⟨(⟨_, _, g⟩, fun p => couponBox 1 0 p), ⟨1, _, rfl, rfl, fun p => by simp⟩,
        Prod.ext rfl (funext fun p => ?_)⟩
      show chart (couponBox 1 0 p) = toSphereThree (box 1 p)
      rw [hlift 1 p p.2 (.inr rfl)]
      norm_num [box]
  · rintro (⟨c, -⟩ | ⟨⟨b, C⟩, ⟨k, x, hx, hgen, hC⟩, e⟩)
    · exact c.elim0
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    obtain ⟨s, t, bx⟩ := b
    simp only at hgen
    rcases k with _ | _ | k
    · cases hx; cases hgen
      refine ⟨(0 : Fin 2), Prod.ext rfl (funext fun p => ?_)⟩
      show toSphereThree (box 0 p) = chart (C p)
      rw [show C p = _ from hC p]
      simp only [Nat.cast_zero, List.length_nil]
      rw [hlift 0 p p.2 (.inl rfl)]
      simp [box]
    · cases hx; cases hgen
      refine ⟨(1 : Fin 2), Prod.ext rfl (funext fun p => ?_)⟩
      show toSphereThree (box 1 p) = chart (C p)
      rw [show C p = _ from hC p]
      simp only [List.length_nil, Nat.cast_zero, zero_add, Nat.cast_one]
      rw [hlift 1 p p.2 (.inr rfl)]
      norm_num [box]
    · cases hx

/-- Outside the box the classes of the two circles have one pullback to the complement of both. -/
lemma exists_pullback_eq :
    ∃ (j : C(↥((straightTriple d P).graph.image ∪ boxImage)ᶜ, ↥(straightTriple d P).graph.imageᶜ))
      (j' : C(↥((straightTriple d P).graph.image ∪ boxImage)ᶜ,
        ↥(brokenTriple f g d d').graph.imageᶜ)),
      (∀ p, (j p).1 = p.1) ∧ (∀ p, (j' p).1 = p.1) ∧
        ∀ z, (brokenTriple f g d d').omega (singularHomologyMap 1 j' z) =
          (straightTriple d P).omega (singularHomologyMap 1 j z) := by
  have hsub : ∀ b : Bool, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ ((straightGraph P).image ∪ boxImage)ᶜ,
      sphereMap (equation b s) q ≠ 0 := by
    intro b s hs q hq h0
    obtain ⟨x, ⟨hx, hy⟩, rfl⟩ := (sphereMap_eq_zero_iff q).1 h0
    obtain ⟨hz, hside⟩ := equation_eq_zero hy hx
    have out : x 0 = leftSide b 0 (x 2) ∨ x 0 = rightSide (x 2) → False := fun h => by
      refine hq (.inl (zero_mem_straight (b := b) _ ?_))
      rw [sphereMap_toSphereThree, planarMap_eq_zero_iff]
      refine ⟨?_, hy⟩
      rw [equation, hy,
        max_eq_left (sub_nonpos.2 (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩))]
      rcases h with h | h <;> rw [h] <;> simp
    rcases hside with hl | hr
    · by_cases hin : x 2 ∈ Icc (1 : ℝ) 3
      · refine hq (.inr (mem_boxImage ?_ hy hin ?_))
        · have := leftSide_mem (sd := b) hs (x 2)
          rw [hl]
          exact ⟨this.1,
            by linarith [this.2, bend_le_half (x 2), (bulge_mem (x 2 - 1)).2]⟩
        · rw [hl]
          linarith [(leftSide_mem (sd := b) hs (x 2)).2, bend_of_mem hin]
      · refine out (.inl ?_)
        rw [hl, leftSide, leftSide, push_of_notMem fun h => hin ⟨by linarith [h.1],
          by linarith [h.2]⟩, dent_of_notMem fun h => hin (Ioo_subset_Icc_self h)]
        ring
    · exact out (.inr hr)
  have h1 : ∀ p ∈ ((straightGraph P).image ∪ boxImage)ᶜ, p ∉ (straightGraph P).image :=
    fun p hp h => hp (.inl h)
  have h2 : ∀ p ∈ ((straightGraph P).image ∪ boxImage)ᶜ, p ∉ (brokenGraph f g).image := by
    intro p hp hpG
    rcases hpG with h | h
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
      obtain ⟨e', t', ht', -, he⟩ := (strandsAlong_broken_outside f g).le
        ⟨e, t, ht, fun hb => hp (.inr hb), rfl⟩
      refine hp (.inl (.inl (mem_iUnion.2 ⟨e', t', ht', ?_⟩)))
      exact (congrArg (fun q => (q.2.1).proj) he).symm
    · obtain ⟨c, w, hw, rfl⟩ := mem_iUnion.1 h
      obtain ⟨hx, hz⟩ := box_mem (c := c) hw
      refine hp (.inr (mem_boxImage (p := box c w) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (by simp [box, couponBox]) ?_ (by linarith [hx.2, (bulge_mem (box c w 2 - 1)).1])))
      change Fin 2 at c
      fin_cases c <;> simp at hz ⊢ <;> constructor <;> linarith
  refine ⟨⟨fun p => ⟨p.1, h1 p.1 p.2⟩, by fun_prop⟩, ⟨fun p => ⟨p.1, h2 p.1 p.2⟩, by fun_prop⟩,
    fun _ => rfl, fun _ => rfl, ?_⟩
  intro z
  show windingClass _ _ _ d' _ + windingClass _ _ _ (d - d') _ = windingClass _ _ _ d _
  have key : ∀ (b : Bool) (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      windingClass (right_mem_Icc.2 zero_le_one) _ (equation_ne_broken f g (b := b)) c
          (singularHomologyMap 1 (⟨fun p => ⟨p.1, h2 p.1 p.2⟩, by fun_prop⟩ :
            C(↥((straightGraph P).image ∪ boxImage)ᶜ, ↥(brokenGraph f g).imageᶜ)) z) =
        windingClass (left_mem_Icc.2 zero_le_one) _ (equation_ne_straight (b := b)) c
          (singularHomologyMap 1 (⟨fun p => ⟨p.1, h1 p.1 p.2⟩, by fun_prop⟩ :
            C(↥((straightGraph P).image ∪ boxImage)ᶜ, ↥(straightGraph P).imageᶜ)) z) :=
    fun b c => windingClass_restrict _ _ (hsub b) c _ _ (fun _ => rfl) (fun _ => rfl) z
  refine (congrArg₂ (· + ·) (key true d') (key false (d - d'))).trans ?_
  refine (windingClass_zero_add _ _ _ _ _).symm.trans ?_
  exact congrArg (fun x => windingClass _ _ _ x _) (add_sub_cancel d' d)

end Canon.ModifiedStrand

end
