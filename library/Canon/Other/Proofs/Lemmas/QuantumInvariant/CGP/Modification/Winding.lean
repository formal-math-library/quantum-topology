import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.Loop.WindingClass
import Canon.Other.Proofs.Lemmas.Manifold.Planar.Equation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.Curves
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph

/-!
# Winding round the strand broken by two coupons

For `s` between `0` and `1` a function of space whose zeros in the plane of the diagram are a
closed curve: at `0` the round curve, at `1` the curve through both coupons and one of the short
arcs, the left one for `true` and the right one for `false`. The curve moves only next to the
coupons. The turn of the function, with the coordinate `x₁`, gives a class on the complement with
one value on all meridians of the curve.

## Main definitions

* `Canon.ModifiedStrand.equation`, `Canon.ModifiedStrand.windingClass`

## Main results

* `Canon.ModifiedStrand.windingClass_meridian`, `Canon.ModifiedStrand.windingClass_away`
* `Canon.ModifiedStrand.windingClass_restrict`: the classes for `0` and `1` agree where no curve
  of the family passes.
-/

noncomputable section

open Set Real Filter Canon.SlicedTangle
open scoped Topology Manifold ContDiff

namespace Canon.ModifiedStrand

/-- The inner part of the layers, faded out at both ends. -/
def ramp (z : ℝ) : ℝ := swellStep (3 * (z - 4 / 3)) * swellStep (3 * (8 / 3 - z))

/-- How far the curve through the coupons and a short arc is pushed to the left. -/
def push (b : Bool) (z : ℝ) : ℝ :=
  dent z + bif b then ramp z / 12 - 7 / 12 * bulge (3 * z - 5)
    else -(ramp z / 12) - 17 / 12 * bulge (3 * z - 5)

/-- The short arc that the curve runs through, as a function of the height. -/
def short (b : Bool) (z : ℝ) : ℝ := bif b then shortLeft z else shortRight z

/-- The left side of the curve, as a function of the height. -/
def leftSide (b : Bool) (s z : ℝ) : ℝ := 1 + bend z - s * push b z

/-- The right side, as a function of the height. -/
def rightSide (z : ℝ) : ℝ := 2 + bulge (z - 1) - bend z

/-- The function whose zeros in the plane of the diagram are the curve. -/
def equation (b : Bool) (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (x 0 - leftSide b s (x 2)) * (x 0 - rightSide (x 2)) + x 1 ^ 2 +
    max 0 (|x 2 - 2| - 5 / 4) ^ 2

variable {sd : Bool}

lemma ramp_mem (z : ℝ) : ramp z ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (swellStep_nonneg _) (swellStep_nonneg _),
    mul_le_one₀ (swellStep_le_one _) (swellStep_nonneg _) (swellStep_le_one _)⟩

lemma ramp_of_notMem {z : ℝ} (h : z ∉ Ioo (4 / 3 : ℝ) (8 / 3)) : ramp z = 0 := by
  rcases le_or_gt z (4 / 3) with h0 | h0
  · rw [ramp, swellStep_of_nonpos (u := 3 * (z - 4 / 3)) (by linarith), zero_mul]
  · rw [ramp, swellStep_of_nonpos (u := 3 * (8 / 3 - z))
      (by linarith [le_of_not_gt fun h2 => h ⟨h0, h2⟩]), mul_zero]

lemma push_of_notMem {z : ℝ} (h : z ∉ Ioo (4 / 3 : ℝ) (8 / 3)) : push sd z = dent z := by
  rw [push, ramp_of_notMem h, bulge_of_notMem fun hu => h ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  cases sd <;> simp

lemma push_of_mem {z : ℝ} (h : z ∈ Icc (5 / 3 : ℝ) (7 / 3)) : push sd z = 1 - short sd z := by
  rw [push, dent_of_mem ⟨by linarith [h.1], by linarith [h.2]⟩, ramp,
    swellStep_of_one_le (u := 3 * (z - 4 / 3)) (by linarith [h.1]),
    swellStep_of_one_le (u := 3 * (8 / 3 - z)) (by linarith [h.2])]
  cases sd <;> simp [short, shortLeft, shortRight] <;> ring

lemma short_mem (z : ℝ) : short sd z ∈ Icc (5 / 12 : ℝ) (1 + bulge (z - 1)) := by
  have := bulge_mem (3 * z - 5)
  cases sd
  · refine ⟨?_, shortRight_le⟩
    simp only [short, cond_false, shortRight]
    linarith [this.1]
  · refine ⟨?_, (shortLeft_le_one z).trans (by linarith [(bulge_mem (z - 1)).1])⟩
    simp only [short, cond_true, shortLeft]
    linarith [this.1]

lemma push_mem (z : ℝ) : push sd z ∈ Icc (-bulge (z - 1)) (7 / 12 : ℝ) := by
  by_cases h : z ∈ Icc (5 / 3 : ℝ) (7 / 3)
  · rw [push_of_mem h]
    have := short_mem (sd := sd) z
    constructor <;> linarith [this.1, this.2]
  · have hd := dent_mem z
    have hr := ramp_mem z
    have hu := (bulge_mem (z - 1)).1
    rw [push, bulge_of_notMem (u := 3 * z - 5)
      fun hu => h ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    by_cases hz : z ∈ Ioo (4 / 3 : ℝ) (8 / 3)
    · rw [dent_of_mem ⟨hz.1.le, hz.2.le⟩]
      cases sd <;> simp <;> constructor <;> linarith [hr.1, hr.2]
    · rw [ramp_of_notMem hz]
      cases sd <;> simp <;> constructor <;> linarith [hd.1, hd.2]

lemma leftSide_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    leftSide sd s z ∈ Icc (0 : ℝ) (1 + bend z + bulge (z - 1)) := by
  have := push_mem (sd := sd) z
  have := (bulge_mem (z - 1)).1
  unfold leftSide
  constructor <;> nlinarith [bend_nonneg z, hs.1, hs.2, (push_mem (sd := sd) z).1,
    (push_mem (sd := sd) z).2]

lemma leftSide_lt_rightSide {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z : ℝ}
    (hz : z ∈ Ioo (3 / 4 : ℝ) (13 / 4)) : leftSide sd s z < rightSide z := by
  unfold rightSide
  linarith [(leftSide_mem (sd := sd) hs z).2, bend_lt_half hz]

lemma continuous_equation (s : ℝ) : Continuous (equation sd s) := by
  have hb := continuous_bend
  have hd := contDiff_dent.continuous
  have hu := contDiff_bulge.continuous
  have hr : Continuous ramp :=
    (contDiff_swellStep.continuous.comp (by fun_prop)).mul
      (contDiff_swellStep.continuous.comp (by fun_prop))
  unfold equation leftSide rightSide push
  cases sd <;> simp only [cond_false, cond_true] <;> fun_prop

lemma equation_lower {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 3)) :
    x 1 ^ 2 - 24 ≤ equation sd s x ∧ ‖x‖ ^ 2 / 2 - 24 ≤ equation sd s x := by
  have hL := leftSide_mem (sd := sd) hs (x 2)
  have hR : rightSide (x 2) ∈ Icc (0 : ℝ) 3 := by
    unfold rightSide
    constructor <;>
      linarith [(bulge_mem (x 2 - 1)).1, (bulge_mem (x 2 - 1)).2, bend_nonneg (x 2),
        bend_le_half (x 2)]
  have hb := bend_le_half (x 2)
  have h0 : x 0 ^ 2 / 2 - 11 ≤ (x 0 - leftSide sd s (x 2)) * (x 0 - rightSide (x 2)) := by
    have hL' : leftSide sd s (x 2) ≤ 3 := by linarith [hL.2, (bulge_mem (x 2 - 1)).2]
    nlinarith [sq_nonneg (x 0 - leftSide sd s (x 2) - rightSide (x 2)), hL.1, hR.1, hR.2,
      mul_nonneg hL.1 hR.1]
  have h2 : x 2 ^ 2 / 2 - 12 ≤ max 0 (|x 2 - 2| - 5 / 4) ^ 2 := by
    rcases le_total (|x 2 - 2| - 5 / 4) 0 with h | h
    · rw [max_eq_left h]
      rcases abs_cases (x 2 - 2) with ⟨e, he⟩ | ⟨e, he⟩ <;> rw [e] at h <;> nlinarith
    · rw [max_eq_right h]
      rcases abs_cases (x 2 - 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h ⊢ <;>
        nlinarith [sq_nonneg (x 2 - 13 / 2), sq_nonneg (x 2 + 13 / 2)]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, equation]
  constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 1)]

lemma continuous_sphereMap_equation {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Continuous (sphereMap (equation sd s)) :=
  continuous_sphereMap (continuous_equation s) (fun x => (equation_lower hs x).1)
    (tendsto_atTop_mono (fun x => (equation_lower hs x).2) (tendsto_atTop_add_const_right _ _
      (((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).atTop_div_const
        (by norm_num))))

/-- The zeros in the plane are the two sides between the heights of the turns. -/
lemma equation_eq_zero {s : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hy : x 1 = 0) (h : equation sd s x = 0) :
    x 2 ∈ Icc (3 / 4 : ℝ) (13 / 4) ∧ (x 0 = leftSide sd s (x 2) ∨ x 0 = rightSide (x 2)) := by
  rw [equation, hy] at h
  by_cases hz : x 2 ∈ Icc (3 / 4 : ℝ) (13 / 4)
  · refine ⟨hz, ?_⟩
    rw [max_eq_left (sub_nonpos.2 (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩))] at h
    rcases mul_eq_zero.1 (show (x 0 - leftSide sd s (x 2)) * (x 0 - rightSide (x 2)) = 0 by
      linarith)
      with e | e
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  · have hb := bend_eq_half fun h' => hz (Ioo_subset_Icc_self h')
    have hp : push sd (x 2) = 0 := by
      rw [push_of_notMem fun h' => hz ⟨by linarith [h'.1], by linarith [h'.2]⟩,
        dent_of_notMem fun h' => hz ⟨by linarith [h'.1], by linarith [h'.2]⟩]
    have hu : bulge (x 2 - 1) = 0 :=
      bulge_of_notMem fun h' => hz ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hm : 0 < |x 2 - 2| - 5 / 4 := by
      by_contra hm
      obtain ⟨a, b⟩ := abs_le.1 (sub_nonpos.1 (not_lt.1 hm))
      exact hz ⟨by linarith, by linarith⟩
    rw [max_eq_right hm.le, leftSide, rightSide, hb, hp, hu] at h
    nlinarith [mul_pos hm hm, sq_nonneg (x 0 - 3 / 2)]

/-! ### The class -/

/-- The direction of a value of the function off its zeros. -/
def turning {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (K : Set SphereThree)
    (hK : ∀ q ∉ K, sphereMap (equation sd s) q ≠ 0) : C(↥Kᶜ, Circle) :=
  ⟨fun q => ⟨sphereMap (equation sd s) q.1 / (‖sphereMap (equation sd s) q.1‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by simp [hK _ q.2])⟩,
    Continuous.subtype_mk (((continuous_sphereMap_equation hs).comp continuous_subtype_val).div₀
      (Complex.continuous_ofReal.comp (continuous_norm.comp
        ((continuous_sphereMap_equation hs).comp continuous_subtype_val)))
      fun q => by simp [hK _ q.2]) _⟩

/-- The class with the value `d` on a turn round the curve. -/
def windingClass {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (K : Set SphereThree)
    (hK : ∀ q ∉ K, sphereMap (equation sd s) q ≠ 0) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    singularHomology 1 ↥Kᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  (GreatCircle.circleClass d).comp (singularHomologyMap 1 (turning hs K hK))

lemma differentiableAt_sides (s : ℝ) {z : ℝ} (hz : z ∈ Ioo (3 / 4 : ℝ) (13 / 4)) :
    DifferentiableAt ℝ (leftSide sd s) z ∧ DifferentiableAt ℝ rightSide z := by
  have hb := (contDiffAt_bend hz).differentiableAt (by simp)
  have hu : ∀ {k : ℝ → ℝ}, ContDiff ℝ ∞ k → DifferentiableAt ℝ k z := fun hk =>
    hk.differentiable (by simp) z
  have hpush : ContDiff ℝ ∞ (push sd) := by
    have hr : ContDiff ℝ ∞ ramp :=
      (contDiff_swellStep.comp (by fun_prop)).mul (contDiff_swellStep.comp (by fun_prop))
    have hu : ContDiff ℝ ∞ fun z => bulge (3 * z - 5) := contDiff_bulge.comp (by fun_prop)
    cases sd
    · exact contDiff_dent.add ((hr.div_const _).neg.sub (contDiff_const.mul hu))
    · exact contDiff_dent.add ((hr.div_const _).sub (contDiff_const.mul hu))
  exact ⟨(hb.const_add 1).sub ((hu hpush).const_mul s),
    ((hu (contDiff_bulge.comp (contDiff_id.sub contDiff_const))).const_add 2).sub hb⟩

/-- A meridian of a piece of the curve, run in its direction, winds once round the origin. -/
theorem windingClass_meridian {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {K : Set SphereThree}
    (hK : ∀ q ∉ K, sphereMap (equation sd s) q ≠ 0) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {D : Set ℝ} {γ : C(Circle, ↥Kᶜ)}
    (hγ : IsMeridianLoop (ManifoldOrientation.sphere 3) K (fun t => toSphereThree (c t)) D γ)
    (hc : Differentiable ℝ c)
    (hreg : ∀ S : ℝ → ℝ, StrictMono S → Continuous S → (∀ z, S z ∈ D) →
      ∃ z, ∀ᶠ τ in 𝓝 (S z), c τ 1 = 0 ∧ c τ 2 ∈ Ioo (3 / 4 : ℝ) (13 / 4) ∧
        ((c τ 0 = leftSide sd s (c τ 2) ∧ 0 < deriv c τ 2) ∨
          (c τ 0 = rightSide (c τ 2) ∧ deriv c τ 2 < 0))) :
    windingClass hs K hK d (loopHomologyClass γ) = d := by
  obtain ⟨φ, hloc, -, hor, hmem, ⟨S, hS, hSc, hSa⟩, hγ⟩ := hγ
  obtain ⟨z₀, hz₀⟩ := hreg S hS hSc fun z => (hSa z).1
  set τ := S z₀
  obtain ⟨hy, hz, hside⟩ := hz₀.self_of_nhds
  obtain ⟨hdl, hdr⟩ := differentiableAt_sides s hz
  set L' := deriv (leftSide sd s) (c τ 2)
  set R' := deriv rightSide (c τ 2)
  let pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hpr : ∀ i, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x i) (pr i) (c τ) := fun i =>
    (pr i).hasFDerivAt
  have hcoord : ∀ i u, HasDerivAt (fun t => c t i) (deriv c u i) u := fun i u =>
    (pr i).hasFDerivAt.comp_hasDerivAt u (hc u).hasDerivAt
  have he : HasFDerivAt (equation sd s)
      ((c τ 0 - leftSide sd s (c τ 2)) • (pr 0 - R' • pr 2) +
        (c τ 0 - rightSide (c τ 2)) • (pr 0 - L' • pr 2)) (c τ) := by
    have hl := hdl.hasDerivAt.comp_hasFDerivAt (c τ) (hpr 2)
    have hr := hdr.hasDerivAt.comp_hasFDerivAt (c τ) (hpr 2)
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x 0 - leftSide sd s (x 2))
        (pr 0 - L' • pr 2) (c τ) :=
      (hpr 0).fun_sub hl
    have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x 0 - rightSide (x 2))
        (pr 0 - R' • pr 2) (c τ) :=
      (hpr 0).fun_sub hr
    have h3 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x 1 ^ 2)
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (c τ) :=
      ((hpr 1).pow 2).congr_fderiv (by simp [hy])
    refine (((h1.mul h2).fun_add h3).congr_fderiv (by rw [add_zero])).congr_of_eventuallyEq ?_
    filter_upwards [(pr 2).continuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hz)]
      with x hx
    have h3 := hx.1
    have h4 := hx.2
    simp only [pr, EuclideanSpace.coe_proj] at h3 h4
    rw [equation, max_eq_left (sub_nonpos.2 (abs_le.2 ⟨by linarith, by linarith⟩))]
    simp
  have hflat : ∀ᶠ t in 𝓝 τ, c t 1 = 0 ∧ equation sd s (c t) = 0 := by
    filter_upwards [hz₀] with t ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    rw [equation, max_eq_left (sub_nonpos.2 (abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩)),
      h1]
    rcases h3 with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e]
  have hlt := leftSide_lt_rightSide (sd := sd) hs hz
  have hslope : ∀ {G : ℝ → ℝ}, DifferentiableAt ℝ G (c τ 2) →
      (∀ᶠ t in 𝓝 τ, c t 0 = G (c t 2)) → deriv c τ 0 = deriv G (c τ 2) * deriv c τ 2 :=
    fun hG h => (hcoord 0 τ).unique ((hG.hasDerivAt.comp τ (hcoord 2 τ)).congr_of_eventuallyEq h)
  have hmid : ContinuousAt
      (fun t => c t 0 - (leftSide sd s (c t 2) + rightSide (c t 2)) / 2) τ :=
    (hcoord 0 τ).continuousAt.sub
      (((hdl.continuousAt.comp_of_eq (hcoord 2 τ).continuousAt rfl).add
        (hdr.continuousAt.comp_of_eq (hcoord 2 τ).continuousAt rfl)).div_const 2)
  have hpos : 0 < ((c τ 0 - leftSide sd s (c τ 2)) • (pr 0 - R' • pr 2) +
      (c τ 0 - rightSide (c τ 2)) • (pr 0 - L' • pr 2)) (planeFraming (deriv c τ)) := by
    rcases hside with ⟨e, hv⟩ | ⟨e, hv⟩
    · have h0 := hslope hdl <| by
        filter_upwards [hz₀, hmid.eventually (eventually_lt_nhds
          (show c τ 0 - (leftSide sd s (c τ 2) + rightSide (c τ 2)) / 2 < 0 by linarith))]
          with t ht h1
        rcases ht.2.2 with ⟨e', -⟩ | ⟨e', -⟩
        · exact e'
        · linarith [leftSide_lt_rightSide (sd := sd) hs ht.2.1]
      simp [pr, planeFraming, e, h0]
      nlinarith [sq_nonneg L', mul_pos hv (sub_pos.2 hlt)]
    · have h0 := hslope hdr <| by
        filter_upwards [hz₀, hmid.eventually (eventually_gt_nhds
          (show 0 < c τ 0 - (leftSide sd s (c τ 2) + rightSide (c τ 2)) / 2 by linarith))]
          with t ht h1
        rcases ht.2.2 with ⟨e', -⟩ | ⟨e', -⟩
        · linarith [leftSide_lt_rightSide (sd := sd) hs ht.2.1]
        · exact e'
      simp [pr, planeFraming, e, h0]
      nlinarith [sq_nonneg R', mul_pos (neg_pos.2 hv) (sub_pos.2 hlt)]
  have hwind := hasLogShift_sphereMap hloc hor (continuous_sphereMap_equation hs) hS hSc
    (fun z => (hSa z).2)
    (fun x hx => (hmem x).1 (by by_contra h; exact hK _ h hx)) z₀ he (by simp [pr])
    (hc τ).hasDerivAt hflat hpos
  show GreatCircle.circleClass d (singularHomologyMap 1 _ (loopHomologyClass γ)) = d
  rw [class_of_hasLogShift (turning hs K hK) hwind (fun t => ?_), GreatCircle.circleClass_turn]
  show sphereMap (equation sd s) (γ _) / (‖sphereMap (equation sd s) (γ _)‖ : ℂ) = _
  rw [hγ]
  simp only [horizontalCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- A meridian that lives in a copy of space free of zeros has the value `0`. -/
theorem windingClass_away {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {K : Set SphereThree}
    (hK : ∀ q ∉ K, sphereMap (equation sd s) q ≠ 0) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {a : ℝ → SphereThree} {D : Set ℝ} {γ : C(Circle, ↥Kᶜ)}
    (hγ : IsMeridianLoop (ManifoldOrientation.sphere 3) K a D γ)
    (ha : ∀ t ∈ D, sphereMap (equation sd s) (a t) ≠ 0) :
    windingClass hs K hK d (loopHomologyClass γ) = 0 := by
  obtain ⟨φ, hloc, -, -, hmem, ⟨S, -, -, hSa⟩, hγ⟩ := hγ
  have hne : ∀ x, sphereMap (equation sd s) (φ x) ≠ 0 := fun x hx => by
    obtain ⟨h0, h1⟩ := (hmem x).1 (by by_contra h; exact hK _ h hx)
    obtain ⟨hD, e⟩ := hSa (x 2)
    rw [show x = !₂[0, 0, x 2] by ext i; fin_cases i <;> simp [h0, h1], e] at hx
    exact ha _ hD hx
  have hφ : Continuous φ :=
    continuous_iff_continuousAt.2 fun x => (hloc x).contMDiffAt.continuousAt
  have hF : Continuous fun x => sphereMap (equation sd s) (φ x) :=
    (continuous_sphereMap_equation hs).comp hφ
  let A : C(EuclideanSpace ℝ (Fin 3), Circle) :=
    ⟨fun x => ⟨sphereMap (equation sd s) (φ x) / (‖sphereMap (equation sd s) (φ x)‖ : ℂ),
        mem_sphere_zero_iff_norm.2 (by simp [hne x])⟩,
      Continuous.subtype_mk (hF.div₀ (Complex.continuous_ofReal.comp (continuous_norm.comp hF))
        fun x => by simp [hne x]) _⟩
  have hw : Continuous fun p : unitInterval × Circle =>
      (1 - (p.1 : ℝ)) • (!₂[(p.2 : ℂ).re, (p.2 : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3)) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
  let H : ContinuousMap.Homotopy ((turning hs K hK).comp γ) (ContinuousMap.const Circle (A 0)) :=
    { toFun := fun p => A ((1 - (p.1 : ℝ)) • !₂[(p.2 : ℂ).re, (p.2 : ℂ).im, 0])
      continuous_toFun := A.continuous.comp hw
      map_zero_left := fun w => Subtype.ext (by
        show sphereMap (equation sd s) (φ _) / _ = sphereMap (equation sd s) (γ w).1 / _
        simp [hγ w])
      map_one_left := fun w => by simp }
  show GreatCircle.circleClass d (singularHomologyMap 1 _ (loopHomologyClass γ)) = 0
  rw [singularHomologyMap_loopHomologyClass, loopHomologyClass_eq_map,
    Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic ⟨H⟩, ← loopHomologyClass_eq_map,
    show loopHomologyClass (ContinuousMap.const Circle (A 0)) = 0 from
      (congrArg _ (show abelianizedClass _ = 0 from
        congrArg Additive.ofMul (map_one Abelianization.of))).trans (map_zero _),
    map_zero]

/-- Where no curve of the family passes, the two classes agree. -/
theorem windingClass_restrict {K K' : Set SphereThree}
    (hK : ∀ q ∉ K, sphereMap (equation sd 0) q ≠ 0)
    (hK' : ∀ q ∉ K', sphereMap (equation sd 1) q ≠ 0)
    {Y : Set SphereThree} (hY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Y, sphereMap (equation sd s) q ≠ 0)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (j : C(↥Y, ↥Kᶜ)) (j' : C(↥Y, ↥K'ᶜ))
    (hj : ∀ p, (j p : SphereThree) = p) (hj' : ∀ p, (j' p : SphereThree) = p)
    (z : singularHomology 1 ↥Y) :
    windingClass (right_mem_Icc.2 zero_le_one) K' hK' d (singularHomologyMap 1 j' z) =
      windingClass (left_mem_Icc.2 zero_le_one) K hK d (singularHomologyMap 1 j z) := by
  let G : unitInterval × ↥Y → ℂ := fun p =>
    (1 - (p.1 : ℝ)) • sphereMap (equation sd 1) p.2.1 + (p.1 : ℝ) • sphereMap (equation sd 0) p.2.1
  have hne : ∀ p, G p ≠ 0 := by
    rintro ⟨⟨u, hu⟩, ⟨q, hq⟩⟩ e
    rcases eq_or_ne q SphereThree.northPole with rfl | hn
    · simp [G, sphereMap] at e
      have := congrArg Complex.re e
      simp at this
      linarith
    obtain ⟨x, rfl⟩ : ∃ x, toSphereThree x = q := ⟨_, toSphereThree_ofSphereThree hn⟩
    simp only [G, sphereMap_toSphereThree, planarMap, smul_smul] at e
    set a := (1 - u) * (√(1 + equation sd 1 x ^ 2 + x 1 ^ 2))⁻¹
    set b := u * (√(1 + equation sd 0 x ^ 2 + x 1 ^ 2))⁻¹
    have hq1 : (0 : ℝ) < (√(1 + equation sd 1 x ^ 2 + x 1 ^ 2))⁻¹ := by positivity
    have hq0 : (0 : ℝ) < (√(1 + equation sd 0 x ^ 2 + x 1 ^ 2))⁻¹ := by positivity
    have ha : 0 ≤ a := mul_nonneg (by linarith [hu.2]) hq1.le
    have hb : 0 ≤ b := mul_nonneg hu.1 hq0.le
    have hab : 0 < a + b := by
      rcases hu.1.eq_or_lt with h | h
      · simp only [a, b, ← h]
        nlinarith
      · have : 0 < b := mul_pos h hq0
        linarith
    have hre := congrArg Complex.re e
    have him := congrArg Complex.im e
    simp at hre him
    have hy : x 1 = 0 :=
      (mul_eq_zero.1 (show (a + b) * x 1 = 0 by linarith)).resolve_left hab.ne'
    have hs : a / (a + b) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ha hab.le, (div_le_one hab).2 (by linarith)⟩
    refine hY _ hs _ hq ?_
    rw [sphereMap_toSphereThree, planarMap_eq_zero_iff]
    refine ⟨?_, hy⟩
    have : equation sd (a / (a + b)) x = (a * equation sd 1 x + b * equation sd 0 x) / (a + b) := by
      simp only [equation, leftSide]
      field_simp
      ring
    rw [this, show a * equation sd 1 x + b * equation sd 0 x = 0 by linarith, zero_div]
  have hG : Continuous G := by
    have h1 := continuous_sphereMap_equation (sd := sd) (right_mem_Icc.2 zero_le_one)
    have h0 := continuous_sphereMap_equation (sd := sd) (left_mem_Icc.2 zero_le_one)
    have hu : Continuous fun p : unitInterval × ↥Y => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hq : Continuous fun p : unitInterval × ↥Y => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub hu).smul (h1.comp hq)).add (hu.smul (h0.comp hq))
  let H : ContinuousMap.Homotopy ((turning (right_mem_Icc.2 zero_le_one) K' hK').comp j')
      ((turning (left_mem_Icc.2 zero_le_one) K hK).comp j) :=
    { toFun := fun p => ⟨G p / (‖G p‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hne p])⟩
      continuous_toFun := Continuous.subtype_mk (hG.div₀ (Complex.continuous_ofReal.comp
        (continuous_norm.comp hG)) fun p => by simp [hne p]) _
      map_zero_left := fun p => Subtype.ext (by
        show _ = sphereMap (equation sd 1) (j' p).1 / _
        simp [G, hj' p])
      map_one_left := fun p => Subtype.ext (by
        show _ = sphereMap (equation sd 0) (j p).1 / _
        simp [G, hj p]) }
  simp only [windingClass, AddMonoidHom.comp_apply]
  rw [← singularHomologyMap_comp, ← singularHomologyMap_comp,
    Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic ⟨H⟩]

/-- At `0` the two families of curves start at one curve, and the classes of two values add up. -/
theorem windingClass_zero_add {K : Set SphereThree}
    (hK : ∀ q ∉ K, sphereMap (equation true 0) q ≠ 0)
    (hK' : ∀ q ∉ K, sphereMap (equation false 0) q ≠ 0)
    (d d' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (z : singularHomology 1 ↥Kᶜ) :
    windingClass (left_mem_Icc.2 zero_le_one) K hK (d + d') z =
      windingClass (left_mem_Icc.2 zero_le_one) K hK d z +
        windingClass (left_mem_Icc.2 zero_le_one) K hK' d' z := by
  have h : turning (left_mem_Icc.2 zero_le_one) K hK' = turning (left_mem_Icc.2 zero_le_one) K hK :=
    ContinuousMap.ext fun q => Subtype.ext (by
      simp [turning, sphereMap, planarMap, equation, leftSide])
  simp only [windingClass, AddMonoidHom.comp_apply, h, GreatCircle.circleClass,
    zmultiplesHom_apply, zsmul_add]

end Canon.ModifiedStrand

end
