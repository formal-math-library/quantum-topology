/-
A coupon with two legs drawn along the arc of the cube with both ends on the bottom face.
-/
import Canon.DGGPR.Proofs.Local.VariationExistence
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.ArcTube

/-!
# A coupon on the arc

The vertical ribbons above and below a coupon, at the heights between `-3/2` and `5/2`, are laid
along the arc of the cube with both ends on the bottom face.  The ribbons and the coupon form a
diagram from the two feet to nothing: the upper ribbon comes down at the second foot.

## Main definitions

* `BordismPresentation.ModularFunctor.arcFeet`: the two points at the feet.
* `BordismPresentation.ModularFunctor.longLine`: the two ribbons in the column.

## Main results

* `BordismPresentation.ModularFunctor.exists_arcTubeDiagram`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning Set Filter Function

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u}

/-- The height of the leg `upper` at the parameter `s`. -/
def legTime (upper : Bool) (s : ℝ) : ℝ :=
  (bif upper then 2 / 3 else -(3 / 2)) + 11 / 6 * s

/-- The heights of the leg `upper` without its foot. -/
def legRange (upper : Bool) : Set ℝ :=
  bif upper then Ico (2 / 3) (5 / 2) else Ioc (-(3 / 2)) (1 / 3)

/-- The two points at the feet of the arc, framed by `k`. -/
def arcFeet {k : ℝ} (hk : k ≠ 0) (V V' : C) : Boundary C where
  pts := {((1 / 2, 1 / 4), (k, 0), V, true), ((1 / 2, 3 / 4), (k, 0), V', true)}
  finite := toFinite _
  mem_openSquare := by rintro _ (rfl | rfl) <;> norm_num [openSquare]
  framing_ne_zero := by rintro _ (rfl | rfl) <;> simp [hk]
  position_injective := by
    rintro _ (rfl | rfl) _ (rfl | rfl) h <;> first | rfl | norm_num at h

/-- The two ribbons over and under the coupon in the long column: the lower one runs upwards with
the colour `V`, the upper one downwards with the colour `V'`. -/
def longLine (V V' : C) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  ⋃ upper, axisPoints (bif upper then V' else V, !upper) (legRange upper)

theorem legTime_mem {upper : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    legTime upper s ∈ Icc (-(3 / 2) : ℝ) (5 / 2) ∧
      ((upper = true ∧ 2 / 3 ≤ legTime upper s) ∨ (upper = false ∧ legTime upper s ≤ 1 / 3)) := by
  cases upper <;> simp [legTime, mem_Icc] <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith [hs.1, hs.2]

/-- A parameter of a leg off the foot. -/
theorem legTime_mem_legRange {upper : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : s ≠ bif upper then 1 else 0) : legTime upper s ∈ legRange upper := by
  cases upper <;> simp only [cond] at h
  · have : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h)
    constructor <;> simp only [legTime, cond] <;> linarith [hs.2]
  · have : s < 1 := lt_of_le_of_ne hs.2 h
    constructor <;> simp only [legTime, cond] <;> linarith [hs.1]

theorem legRange_subset (upper : Bool) : legRange upper ⊆ Ioo (-(3 / 2) : ℝ) (5 / 2) := by
  cases upper
  · exact fun t h => ⟨h.1, by linarith [h.2]⟩
  · exact fun t h => ⟨by linarith [h.1], h.2⟩

/-- The first straight piece of the arc. -/
theorem centreArc_eventuallyEq {s : ℝ} (h : s < 1 / 3) :
    centreArc false =ᶠ[𝓝 s] fun u => (1 / 2, 1 / 4, u) := by
  filter_upwards [eventually_lt_nhds h] with u hu
  simp only [centreArc, arc, smoothStep_of_le (by norm_num : (1 / 3 : ℝ) < 2 / 3) hu.le,
    arcHeight_of_le hu.le, outward, level]
  norm_num

/-- The velocity on the first straight piece. -/
theorem deriv_centreArc_of_lt {s : ℝ} (h : s < 1 / 3) :
    deriv (centreArc false) s = (0, 0, 1) := by
  rw [(centreArc_eventuallyEq h).deriv_eq]
  exact ((hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk (hasDerivAt_id s))).deriv

/-- The velocity of the arc has no first component and is not zero. -/
theorem deriv_centreArc_ne_zero (s : ℝ) :
    (deriv (centreArc false) s).1 = 0 ∧ deriv (centreArc false) s ≠ 0 :=
  ⟨by rw [(hasDerivAt_arc false 0 _ s).deriv]; simp,
    (linearIndependent_deriv_arc_arcFraming false 0 (1 / 2, 1 / 2) (v := (1, 0))
      (by simp) s).ne_zero 0⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The coupon on the arc as a diagram**: its ribbons in the open cube are the image of the
ribbons of the long column, its coupon the image of the square. -/
theorem exists_arcTubeDiagram {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 8) {V V' : C} (f : V ⟶ V'ᘁ) :
    ∃ D : Diagram (arcFeet (k := 16 * ε) (by positivity) V V') Boundary.empty,
      {w ∈ D.figure.1 | w.1 ∈ openCube} =
          (fun z => (arcTube ε z.1, fderiv ℝ (arcTube ε) z.1 z.2.1,
            fderiv ℝ (arcTube ε) z.1 z.2.2.1, z.2.2.2)) '' longLine V V' ∧
        D.figure.2 = {(arcTube ε ∘ unitSquare.domRestrict RibbonDiagramB.square,
          Arrow.mk ((RibbonDiagramB.rowIso (.of (V, true))).hom ≫ f ≫
            (RibbonDiagramB.rowIso (.of (V', false))).inv))} ∧
        ∀ p ∈ D.support ∩ openCube,
          (∃ t ∈ Ioo (-(3 / 2) : ℝ) (5 / 2), p = arcTube ε (1 / 2, 1 / 2, t)) ∨
            ∃ q ∈ unitSquare, p = arcTube ε (RibbonDiagramB.square q) := by
  let γ : Bool → ℝ → ℝ × ℝ × ℝ := fun p s => centreArc false (arcTime (legTime p s))
  let κ : ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun q => (1 / 2, 1 / 4 + ε * (q.1 / 2 - 1 / 4), arcTime (1 / 3 + q.2 / 3))
  have hq3 : ∀ {q : ℝ × ℝ}, q ∈ unitSquare → arcTime (1 / 3 + q.2 / 3) < 1 / 3 :=
    fun {q} hq => arcTime_lt_third (by linarith [hq.2.2])
  have hκ : ∀ q ∈ unitSquare, arcTube ε (RibbonDiagramB.square q) = κ q := fun q hq => by
    rw [arcTube_of_lt (show arcTime (RibbonDiagramB.square q).2.2 < 1 / 3 from hq3 hq)]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp [κ, RibbonDiagramB.square]
    · simp only [κ, RibbonDiagramB.square]
      ring
  have hγd : ∀ p s, HasDerivAt (γ p)
      ((11 / 6 : ℝ) • (deriv arcTime (legTime p s) •
        deriv (centreArc false) (arcTime (legTime p s)))) s := fun p s => by
    have h : HasDerivAt (legTime p) (11 / 6 : ℝ) s :=
      (((hasDerivAt_id s).const_mul (11 / 6 : ℝ)).const_add
        (bif p then (2 / 3 : ℝ) else -(3 / 2))).congr_deriv (mul_one _)
    exact (hasDerivAt_centreArc_arcTime (legTime p s)).scomp s h
  have hγc : ∀ p, ContDiff ℝ ∞ (γ p) := fun p =>
    (contDiff_arc false 0 _).comp (contDiff_arcTime.comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have hκd : ∀ q : ℝ × ℝ, ∀ x y : ℝ, fderiv ℝ κ q (x, y) =
      (0, ε * (x / 2), deriv arcTime (1 / 3 + q.2 / 3) * (y / 3)) := fun q x y => by
    let ℓ₁ : ℝ × ℝ →L[ℝ] ℝ := (ε / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ
    let ℓ₂ : ℝ × ℝ →L[ℝ] ℝ :=
      (deriv arcTime (1 / 3 + q.2 / 3) / 3) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have h₁ : HasFDerivAt (fun q : ℝ × ℝ => 1 / 4 + ε * (q.1 / 2 - 1 / 4)) ℓ₁ q := by
      simp only [div_eq_mul_inv]
      refine (((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul_const (2 : ℝ)⁻¹).sub_const
        _).const_mul ε).const_add _).congr_fderiv ?_
      simp [ℓ₁, smul_smul, div_eq_mul_inv]
    have h₂ : HasFDerivAt (fun q : ℝ × ℝ => arcTime (1 / 3 + q.2 / 3)) ℓ₂ q := by
      have h : HasFDerivAt (fun q : ℝ × ℝ => 1 / 3 + q.2 / 3)
          ((1 / 3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        simp only [div_eq_mul_inv]
        refine (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul_const (3 : ℝ)⁻¹).const_add
          _).congr_fderiv ?_
        simp
      exact ((hasDerivAt_arcTime _).differentiableAt.hasDerivAt.comp_hasFDerivAt q h).congr_fderiv
        (by simp only [ℓ₂, smul_smul]; ring_nf)
    have h : HasFDerivAt κ ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ℓ₁.prod ℓ₂)) q :=
      (hasFDerivAt_const (1 / 2 : ℝ) q).prodMk (h₁.prodMk h₂)
    rw [h.fderiv]
    simp only [ℓ₁, ℓ₂, ContinuousLinearMap.prod_apply, zero_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    exact Prod.ext rfl (Prod.ext (by ring) (by ring))
  have hdet : ∀ q : ℝ × ℝ,
      0 < det3 (fderiv ℝ κ q (1, 0)) (fderiv ℝ κ q (0, 1)) (16 * ε, 0, 0) := fun q => by
    rw [hκd, hκd]
    have := deriv_arcTime_pos ((3 : ℝ)⁻¹ + q.2 / 3)
    simp [det3]
    positivity
  have hmem : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, arcTime (legTime p s) ∈ Icc (0 : ℝ) 1 :=
    fun p s hs => arcTime_mem_Icc (legTime_mem hs).1
  -- where the legs meet the coupon
  have hleg : ∀ p, γ p (bif p then 0 else 1) = κ (1 / 2, bif p then 1 else 0) ∧
      deriv (γ p) (bif p then 0 else 1) = (0, 0, 11 / 6 *
        deriv arcTime (1 / 3 + (bif p then (1 : ℝ) else 0) / 3)) := fun p => by
    have ht : legTime p (bif p then 0 else 1) = 1 / 3 + (bif p then (1 : ℝ) else 0) / 3 := by
      cases p <;> norm_num [legTime]
    have hlt : arcTime (1 / 3 + (bif p then (1 : ℝ) else 0) / 3) < 1 / 3 :=
      arcTime_lt_third (by cases p <;> norm_num)
    refine ⟨?_, ?_⟩
    · simp only [γ, ht, κ]
      rw [(centreArc_eventuallyEq hlt).self_of_nhds]
      norm_num
    · rw [(hγd p _).deriv, ht, deriv_centreArc_of_lt hlt]
      simp
  let T : Assembly (arcFeet (k := 16 * ε) (by positivity) V V') Boundary.empty Bool Unit :=
    { M := ⟨fun z => z, fun _ => rfl⟩
      dir := fun p => !p
      col := fun p => bif p then V' else V
      legs := fun _ top => [(top, !top)]
      arrow := fun _ => Arrow.mk ((RibbonDiagramB.rowIso (.of (V, true))).hom ≫ f ≫
        (RibbonDiagramB.rowIso (.of (V', false))).inv)
      curve := γ
      frame := fun _ _ => (16 * ε, 0, 0)
      plaque := fun _ => κ
      legs_nodup := fun _ _ => List.nodup_singleton _
      legs_disjoint := by
        rintro ⟨⟩ top ⟨⟩ top' hne z hz hz'
        simp only [List.mem_singleton] at hz hz'
        exact hne (congrArg (fun b => ((), b)) (congrArg Prod.fst (hz.symm.trans hz')))
      legs_unmatched := fun _ _ _ _ => rfl
      mate_col := fun _ => rfl
      mate_dir := fun _ h => absurd rfl h
      arrow_left := fun _ => rfl
      arrow_right := fun _ => rfl
      curve_contDiff := hγc
      frame_contDiff := fun _ => contDiff_const
      plaque_contDiff := fun _ => contDiff_const.prodMk
        ((contDiff_const.add (contDiff_const.mul ((contDiff_fst.div_const _).sub
          contDiff_const))).prodMk (contDiff_arcTime.comp
            (contDiff_const.add (contDiff_snd.div_const _))))
      fits_curve := fun _ h => absurd rfl h
      fits_frame := fun _ h => absurd rfl h
      independent := fun p s _ => by
        rw [(hγd p s).deriv, LinearIndependent.pair_iff]
        intro x y h
        obtain ⟨h1, hT⟩ := deriv_centreArc_ne_zero (arcTime (legTime p s))
        have hy : y = 0 := by
          have e := congrArg Prod.fst h
          simpa [h1, hε.ne'] using e
        subst hy
        rw [zero_smul, add_zero, smul_smul, smul_smul] at h
        have := (smul_eq_zero.1 h).resolve_right hT
        exact ⟨by simpa [(deriv_arcTime_pos _).ne'] using this, rfl⟩
      curve_injective := fun p p' s s' hs hs' h => by
        have e := strictMono_arcTime.injective
          (arc_injOn false 0 _ (hmem p s hs) (hmem p' s' hs') h)
        left
        cases p <;> cases p' <;> simp only [legTime, cond] at e
        · exact ⟨rfl, by linarith⟩
        · linarith [hs.2, hs'.1]
        · linarith [hs.1, hs'.2]
        · exact ⟨rfl, by linarith⟩
      plaque_upward := fun _ q _ => by
        rw [hκd]
        exact mul_pos (deriv_arcTime_pos _) (by norm_num)
      plaque_immersion := fun _ q _ => by
        rintro ⟨x, y⟩ ⟨x', y'⟩ e
        rw [hκd, hκd] at e
        simp only [Prod.mk.injEq, true_and, mul_eq_mul_left_iff, hε.ne',
          (deriv_arcTime_pos _).ne', or_false] at e
        exact Prod.ext (by linarith [e.1]) (by linarith [e.2])
      plaque_injective := fun _ _ q q' _ _ h => by
        simp only [κ, Prod.mk.injEq, true_and, add_right_inj, mul_eq_mul_left_iff, hε.ne',
          or_false, strictMono_arcTime.injective.eq_iff] at h
        exact ⟨rfl, Prod.ext (by linarith [h.1]) (by linarith [h.2])⟩
      plaque_mem_openCube := fun _ q hq => by
        have h3 := hq3 hq
        have h0 : 0 < arcTime (1 / 3 + q.2 / 3) :=
          (arcTime_mem_Ioo.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).1
        refine ⟨⟨⟨by norm_num [κ], by norm_num [κ]⟩, ?_, ?_⟩, h0, by
          show arcTime _ < 1
          linarith⟩
        · show 0 < 1 / 4 + ε * (q.1 / 2 - 1 / 4)
          nlinarith [hq.1.1, hq.1.2]
        · show 1 / 4 + ε * (q.1 / 2 - 1 / 4) < 1
          nlinarith [hq.1.1, hq.1.2]
      curve_plaque := fun p c s q hs hq h => by
        set τ := arcTime (legTime p s) with hτ
        have h3 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) h
        simp only [γ, κ, centreArc, arc, outward, level, Bool.false_eq_true, if_false] at h3
        have hh : arcHeight (arcTime (1 / 3 + q.2 / 3)) = arcHeight τ := by
          rw [arcHeight_of_le (hq3 hq).le, hτ]
          linarith
        rcases eq_or_eq_one_sub_of_arcHeight_eq hh with e | e
        · have ht := strictMono_arcTime.injective e
          cases p <;> simp only [legTime, cond] at ht
          · exact ⟨true, false, List.mem_singleton.2 rfl,
              by norm_num [level]; linarith [hs.2, hq.2.1],
              by norm_num [level]; linarith [hs.2, hq.2.1]⟩
          · exact ⟨false, true, List.mem_singleton.2 rfl,
              by norm_num [level]; linarith [hs.1, hq.2.2],
              by norm_num [level]; linarith [hs.1, hq.2.2]⟩
        · exfalso
          have h2 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) h
          simp only [γ, κ, centreArc, arc] at h2
          rw [smoothStep_of_ge (by norm_num) (show 2 / 3 ≤ arcTime (legTime p s) by
            rw [← hτ, e]; linarith [hq3 hq])] at h2
          nlinarith [hq.1.1, hq.1.2]
      legs_attached := by
        rintro ⟨⟩ top
        refine ⟨[1 / 2], List.sortedLT_iff_pairwise.2 (List.pairwise_singleton _ _),
          fun x hx => by rw [List.mem_singleton.1 hx]; norm_num,
          List.Forall₂.cons ?_ List.Forall₂.nil⟩
        have e : level (!top) = bif top then 0 else 1 := by cases top <;> simp [level]
        have e' : level top = bif top then 1 else 0 := by cases top <;> simp [level]
        obtain ⟨h1, h2⟩ := hleg top
        refine ⟨by rw [e, e']; exact h1, ⟨0, 11 / 2, by norm_num, ?_⟩, hdet _⟩
        show -outward (!top) • deriv (γ top) (level (!top)) =
          (0 : ℝ) • fderiv ℝ κ (1 / 2, level top) (1, 0) +
            (11 / 2 * outward top) • fderiv ℝ κ (1 / 2, level top) (0, 1)
        rw [e, h2, hκd, hκd, ← e']
        cases top <;> simp [outward, level] <;> ring
      curve_mem_openCube := fun p s hs h => by
        refine arc_mem_openCube_of_mem_Ioo false le_rfl (by norm_num [openSquare]) (by norm_num) ?_
        refine arcTime_mem_Ioo.2 (legRange_subset p (legTime_mem_legRange hs ?_))
        refine fun hne => h p rfl (fun _ top hm => ?_) (hne.trans (by cases p <;> simp [level]))
        have := congrArg Prod.snd (List.mem_singleton.1 hm)
        have := congrArg Prod.fst (List.mem_singleton.1 hm)
        cases p <;> cases top <;> simp_all
      outer_end := by
        rintro ⟨p, e⟩ - hz
        obtain rfl : e = p := by
          by_contra hne
          exact hz () p (List.mem_singleton.2 (Prod.ext rfl (by cases p <;> cases e <;> simp_all)))
        refine ⟨false, (((1 / 2, bif e then 3 / 4 else 1 / 4) : ℝ × ℝ), ((16 * ε, 0) : ℝ × ℝ),
          bif e then V' else V, true), ?_, rfl, ?_, ?_⟩
        · cases e
          · exact Or.inl rfl
          · exact Or.inr rfl
        · cases e <;> rfl
        · cases e
          · have hev : ∀ s ∈ Icc (0 : ℝ) 1,
                γ false s = (1 / 2, 1 / 4, arcTime (legTime false s)) := fun s hs =>
              (centreArc_eventuallyEq (arcTime_lt_third (by
                simp only [legTime, cond]; linarith [hs.2]))).self_of_nhds
            refine ⟨?_, rfl, eventually_nhdsWithin_of_forall fun s hs =>
              ⟨by rw [hev s hs], by rw [hev s hs]; rfl, rfl⟩⟩
            rw [show level false = (0 : ℝ) from rfl, hev 0 (left_mem_Icc.2 zero_le_one)]
            norm_num [legTime, arcTime_bottom]
          · have hc : Continuous fun s => arcTime (legTime true s) :=
              contDiff_arcTime.continuous.comp (continuous_const.add
                (continuous_const.mul continuous_id))
            have h1 : arcTime (legTime true 1) = 1 := by
              norm_num [legTime, arcTime_top]
            have heq : ∀ {s}, 2 / 3 < arcTime (legTime true s) →
                γ true s = (1 / 2, 3 / 4, 1 - arcTime (legTime true s)) := fun {s} hs => by
              have e := arcTube_of_gt (ε := ε) (c := (1 / 2, 1 / 2, legTime true s)) hs
              rw [arcTube_axis] at e
              exact e.trans (by simp)
            refine ⟨?_, rfl, ?_⟩
            · rw [show level true = (1 : ℝ) from rfl, heq (by rw [h1]; norm_num), h1, sub_self]
              rfl
            · refine eventually_nhdsWithin_of_eventually_nhds ?_
              filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds
                (show (2 / 3 : ℝ) < arcTime (legTime true (level true)) by
                  rw [show level true = (1 : ℝ) from rfl, h1]; norm_num))] with s hs
              exact ⟨by rw [heq hs], by rw [heq hs]; rfl, rfl⟩
      boundary_covered := by
        intro top a ha
        cases top
        · rcases ha with rfl | rfl
          · refine ⟨(false, false), rfl, fun _ top => by cases top <;> simp, ?_⟩
            show centreArc false _ = _
            rw [show legTime false (level false) = -(3 / 2) by norm_num [legTime, level],
              arcTime_bottom, (centreArc_eventuallyEq (by norm_num)).self_of_nhds]
            rfl
          · refine ⟨(true, true), rfl, fun _ top => by cases top <;> simp, ?_⟩
            show centreArc false _ = _
            rw [show legTime true (level true) = (5 / 2 : ℝ) by norm_num [legTime, level],
              ← arcTube_axis ε, arcTube_of_gt (by rw [arcTime_top]; norm_num), arcTime_top]
            simp [level]
        · exact absurd ha (notMem_empty a) }
  have hoff : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, γ p s ∈ openCube →
      legTime p s ∈ legRange p := fun p s hs hc => by
    refine legTime_mem_legRange hs fun hne => ?_
    have hv : γ p s = centreArc false (level p) := by
      subst hne
      cases p <;> simp only [γ, legTime, cond, level] <;> norm_num [arcTime_bottom, arcTime_top]
    have h0 := hc.2.1
    rw [hv] at h0
    cases p
    · simp [centreArc, arc, level, outward, arcHeight_of_le] at h0
    · simp [centreArc, arc, level, outward, arcHeight_of_ge (by norm_num : (2 / 3 : ℝ) ≤ 1)] at h0
  refine ⟨T.diagram, Set.ext fun w => ⟨?_, ?_⟩, ?_, fun x hx => ?_⟩
  · rintro ⟨hw, hc⟩
    rw [T.figure_diagram] at hw
    obtain ⟨p, s, hs, a, ha, b, hb, c, rfl⟩ := hw
    refine ⟨((1 / 2, 1 / 2, legTime p s), (0, 0, (11 / 6 * a) * outward (!p)),
      (16 * b, 0, 11 / 6 * c), bif p then V' else V),
      mem_iUnion.2 ⟨p, _, hoff p s hs hc, _, by positivity, _, by positivity, _, rfl⟩, ?_⟩
    show (arcTube ε _, _, _, _) = (γ p s, (a * outward (!p)) • deriv (γ p) s,
      b • ((16 * ε, 0, 0) : ℝ × ℝ × ℝ) + c • deriv (γ p) s, _)
    rw [(hγd p s).deriv]
    refine Prod.ext (arcTube_axis ε _) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show fderiv ℝ (arcTube ε) _ _ = _
      rw [fderiv_arcTube_axis]
      cases p <;> ext <;> simp [outward] <;> ring
    · show fderiv ℝ (arcTube ε) _ _ = _
      rw [fderiv_arcTube_axis]
      ext <;> simp <;> ring
  · rintro ⟨_, hz, rfl⟩
    obtain ⟨p, t, ht, a, ha, b, hb, c, rfl⟩ := mem_iUnion.1 hz
    have hs : (t - bif p then 2 / 3 else -(3 / 2)) / (11 / 6) ∈ Icc (0 : ℝ) 1 := by
      cases p <;> simp only [legRange, cond, mem_Ioc, mem_Ico] at ht ⊢ <;> constructor <;>
        linarith [ht.1, ht.2]
    set s := (t - bif p then 2 / 3 else -(3 / 2)) / (11 / 6) with hsdef
    have hts : legTime p s = t := by
      rw [hsdef, legTime]
      ring
    refine ⟨?_, ?_⟩
    · rw [T.figure_diagram]
      refine ⟨p, s, hs, 6 / 11 * a, by positivity, b / 16, by positivity, 6 / 11 * c, ?_⟩
      show _ = (γ p s, (6 / 11 * a * outward (!p)) • deriv (γ p) s,
        (b / 16) • ((16 * ε, 0, 0) : ℝ × ℝ × ℝ) + (6 / 11 * c) • deriv (γ p) s, _)
      rw [(hγd p s).deriv]
      simp only [γ, hts]
      refine Prod.ext (arcTube_axis ε _) (Prod.ext ?_ (Prod.ext ?_ rfl))
      · show fderiv ℝ (arcTube ε) _ _ = _
        rw [fderiv_arcTube_axis]
        cases p <;> ext <;> simp [outward] <;> ring
      · show fderiv ℝ (arcTube ε) _ _ = _
        rw [fderiv_arcTube_axis]
        ext <;> simp <;> ring
    · show arcTube ε _ ∈ openCube
      rw [arcTube_axis]
      exact arc_mem_openCube_of_mem_Ioo false le_rfl (by norm_num [openSquare]) (by norm_num)
        (arcTime_mem_Ioo.2 (legRange_subset p ht))
  · rw [T.figure_diagram]
    show range (fun _ : Unit => _) = _
    refine Set.range_unique.trans ?_
    exact congrArg _ (Prod.ext (funext fun q => (hκ q.1 q.2).symm) rfl)
  · obtain ⟨hx, hc⟩ := hx
    rcases hx with hx | hx
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨j, -, u, hu, -, e, -⟩ := T.exists_local r hs
      change T.strand r s ∈ openCube at hc
      rw [e] at hc
      refine Or.inl ⟨_, legRange_subset _ (hoff _ _ (RibbonGraphB.ite_sub_mem_Icc _ hu) hc), ?_⟩
      rw [arcTube_axis]
      exact e
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr ⟨q, hq, (hκ q hq).symm⟩

end BordismPresentation.ModularFunctor

end
