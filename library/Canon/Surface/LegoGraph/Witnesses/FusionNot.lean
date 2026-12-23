/-
A marking of the four-holed sphere from which no fusion starts.
-/
import Canon.BordismPresentation.GenusZero.Witnesses.NonAdjacent
import Canon.Lemmas.Surface.EncirclingSeams

/-!
# A marking without a fusion

Cut the four-holed sphere along `|z + 1| = 2` and take in the inner piece the seams around both
holes.  Their loop winds around the hole about `-2`.  A fusion needs seams which a chart carries
from the standard ones; these lie in a convex part of the model below the holes, so no loop in
them winds.

* `Surface.FusionNotWitness.exists_not_isFusionMove`: the marking.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.FusionWitness

noncomputable section

namespace Surface.FusionNotWitness

open BordismPresentation.NonAdjacent (eq_of_isCutComponent fusionSeams_subset)

/-- A retraction of the plane onto the part of the standard four-holed sphere below the holes,
between the lines through the lowest points. -/
def retract (z : ℂ) : ℂ :=
  let y := max (-4) (min (-1 / 2) z.im)
  ⟨max (-min 2 (2 * (4 + y))) (min (min 2 (2 * (4 + y))) z.re), y⟩

theorem continuous_retract : Continuous retract := by
  exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun z : ℂ =>
    (max (-min 2 (2 * (4 + max (-4) (min (-1 / 2) z.im))))
      (min (min 2 (2 * (4 + max (-4) (min (-1 / 2) z.im)))) z.re),
      max (-4) (min (-1 / 2) z.im)))

theorem retract_mem (z : ℂ) : retract z ∈ holedDisc 4 fourHoles := by
  set y := max (-4) (min (-1 / 2) z.im)
  set b := min 2 (2 * (4 + y))
  have hy : -4 ≤ y := le_max_left _ _
  have hy' : y ≤ -1 / 2 := max_le (by norm_num) (min_le_left _ _)
  have hb : 0 ≤ b := le_min zero_le_two (by linarith)
  have hre : |(retract z).re| ≤ b := by
    show |max (-b) (min b z.re)| ≤ b
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have him : (retract z).im = y := rfl
  refine ⟨mem_closedBall_zero_iff.2 ((pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num)
    two_ne_zero).1 ?_), ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_apply, him]
    have h1 := mul_le_mul hre hre (abs_nonneg _) hb
    rw [abs_mul_abs_self] at h1
    rcases le_or_gt y (-3) with h | h
    · have hby : b ≤ 2 * (4 + y) := min_le_right _ _
      nlinarith [mul_le_mul hby hby hb (by linarith)]
    · have hb2 : b ≤ 2 := min_le_left _ _
      nlinarith
  · simp only [mem_iUnion, mem_ball, not_exists, not_lt]
    intro a ha
    rw [dist_eq_norm]
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [fourHoles] at ha
    rcases ha with rfl | rfl | rfl <;> simp [him] <;> linarith [neg_le_abs y]

/-- The retraction fixes the standard seams. -/
theorem retract_eq {z : ℂ} (hz : z ∈ ⋃₀ fusionSeams) : retract z = z := by
  let D : Set ℂ := {w | -4 ≤ w.im} ∩ {w | w.im ≤ -1 / 2} ∩ {w | w.re ≤ 2} ∩ {w | -2 ≤ w.re} ∩
    {w | w.re - 2 * w.im ≤ 8} ∩ {w | -8 ≤ w.re + 2 * w.im}
  have hD : Convex ℝ D := by
    have hre := Complex.reLm.isLinear
    have him := Complex.imLm.isLinear
    have h1 : IsLinearMap ℝ fun w : ℂ => w.re - 2 * w.im :=
      (Complex.reLm - (2 : ℝ) • Complex.imLm).isLinear
    have h2 : IsLinearMap ℝ fun w : ℂ => w.re + 2 * w.im :=
      (Complex.reLm + (2 : ℝ) • Complex.imLm).isLinear
    exact (((((convex_halfSpace_ge him _).inter (convex_halfSpace_le him _)).inter
      (convex_halfSpace_le hre _)).inter (convex_halfSpace_ge hre _)).inter
      (convex_halfSpace_le h1 _)).inter (convex_halfSpace_ge h2 _)
  have hD' : ⋃₀ fusionSeams ⊆ D := by
    refine sUnion_subset fun s hs => ?_
    simp only [fusionSeams, mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try refine union_subset ?_ ?_) <;> refine hD.segment_subset ?_ ?_ <;>
      norm_num [D, fusionPoint, Complex.div_ofNat_re, Complex.div_ofNat_im]
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hD' hz
  simp only [mem_ofPred_eq] at h1 h2 h3 h4 h5 h6
  have hy : max (-4) (min (-1 / 2) z.im) = z.im := by rw [min_eq_right h2, max_eq_right h1]
  apply Complex.ext <;> simp only [retract, hy]
  rw [min_eq_right (le_min h3 (by linarith) |>.trans' le_rfl),
    max_eq_right]
  rcases le_total 2 (2 * (4 + z.im)) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- Two continuous logarithms of one function on a connected set change by the same amount. -/
theorem sub_eq_sub {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {f g : A → ℂ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x, Complex.exp (f x) = Complex.exp (g x))
    (a b : A) : f b - f a = g b - g a := by
  have he := Complex.isCoveringMap_exp.const_of_comp (g := fun x => f x - g x) (hf.sub hg)
    (fun x y => Subtype.ext (by
      show Complex.exp (f x - g x) = Complex.exp (f y - g y)
      simp [Complex.exp_sub, h, Complex.exp_ne_zero])) b a
  linear_combination he

/-- The marking with the seams around both holes in the inner piece. -/
def encircling : Marking eSurface :=
  markingOf isCut_fusion isPiece_inner isPiece_outer isPantsSeams_encirclingSeams
    isPantsSeams_outerSeams

theorem mem_seams {A : Set ℂ} (h : A ∈ (fun s => innerChart '' s) '' encirclingSeams ∪
    (fun s => outerChart '' s) '' outerSeams) : lift '' A ∈ encircling.seams :=
  mem_image_of_mem _ h

/-- Each marked point lies on a seam. -/
theorem exists_seam_vertex (j : Fin 4) : ∃ A ∈ encircling.seams, lift (vertex j) ∈ A := by
  have hout : ∀ s : Set ℂ, outerChart '' (outerChart.symm '' s) = s := fun s => by
    simp [image_image]
  have hO : ∀ {s : Set ℂ}, outerChart.symm '' s ∈ outerSeams → ∀ {z}, z ∈ s →
      ∃ A ∈ encircling.seams, lift z ∈ A := fun {s} hs {z} hz =>
    ⟨_, mem_seams (Or.inr (mem_image_of_mem _ hs)), mem_image_of_mem _ ((hout s).symm ▸ hz)⟩
  have hI : ∀ {z}, z ∈ innerChart '' segment ℝ leftPoint rightPoint →
      ∃ A ∈ encircling.seams, lift z ∈ A := fun {z} hz =>
    ⟨_, mem_seams (Or.inl (mem_image_of_mem _ (mem_insert _ _))), mem_image_of_mem _ hz⟩
  fin_cases j
  · exact hO (s := segment ℝ fusionPoint (-4 * Complex.I)) (by simp [outerSeams])
      (by simpa [vertex] using right_mem_segment ℝ fusionPoint (-4 * Complex.I))
  · exact hI ⟨leftPoint, left_mem_segment ℝ _ _, by simp [vertex, innerChart, leftPoint]; ring⟩
  · exact hI ⟨rightPoint, right_mem_segment ℝ _ _, by simp [vertex, innerChart, rightPoint]; ring⟩
  · exact hO (s := segment ℝ (2 - Complex.I / 2) (-4 * Complex.I)) (by simp [outerSeams])
      (by simpa [vertex] using left_mem_segment ℝ (2 - Complex.I / 2) (-4 * Complex.I))

theorem lift_vertex_mem_boundary (j : Fin 4) : lift (vertex j) ∈ (𝓡∂ 2).boundary Sphere4 := by
  refine eSurface.markedPoints_subset ?_
  show (lift (vertex j) : ℂ) ∈ vertices 4 fourHoles
  rw [val_lift (vertex_mem_carrier j), vertices_eq]
  exact mem_range_self j

theorem lift_vertex_injective : Function.Injective fun j => lift (vertex j) := fun i j e => by
  have h := injOn_lift (vertex_mem_carrier i) (vertex_mem_carrier j) e
  fin_cases i <;> fin_cases j <;> simp [vertex, Complex.ext_iff] at h ⊢ <;> norm_num at h

/-- A chart whose standard seams give all seams is injective on them: the four marked points are
the images of the four vertices. -/
theorem injOn_fusionSeams {φ : ℂ → Sphere4} (hinj : InjOn φ (openHoledDisc 4 fourHoles))
    (hint : ∀ z ∈ openHoledDisc 4 fourHoles, φ z ∉ (𝓡∂ 2).boundary Sphere4)
    (hall : encircling.seams = (fun s => φ '' s) '' fusionSeams) :
    InjOn φ (⋃₀ fusionSeams) := by
  have hsub : ⋃₀ fusionSeams ⊆ openHoledDisc 4 fourHoles ∪ vertices 4 fourHoles :=
    sUnion_subset fun s hs' => FusionWitness.inner_eq ▸ fusionSeams_subset s hs'
  have hvert : ∀ j, ∃ i, φ (vertex i) = lift (vertex j) := by
    intro j
    obtain ⟨A, hA, hjA⟩ := exists_seam_vertex j
    rw [hall] at hA
    obtain ⟨s, hs', rfl⟩ := hA
    obtain ⟨z, hz, hzj⟩ := hjA
    rcases hsub (mem_sUnion_of_mem hz hs') with hzo | hzv
    · exact absurd (hzj ▸ lift_vertex_mem_boundary j) (hint z hzo)
    · obtain ⟨i, rfl⟩ := vertices_eq ▸ hzv
      exact ⟨i, hzj⟩
  choose σ hσ using hvert
  have hσi : Function.Injective σ := fun i j e =>
    lift_vertex_injective ((hσ i).symm.trans ((congrArg (fun l => φ (vertex l)) e).trans (hσ j)))
  have hσs := Finite.surjective_of_injective hσi
  have hb : ∀ i, φ (vertex i) ∈ (𝓡∂ 2).boundary Sphere4 := fun i => by
    obtain ⟨j, rfl⟩ := hσs i
    exact hσ j ▸ lift_vertex_mem_boundary j
  intro z hz w hw e
  rcases hsub hz with hz | hz <;> rcases hsub hw with hw | hw
  · exact hinj hz hw e
  · obtain ⟨i, rfl⟩ := vertices_eq ▸ hw
    exact absurd (e.symm ▸ hb i) (hint z hz)
  · obtain ⟨i, rfl⟩ := vertices_eq ▸ hz
    exact absurd (e ▸ hb i) (hint w hw)
  · obtain ⟨i, rfl⟩ := vertices_eq ▸ hz
    obtain ⟨i', rfl⟩ := vertices_eq ▸ hw
    obtain ⟨j, rfl⟩ := hσs i
    obtain ⟨j', rfl⟩ := hσs i'
    rw [hσ, hσ] at e
    rw [lift_vertex_injective e]

/-- On the seams around both holes `z + 2` has no continuous logarithm: their loop winds. -/
theorem false_of_log {R : Set Sphere4} {L : R → ℂ} (hLc : Continuous L)
    (hL : ∀ q : R, Complex.exp (L q) = ((q : Sphere4) : ℂ) + 2)
    (hpR : ∀ A ∈ encirclingSeams, ∀ w ∈ A, lift (innerChart w) ∈ R) : False := by
  have hin : ∀ A ∈ encirclingSeams, ∀ w ∈ A, innerChart w ∈ sphere4.carrier := fun A hA w hw => by
    rcases mapsTo_carrier isPiece_inner
      ((PantsModel.seams_subset isPantsSeams_encirclingSeams hA).1 hw) with (e | e) | e
    · exact subset_carrier isCut_fusion e
    · exact sphere4.inner_subset_carrier (fusionCurve_subset_inner e)
    · exact e.1
  have change : ∀ {A : Set ℂ} (hA : A ∈ encirclingSeams), IsPreconnected A → ∀ {B : ℂ → ℂ},
      ContinuousOn B A → (∀ w ∈ A, Complex.exp (B w) = w + 1) → ∀ {a b : ℂ} (ha : a ∈ A)
      (hb : b ∈ A), L ⟨lift (innerChart b), hpR A hA b hb⟩ -
        L ⟨lift (innerChart a), hpR A hA a ha⟩ = B b - B a := by
    intro A hA hconn B hB hBe a b ha hb
    have : PreconnectedSpace A := Subtype.preconnectedSpace hconn
    have hci : Continuous fun w : A => innerChart (w : ℂ) :=
      innerChart.continuous.comp continuous_subtype_val
    have hcar : ∀ w : A, innerChart (w : ℂ) ∈ sphere4.carrier := fun w => hin A hA w w.2
    have hcl : Continuous fun w : A => lift (innerChart (w : ℂ)) :=
      continuousOn_lift.comp_continuous hci hcar
    have hcp : Continuous fun w : A => (⟨lift (innerChart w), hpR A hA w w.2⟩ : R) :=
      hcl.subtype_mk _
    have h := sub_eq_sub (A := A) (f := fun w => L ⟨lift (innerChart w), hpR A hA w w.2⟩)
      (g := fun w => B w) (hLc.comp hcp) (hB.comp_continuous continuous_subtype_val fun w => w.2)
      (fun w => ?_) ⟨a, ha⟩ ⟨b, hb⟩
    · exact h
    · rw [hL, hBe w w.2, val_lift (hin A hA w w.2)]
      simp [innerChart]
      ring
  have hslit : ∀ {p q : ℂ}, p.im ≤ -1 / 2 → q.im ≤ -1 / 2 → ∀ w ∈ segment ℝ p q,
      w + 1 ∈ Complex.slitPlane := fun {p q} h h' w hw => Or.inr (by
    have : w.im ≤ -1 / 2 := (convex_halfSpace_im_le (-1 / 2 : ℝ)).segment_subset h h' hw
    simp only [Complex.add_im, Complex.one_im, add_zero]
    linarith)
  have hlog : ∀ {p q : ℂ}, p.im ≤ -1 / 2 → q.im ≤ -1 / 2 →
      ContinuousOn (fun w => Complex.log (w + 1)) (segment ℝ p q) ∧
        ∀ w ∈ segment ℝ p q, Complex.exp (Complex.log (w + 1)) = w + 1 := fun h h' =>
    ⟨(continuousOn_id.add continuousOn_const).clog (hslit h h'),
      fun w hw => Complex.exp_log (Complex.slitPlane_ne_zero (hslit h h' w hw))⟩
  have hl : leftPoint.im ≤ -1 / 2 := by simp [leftPoint]; norm_num
  have hr : rightPoint.im ≤ -1 / 2 := by simp [rightPoint]; norm_num
  have ho : outerPoint.im ≤ -1 / 2 := by simp [outerPoint]; norm_num
  have hc0 : (-1 - Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have mLR : segment ℝ leftPoint rightPoint ∈ encirclingSeams := mem_insert _ _
  have mLO : segment ℝ leftPoint outerPoint ∈ encirclingSeams :=
    mem_insert_of_mem _ (mem_insert _ _)
  have mRO : encirclingArc ∈ encirclingSeams := by simp [encirclingSeams]
  have e₁ := change mLR (convex_segment _ _).isPreconnected (hlog hl hr).1 (hlog hl hr).2
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have e₂ := change mLO (convex_segment _ _).isPreconnected (hlog hl ho).1 (hlog hl ho).2
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have e₃ := change mRO (isPreconnected_Icc.image _ continuous_encirclingPath.continuousOn)
    (B := fun w => Complex.log ((-1 - Complex.I) * (w + 1)) - Complex.log (-1 - Complex.I))
    (((continuousOn_const.mul (continuousOn_id.add continuousOn_const)).clog
      fun w hw => mul_mem_slitPlane hw).sub continuousOn_const)
    (fun w hw => by
      rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (mul_mem_slitPlane hw)),
        Complex.exp_log hc0, mul_div_cancel_left₀ _ hc0])
    rightPoint_mem_encirclingArc outerPoint_mem_encirclingArc
  have hsum : (Complex.log (rightPoint + 1) - Complex.log (outerPoint + 1) +
      Complex.log ((-1 - Complex.I) * (outerPoint + 1)) -
        Complex.log ((-1 - Complex.I) * (rightPoint + 1))).im = 0 := by
    rw [← Complex.zero_im]
    congr 1
    linear_combination e₂ - e₁ - e₃
  have a1 : -(Real.pi / 2) ≤ (rightPoint + 1).arg :=
    Complex.neg_pi_div_two_le_arg_iff.2 (Or.inl (by simp [rightPoint]))
  have a2 : (outerPoint + 1).arg < 0 := Complex.arg_neg_iff.2 (by simp [outerPoint])
  have a3 : ((-1 - Complex.I) * (rightPoint + 1)).arg < -(Real.pi / 2) :=
    not_le.1 fun h => by
      have := Complex.neg_pi_div_two_le_arg_iff.1 h
      simp [rightPoint] at this
      norm_num at this
  have a4 : Real.pi / 2 < ((-1 - Complex.I) * (outerPoint + 1)).arg :=
    not_le.1 fun h => by
      have := Complex.arg_le_pi_div_two_iff.1 h
      simp [outerPoint] at this
      norm_num at this
  simp [Complex.log_im] at hsum
  linarith [Real.pi_pos]


/-- With the seams around both holes in the inner piece no fusion starts, whatever its end. -/
theorem exists_not_isFusionMove :
    ∃ M : Marking eSurface, M.curves = fusionMarking.curves ∧
      M.points = fusionMarking.points ∧ ∀ M' : Marking eSurface, ¬ M.IsFusionMove M' := by
  set M := encircling
  refine ⟨M, rfl, rfl, ?_⟩
  rintro M' ⟨c, hc, φ, hφ, -, hp, hs, -, -, -⟩
  obtain rfl : c = lift '' fusionCurve := hc
  obtain ⟨hcont, hinj, hcut, -, hcirc, hv⟩ := hφ
  rw [show M.curves = {lift '' fusionCurve} from rfl, Set.sdiff_self] at hcut hcirc
  have hU := eq_of_isCutComponent hcut
  have hint : ∀ z ∈ openHoledDisc 4 fourHoles, φ z ∉ (𝓡∂ 2).boundary Sphere4 := fun z hz =>
    hU.subset (mem_image_of_mem φ hz)
  -- all seams are images of the standard ones
  have hall : M.seams = (fun s => φ '' s) '' fusionSeams := by
    rw [← hs]
    refine subset_antisymm (fun A hA => ⟨hA, ?_⟩) fun A hA => hA.1
    obtain ⟨q, hq, hq'⟩ := M.seam_meets A hA
    exact ⟨q, hq, hU.symm.subset fun hb => hq' (Or.inl hb)⟩
  set K := ⋃₀ fusionSeams
  have hKinj : InjOn φ K := injOn_fusionSeams hinj hint hall
  have hKdisc : K ⊆ holedDisc 4 fourHoles := fun z hz => retract_eq hz ▸ retract_mem z
  -- a logarithm of `z + 2` on the seams
  have hKc : IsCompact K := by
    refine Finite.isCompact_sUnion (by simp [fusionSeams]) fun s hs' => ?_
    have hseg : ∀ p q : ℂ, IsCompact (segment ℝ p q) := fun p q =>
      segment_eq_image_lineMap ℝ p q ▸ isCompact_Icc.image AffineMap.lineMap_continuous
    simp only [fusionSeams, mem_insert_iff, mem_singleton_iff] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hseg _ _ | exact (hseg _ _).union (hseg _ _)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have he : Topology.IsClosedEmbedding (fun z : K => φ z) :=
    ((hcont.mono hKdisc).comp_continuous continuous_subtype_val fun z => z.2).isClosedEmbedding
      fun z w e => Subtype.ext (hKinj z.2 w.2 e)
  have hW0 : ∀ z, (φ (retract z) : ℂ) + 2 ≠ 0 := fun z h => by
    have hm := FusionWitness.carrier_eq.subset (φ (retract z)).2
    exact hm.2 (mem_iUnion₂.2 ⟨-2, by simp [fourHoles],
      mem_ball_iff_norm.2 (by rw [sub_neg_eq_add, h]; simp)⟩)
  have hWc : Continuous fun z => (φ (retract z) : ℂ) + 2 :=
    (continuous_subtype_val.comp (hcont.comp_continuous continuous_retract retract_mem)).add
      continuous_const
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun z => ⟨(φ (retract z) : ℂ) + 2, hW0 z⟩, hWc.subtype_mk _⟩ : C(ℂ, {z : ℂ // z ≠ 0})) 0
    (Complex.log ((φ (retract 0) : ℂ) + 2)) (Subtype.ext (Complex.exp_log (hW0 0)))
  have h := false_of_log (R := range fun z : K => φ z)
    (L := fun q => G (he.isEmbedding.toHomeomorph.symm q : K)) (by fun_prop) (fun q => ?_)
    fun A hA w hw => ?_
  · exact h
  · obtain ⟨z, rfl⟩ := he.isEmbedding.toHomeomorph.surjective q
    have h := congrArg Subtype.val (congrFun hG (z : ℂ))
    simp only [Function.comp_apply, ContinuousMap.coe_mk] at h
    simp only [Homeomorph.symm_apply_apply]
    rw [h, retract_eq z.2]
    rfl
  · obtain ⟨s, hs', e⟩ : lift '' (innerChart '' A) ∈ (fun s => φ '' s) '' fusionSeams :=
      hall.subset (mem_seams (Or.inl (mem_image_of_mem _ hA)))
    obtain ⟨z, hz, hzw⟩ := e.symm.subset (mem_image_of_mem _ (mem_image_of_mem _ hw))
    exact ⟨⟨z, mem_sUnion_of_mem hz hs'⟩, hzw⟩

end Surface.FusionNotWitness
