/-
Tests for families of almost complex structures over rectangles.
-/
import Canon.Lemmas.Published5.SlidingBump
import Canon.Lemmas.Published5.TorusRectangles
import Canon.Published5.RectangleFamily
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for families over rectangles

* Four circles on the torus.  For any six smooth paths of sheared structures there is a family with
  these paths: four of them at the vertices, the two others on the necks of tall and of flat
  rectangles.
* A family determines the families over triangles, as its limits for tall and for flat rectangles.
* A family that is constant on each rectangle is constant, and all its data are the same structure.
* Non-examples: a bump that slides into a vertex, a bump halfway between the two triangles of a tall
  rectangle, a member whose square is not `-1`, a family that jumps at one height or has a kink
  there, a marked point on a curve, a region without marked points.
-/

namespace Published5.RectangleFamilySanity

open FloerAnalysis FloerAnalysis.ShearFamily HeegaardFloer HeegaardFloer.TorusShear
open GluedParameter SlidingBump TorusRectangles
open Complex Filter
open scoped Manifold ContDiff Topology Real

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a : Fin 4 → Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J : ℝ → ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- Value.  For `b = 0` the coordinate is that of the strip of Whitney disks. -/
theorem endCoordinate_zero (z : ℂ) : endCoordinate 0 z = stripCoordinate z := by
  rw [endCoordinate, ofReal_zero, add_zero, stripCoordinate]

/-- Value.  At the upper end the coordinate for `b = 0`, reversed, is that of the strip as well. -/
theorem one_sub_endCoordinate_zero {z : ℂ} (hz : z ∈ puncturedTriangle) :
    1 - endCoordinate 0 (-z) = stripCoordinate z := by
  have hw := halfPlanePoint_mem hz
  rw [endCoordinate_zero]
  change 1 - angle (halfPlanePoint (-z)) = angle (halfPlanePoint z)
  rw [halfPlanePoint_neg, angle_neg_inv hw.1 fun h => hw.2 (Or.inl h), sub_sub_cancel]

/-- The height of a flat rectangle after the quarter turn. -/
theorem exp_dualHeight {h : ℝ} (hh : 0 < h) :
    Real.exp (π * -dualHeight h) = Real.tanh (π * h / 2) := by
  rw [dualHeight, neg_div, neg_neg, mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log (tanh_pos hh)]

/-- Property.  For tall rectangles the family is that over the two triangles. -/
theorem eventually_eq_tall (H : IsRectangleFamily a B V g P K J) {z : ℂ}
    (hz : z ∈ puncturedTriangle) :
    ∀ᶠ h in atTop, J h z = K 0 1 2 z ∧ J h (moveDown (-h) z) = K 0 2 3 z := by
  obtain ⟨T, hT⟩ := H.eq_tall
  filter_upwards [hT, eventually_tall hz T] with h h1 ⟨⟨h2, h3⟩, h4, h5, h6⟩
  refine ⟨(h1 z (mem_disks_iff.1 h2)).1 h3, ?_⟩
  rw [(h1 _ (mem_disks_iff.1 h4)).2 h5, h6]

/-- Property.  For flat rectangles the family is that over the two other triangles. -/
theorem eventually_eq_flat (H : IsRectangleFamily a B V g P K J) {z : ℂ}
    (hz : z ∈ puncturedTriangle) :
    ∀ᶠ h in 𝓝[>] 0, J h z = K 0 1 3 z ∧ J h (-I * moveDown (dualHeight h) z) = K 1 2 3 z := by
  obtain ⟨T, hT⟩ := H.eq_flat
  filter_upwards [hT, eventually_flat hz T, self_mem_nhdsWithin] with h h1 h2 h0
  obtain ⟨⟨h3, h4⟩, h5, h6, h7⟩ := h2 _ (exp_dualHeight h0)
  rw [neg_neg] at h5 h6 h7
  have e : I * (-I * moveDown (dualHeight h) z) = moveDown (dualHeight h) z := by
    linear_combination (-moveDown (dualHeight h) z) * I_mul_I
  refine ⟨(h1 z (mem_disks_iff.1 h3)).2 h4, ?_⟩
  rw [(h1 _ (mem_disks_iff.1 h5)).1 (by rwa [e]), e, h7]

/-- The coordinate takes its values in the unit interval. -/
theorem endCoordinate_mem (b : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    endCoordinate b z ∈ Set.Icc (0 : ℝ) 1 := by
  refine angle_mem (w := halfPlanePoint z + b) ?_
  change 0 ≤ (halfPlanePoint z + b).im
  rw [add_im, ofReal_im, add_zero, im_halfPlanePoint]
  refine div_nonneg (sub_nonneg.2 ?_) (normSq_nonneg _)
  rw [normSq_eq_norm_sq]
  exact pow_le_one₀ (norm_nonneg _) hz

/-- A nearly symmetric structure is a smooth family that is constant. -/
theorem contMDiffOn_of_isNearlySymmetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {b c : Fin d → Set S}
    (hF : IsNearlySymmetric b c B V g F)
    (s : Set (E × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) :
    ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun p : E × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨p.2.1, F p.2.1 p.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) s :=
  hF.2.1.2.comp ((contMDiffOn_const (c := (0 : ℝ))).prodMk contMDiffOn_snd)
    fun _ _ => ⟨⟨le_rfl, zero_le_one⟩, Set.mem_univ _⟩

/-- Value.  The families that are constant on each rectangle are the constant ones, with the same
structure as the paths and over the triangles. -/
theorem isRectangleFamily_iff_of_height {F : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} :
    IsRectangleFamily a B V g P K (fun h _ => F h) ↔
      MeetsEveryRegion (Fin.append (a 0) (a 1)) (Fin.append (a 2) (a 3)) B ∧
      (∀ i j, IsNearlySymmetric (a i) (a j) B V g (F 1)) ∧ (∀ h > 0, F h = F 1) ∧
      (∀ i j, i < j → ∀ s ∈ Set.Icc (0 : ℝ) 1, P i j s = F 1) ∧
      ∀ i j l, i < j → j < l → ∀ z ∈ puncturedTriangle, K i j l z = F 1 := by
  constructor
  · intro H
    have h0 : (0 : ℂ) ∈ puncturedTriangle :=
      ⟨mem_closedBall_zero_iff.2 (by simp), by simp [eq_comm]⟩
    obtain ⟨A, hA⟩ : ∃ A, ∀ᶠ h in atTop, F h = A :=
      ⟨_, (eventually_eq_tall H h0).mono fun _ h => h.1⟩
    have hK : ∀ z ∈ puncturedTriangle, K 0 1 2 z = A ∧ K 0 2 3 z = A := fun z hz => by
      obtain ⟨h, h1, h2⟩ := (hA.and (eventually_eq_tall H hz)).exists
      exact ⟨h2.1.symm.trans h1, h2.2.symm.trans h1⟩
    have hP : ∀ i j l, i < j → j < l → (∀ z ∈ puncturedTriangle, K i j l z = A) →
        ∀ s ∈ Set.Icc (0 : ℝ) 1, P i j s = A ∧ P j l s = A ∧ P i l s = A :=
        fun i j l hi hj h s hs => by
      obtain ⟨T, -, -, h1, h2, h3⟩ := H.isTriangleFamily i j l hi hj
      obtain ⟨⟨z1, e1, f1, g1⟩, ⟨z2, e2, f2, g2⟩, z3, e3, f3, g3⟩ := exists_stripCoordinate T hs
      exact ⟨by rw [← g1, ← h1 z1 e1 f1, h z1 e1], by rw [← g2, ← h2 z2 e2 f2, h z2 e2],
        by rw [← g3, ← h3 z3 e3 f3, h z3 e3]⟩
    have hF : ∀ h > 0, F h = A := fun h hh => by
      obtain ⟨b, -, hb⟩ := H.eq_path
      obtain ⟨T, hT⟩ := hb h hh
      obtain ⟨z, hz, h1⟩ := exists_mem_incomingEnd hh T
      rw [(hT.self_of_nhds z (mem_disks_iff.1 hz)).1 h1]
      exact (hP 0 1 2 (by decide) (by decide) (fun z h => (hK z h).1) _
        (endCoordinate_mem _ (mem_closedBall_zero_iff.1 hz.2.1.1))).1
    have hK' : ∀ i j l, i < j → j < l → ∀ z ∈ puncturedTriangle, K i j l z = A := by
      have key : ∀ i j l : Fin 4, i < j → j < l → (i = 0 ∧ j = 1 ∧ l = 2) ∨
        (i = 0 ∧ j = 2 ∧ l = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 3) ∨ (i = 1 ∧ j = 2 ∧ l = 3) := by decide
      intro i j l hi hj z hz
      obtain ⟨h, h1, h2⟩ := ((eventually_eq_flat H hz).and self_mem_nhdsWithin).exists
      rw [hF h h2] at h1
      rcases key i j l hi hj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩
      exacts [(hK z hz).1, (hK z hz).2, h1.1.symm, h1.2.symm]
    have h1 := hF 1 one_pos
    obtain ⟨z, hz, -⟩ := exists_mem_incomingEnd one_pos 0
    refine ⟨H.meetsEveryRegion, H.isNearlySymmetric (1, z) (mem_disks_iff.1 hz),
      fun h hh => (hF h hh).trans h1.symm, fun i j hij s hs => ?_,
      fun i j l hi hj z hz => (hK' i j l hi hj z hz).trans h1.symm⟩
    · have key : ∀ i j : Fin 4, i < j → (∃ l, j < l) ∨ (∃ l, l < i) ∨ ∃ l, i < l ∧ l < j := by
        decide
      rw [h1]
      rcases key i j hij with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨l, hl, hl'⟩
      exacts [(hP i j l hij hl (hK' i j l hij hl) s hs).1,
        (hP l i j hl hij (hK' l i j hl hij) s hs).2.1,
        (hP i l j hl hl' (hK' i l j hl hl') s hs).2.2]
  · rintro ⟨hB, hF, h1, hP, hK⟩
    have hP' : ∀ {i j : Fin 4} (b : ℝ) {z : ℂ}, i < j → ‖z‖ ≤ 1 → F 1 = P i j (endCoordinate b z) :=
      fun b z h hz => (hP _ _ h _ (endCoordinate_mem b hz)).symm
    exact {
      meetsEveryRegion := hB
      contMDiffOn := (contMDiffOn_of_isNearlySymmetric (hF 0 0) _).congr fun p hp => by
        rw [h1 p.1.1 hp.1.1]
      isNearlySymmetric := fun p hp i j => (h1 p.1 hp.1).symm ▸ hF i j
      eq_path := ⟨0, fun _ => contDiffOn_const, fun h₀ hh => ⟨0, by
        filter_upwards [lt_mem_nhds hh] with h h0 z hz
        rw [h1 h h0]
        refine ⟨fun _ => hP' _ (by decide) hz.2.1,
          fun _ => hP' _ (by decide) (by simpa using hz.2.1),
          fun _ => hP' _ (by decide) (by simpa [vertexTurn] using norm_moveDown_le h hz.2.1),
          fun _ => (hP _ _ (by decide) _ ?_).symm⟩
        have := endCoordinate_mem ((0 : Fin 4 → ℝ → ℝ) 3 h) (z := -z) (by simpa using hz.2.1)
        exact ⟨sub_nonneg.2 this.2, by linarith [this.1]⟩⟩⟩
      isTriangleFamily := fun i j l hi hj => by
        have e : ∀ {i j : Fin 4} {z : ℂ}, i < j → ‖z‖ ≤ 1 → F 1 = P i j (stripCoordinate z) :=
          fun h hz => endCoordinate_zero _ ▸ hP' 0 h hz
        refine ⟨0, (contMDiffOn_of_isNearlySymmetric (hF 0 0) _).congr fun p hp => by
          rw [hK i j l hi hj p.1 hp.1], fun z hz => ?_, fun z hz _ => ?_, fun z hz _ => ?_,
          fun z hz _ => ?_⟩ <;> rw [hK i j l hi hj z hz]
        · exact ⟨hF i j, hF j l⟩
        · exact e hi (mem_closedBall_zero_iff.1 hz.1)
        · exact e hj (by simpa using hz.1)
        · exact e (hi.trans hj) (mem_closedBall_zero_iff.1 hz.1)
      eq_tall := ⟨0, by
        filter_upwards [eventually_gt_atTop 0] with h h0 z hz
        have hd := mem_disks_iff.2 hz
        rw [h1 h h0, hK 0 1 2 (by decide) (by decide) z hd.2.1,
          hK 0 2 3 (by decide) (by decide) _ (moveDown_mem hd)]
        exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
      eq_flat := ⟨0, by
        filter_upwards [self_mem_nhdsWithin] with h h0 z hz
        have hd := mem_disks_iff.2 hz
        rw [h1 h h0, hK 0 1 3 (by decide) (by decide) z hd.2.1]
        exact ⟨fun h' => (hK 1 2 3 (by decide) (by decide) _
          (moveDown_I_mul_mem (exp_dualHeight h0) hd h')).symm, fun _ => rfl⟩⟩ }

/-- The centre of the disk is a point of every rectangle. -/
theorem zero_mem {h : ℝ} (hh : 0 < h) : (h, (0 : ℂ)) ∈ puncturedRectangles := by
  refine mem_disks_iff.1 ⟨hh, ⟨by simp, by simp [eq_comm]⟩, fun e => ?_⟩
  have e1 := halfPlanePoint_fourthVertex h
  rw [← show (0 : ℂ) = _ from e, halfPlanePoint] at e1
  simpa using (congrArg im e1).trans (ofReal_im _)

/-- Non-example.  With a marked point on a curve there is no family. -/
theorem not_isRectangleFamily_of_mem {p : S} {i : Fin 4} {k : Fin d} (hp : p ∈ B) (hk : p ∈ a i k) :
    ¬ IsRectangleFamily a B V g P K J := fun H =>
  Set.disjoint_left.1 (H.isNearlySymmetric (1, 0) (zero_mem one_pos) i i).1.2.1 hp
    (Set.mem_iUnion.2 ⟨k, Or.inl hk⟩)

/-- Non-example.  Without marked points there is no family, unless the curves cover the surface. -/
theorem not_isRectangleFamily_empty {p : S} (hp : ∀ i k, p ∉ a i k) :
    ¬ IsRectangleFamily a ∅ V g P K J := fun H => by
  obtain ⟨z, hz, -⟩ := H.meetsEveryRegion p fun h => by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
    refine Fin.addCases (fun l hl => ?_) (fun l hl => ?_) k hk <;>
      simp only [Fin.append_left, Fin.append_right] at hl
    · exact hl.elim (hp 0 l) (hp 2 l)
    · exact hl.elim (hp 1 l) (hp 3 l)
  exact hz

end General

/-! ### Sheared structures on the torus -/

/-- Example.  On the torus with four circles there is a family for any six smooth paths of sheared
structures, with families over triangles that interpolate between them. -/
theorem isRectangleFamily_glued {F : Fin 4 → Fin 4 → ℝ → ℝ} (hF : ∀ i j, ContDiff ℝ ∞ (F i j)) :
    IsRectangleFamily circles markedPoints halfSet AngleTorus.flatMetric
      (fun i j s => shearField (F i j s))
      (fun i j l z => shearField (overTriangle (F i j) (F j l) (F i l) z))
      fun h z => shearField (overRectangle F h z) := by
  refine ⟨meetsEveryRegion_markedPoints, contMDiffOn_shearField
      (τ := fun p : ℝ × ℂ => overRectangle F p.1 p.2)
      ((contDiffOn_overRectangle hF).mono fun _ => mem_disks_iff.2),
    fun _ _ => isNearlySymmetric_shearField _, ⟨otherEnd, contDiffOn_otherEnd, fun h₀ hh => ?_⟩,
    fun i j l _ _ => ⟨2, contMDiffOn_shearField
      (contDiffOn_overTriangle (hF i j) (hF j l) (hF i l)), fun _ _ =>
        ⟨isNearlySymmetric_shearField _ _ _, isNearlySymmetric_shearField _ _ _⟩,
      fun z hz h => congrArg shearField ((overTriangle_eq hz).1 h),
      fun z hz h => congrArg shearField ((overTriangle_eq hz).2.1 h),
      fun z hz h => congrArg shearField ((overTriangle_eq hz).2.2 h)⟩, ⟨2, ?_⟩, ⟨2, ?_⟩⟩
  · obtain ⟨T, hT⟩ := exists_overRectangle_eq F hh
    refine ⟨T, hT.mono fun h hh z hz => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hh z (mem_disks_iff.2 hz)
    exact ⟨fun h => congrArg shearField (h1 h), fun h => congrArg shearField (h2 h),
      fun h => congrArg shearField (h3 h), fun h => congrArg shearField (h4 h)⟩
  · have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)
    filter_upwards [h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with h hh z hz
    obtain ⟨h2, h3⟩ := overRectangle_eq_tall F hh (mem_disks_iff.2 hz)
    exact ⟨fun h => congrArg shearField (h2 h), fun h => congrArg shearField (h3 h)⟩
  · have h1 : ContinuousAt (fun h : ℝ => Real.exp (-(π * h))) 0 := by fun_prop
    have h2 : (1 / 2 : ℝ) < Real.exp (-(π * 0)) := by norm_num
    filter_upwards [nhdsWithin_le_nhds (h1.eventually_const_le h2), self_mem_nhdsWithin]
      with h hh h0 z hz
    obtain ⟨h3, h4⟩ := overRectangle_eq_flat F hh (exp_dualHeight h0) (mem_disks_iff.2 hz)
    exact ⟨fun h => congrArg shearField (h3 h), fun h => congrArg shearField (h4 h)⟩

/-- Value.  Each sheared structure is a constant family, and its other data are constant as well.
With parameter zero it is the complex structure, and with the others it is not. -/
theorem isRectangleFamily_shearField_iff {t : ℝ}
    {P : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
    {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x} :
    IsRectangleFamily circles markedPoints halfSet AngleTorus.flatMetric P K
        (fun _ _ => shearField t) ↔
      (∀ i j, i < j → ∀ s ∈ Set.Icc (0 : ℝ) 1, P i j s = shearField t) ∧
      ∀ i j l, i < j → j < l → ∀ z ∈ puncturedTriangle, K i j l z = shearField t :=
  isRectangleFamily_iff_of_height.trans ⟨fun h => h.2.2.2,
    fun h => ⟨meetsEveryRegion_markedPoints, isNearlySymmetric_shearField t, fun _ _ => rfl, h⟩⟩

/-- Non-example.  The neighbourhoods of a vertex have the same size for all heights near a given
one: a bump that slides into a vertex makes no family. -/
theorem not_isRectangleFamily_slide :
    ¬ IsRectangleFamily circles markedPoints halfSet AngleTorus.flatMetric
      (fun _ _ _ => shearField 0) (fun _ _ _ _ => shearField 0)
      fun h z => shearField (slide (fun h => (h - 1) ^ 2) h z) := by
  intro H
  obtain ⟨b, -, hb⟩ := H.eq_path
  obtain ⟨T, hT⟩ := hb 1 one_pos
  obtain ⟨h, hh, z, hz, he, hs⟩ := ((hT.filter_mono nhdsWithin_le_nhds).and
    (eventually_exists_slide_eq_one T)).exists
  have h1 := (hh z (mem_disks_iff.1 hz)).1 he
  have h2 := shearField_crossing_injective (congrFun h1 crossing)
  rw [hs] at h2
  exact one_ne_zero h2

/-- Non-example.  A smooth family with a member whose square is not `-1` is none. -/
theorem not_isRectangleFamily_shearAt :
    ¬ IsRectangleFamily circles markedPoints halfSet AngleTorus.flatMetric
      (fun _ _ _ => shearField 0) (fun _ _ _ _ => shearField 0)
      fun h z x => (shearAt (slide (fun _ => 1 / 4) h z) x).comp (complexStructure _ x) := by
  intro H
  obtain ⟨z, hz, hb⟩ := exists_slide_eq_one
  set p : Fin 1 → AngleTorus := fun _ => AngleTorus.mk 1 1 with hp
  have hw : weight p = 1 := by simp [weight, hp, AngleTorus.mk]
  have key (v : Fin 1 → ℂ) : shearAt 1 crossing (I • dMk p v) =
      dMk p (I • v + torusNil p (I • v)) := by
    rw [← dMk_smul_I, ← one_smul ℝ (torusNil p (I • v))]
    exact shearAt_dMk 1 p _
  have h : shearAt (slide (fun _ => 1 / 4) 1 z) crossing (I •
      shearAt (slide (fun _ => 1 / 4) 1 z) crossing (I • dMk p fun _ => 1)) = -dMk p fun _ => 1 :=
    (H.isNearlySymmetric (1, z) (mem_disks_iff.1 (hz 1 one_pos)) 0 0).2.1.1 0 ⟨le_rfl, zero_le_one⟩
      crossing (dMk p fun _ => 1)
  rw [hb 1 (by norm_num), key, key, ← map_neg] at h
  have h' := congrFun (ModuliTransport.mfderiv_injective realMk p h) 0
  simp [torusNil, nilMap_apply, hw, Complex.ext_iff] at h'

/-- Non-example.  A family that jumps at one height is none. -/
theorem not_isRectangleFamily_jump :
    ¬ IsRectangleFamily circles markedPoints halfSet AngleTorus.flatMetric
      (fun _ _ _ => shearField 0) (fun _ _ _ _ => shearField 0)
      fun h z => shearField (if h = 1 ∧ z = 0 then 1 else 0) := by
  intro H
  have h1 := contDiffOn_of_shearField (τ := fun p : ℝ × ℂ => if p.1 = 1 ∧ p.2 = 0 then 1 else 0)
    H.contMDiffOn
  have h2 : ContinuousAt (fun h : ℝ => if h = 1 ∧ (0 : ℂ) = 0 then (1 : ℝ) else 0) 1 :=
    (h1.continuousOn.comp (f := fun h : ℝ => (h, (0 : ℂ))) (by fun_prop)
      fun h (hh : h ∈ Set.Ioi 0) => zero_mem hh).continuousAt (Ioi_mem_nhds one_pos)
  have h3 := (h2.tendsto.mono_left nhdsWithin_le_nhds).congr' (f₂ := fun _ => 0) (l₁ := 𝓝[≠] 1) (by
    filter_upwards [self_mem_nhdsWithin] with h hh using if_neg fun k => hh k.1)
  rw [if_pos ⟨rfl, rfl⟩] at h3
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h3)

/-- Non-example.  A family that is smooth on each rectangle and continuous is none when it has a
kink in the height. -/
theorem not_isRectangleFamily_kink :
    ¬ IsRectangleFamily circles markedPoints halfSet AngleTorus.flatMetric
      (fun _ _ _ => shearField 0) (fun _ _ _ _ => shearField 0)
      fun h z => shearField (|h - 1| * slide (fun _ => 1 / 4) h z) := by
  intro H
  obtain ⟨z, hz, hs⟩ := exists_slide_eq_one
  have h1 := contDiffOn_of_shearField
    (τ := fun p : ℝ × ℂ => |p.1 - 1| * slide (fun _ => 1 / 4) p.1 p.2) H.contMDiffOn
  have h2 : DifferentiableAt ℝ (fun h => |h - 1| * slide (fun _ => 1 / 4) h z) 1 :=
    ((h1.differentiableOn (by simp)).comp (f := fun h : ℝ => (h, z)) (by fun_prop)
      fun h (hh : h ∈ Set.Ioi 0) => mem_disks_iff.1 (hz h hh)).differentiableAt
        (Ioi_mem_nhds one_pos)
  have h3 : DifferentiableAt ℝ (fun h : ℝ => |h - 1|) 1 := h2.congr_of_eventuallyEq <| by
    filter_upwards [Metric.closedBall_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with h hh
    rw [hs h hh, mul_one]
  exact not_differentiableAt_abs_zero
    (by simpa using (differentiableAt_comp_sub (f := fun x : ℝ => |x|) 1).1 h3)

/-- Non-example.  In a long rectangle the whole part between the two triangles has the path of
their common vertex: with a bump halfway up there is no family, although over bounded parts of the
triangles the members are the structures of the triangles. -/
theorem not_isRectangleFamily_neck :
    ¬ IsRectangleFamily circles markedPoints halfSet AngleTorus.flatMetric
      (fun _ _ _ => shearField 0) (fun _ _ _ _ => shearField 0)
      fun h z => shearField (neck h z) := by
  intro H
  obtain ⟨T, hT⟩ := H.eq_tall
  obtain ⟨h, h1, h2, h3⟩ := (hT.and ((eventually_ge_atTop 3).and
    (eventually_ge_atTop (2 * T)))).exists
  obtain ⟨z, hz, he, hn⟩ := exists_neck_eq_one h2 h3
  have h4 := shearField_crossing_injective (congrFun ((h1 z (mem_disks_iff.1 hz)).1 he) crossing)
  rw [hn] at h4
  exact one_ne_zero h4

end Published5.RectangleFamilySanity
