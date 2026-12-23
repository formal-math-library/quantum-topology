/-
The figures of a handle and of a reversed handle in the space of both halves.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Cohandle
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.LoopStrands

/-!
# Handle figures in the coordinates of the loop

In a handle space read backwards and followed by the same handle space the figure of a handle
drawn in the second half and that of a reversed handle drawn in the first are parts of the lines
of the circles which stay and of the loop: the loop runs upwards between the coupons through the
foot `a` and downwards through the foot `b`, and the two coupons are those of the long column.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.map_handleFigure_right`.
* `BordismPresentation.ModularFunctor.IsHandleMap.map_cohandleFigure_left`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold
open CGP.UnitBall (flipHeight)

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The heights of the arc of the second half. -/
def upperArcHeight (t : ℝ) : ℝ :=
  t / 2 + 3 / 4

/-- The heights of the arc of the first half, read backwards. -/
def lowerArcHeight (t : ℝ) : ℝ :=
  t / 2 + 11 / 4

/-- The column of an arc is a column about the loop. -/
theorem arcPlace_eq_loopCoord :
    arcPlace (1 / 4) = loopCoord ∘ columnShape 0 (1 / 16) (1 / 16) (1 / 2) upperArcHeight :=
  funext fun p => by
    refine Prod.ext ?_ ?_
    · simp only [arcPlace, Function.comp_apply, loopCoord_apply, columnShape]
      apply Complex.ext <;> simp <;> norm_num
    · simp only [arcPlace, Function.comp_apply, loopCoord_apply, columnShape, upperArcHeight]
      ring

/-- The long column on the lower coupon. -/
theorem longPlace_squeeze_false {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    longPlace (squeeze false p) =
      (loopCoord ∘ columnShape 0 (1 / 16) (1 / 16) (1 / 2) upperArcHeight) p := by
  simp only [longPlace, Function.comp_apply, columnShape, squeeze, level, Bool.false_eq_true,
    if_false, upperArcHeight]
  rw [longHeight_of_low ⟨by linarith [hp.1], by linarith [hp.2]⟩]
  simp

/-- The long column on the upper coupon. -/
theorem longPlace_squeeze_true {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    longPlace (squeeze true p) =
      (loopCoord ∘ columnShape 0 (1 / 16) (1 / 16) (1 / 2) lowerArcHeight) p := by
  simp only [longPlace, Function.comp_apply, columnShape, squeeze, level, if_true, lowerArcHeight]
  rw [longHeight_of_high ⟨by linarith [hp.1], by linarith [hp.2]⟩]
  refine congrArg loopCoord (Prod.ext rfl (Prod.ext rfl ?_))
  ring

/-- The heights of an affine column over a half open interval. -/
theorem image_half_add_Ioc (r x y : ℝ) :
    (fun t : ℝ => t / 2 + r) '' Ioc x y = Ioc (x / 2 + r) (y / 2 + r) := by
  ext t
  exact ⟨fun ⟨s, hs, e⟩ => e ▸ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    fun ht => ⟨2 * (t - r), ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩⟩

/-- The heights of an affine column over a half open interval. -/
theorem image_half_add_Ico (r x y : ℝ) :
    (fun t : ℝ => t / 2 + r) '' Ico x y = Ico (x / 2 + r) (y / 2 + r) := by
  ext t
  exact ⟨fun ⟨s, hs, e⟩ => e ▸ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    fun ht => ⟨2 * (t - r), ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface} {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier}
  (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))

include hg hq

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] hg hq in
/-- Rods carried by coordinates which are read in other ones. -/
theorem image_rod_half {j : B.carrier → Z.carrier} (hj : ∀ w,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w)
    {Q : X.surface.carrier × ℝ → B.carrier} {i : S.index} {Γ' : ℂ × ℝ → Z.carrier} {φ : ℝ → ℝ}
    {I : Set ℝ} (hI : I ⊆ Ioo 0 1)
    (hQ : ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (discCoord X i Q) (0, t))
    (hΓ' : ∀ t ∈ I, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ' (0, φ t))
    (hφ : ∀ t ∈ I, ∃ k > (0 : ℝ), HasDerivAt φ k t)
    (he : ∀ z, ∀ t ∈ Ioo (0 : ℝ) 1, j (Q (X.disc i z, t)) = Γ' (z, φ t)) (V : C) :
    (fun z => (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Z.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
      rod (discCoord X i Q) I V = rod Γ' (φ '' I) V :=
  image_rod (fun _ _ => hj _) (fun t ht => hQ t (hI ht)) hΓ' hφ fun t ht => eventually_of_mem
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds (show ((0 : ℂ), t) ∈ _ from ⟨trivial, hI ht⟩))
    fun p hp => he p.1 p.2 hp.2

omit [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
/-- The lines on the loop are differentiable, also turned over. -/
theorem IsHandleMap.mdifferentiableAt_lines (c t : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂) ((0 : ℂ), t) ∧
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
        (fun p => loopLine X a b q j₁ j₂ (seamReflection p.1, c - p.2)) ((0 : ℂ), t) := by
  refine ⟨hq.mdifferentiableAt_loopLine hg (w := 0) (by norm_num) t,
    MDifferentiableAt.comp (I' := 𝓘(ℝ, ℂ × ℝ)) (g := loopLine X a b q j₁ j₂)
      (f := fun p : ℂ × ℝ => (seamReflection p.1, c - p.2)) ((0 : ℂ), t) ?_ ?_⟩
  · simpa [seamReflection] using hq.mdifferentiableAt_loopLine hg (w := 0) (by norm_num) (c - t)
  · exact (((Complex.conjCLE.toContinuousLinearMap.differentiable.comp
      differentiable_fst).neg).prodMk (differentiable_snd.const_sub c) _).mdifferentiableAt

omit hg in
/-- The column of an arc carried to the space of both halves is a column about the loop. -/
theorem IsHandleMap.map_arcImage {j : B.carrier → Z.carrier}
    (hj : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w) {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : Differentiable ℝ f) (hfcol : ∀ p ∈ column, f p ∈ column) {η : ℝ → ℝ}
    (he : ∀ p, (arcPlace (1 / 4) (f p)).2 ∈ Icc (0 : ℝ) 2 →
      j (arcMap X a b q (arcPlace (1 / 4) (f p))) =
        loopLine X a b q j₁ j₂ (loopCoord (columnShape 0 (1 / 16) (1 / 16) (1 / 2) η p)))
    (x y : C × Bool) (g : RibbonDiagramB.obj (.of x) ⟶ RibbonDiagramB.obj (.of y)) :
    BordismFigure.map j (Figure.image (𝓡∂ (2 + 1)) (arcChart X a b q (1 / 4) ∘ f)
        (columnFigure (RibbonDiagramB.coupon (.of x) (.of y) g))) =
      Figure.image (𝓡∂ (2 + 1))
        (loopLine X a b q j₁ j₂ ∘ loopCoord ∘ columnShape 0 (1 / 16) (1 / 16) (1 / 2) η)
        (columnFigure (RibbonDiagramB.coupon (.of x) (.of y) g)) := by
  set E := RibbonDiagramB.coupon (.of x) (.of y) g with hE
  have hsq : ∀ w ∈ (columnFigure E).2, ∀ r : unitSquare, w.1 r ∈ column := by
    intro w hw r
    rw [hE, columnFigure_coupon_arc, mem_singleton_iff] at hw
    subst hw
    exact ⟨⟨⟨by norm_num [RibbonDiagramB.square], by norm_num [RibbonDiagramB.square]⟩,
      show 0 ≤ 1 / 4 + (r : ℝ × ℝ).1 / 2 by linarith [r.2.1.1],
      show 1 / 4 + (r : ℝ × ℝ).1 / 2 ≤ 1 by linarith [r.2.1.2]⟩,
      show -1 ≤ 1 / 3 + (r : ℝ × ℝ).2 / 3 by linarith [r.2.2.1],
      show 1 / 3 + (r : ℝ × ℝ).2 / 3 ≤ 2 by linarith [r.2.2.2]⟩
  have hcd : ∀ p ∈ column, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (arcChart X a b q (1 / 4) ∘ f) p := fun p hp =>
    (((hq.regular_arc _ (arcPlace_mem hq.radius_pos (hfcol p hp))).mdifferentiableAt (n := ∞)
      (by simp)).comp (f p)
        ((contDiff_arcPlace _).differentiable (by simp) _).mdifferentiableAt).comp p
      (hf p).mdifferentiableAt
  rw [map_figureImage _ _ (columnFigure E) (fun z hz => hcd _ (columnSlab_subset_column hz.2))
    fun z _ => hj _]
  have hev : ∀ p ∈ column, j ∘ arcChart X a b q (1 / 4) ∘ f =ᶠ[𝓝 p]
      loopLine X a b q j₁ j₂ ∘ loopCoord ∘ columnShape 0 (1 / 16) (1 / 16) (1 / 2) η :=
    fun p hp => by
      filter_upwards [((continuous_snd.comp (contDiff_arcPlace (1 / 4)).continuous).comp
        hf.continuous).continuousAt.preimage_mem_nhds (Icc_mem_nhds
          (arcPlace_mem hq.radius_pos (hfcol p hp)).2.1
          (arcPlace_mem hq.radius_pos (hfcol p hp)).2.2)] with z hz
      exact he z hz
  refine Prod.ext (image_congr fun z hz => ?_) ?_
  · have e := hev z.1 (columnSlab_subset_column hz.2)
    refine figurePoint_ext e.self_of_nhds ?_ ?_ _ <;> rw [e.mfderiv_eq] <;> rfl
  · refine Set.ext fun w => exists_congr fun w₀ => and_congr_right fun hw₀ => ?_
    rw [show (j ∘ arcChart X a b q (1 / 4) ∘ f) ∘ w₀.1 =
        (loopLine X a b q j₁ j₂ ∘ loopCoord ∘ columnShape 0 (1 / 16) (1 / 16) (1 / 2) η) ∘ w₀.1 from
      funext fun s => (hev _ (hsq _ hw₀ s)).self_of_nhds]

/-- **The figure of a handle in the second half.** -/
theorem IsHandleMap.map_handleFigure_right (lS : S.index → C)
    (f : RibbonDiagramB.obj (.of (lS a, true)) ⟶ RibbonDiagramB.obj (.of (lS b, false))) :
    BordismFigure.map j₂ (handleFigure X a b q (range G.keep) lS (1 / 4)
        (RibbonDiagramB.coupon (.of (lS a, true)) (.of (lS b, false)) f)) =
      ((⋃ j, rod (keepLine X G q j₁ j₂ j) (Ioo 0 1) (lS (G.keep j))) ∪
          (rod (loopLine X a b q j₁ j₂) (Ioc 0 (11 / 12)) (lS a) ∪
            pushPoint (loopLine X a b q j₁ j₂ ∘ strandPlace) ''
              axisPoints (lS b, false) (Ico (13 / 12) 2)),
        (Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ longPlace)
          ((∅, {(squeeze false ∘ unitSquare.domRestrict RibbonDiagramB.square,
            Arrow.mk ((RibbonDiagramB.rowIso (.of (lS a, true))).hom ≫ f ≫
              (RibbonDiagramB.rowIso (.of (lS b, false))).inv))}) : Figure C)).2) := by
  have hj : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ w := fun w =>
    (hg.contMDiff_right w).mdifferentiableAt (by simp)
  have h14 : Ioc (0 : ℝ) (1 / 4) ⊆ Ioo 0 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hd : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (discCoord X i q) (0, t) := fun i t ht =>
    (hq.regular_disc i (p := ((0 : ℂ), t))
      ⟨mem_ball_self (by norm_num), ht⟩).mdifferentiableAt (n := ∞) (by simp)
  have hcol : BordismFigure.map j₂ (Figure.image (𝓡∂ (2 + 1)) (arcChart X a b q (1 / 4))
      (columnFigure (RibbonDiagramB.coupon (.of (lS a, true)) (.of (lS b, false)) f))) =
      Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ loopCoord ∘
        columnShape 0 (1 / 16) (1 / 16) (1 / 2) upperArcHeight)
        (columnFigure (RibbonDiagramB.coupon (.of (lS a, true)) (.of (lS b, false)) f)) :=
    hq.map_arcImage hj (f := id) differentiable_id (fun _ hp => hp) (η := upperArcHeight)
      (fun p hp => by
        simp only [arcPlace_eq_loopCoord, Function.comp_apply, id] at hp ⊢
        exact (loopLine_of_mem_second _ hp).symm) (lS a, true) (lS b, false) f
  have hηd : Differentiable ℝ upperArcHeight :=
    (differentiable_id.div_const 2).add_const _
  have hηk : ∀ t, ∃ d > (0 : ℝ), HasDerivAt upperArcHeight d t := fun t =>
    ⟨1 / 2, by norm_num, ((hasDerivAt_id' t).div_const 2).add_const _⟩
  rw [handleFigure, show ({X.mark a (lS a), X.mark b (lS b)} : Set _) =
    (fun i => X.mark i (lS i)) '' {a, b} by rw [image_pair]]
  refine Prod.ext ?_ ?_
  · show _ '' (_ ∪ _ ∪ _) = _
    rw [image_union, image_union, show (_ '' (Figure.image (𝓡∂ (2 + 1)) (arcChart X a b q (1 / 4))
      (columnFigure (RibbonDiagramB.coupon (.of (lS a, true)) (.of (lS b, false)) f))).1) = _ from
      congrArg Prod.fst hcol, verticalPart_marks X q _ lS _ fun i _ t ht => hd i t ht,
      verticalPart_marks X q _ lS _ fun i _ t ht => hd i t (h14 ht), biUnion_range,
      biUnion_insert, biUnion_singleton, image_iUnion, image_union, union_assoc]
    refine congrArg₂ (· ∪ ·) (iUnion_congr fun j => ?_) ?_
    · rw [image_rod_half hj (Γ' := keepLine X G q j₁ j₂ j) (φ := id) Subset.rfl (hd _)
        (fun t ht => (hq.regular_keepLine hg j ⟨mem_ball_self (by norm_num),
          show t ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith [ht.1], ht.2⟩⟩).mdifferentiableAt
            (n := ∞) (by simp))
        (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩)
        (fun z t ht => (hq.keepLine_of_nonneg hg j z ht.1.le).symm), image_id]
    rw [image_rod_half hj (i := a) (Γ' := loopLine X a b q j₁ j₂) (φ := id) h14 (hd a)
        (fun t _ => (hq.mdifferentiableAt_lines hg 0 t).1)
        (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩) (fun z t ht => ?_),
      image_rod_half hj (i := b) (φ := id) h14 (hd b)
        (Γ' := fun p => loopLine X a b q j₁ j₂ (seamReflection p.1, 2 - p.2))
        (fun t _ => (hq.mdifferentiableAt_lines hg 2 t).2)
        (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩) (fun z t ht => ?_),
      image_id, hq.rod_turned_eq_strand hg, hq.rod_loop_eq_strand hg,
      hq.rod_loop_eq_strand hg, columnFigure_coupon_arc]
    · show _ ∪ pushPoint _ '' (_ ∪ _) = _
      rw [image_union, hq.image_axisPoints_loop hg hηd (fun t _ => hηk t),
        hq.image_axisPoints_loop hg hηd (fun t _ => hηk t), union_union_union_comm]
      simp only [← image_union, ← axisPoints_union]
      have e₁ : Ioc (0 : ℝ) (1 / 4) ∪ upperArcHeight '' Ioc (-1) (1 / 3) = Ioc 0 (11 / 12) := by
        unfold upperArcHeight
        rw [image_half_add_Ioc]
        norm_num
      have e₂ : (fun t : ℝ => 2 - t) '' Ioc 0 (1 / 4) ∪ upperArcHeight '' Ico (2 / 3) 2 =
          Ico (13 / 12) 2 := by
        unfold upperArcHeight
        rw [image_half_add_Ico, image_const_sub_Ioc, union_comm]
        norm_num
      rw [e₁, e₂, image_union]
    · show _ = loopLine X a b q j₁ j₂ (seamReflection z, 2 - t)
      rw [loopLine_of_mem_second _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, arcMap,
        if_neg (by linarith [ht.2]),
        show seamReflection (seamReflection z) = z by simp [seamReflection],
        sub_sub_cancel]
    · show _ = loopLine X a b q j₁ j₂ (z, t)
      rw [loopLine_of_mem_second z ⟨ht.1.le, by show t ≤ 2; linarith [ht.2]⟩, arcMap,
        if_pos (show t ≤ 1 from ht.2.le)]
  · show _ '' (∅ ∪ ∅ ∪ _) = _
    rw [empty_union, empty_union, show (_ '' (Figure.image (𝓡∂ (2 + 1))
      (arcChart X a b q (1 / 4)) (columnFigure (RibbonDiagramB.coupon (.of (lS a, true))
        (.of (lS b, false)) f))).2) = _ from congrArg Prod.snd hcol, columnFigure_coupon_arc]
    refine Set.ext fun w => ?_
    simp only [Figure.image, mem_singleton_iff, exists_eq_left, mem_ofPred_eq]
    refine and_congr_right fun _ => ?_
    rw [show (loopLine X a b q j₁ j₂ ∘ longPlace) ∘ squeeze false ∘
        unitSquare.domRestrict RibbonDiagramB.square =
      (loopLine X a b q j₁ j₂ ∘ loopCoord ∘
        columnShape 0 (1 / 16) (1 / 16) (1 / 2) upperArcHeight) ∘
        unitSquare.domRestrict RibbonDiagramB.square from funext fun r =>
      congrArg (loopLine X a b q j₁ j₂) (longPlace_squeeze_false (p := RibbonDiagramB.square r)
        ⟨by show 1 / 3 ≤ 1 / 3 + (r : ℝ × ℝ).2 / 3; linarith [r.2.2.1],
          by show 1 / 3 + (r : ℝ × ℝ).2 / 3 ≤ 2 / 3; linarith [r.2.2.2]⟩)]

/-- **The figure of a reversed handle in the first half.** -/
theorem IsHandleMap.map_cohandleFigure_left (lS : S.index → C)
    (g : RibbonDiagramB.obj (.of (lS b, false)) ⟶ RibbonDiagramB.obj (.of (lS a, true))) :
    BordismFigure.map (X := B.carrier) j₁ (cohandleFigure X a b q (range G.keep) lS (1 / 4)
        (RibbonDiagramB.coupon (.of (lS b, false)) (.of (lS a, true)) g)) =
      ((⋃ j, rod (keepLine X G q j₁ j₂ j) (Ioo (-1) 0) (lS (G.keep j))) ∪
          (rod (loopLine X a b q j₁ j₂) (Ico (37 / 12) 4) (lS a) ∪
            pushPoint (loopLine X a b q j₁ j₂ ∘ strandPlace) ''
              axisPoints (lS b, false) (Ioc 2 (35 / 12))),
        (Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ longPlace)
          ((∅, {(squeeze true ∘ unitSquare.domRestrict RibbonDiagramB.square,
            Arrow.mk ((RibbonDiagramB.rowIso (.of (lS b, false))).hom ≫ g ≫
              (RibbonDiagramB.rowIso (.of (lS a, true))).inv))}) : Figure C)).2) := by
  have hj : ∀ w : B.carrier, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ w := fun w =>
    (hg.contMDiff_left w).mdifferentiableAt (by simp)
  have h34 : Ico (3 / 4 : ℝ) 1 ⊆ Ioo 0 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  set q' : X.surface.carrier × ℝ → B.carrier := fun p => q (p.1, 1 - p.2)
  have hd : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (discCoord X i q') (0, t) := fun i t ht =>
    MDifferentiableAt.comp (I' := 𝓘(ℝ, ℂ × ℝ)) (g := discCoord X i q)
      (f := fun p : ℂ × ℝ => (p.1, 1 - p.2)) ((0 : ℂ), t)
      ((hq.regular_disc i (p := ((0 : ℂ), 1 - t)) ⟨mem_ball_self (by norm_num),
        by linarith [ht.2], by linarith [ht.1]⟩).mdifferentiableAt (n := ∞) (by simp))
      (differentiableAt_fst.prodMk (differentiableAt_snd.const_sub 1)).mdifferentiableAt
  have hfd : Differentiable ℝ flipHeight := differentiable_fst.prodMk
    (differentiable_snd.fst.prodMk (differentiable_snd.snd.const_sub 1))
  have hcol : BordismFigure.map (X := B.carrier) j₁ (Figure.image (𝓡∂ (2 + 1))
      (arcChart X a b q (1 / 4) ∘ flipHeight)
      (columnFigure (RibbonDiagramB.coupon (.of (lS b, false)) (.of (lS a, true)) g))) =
      Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ loopCoord ∘
        columnShape 0 (1 / 16) (1 / 16) (1 / 2) lowerArcHeight)
        (columnFigure (RibbonDiagramB.coupon (.of (lS b, false)) (.of (lS a, true)) g)) :=
    hq.map_arcImage hj (f := flipHeight) hfd
      (fun p hp => ⟨hp.1, by show -1 ≤ 1 - p.2.2; linarith [hp.2.2],
        by show 1 - p.2.2 ≤ 2; linarith [hp.2.1]⟩) (η := lowerArcHeight)
      (fun p hp => by
        have e : loopCoord (columnShape 0 (1 / 16) (1 / 16) (1 / 2) lowerArcHeight p) =
            ((arcPlace (1 / 4) (flipHeight p)).1, 4 - (arcPlace (1 / 4) (flipHeight p)).2) := by
          simp only [arcPlace_eq_loopCoord, Function.comp_apply, loopCoord_apply, columnShape,
            flipHeight, upperArcHeight, lowerArcHeight]
          refine Prod.ext rfl ?_
          ring
        rw [e, hq.loopLine_of_mem_first hg _ ⟨by linarith [hp.2], by linarith [hp.1]⟩]
        exact congrArg j₁ (congrArg (arcMap X a b q) (Prod.ext rfl (sub_sub_cancel 4 _).symm)))
      (lS b, false) (lS a, true) g
  have hηd : Differentiable ℝ lowerArcHeight :=
    (differentiable_id.div_const 2).add_const _
  have hηk : ∀ t, ∃ d > (0 : ℝ), HasDerivAt lowerArcHeight d t := fun t =>
    ⟨1 / 2, by norm_num, ((hasDerivAt_id' t).div_const 2).add_const _⟩
  rw [cohandleFigure, show ({X.mark a (lS a), X.mark b (lS b)} : Set _) =
    (fun i => X.mark i (lS i)) '' {a, b} by rw [image_pair]]
  refine Prod.ext ?_ ?_
  · show _ '' (_ ∪ _ ∪ _) = _
    rw [image_union, image_union, show (_ '' (Figure.image (𝓡∂ (2 + 1))
      (arcChart X a b q (1 / 4) ∘ flipHeight) (columnFigure (RibbonDiagramB.coupon
        (.of (lS b, false)) (.of (lS a, true)) g))).1) = _ from congrArg Prod.fst hcol]
    rw [show (fun (t : ℝ) (x : X.surface.carrier) => q (x, 1 - t)) = fun t x => q' (x, t) from rfl]
    erw [verticalPart_marks X q' _ lS _ fun i _ t ht => hd i t ht,
      verticalPart_marks X q' _ lS _ fun i _ t ht => hd i t (h34 ht)]
    rw [biUnion_range, biUnion_insert, biUnion_singleton, image_iUnion, image_union, union_assoc]
    refine congrArg₂ (· ∪ ·) (iUnion_congr fun j => ?_) ?_
    · refine (image_rod_half hj (Γ' := keepLine X G q j₁ j₂ j) (φ := fun t => t - 1) Subset.rfl
        (hd _)
        (fun t ht => (hq.regular_keepLine hg j ⟨mem_ball_self (by norm_num),
          show t - 1 ∈ Ioo (-1 : ℝ) 1 from
            ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩).mdifferentiableAt (n := ∞) (by simp))
        (fun t _ => ⟨1, one_pos, (hasDerivAt_id t).sub_const 1⟩)
        (fun z t ht => ?_) _).trans ?_
      · rw [keepLine_of_nonpos j z (by linarith [ht.2]), neg_sub]
      · rw [image_sub_const_Ioo]
        norm_num
    erw [image_rod_half hj (i := a) (Γ' := loopLine X a b q j₁ j₂) (φ := fun t => 3 + t) h34
        (hd a) (fun t _ => (hq.mdifferentiableAt_lines hg 0 _).1)
        (fun t _ => ⟨1, one_pos, (hasDerivAt_id t).const_add 3⟩) (fun z t ht => ?_),
      image_rod_half hj (i := b) (φ := id) h34 (hd b)
        (Γ' := fun p => loopLine X a b q j₁ j₂ (seamReflection p.1, 3 - p.2))
        (fun t _ => (hq.mdifferentiableAt_lines hg 3 t).2)
        (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩) (fun z t ht => ?_)]
    · rw [image_id, hq.rod_turned_eq_strand hg, hq.rod_loop_eq_strand hg,
        hq.rod_loop_eq_strand hg, columnFigure_coupon_arc]
      show _ ∪ pushPoint _ '' (_ ∪ _) = _
      rw [image_union, hq.image_axisPoints_loop hg hηd (fun t _ => hηk t),
        hq.image_axisPoints_loop hg hηd (fun t _ => hηk t),
        union_comm (pushPoint _ '' axisPoints (lS b, false) (lowerArcHeight '' _)),
        union_union_union_comm]
      simp only [← image_union, ← axisPoints_union]
      have e₁ : (fun t : ℝ => 3 + t) '' Ico (3 / 4) 1 ∪ lowerArcHeight '' Ico (2 / 3) 2 =
          Ico (37 / 12) 4 := by
        unfold lowerArcHeight
        rw [image_half_add_Ico, image_const_add_Ico, union_comm]
        norm_num
      have e₂ : (fun t : ℝ => 3 - t) '' Ico (3 / 4) 1 ∪ lowerArcHeight '' Ioc (-1) (1 / 3) =
          Ioc 2 (35 / 12) := by
        unfold lowerArcHeight
        rw [image_half_add_Ioc, image_const_sub_Ico]
        norm_num
      rw [e₁, e₂, image_union]
    · show j₁ (q (X.disc b z, 1 - t)) = loopLine X a b q j₁ j₂ (seamReflection z, 3 - t)
      rw [hq.loopLine_of_mem_first hg _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      refine congrArg j₁ ?_
      show (q (X.disc b z, 1 - t) : B.carrier) = arcMap X a b q (seamReflection z, 4 - (3 - t))
      rw [arcMap, if_neg (by linarith [ht.1]),
        show seamReflection (seamReflection z) = z by simp [seamReflection]]
      exact congrArg q (Prod.ext rfl (by ring))
    · show j₁ (q (X.disc a z, 1 - t)) = loopLine X a b q j₁ j₂ (z, 3 + t)
      rw [hq.loopLine_of_mem_first hg _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      refine congrArg j₁ ?_
      show (q (X.disc a z, 1 - t) : B.carrier) = arcMap X a b q (z, 4 - (3 + t))
      rw [arcMap, if_pos (by linarith [ht.1])]
      exact congrArg q (Prod.ext rfl (by ring))
  · show _ '' (∅ ∪ ∅ ∪ _) = _
    rw [empty_union, empty_union, show (_ '' (Figure.image (𝓡∂ (2 + 1))
      (arcChart X a b q (1 / 4) ∘ flipHeight) (columnFigure (RibbonDiagramB.coupon
        (.of (lS b, false)) (.of (lS a, true)) g))).2) = _ from congrArg Prod.snd hcol,
      columnFigure_coupon_arc]
    refine Set.ext fun w => ?_
    simp only [Figure.image, mem_singleton_iff, exists_eq_left, mem_ofPred_eq]
    refine and_congr_right fun _ => ?_
    rw [show (loopLine X a b q j₁ j₂ ∘ longPlace) ∘ squeeze true ∘
        unitSquare.domRestrict RibbonDiagramB.square =
      (loopLine X a b q j₁ j₂ ∘ loopCoord ∘
        columnShape 0 (1 / 16) (1 / 16) (1 / 2) lowerArcHeight) ∘
        unitSquare.domRestrict RibbonDiagramB.square from funext fun r =>
      congrArg (loopLine X a b q j₁ j₂) (longPlace_squeeze_true (p := RibbonDiagramB.square r)
        ⟨by show 1 / 3 ≤ 1 / 3 + (r : ℝ × ℝ).2 / 3; linarith [r.2.2.1],
          by show 1 / 3 + (r : ℝ × ℝ).2 / 3 ≤ 2 / 3; linarith [r.2.2.2]⟩)]

end BordismPresentation.ModularFunctor

end
