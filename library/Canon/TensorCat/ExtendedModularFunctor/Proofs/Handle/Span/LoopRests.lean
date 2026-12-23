/-
What is outside the columns about the loop.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.LoopFigures

/-!
# Outside the columns about the loop

The lines of the circles which stay, the loop outside a column and two coupons with a strand
across the paired column lie off the columns, and together with what the columns show they are
the lines, the loop and the two coupons with their strand.

## Main definitions

* `BordismPresentation.ModularFunctor.pairRest`: what is outside the paired column.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.loopRest_notMem`, `pairRest_notMem`,
  `spareRest_notMem`: the figures lie off the columns.
* `BordismPresentation.ModularFunctor.IsHandleMap.pairRest_sup_id`, `pairRest_sup_tensor`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The heights of the paired column are on the middle third of the spare one. -/
theorem image_longHeight_subset_spareHeight :
    longHeight '' Ioo (-1) 2 ⊆ spareHeight '' Icc (1 / 3) (2 / 3) := by
  rintro _ ⟨z, hz, rfl⟩
  have h1 := strictMono_longHeight hz.1
  have h2 := strictMono_longHeight hz.2
  refine intermediate_value_Icc (by norm_num) contDiff_spareHeight.continuous.continuousOn
    ⟨?_, ?_⟩
  · linarith [spareHeight_third.1, longHeight_neg_one]
  · linarith [spareHeight_third.2, longHeight_two]

/-- The heights of a column stay between those of its two ends. -/
theorem longHeight_mem_of_mem_column {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    longHeight p.2.2 ∈ Icc (longHeight (-1)) (longHeight 2) :=
  ⟨strictMono_longHeight.monotone hp.2.1, strictMono_longHeight.monotone hp.2.2⟩

/-- The heights of the places. -/
theorem places_snd (s : ℝ) (p : ℝ × ℝ × ℝ) : (shiftedPlace s p).2 = longHeight p.2.2 + s ∧
    (pairPlace p).2 = longHeight p.2.2 ∧ (sparePlace p).2 = spareHeight p.2.2 := by
  simp [shiftedPlace, pairPlace, sparePlace, loopCoord_apply, columnShape]

/-- The places of the columns lie in the disc of radius one. -/
theorem places_mem_ball (s : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    (shiftedPlace s p).1 ∈ ball (0 : ℂ) 1 ∧ (pairPlace p).1 ∈ ball (0 : ℂ) 1 ∧
      (sparePlace p).1 ∈ ball (0 : ℂ) 1 := by
  obtain ⟨⟨⟨h1, h1'⟩, h2, h2'⟩, -⟩ := hp
  refine ⟨?_, ?_, ?_⟩ <;> refine mem_ball_zero_iff.2 ((norm_loopCoord_le _).trans_lt ?_) <;>
    simp only [columnShape]
  all_goals
    refine lt_of_le_of_lt (add_le_add (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩))
      (show (1 / 4 : ℝ) + 1 / 4 < 1 by norm_num) <;> linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T}
  {X : SmoothModel S} {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier}

/-- What is outside the paired column: the lines which stay, the loop and the two coupons `f`,
`g` of the spare column with their strand, cut by the paired column. -/
def pairRest (X : SmoothModel S) {Y : SmoothModel T} (G : Gluing S a b T)
    {B : BordismB X.surface Y.surface} {Z : BordismB Y.surface Y.surface}
    (q : X.surface.carrier × ℝ → B.carrier) (j₁ : (BordismB.reverse B).carrier → Z.carrier)
    (j₂ : B.carrier → Z.carrier) (l : T.index → C) (x w : C)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (.of (w, true)))
    (g : RibbonDiagramB.obj (.of (w, true)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) :
    BordismFigure C Z.carrier :=
  keepFigure X G q j₁ j₂ l ⊔ (rod (loopLine X a b q j₁ j₂) (outsideHeights 0) x, ∅) ⊔
    (rod (fun p => loopLine X a b q j₁ j₂ (p.1 + ((1 / 16 : ℝ) : ℂ), p.2))
        (spareHeight '' Icc (1 / 3) (2 / 3) \ longHeight '' Ioo (-1) 2) w,
      (Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ sparePlace)
        ((∅, couponPair f g) : Figure C)).2)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of the lines which stay is on one of them. -/
theorem exists_of_mem_keepFigure {l : T.index → C}
    {z : Σ y : Z.carrier, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C}
    (hz : z ∈ (keepFigure X G q j₁ j₂ l).1) :
    ∃ j, ∃ h ∈ Ioo (-1 : ℝ) 1, z.1 = keepLine X G q j₁ j₂ j ((0 : ℂ), h) := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hz
  obtain ⟨t, ht, e⟩ := exists_fst_of_mem_rod hj
  exact ⟨j, t, ht, e⟩

variable (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))

include hg hq

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The lines which stay do not meet the tube of the loop. -/
theorem IsHandleMap.keepFigure_ne_loopLine {l : T.index → C}
    {z : Σ y : Z.carrier, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C}
    (hz : z ∈ (keepFigure X G q j₁ j₂ l).1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (h : ℝ) :
    z.1 ≠ loopLine X a b q j₁ j₂ (w, h) := by
  obtain ⟨j, t, ht, e⟩ := exists_of_mem_keepFigure hz
  rw [e]
  exact hq.keepLine_ne_loopLine hg j (mem_ball_self one_pos) hw (Ioo_subset_Icc_self ht) h

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **The loop outside a column lies off it**, with the lines which stay. -/
theorem IsHandleMap.loopRest_notMem (s : ℝ) (l : T.index → C) (V : C)
    {z : Σ y : Z.carrier, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C}
    (hz : z ∈ (keepFigure X G q j₁ j₂ l ⊔
      (rod (loopLine X a b q j₁ j₂) (outsideHeights s) V, ∅) : BordismFigure C Z.carrier).1) :
    z.1 ∉ (loopLine X a b q j₁ j₂ ∘ shiftedPlace s) '' columnSlab := by
  rintro ⟨p, hp, e⟩
  have hb := (places_mem_ball s (columnSlab_subset_column hp)).1
  rcases hz with hz | hz
  · exact hq.keepFigure_ne_loopLine hg hz hb _ e.symm
  obtain ⟨t, ⟨ht, ht'⟩, e'⟩ := exists_fst_of_mem_rod hz
  obtain ⟨-, n, hn⟩ := (hq.loopLine_eq_iff hg hb (mem_ball_self one_pos)).1 (e.trans e')
  have h1 := strictMono_longHeight hp.2.1
  have h2 := strictMono_longHeight hp.2.2
  have hk : longHeight p.2.2 + s = t + n * 4 := (places_snd s p).1.symm.trans hn
  have e1 := longHeight_neg_one
  have e2 := longHeight_two
  rcases lt_trichotomy n 0 with hn0 | rfl | hn0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith
  · push_cast at hk; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    linarith

/-- **What is outside the paired column lies off it.** -/
theorem IsHandleMap.pairRest_notMem (l : T.index → C) (x w : C)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (.of (w, true)))
    (g : RibbonDiagramB.obj (.of (w, true)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) :
    (∀ z ∈ (pairRest X G q j₁ j₂ l x w f g).1,
        z.1 ∉ (loopLine X a b q j₁ j₂ ∘ pairPlace) '' columnSlab) ∧
      ∀ v ∈ (pairRest X G q j₁ j₂ l x w f g).2, ∀ r,
        v.1 r ∉ (loopLine X a b q j₁ j₂ ∘ pairPlace) '' column := by
  refine ⟨?_, ?_⟩
  · rintro z (hz | hz) ⟨p, hp, e⟩
    · obtain ⟨-, hb, -⟩ := places_mem_ball 0 (columnSlab_subset_column hp)
      rcases hz with hz | hz
      · exact hq.keepFigure_ne_loopLine hg hz hb _ e.symm
      obtain ⟨t, ⟨ht, ht'⟩, e'⟩ := exists_fst_of_mem_rod hz
      obtain ⟨-, n, hn⟩ := (hq.loopLine_eq_iff hg hb (mem_ball_self one_pos)).1 (e.trans e')
      have h1 := strictMono_longHeight hp.2.1
      have h2 := strictMono_longHeight hp.2.2
      have hk : longHeight p.2.2 = t + n * 4 := (places_snd 0 p).2.1.symm.trans hn
      have e1 := longHeight_neg_one
      have e2 := longHeight_two
      rcases lt_trichotomy n 0 with hn0 | rfl | hn0
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        linarith
      · push_cast at hk; linarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
        linarith
    · obtain ⟨-, hb, -⟩ := places_mem_ball 0 (columnSlab_subset_column hp)
      obtain ⟨t, ⟨⟨u, hu, rfl⟩, ht⟩, e'⟩ := exists_fst_of_mem_rod
        (Γ := fun p => loopLine X a b q j₁ j₂ (p.1 + ((1 / 16 : ℝ) : ℂ), p.2))
        (I := spareHeight '' Icc (1 / 3) (2 / 3) \ longHeight '' Ioo (-1) 2) (V := w) hz
      obtain ⟨-, n, hn⟩ := (hq.loopLine_eq_iff hg hb (by
        rw [zero_add, mem_ball_zero_iff, Complex.norm_real]; norm_num)).1 (e.trans e')
      have hk : longHeight p.2.2 = spareHeight u + n * 4 := (places_snd 0 p).2.1.symm.trans hn
      have h1 := longHeight_mem (z := p.2.2) ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have h2 := spareHeight_mem u
      have hn0 : n = 0 := by
        have : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      refine ht ⟨p.2.2, hp.2, ?_⟩
      rw [hk, hn0, Int.cast_zero, zero_mul, add_zero]
  · rintro v ((hv | hv) | ⟨v₀, hv₀, -, hsame⟩) r ⟨p, hp, e⟩
    · exact hv.elim
    · exact hv.elim
    obtain ⟨σ, hσ, -⟩ := hsame
    obtain ⟨top, hw₀⟩ : ∃ top : Bool,
        v₀.1 = squeeze top ∘ unitSquare.domRestrict RibbonDiagramB.square := by
      rcases hv₀ with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := (σ r).2
    set u := squeeze top (RibbonDiagramB.square (σ r)) with hu
    have hcol : u ∈ column := by
      cases top <;> simp only [hu, squeeze, RibbonDiagramB.square, level, if_true,
        Bool.false_eq_true, if_false] <;>
        refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
    have he : loopLine X a b q j₁ j₂ (pairPlace p) = loopLine X a b q j₁ j₂ (sparePlace u) :=
      e.trans ((hσ r).trans (by simp only [Function.comp_apply, hw₀]; rfl))
    obtain ⟨-, n, hn⟩ := (hq.loopLine_eq_iff hg (places_mem_ball 0 hp).2.1
      (places_mem_ball 0 hcol).2.2).1 he
    simp only [columnShape, one_mul, add_zero] at hn
    have e1 := longHeight_mem_of_mem_column hp
    have e2 := longHeight_neg_one
    have e3 := longHeight_two
    have hout : spareHeight u.2.2 < 1 / 2 ∨ 7 / 2 < spareHeight u.2.2 := by
      cases top
      · refine Or.inl (lt_of_le_of_lt (strictMono_spareHeight.monotone ?_) spareHeight_third.1)
        simp [hu, squeeze, RibbonDiagramB.square, level]
        linarith
      · refine Or.inr (lt_of_lt_of_le spareHeight_third.2 (strictMono_spareHeight.monotone ?_))
        simp [hu, squeeze, RibbonDiagramB.square, level]
        linarith
    have h4 := spareHeight_mem u.2.2
    have hn0 : n = 0 := by
      have : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith [e1.1, h4.2], by linarith [e1.2, h4.1]⟩
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn
    rcases hout with h | h <;> linarith [e1.1, e1.2]

/-- **Two columns apart**: what the long column shows lies off the spare one, as do the loop and
the lines which stay. -/
theorem IsHandleMap.spareRest_notMem (l : T.index → C) (x : C)
    (E : RibbonDiagramB C (.of (x, true)) (.of (x, true))) :
    let F : BordismFigure C Z.carrier := keepFigure X G q j₁ j₂ l ⊔
      (rod (loopLine X a b q j₁ j₂) (outsideHeights 0) x, ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ longPlace) (columnFigure E)
    (∀ z ∈ F.1, z.1 ∉ (loopLine X a b q j₁ j₂ ∘ sparePlace) '' columnSlab) ∧
      ∀ v ∈ F.2, ∀ r, v.1 r ∉ (loopLine X a b q j₁ j₂ ∘ sparePlace) '' column := by
  intro F
  have him : ∀ p ∈ column, (1 / 32 : ℝ) < (sparePlace p).1.re := fun p hp => by
    obtain ⟨-, h2, -⟩ := hp.1
    simp [sparePlace, loopCoord_apply, columnShape]
    linarith
  have hlong : ∀ p ∈ column, (longPlace p).1.re ≤ (1 / 32 : ℝ) := fun p hp => by
    obtain ⟨-, -, h2⟩ := hp.1
    simp [longPlace, loopCoord_apply, columnShape]
    linarith
  have hoff : ∀ p ∈ column, ∀ p' ∈ column,
      loopLine X a b q j₁ j₂ (longPlace p') ≠ loopLine X a b q j₁ j₂ (sparePlace p) :=
    fun p hp p' hp' e => by
      have hb := (places_mem_ball 0 hp').1
      rw [shiftedPlace_zero] at hb
      have h := ((hq.loopLine_eq_iff hg hb (places_mem_ball 0 hp).2.2).1 e).1
      exact absurd (him p hp) (not_lt.2 (h ▸ hlong p' hp'))
  refine ⟨?_, ?_⟩
  · rintro z ((hz | hz) | ⟨z₀, hz₀, rfl⟩) ⟨p, hp, e⟩
    · exact hq.keepFigure_ne_loopLine hg hz
        (places_mem_ball 0 (columnSlab_subset_column hp)).2.2 _ e.symm
    · obtain ⟨t, -, e'⟩ := exists_fst_of_mem_rod hz
      have h := ((hq.loopLine_eq_iff hg (places_mem_ball 0 (columnSlab_subset_column hp)).2.2
        (mem_ball_self one_pos)).1 (e.trans e')).1
      have := him p (columnSlab_subset_column hp)
      rw [h] at this
      norm_num at this
    · exact hoff p (columnSlab_subset_column hp) _ (columnSlab_subset_column hz₀.2) e.symm
  · rintro v ((hv | hv) | ⟨v₀, hv₀, -, hsame⟩) r ⟨p, hp, e⟩
    · exact hv.elim
    · exact hv.elim
    obtain ⟨σ, hσ, -⟩ := hsame
    obtain ⟨η, hη, -, hm⟩ := exists_margin E
    obtain ⟨h1, h2, h3⟩ := hm (v₀.1 (σ r)) (Or.inr ⟨v₀, hv₀, σ r, rfl⟩)
    refine hoff p hp (v₀.1 (σ r)) ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ ((hσ r).symm.trans e.symm) <;>
      linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **The paired column with two strands** shows, with what is outside it, the lines, the loop and
the spare column. -/
theorem IsHandleMap.pairRest_sup_id (l : T.index → C) (x w : C)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (.of (w, true)))
    (g : RibbonDiagramB.obj (.of (w, true)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) :
    pairRest X G q j₁ j₂ l x w f g ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ pairPlace)
          (columnFigure (RibbonDiagramB.id
            (FreeMonoidalCategory.tensor (.of (x, true)) (.of (w, true))))) =
      keepFigure X G q j₁ j₂ l ⊔ (rod (loopLine X a b q j₁ j₂) (Ico 0 4) x, ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ sparePlace)
          (columnFigure ((RibbonDiagramB.coupon FreeMonoidalCategory.unit (.of (w, true)) f).comp
            (RibbonDiagramB.coupon (.of (w, true)) FreeMonoidalCategory.unit g))) := by
  rw [hq.image_sparePlace_comp hg, pairRest, sup_right_comm,
    sup_assoc (keepFigure X G q j₁ j₂ l), hq.image_pairPlace_id_sup hg,
    ← sup_assoc (keepFigure X G q j₁ j₂ l), sup_assoc]
  congr 1
  refine Prod.ext ?_ ?_
  · show rod (fun p => loopLine X a b q j₁ j₂ (p.1 + ((1 / 16 : ℝ) : ℂ), p.2)) _ w ∪
      rod (fun p => loopLine X a b q j₁ j₂ (p.1 + ((1 / 16 : ℝ) : ℂ), p.2)) _ w = _
    rw [← rod_union, union_sdiff_cancel image_longHeight_subset_spareHeight]
  · exact empty_union _

/-- **The paired column with an expression beside a strand** shows, with what is outside it, the
lines, the loop with the expression and the spare column. -/
theorem IsHandleMap.pairRest_sup_tensor (l : T.index → C) (x w : C)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (.of (w, true)))
    (g : RibbonDiagramB.obj (.of (w, true)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
    (E : RibbonDiagramB C (.of (x, true)) (.of (x, true))) :
    pairRest X G q j₁ j₂ l x w f g ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ pairPlace)
          (columnFigure (RibbonDiagramB.tensor E (RibbonDiagramB.id (.of (w, true))))) =
      keepFigure X G q j₁ j₂ l ⊔ (rod (loopLine X a b q j₁ j₂) (outsideHeights 0) x, ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ longPlace) (columnFigure E) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ sparePlace)
          (columnFigure ((RibbonDiagramB.coupon FreeMonoidalCategory.unit (.of (w, true)) f).comp
            (RibbonDiagramB.coupon (.of (w, true)) FreeMonoidalCategory.unit g))) := by
  rw [hq.image_sparePlace_comp hg, hq.image_pairPlace_tensor hg, pairRest, ← sup_assoc,
    sup_right_comm _ _ (Figure.image _ _ (columnFigure E)), sup_assoc]
  congr 1
  refine Prod.ext ?_ ?_
  · show rod (fun p => loopLine X a b q j₁ j₂ (p.1 + ((1 / 16 : ℝ) : ℂ), p.2)) _ w ∪
      rod (fun p => loopLine X a b q j₁ j₂ (p.1 + ((1 / 16 : ℝ) : ℂ), p.2)) _ w = _
    rw [← rod_union, sdiff_union_self,
      union_eq_self_of_subset_right image_longHeight_subset_spareHeight]
  · exact union_empty _

end BordismPresentation.ModularFunctor

end
