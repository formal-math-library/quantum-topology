/-
Admissibility of double handles and graphs with a loop through them.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.CohandleSquare
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.GraphsChart
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.GraphsLines
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.GraphsLoop

/-!
# Graphs with a loop in a double handle

Every component of the space of a handle reaches the glued surface, so a double handle is
admissible with any graph.  In a double handle the lines of the circles
which stay, the loop and a closed expression in the spare column lie apart and so form one graph.

## Main results

* `BordismPresentation.ModularFunctor.exists_graph_mapsTo`: a graph without free ends lies in
  any open set containing its figure.
* `BordismPresentation.ModularFunctor.IsHandleMap.isAdmissible_double`.
* `BordismPresentation.ModularFunctor.IsHandleMap.exists_keepLoopGraph`.
* `BordismPresentation.ModularFunctor.IsHandleMap.exists_spareGraph`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface} {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier}

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A graph without free ends is one whose chart lies in a given open set containing the points
of its ribbons and coupons. -/
theorem exists_graph_mapsTo {R R' : DecoratedSurface C} {W : BordismB R.surface R'.surface}
    (K : CobordismGraph (S := R.unmarked) (S' := R'.unmarked) W) {O : Set W.carrier}
    (hO : IsOpen O) (h₁ : ∀ z ∈ K.figure.1, z.1 ∈ O)
    (h₂ : ∀ z ∈ K.figure.2, ∀ u, z.1 u ∈ O) :
    ∃ K' : CobordismGraph (S := R.unmarked) (S' := R'.unmarked) W,
      K'.figure = K.figure ∧ ∀ h, ∀ p ∈ K'.nhd, K'.chart h p ∈ O := by
  rcases K.nhd.eq_empty_or_nonempty with he | hne
  · exact ⟨K, rfl, fun h => absurd he h.ne_empty⟩
  have hsub : K.diagram.support ∩ openCube ⊆ K.nhd ∩ K.chart hne ⁻¹' O := by
    refine fun p hp => ⟨K.support_subset_nhd hp, ?_⟩
    rcases (K.diagram.mem_support_iff_figure).1 hp.1 with ⟨w, hw, rfl⟩ | ⟨w, hw, u, rfl⟩
    · exact h₁ _ ((K.mem_figure_fst_iff (pushPoint (K.chart hne) w)).2 ⟨hne, w, hw, hp.2, rfl⟩)
    · exact h₂ (K.chart hne ∘ w.1, w.2) ((K.mem_figure_snd_iff _).2
        ⟨hne, w, hw, rfl, IsSameCoupon.refl _⟩) u
  let K' : CobordismGraph (S := R.unmarked) (S' := R'.unmarked) W :=
    { bottom := K.bottom
      top := K.top
      diagram := K.diagram
      nhd := K.nhd ∩ K.chart hne ⁻¹' O
      chart := fun _ => K.chart hne
      isOpen_nhd := (K.contMDiffOn_chart hne).continuousOn.isOpen_inter_preimage K.isOpen_nhd hO
      support_subset_nhd := hsub
      contMDiffOn_chart := fun _ => (K.contMDiffOn_chart hne).mono inter_subset_left
      injOn_chart := fun _ => (K.injOn_chart hne).mono inter_subset_left
      preservesAt_chart := fun _ p hp => K.preservesAt_chart hne p hp.1
      bottom_end := fun a ha => by
        obtain ⟨p, hp, -⟩ := K.bottom_end a ha
        exact hp.elim
      marks_bottom := fun p hp => hp.elim
      top_end := fun a ha => by
        obtain ⟨p, hp, -⟩ := K.top_end a ha
        exact hp.elim
      marks_top := fun p hp => hp.elim }
  refine ⟨K', Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_), fun _ p hp => hp.2⟩
  · rw [K'.mem_figure_fst_iff, K.mem_figure_fst_iff]
    exact ⟨fun ⟨_, h⟩ => ⟨hne, h⟩, fun ⟨_, w, hw, hc, e⟩ =>
      ⟨⟨w.1, hsub ⟨K.diagram.fst_mem_support_of_mem_figure hw, hc⟩⟩, w, hw, hc, e⟩⟩
  · rw [K'.mem_figure_snd_iff, K.mem_figure_snd_iff]
    refine ⟨fun ⟨_, h⟩ => ⟨hne, h⟩, fun ⟨_, w, hw, e⟩ => ?_⟩
    obtain ⟨c, rfl⟩ := id hw
    let u₀ : unitSquare := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
    exact ⟨⟨_, hsub ⟨K.diagram.mem_support_iff_figure.2 (Or.inr ⟨_, hw, u₀, rfl⟩),
      K.diagram.plaque_mem_openCube c _ u₀.2⟩⟩, _, hw, e⟩

variable (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))

include hg hq

/-- A double handle is admissible with any graph. -/
theorem IsHandleMap.isAdmissible_double {l : T.index → C}
    (K : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z) (n : ℤ) :
    (⟨Z, K, n⟩ : DecoratedCobordism (Y.decorate l) (Y.decorate l)).IsAdmissible := fun x hx => by
  obtain ⟨ε, hε, hin⟩ := hg.exists_inCollar
  have hleft : ∀ p, ∃ y, Z.inEnd y ∈ connectedComponent (j₁ p) := fun p => by
    obtain ⟨y, hy⟩ := hq.exists_outEnd_mem_connectedComponent p
    refine ⟨y, ?_⟩
    show Z.inCollar (halfLineMk 0, y) ∈ _
    rw [← hin (halfLineMk 0, y) (by simpa [halfLineMk] using hε)]
    exact hg.continuous_left.image_connectedComponent_subset p (mem_image_of_mem _ hy)
  suffices h : ∃ y, Z.inEnd y ∈ connectedComponent x by
    obtain ⟨y, hy⟩ := h
    exact (hx.le_bot ⟨hy, ⟨y, rfl⟩⟩).elim
  rcases hg.range_union.ge (mem_univ x) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact hleft p
  obtain ⟨⟨x', t⟩, ⟨-, ht⟩, rfl⟩ := hq.surjOn (mem_univ p)
  have hdown : j₁ (q (x', 0)) ∈ connectedComponent (j₂ (q (x', t))) := by
    rw [hq.bottom, apply_inEnd_eq hg, ← hq.bottom]
    exact ((isPreconnected_Icc.image _ (hq.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨trivial, hs⟩)).image _
        hg.continuous_right.continuousOn).subset_connectedComponent ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          ⟨_, ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, rfl⟩
  rw [connectedComponent_eq hdown]
  exact hleft _

/-- The lines of the circles which stay and the loop form one graph, inside small tubes. -/
theorem IsHandleMap.exists_keepLoopGraph (l : T.index → C) (x : C) :
    ∃ K : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z,
      K.figure = keepFigure X G q j₁ j₂ l ⊔
        (rod (loopLine X a b q j₁ j₂) (Ico 0 4) x, ∅) := by
  obtain ⟨K₁, h₁, hc₁⟩ := hq.exists_keepLineGraph hg l
  obtain ⟨K₂, h₂, hc₂⟩ := hq.exists_loopGraph hg l x (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨K, hK₁, hK₂⟩ := CobordismGraph.exists_union K₁ K₂ fun u v p hp p' hp' e => by
    obtain ⟨j, w, ⟨hw₁, hw₂⟩, e₁⟩ := hc₁ u p hp
    obtain ⟨w', ⟨hw', -⟩, e₂⟩ := hc₂ v p' hp'
    exact hq.keepLine_ne_loopLine hg j (ball_subset_ball (by norm_num) hw₁)
      (ball_subset_ball (by norm_num) hw') (Ioo_subset_Icc_self hw₂) w'.2
      (e₁.symm.trans (e.trans e₂))
  exact ⟨K, Prod.ext (hK₁.trans (congrArg₂ (· ∪ ·) (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)))
    (hK₂.trans (congrArg₂ (· ∪ ·) (congrArg Prod.snd h₁) (congrArg Prod.snd h₂)))⟩

/-- The lines of the circles which stay, the loop and a closed expression in the spare column
form one graph. -/
theorem IsHandleMap.exists_spareGraph (l : T.index → C) (x : C)
    (E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    ∃ K : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z,
      K.figure = keepFigure X G q j₁ j₂ l ⊔ (rod (loopLine X a b q j₁ j₂) (Ico 0 4) x, ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ sparePlace) (columnFigure E) := by
  obtain ⟨K₁, h₁, hc₁⟩ := hq.exists_keepLineGraph hg l
  obtain ⟨K₂, h₂, hc₂⟩ := hq.exists_loopGraph hg l x (r := 1 / 32) (by norm_num) (by norm_num)
  have hbound : ∀ p ∈ placeRegion,
      |1 / 64 * (p.1 - 1 / 2)| + |1 / 64 * (p.2.1 - 1 / 2) + 1 / 16| < (1 / 4 : ℝ) := fun p hp => by
    have h₂ := abs_add_le (1 / 64 * (p.2.1 - 1 / 2)) (1 / 16 : ℝ)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)] at h₂ ⊢
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)] at h₂
    linarith [hp.1, hp.2.1]
  obtain ⟨hs, hi, ho⟩ := hq.isColumnChart_loopLine hg (w := 1 / 16) (sx := 1 / 64) (sy := 1 / 64)
    (c := 1 / 2) (by norm_num) (by norm_num) contDiff_spareHeight exists_hasDerivAt_spareHeight
    (h₀ := 0) (fun z _ => by simpa using spareHeight_mem z) hbound
  set U : Set (ℝ × ℝ × ℝ) := {p ∈ placeRegion | |p.2.1 - 1 / 2| < 3 / 4}
  obtain ⟨K₃, h₃, hc₃⟩ := exists_chartGraph (S := (Y.decorate l).unmarked)
    (S' := (Y.decorate l).unmarked) (U := U)
    (isOpen_placeRegion.inter
      (isOpen_lt (continuous_snd.fst.sub continuous_const).abs continuous_const))
    (fun p hp => ⟨column_subset_placeRegion hp,
      abs_lt.2 ⟨by linarith [hp.1.2.1], by linarith [hp.1.2.2]⟩⟩)
    (hs.mono fun p hp => hp.1) (hi.mono fun p hp => hp.1) (fun p hp => ho p hp.1) E
  have hmem : ∀ c ∈ U, (sparePlace c).1 ∈ ball (0 : ℂ) (1 / 4) ∧
      1 / 32 < ‖(sparePlace c).1‖ := by
    intro c hc
    have hy := abs_lt.1 hc.2
    refine ⟨mem_ball_zero_iff.2 ((norm_loopCoord_le _).trans_lt (hbound c hc.1)), ?_⟩
    refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
    simp only [sparePlace, Function.comp_apply, loopCoord_apply, columnShape]
    simp
    rw [abs_of_pos (by linarith)]
    linarith
  have hfar : ∀ c ∈ U, ∀ w : ℂ × ℝ, w.1 ∈ ball (0 : ℂ) (1 / 32) →
      loopLine X a b q j₁ j₂ w ≠ loopLine X a b q j₁ j₂ (sparePlace c) := fun c hc w hw e => by
    obtain ⟨e', -⟩ := (hq.loopLine_eq_iff hg (ball_subset_ball (by norm_num) hw)
      (ball_subset_ball (by norm_num) (hmem c hc).1)).1 e
    rw [e', mem_ball_zero_iff] at hw
    exact absurd hw (not_lt.2 (hmem c hc).2.le)
  obtain ⟨K₄, h₄, h₄'⟩ := CobordismGraph.exists_union_of_marks
    (S := (Y.decorate l).unmarked) (S' := (Y.decorate l).unmarked) (hA₁ := empty_subset _)
    (hA₂ := empty_subset _) (hB₁ := empty_subset _) (hB₂ := empty_subset _)
    subset_union_left subset_union_left K₂ K₃ fun u v p hp p' hp' e => by
      obtain ⟨w, ⟨hw, -⟩, e₁⟩ := hc₂ u p hp
      obtain ⟨c, hc, e₂⟩ := hc₃ v p' hp'
      exact hfar c hc w hw (e₁.symm.trans (e.trans e₂))
  have hpts : ∀ (v : K₃.nhd.Nonempty) (p), p ∈ K₃.diagram.support ∩ openCube →
      K₃.chart v p ∈ loopLine X a b q j₁ j₂ '' (ball (0 : ℂ) (1 / 4) ×ˢ univ) := fun v p hp => by
    obtain ⟨c, hc, e⟩ := hc₃ v p (K₃.support_subset_nhd hp)
    exact ⟨sparePlace c, ⟨(hmem c hc).1, trivial⟩, e.symm⟩
  obtain ⟨K₅, h₅, hc₅⟩ := exists_graph_mapsTo (R := Y.decorate l) (R' := Y.decorate l) K₄
    (O := loopLine X a b q j₁ j₂ '' (ball (0 : ℂ) (1 / 4) ×ˢ univ))
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt (isOpen_ball.prod isOpen_univ)
      fun w hw => hq.regular_loopLine hg hw.1)
    (fun z hz => by
      rcases h₄.le hz with hz | hz
      · obtain ⟨u, -, α, -, β, -, γ, rfl⟩ := (congrArg Prod.fst h₂).le hz
        exact ⟨(0, u), ⟨mem_ball_self (by norm_num), trivial⟩, rfl⟩
      · obtain ⟨v, w, hw, hc, rfl⟩ := (K₃.mem_figure_fst_iff z).1 hz
        exact hpts v w.1 ⟨K₃.diagram.fst_mem_support_of_mem_figure hw, hc⟩)
    fun z hz u => by
      rcases h₄'.le hz with hz | hz
      · exact ((congrArg Prod.snd h₂).le hz).elim
      · obtain ⟨v, w, hw, -, ρ, hρ, -⟩ := (K₃.mem_figure_snd_iff z).1 hz
        rw [hρ u]
        refine hpts v _ ⟨K₃.diagram.mem_support_iff_figure.2 (Or.inr ⟨w, hw, ρ u, rfl⟩), ?_⟩
        obtain ⟨c, rfl⟩ := hw
        exact K₃.diagram.plaque_mem_openCube c _ (ρ u).2
  obtain ⟨K, hK₁, hK₂⟩ := CobordismGraph.exists_union K₁ K₅ fun u v p hp p' hp' e => by
    obtain ⟨j, w, ⟨hw₁, hw₂⟩, e₁⟩ := hc₁ u p hp
    obtain ⟨w', ⟨hw', -⟩, e₂⟩ := hc₅ v p' hp'
    exact hq.keepLine_ne_loopLine hg j (ball_subset_ball (by norm_num) hw₁)
      (ball_subset_ball (by norm_num) hw') (Ioo_subset_Icc_self hw₂) w'.2
      (e₁.symm.trans (e.trans e₂.symm))
  refine ⟨K, Prod.ext ?_ ?_⟩
  · rw [hK₁, h₅, h₄, h₁, h₂, h₃, ← union_assoc]
    rfl
  · rw [hK₂, h₅, h₄', h₁, h₂, h₃, ← union_assoc]
    rfl

end BordismPresentation.ModularFunctor

end
