/-
The figure of a reversed handle followed by a handle over one surface.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.SeamFigure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.Homeo
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.Lines
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.CompositeMap

/-!
# The figure of a reversed handle followed by a handle

In the cylinder of the heights `[0, 2]` over the surface in the middle the coordinates about all
lines are regular.  The graph of the gluing is the lines over the circles which both gluings keep,
those over the feet of the handle up to the height `5/4`, those over the feet of the reversed
handle from the height `3/4` on, and the two columns.

## Main results

* `BordismPresentation.ModularFunctor.regular_backForthLine`.
* `BordismPresentation.ModularFunctor.figure_backForth`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Manifold Function

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {U S₁ S₂ T : ParametrizedSurface} {a c b d : U.index} {b₁ d₁ : S₁.index}
  {a₂ c₂ : S₂.index} {G₁ : Gluing U a c S₁} {G₁₂ : Gluing S₁ b₁ d₁ T} {G₂ : Gluing U b d S₂}
  {G₂₁ : Gluing S₂ a₂ c₂ T} {X : SmoothModel U} {Y₁ : SmoothModel S₁} {Y₂ : SmoothModel S₂}

section Regular

variable {B₁ : BordismB Y₁.surface X.surface} {B₂ : BordismB X.surface Y₂.surface}
  {Z : BordismB Y₁.surface Y₂.surface} {k₁ : B₁.carrier → Z.carrier}
  {k₂ : B₂.carrier → Z.carrier} {p₁ : X.surface.carrier × ℝ → B₁.carrier}
  {p₂ : X.surface.carrier × ℝ → B₂.carrier}

/-- The lines up to the height `1` are in the reversed handle. -/
theorem backForthLine_of_le (i : U.index) {p : ℂ × ℝ} (hp : p.2 ≤ 1) :
    discCoord X i (backForth (k₁ ∘ p₁) (k₂ ∘ p₂)) p = k₁ (p₁ (X.disc i p.1, 1 - p.2)) :=
  if_pos hp

/-- The lines above the height `1` are in the handle. -/
theorem backForthLine_of_gt (i : U.index) {p : ℂ × ℝ} (hp : 1 < p.2) :
    discCoord X i (backForth (k₁ ∘ p₁) (k₂ ∘ p₂)) p = k₂ (p₂ (X.disc i p.1, p.2 - 1)) :=
  if_neg (not_le.2 hp)

variable (hg : BordismB.IsGluing B₁ B₂ Z k₁ k₂)
  (hq₁ : IsHandleMap G₁ X Y₁ (BordismB.reverse B₁) p₁ (1 / 4))
  (hq₂ : IsHandleMap G₂ X Y₂ B₂ p₂ (1 / 4))
include hg hq₁ hq₂

/-- Near the seam the coordinates about the lines are the two-sided collar. -/
theorem eventually_bicollar_eq_backForthLine (i : U.index) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (1 / 4)) :
    ∀ᶠ w in 𝓝 (z, (1 : ℝ)), bicollar B₁ B₂ k₁ k₂ (w.2 - 1, X.disc i w.1) =
      discCoord X i (backForth (k₁ ∘ p₁) (k₂ ∘ p₂)) w := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hq₁.eq_inCollar
  obtain ⟨ε₂, hε₂, h₂⟩ := hq₂.eq_inCollar
  filter_upwards [(isOpen_ball.prod (isOpen_Ioo (a := 1 - ε₁) (b := 1 + ε₂))).mem_nhds
    (show (z, (1 : ℝ)) ∈ _ from ⟨hz, by linarith, by linarith⟩)] with w hw
  obtain ⟨hw1, hw2, hw3⟩ := hw
  rcases le_or_gt w.2 1 with h | h
  · have e := h₁ i w.1 hw1 (1 - w.2) ⟨by linarith, by linarith⟩
    rw [backForthLine_of_le i h, IsGluing.bicollar_of_nonpos (by linarith), neg_sub, e]
    rfl
  · have e := h₂ i w.1 hw1 (w.2 - 1) ⟨by linarith, by linarith⟩
    rw [backForthLine_of_gt i h, hg.bicollar_of_nonneg (by linarith), e]

/-- **The coordinates about all lines through the reversed handle and the handle are regular.** -/
theorem regular_backForthLine (i : U.index) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      (discCoord X i (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))) p := by
  obtain ⟨z, s⟩ := p
  obtain ⟨hz, hs0, hs2⟩ := hp
  rcases lt_trichotomy s 1 with hs | rfl | hs
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
        (hq₁.regular_discCoord_down i (p := (z, s)) ⟨hz, hs0, hs⟩)
        (hg.isLocalDiffeomorphAt_left _ fun hm => ?_)) ?_
    · obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 hm
      exact hq₁.notMem_range_inEnd (p := (X.disc i z, 1 - s)) ⟨by linarith, by linarith⟩
        ⟨y, hy.symm⟩
    · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show (z, s).2 < 1 from hs))] with w hw
      exact (backForthLine_of_le i hw.le).symm
  · let d : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)⟯ (ℝ × ℂ) :=
      { toFun := fun p => (p.2 - 1, p.1)
        invFun := fun p => (p.2, p.1 + 1)
        left_inv := fun p => Prod.ext rfl (sub_add_cancel p.2 1)
        right_inv := fun p => Prod.ext (add_sub_cancel_right p.1 1) rfl
        contMDiff_toFun := (contDiff_snd.sub contDiff_const).contMDiff.prodMk
          contDiff_fst.contMDiff
        contMDiff_invFun := contMDiff_snd.prodMk_space
          ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst) }
    have hsm : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (Prod.map id (X.disc i)) ((0 : ℝ), z) :=
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph (0 : ℝ)).prodMap
        (X.smooth i z (ball_subset_ball (by norm_num) hz))
    have hd : d (z, 1) = ((0 : ℝ), z) := Prod.ext (sub_self 1) rfl
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (Prod.map id (X.disc i) ∘ d) (z, 1) :=
      IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × X.surface.carrier)
        (d.isLocalDiffeomorph (z, 1)) (hd.symm ▸ hsm)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier h1 (g := bicollar B₁ B₂ k₁ k₂) ?_)
      (eventually_bicollar_eq_backForthLine hg hq₁ hq₂ i hz)
    change IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (bicollar B₁ B₂ k₁ k₂)
      (Prod.map id (X.disc i) (d (z, 1)))
    rw [hd]
    exact hg.isLocalDiffeomorphAt_bicollar _
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
        (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) B₂.carrier
          ((liftDiffeo (-1)).isLocalDiffeomorph (z, s))
          (hq₂.regular_disc i (p := (z, s + -1)) ⟨hz, by linarith, by linarith⟩))
        (hg.isLocalDiffeomorphAt_right _ fun hm => ?_)) ?_
    · obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 hm
      exact hq₂.notMem_range_inEnd (p := (X.disc i z, s + -1)) ⟨by linarith, by linarith⟩
        ⟨y, hy.symm⟩
    · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show 1 < (z, s).2 from hs))] with w hw
      exact (backForthLine_of_gt i hw).symm

end Regular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {lU : U.index → C} {l₁ : S₁.index → C} {l₂ : S₂.index → C} {V V' P P' : C}
  {E : RibbonDiagramB C (.of (V', false)) (.of (V, true))}
  {E' : RibbonDiagramB C (.of (P, true)) (.of (P', false))}
  {W₁ : DecoratedCobordism (Y₁.decorate l₁) (X.decorate lU)}
  {W₂ : DecoratedCobordism (X.decorate lU) (Y₂.decorate l₂)}
  {Z : DecoratedCobordism (Y₁.decorate l₁) (Y₂.decorate l₂)}
  {k₁ : W₁.toBordismB.carrier → Z.toBordismB.carrier}
  {k₂ : W₂.toBordismB.carrier → Z.toBordismB.carrier}
  {p₁ : X.surface.carrier × ℝ → W₁.toBordismB.carrier}
  {p₂ : X.surface.carrier × ℝ → W₂.toBordismB.carrier}

/-- The circles kept by a gluing are those kept by a second one too and those glued by it. -/
theorem range_keep_eq_union (G : Gluing U a c S₁) (G' : Gluing S₁ b₁ d₁ T) :
    range G.keep = range (G.keep ∘ G'.keep) ∪ {G.keep b₁, G.keep d₁} := by
  rw [range_comp, G'.range_keep, ← image_pair G.keep, ← image_union, compl_union_self,
    image_univ]

/-- **The figure of a reversed handle followed by a handle**, read in the cylinder of the heights
`[0, 2]` over the surface in the middle. -/
theorem figure_backForth (hk : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (hb : G₁.keep b₁ = b) (hd : G₁.keep d₁ = d) (ha : G₂.keep a₂ = a) (hc : G₂.keep c₂ = c)
    (hV : lU a = V) (hV' : lU c = V') (hP : lU b = P) (hP' : lU d = P')
    (hq₁ : IsHandleMap G₁ X Y₁ (BordismB.reverse W₁.toBordismB) p₁ (1 / 4))
    (hfig₁ : W₁.graph.figure = cohandleFigure X a c p₁ (range G₁.keep) lU (1 / 4) E)
    (hq₂ : IsHandleMap G₂ X Y₂ W₂.toBordismB p₂ (1 / 4))
    (hfig₂ : W₂.graph.figure = handleFigure X b d p₂ (range G₂.keep) lU (1 / 4) E')
    (hg : BordismB.IsGluing W₁.toBordismB W₂.toBordismB Z.toBordismB k₁ k₂)
    (hsupp : Z.graph.support = k₁ '' W₁.graph.support ∪ k₂ '' W₂.graph.support)
    (hfst : {z ∈ Z.graph.figure.1 | z.1 ∉ range (k₁ ∘ W₁.toBordismB.outEnd)} =
      (W₁.graph.figure.map k₁).1 ∪ (W₂.graph.figure.map k₂).1)
    (hsnd : Z.graph.figure.2 = (W₁.graph.figure.map k₁).2 ∪ (W₂.graph.figure.map k₂).2) :
    Z.graph.figure =
      (((⋃ k, rod (discCoord X (G₁.keep (G₁₂.keep k)) (backForth (k₁ ∘ p₁) (k₂ ∘ p₂)))
            (Ioo 0 2) (lU (G₁.keep (G₁₂.keep k)))) ∪
          (rod (discCoord X b (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))) (Ioc 0 (5 / 4)) P ∪
            rod (discCoord X d (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))) (Ioc 0 (5 / 4)) P') ∪
          (rod (discCoord X a (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))) (Ico (3 / 4) 2) V ∪
            rod (discCoord X c (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))) (Ico (3 / 4) 2) V'), ∅) :
        BordismFigure C Z.toBordismB.carrier) ⊔
        Figure.image (𝓡∂ (2 + 1)) (arcChart X a c (k₁ ∘ p₁) (1 / 4) ∘ CGP.UnitBall.flipHeight)
          (columnFigure E) ⊔
        Figure.image (𝓡∂ (2 + 1)) (arcChart X b d (k₂ ∘ p₂) (1 / 4)) (columnFigure E') := by
  subst hV hV' hP hP'
  set L : U.index → ℂ × ℝ → Z.toBordismB.carrier :=
    fun i => discCoord X i (backForth (k₁ ∘ p₁) (k₂ ∘ p₂)) with hLdef
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4) := mem_ball_self (by norm_num)
  have hk₁ : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₁ w := fun w =>
    (hg.contMDiff_left w).mdifferentiableAt (by simp)
  have hk₂ : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₂ w := fun w =>
    (hg.contMDiff_right w).mdifferentiableAt (by simp)
  have hd₁ : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
      (discCoord X i fun x => p₁ (x.1, 1 - x.2)) (0, t) := fun i t ht =>
    (hq₁.regular_discCoord_down i (p := ((0 : ℂ), t)) ⟨h0, ht⟩).mdifferentiableAt (by simp)
  have hd₂ : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (discCoord X i p₂) (0, t) := fun i t ht =>
    (hq₂.regular_disc i (p := ((0 : ℂ), t)) ⟨h0, ht⟩).mdifferentiableAt (by simp)
  have hdL : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 2,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (L i) (0, s) := fun i s hs =>
    (regular_backForthLine hg hq₁ hq₂ i (p := ((0 : ℂ), s)) ⟨h0, hs⟩).mdifferentiableAt
      (by simp)
  have hnhd : ∀ t ∈ Ioo (0 : ℝ) 1,
      ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝 ((0 : ℂ), t) := fun t ht =>
    (isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨h0, ht⟩
  -- the ribbons of the two pieces
  have hA₁ : ∀ (I : Set ℝ), I ⊆ Ioo 0 1 → ∀ (i : U.index) (W : C),
      (fun z => (⟨k₁ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₁ z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₁ z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Z.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord X i fun x => p₁ (x.1, 1 - x.2)) I W = rod (L i) I W := fun I hI i W => by
    rw [image_rod (Γ' := L i) (φ := id) (fun t _ => hk₁ _) (fun t ht => hd₁ i t (hI ht))
      (fun t ht => hdL i t ⟨(hI ht).1, by linarith [(hI ht).2]⟩)
      (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩)
      fun t ht => eventually_of_mem (hnhd t (hI ht)) fun w hw =>
        (backForthLine_of_le i (p := w) hw.2.2.le).symm, image_id]
  have hA₂ : ∀ (I : Set ℝ), I ⊆ Ioo 0 1 → ∀ (i : U.index) (W : C),
      (fun z => (⟨k₂ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₂ z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₂ z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Z.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord X i p₂) I W = rod (L i) ((fun t => t + 1) '' I) W := fun I hI i W => by
    refine image_rod (φ := fun t => t + 1) (fun t _ => hk₂ _) (fun t ht => hd₂ i t (hI ht))
      (fun t ht => hdL i _ ⟨by linarith [(hI ht).1], by linarith [(hI ht).2]⟩)
      (fun t _ => ⟨1, one_pos, (hasDerivAt_id t).add_const 1⟩)
      fun t ht => eventually_of_mem (hnhd t (hI ht)) fun w hw => ?_
    refine Eq.trans ?_ (backForthLine_of_gt i (p := (w.1, w.2 + 1))
      (show 1 < w.2 + 1 by linarith [hw.2.1])).symm
    exact congrArg (fun t => k₂ (p₂ (X.disc i w.1, t))) (add_sub_cancel_right w.2 1).symm
  -- the ribbons on the seam
  have hseamd : ∀ i, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
      (fun p => bicollar W₁.toBordismB W₂.toBordismB k₁ k₂ (p.2, X.disc i p.1)) (0, 0) :=
    fun i => by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2))
        (fun p : ℂ × ℝ => (p.2, X.disc i p.1)) ((0 : ℂ), (0 : ℝ)) :=
      differentiableAt_snd.mdifferentiableAt.prodMk
        (MDifferentiableAt.comp (g := X.disc i) (f := Prod.fst) ((0 : ℂ), (0 : ℝ))
          ((X.isLocalDiffeomorphAt_disc i
            (mem_ball_self (by norm_num) : (0 : ℂ) ∈ _)).mdifferentiableAt (by simp))
          differentiableAt_fst.mdifferentiableAt)
    exact ((hg.contMDiff_bicollar _).mdifferentiableAt (by simp)).comp ((0 : ℂ), (0 : ℝ)) h1
  have hseam : {z ∈ Z.graph.figure.1 | z.1 ∈ range (k₁ ∘ W₁.toBordismB.outEnd)} =
      ⋃ i, rod (L i) {1} (lU i) := by
    refine (DecoratedCobordism.figure_seam hg Z.graph hsupp hfst).trans
      ((ribbonsOver_marks X _ lU 0 hseamd).trans (iUnion_congr fun i => ?_))
    refine (rod_comp (Γ' := L i) (φ := fun t => t + 1)
      (fun t ht => (show t = 0 from ht) ▸ hseamd i)
      (fun t ht => by
        obtain rfl : t = 0 := ht
        exact hdL i _ ⟨by norm_num, by norm_num⟩)
      (fun t _ => ⟨1, one_pos, (hasDerivAt_id t).add_const 1⟩) (fun t ht => ?_)).trans
      (congrArg (fun I => rod (L i) I (lU i))
        (show (fun t : ℝ => t + 1) '' {0} = ({1} : Set ℝ) by rw [image_singleton, zero_add]))
    obtain rfl : t = 0 := ht
    have h := ((continuous_fst.prodMk
      (continuous_snd.add (continuous_const (y := (1 : ℝ))))).tendsto'
      ((0 : ℂ), (0 : ℝ)) ((0 : ℂ), (1 : ℝ)) (by simp)).eventually
      (eventually_bicollar_eq_backForthLine hg hq₁ hq₂ i h0)
    filter_upwards [h] with w hw
    exact (congrArg
      (fun t => bicollar W₁.toBordismB W₂.toBordismB k₁ k₂ (t, X.disc i w.1))
      (add_sub_cancel_right w.2 1).symm).trans hw
  -- the columns
  have hsub : arcNhd ⊆ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2 :=
    prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) (by norm_num))
  have hcol₁ : BordismFigure.map k₁
      (Figure.image (𝓡∂ (2 + 1)) (arcChart X a c p₁ (1 / 4) ∘ CGP.UnitBall.flipHeight)
        (columnFigure E)) =
      Figure.image (𝓡∂ (2 + 1)) (arcChart X a c (k₁ ∘ p₁) (1 / 4) ∘ CGP.UnitBall.flipHeight)
        (columnFigure E) :=
    map_arcCocolumn X E (fun p hp => (hq₁.regular_arc p (hsub hp)).mdifferentiableAt (by simp))
      (fun p _ => hk₁ _) fun p _ => by simp only [arcMap]; split_ifs <;> rfl
  have hcol₂ : BordismFigure.map k₂
      (Figure.image (𝓡∂ (2 + 1)) (arcChart X b d p₂ (1 / 4)) (columnFigure E')) =
      Figure.image (𝓡∂ (2 + 1)) (arcChart X b d (k₂ ∘ p₂) (1 / 4)) (columnFigure E') :=
    map_arcColumn X E' (fun p hp => (hq₂.regular_arc p (hsub hp)).mdifferentiableAt (by simp))
      (fun p _ => hk₂ _) fun p _ => by simp only [arcMap]; split_ifs <;> rfl
  -- the parameters in the pieces
  have hfeet₁ : Ico (3 / 4 : ℝ) 1 ⊆ Ioo 0 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hfeet₂ : Ioc (0 : ℝ) (1 / 4) ⊆ Ioo 0 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have e₁ : (fun t : ℝ => t + 1) '' Ioo 0 1 = Ioo 1 2 := by
    rw [image_add_const_Ioo]
    norm_num
  have e₂ : (fun t : ℝ => t + 1) '' Ioc 0 (1 / 4) = Ioc 1 (5 / 4) := by
    rw [image_add_const_Ioc]
    norm_num
  -- the circles of the pieces
  have hr₁ : range G₁.keep = range (G₁.keep ∘ G₁₂.keep) ∪ {b, d} := by
    rw [range_keep_eq_union G₁ G₁₂, hb, hd]
  have hr₂ : range G₂.keep = range (G₁.keep ∘ G₁₂.keep) ∪ {a, c} := by
    rw [range_keep_eq_union G₂ G₂₁, ha, hc]
    exact congrArg (range · ∪ _) (funext fun k => (hk k).symm)
  have hr : (univ : Set U.index) = range (G₁.keep ∘ G₁₂.keep) ∪ ({a, c} ∪ {b, d}) := by
    rw [union_comm {a, c}, ← union_assoc, ← hr₁, G₁.range_keep, compl_union_self]
  have hfst₁ : (W₁.graph.figure.map k₁).1 =
      (⋃ k, rod (L (G₁.keep (G₁₂.keep k))) (Ioo 0 1) (lU (G₁.keep (G₁₂.keep k)))) ∪
        (rod (L b) (Ioo 0 1) (lU b) ∪ rod (L d) (Ioo 0 1) (lU d)) ∪
        (rod (L a) (Ico (3 / 4) 1) (lU a) ∪ rod (L c) (Ico (3 / 4) 1) (lU c)) ∪
      (Figure.image (𝓡∂ (2 + 1)) (arcChart X a c (k₁ ∘ p₁) (1 / 4) ∘ CGP.UnitBall.flipHeight)
        (columnFigure E)).1 := by
    have hv : ∀ (K : Set U.index) (I : Set ℝ), I ⊆ Ioo 0 1 →
        (verticalPart ((fun i => X.mark i (lU i)) '' K) I fun t x => p₁ (x, 1 - t)).1 =
          ⋃ i ∈ K, rod (discCoord X i fun x => p₁ (x.1, 1 - x.2)) I (lU i) := fun K I hI =>
      verticalPart_marks X (fun x => p₁ (x.1, 1 - x.2)) K lU I fun i _ t ht => hd₁ i t (hI ht)
    rw [hfig₁, cohandleFigure, ← hcol₁, ← image_pair (fun i => X.mark i (lU i))]
    refine Eq.trans (image_union _ _ _) (congrArg (· ∪ _) ?_)
    refine Eq.trans (image_union _ _ _) (congrArg₂ (· ∪ ·) ?_ ?_)
    · rw [hv _ _ Subset.rfl, hr₁, biUnion_union, biUnion_range, biUnion_insert, biUnion_singleton,
        image_union, image_union, image_iUnion, hA₁ _ Subset.rfl, hA₁ _ Subset.rfl]
      exact congrArg (· ∪ _) (iUnion_congr fun k => hA₁ _ Subset.rfl _ _)
    · rw [hv _ _ hfeet₁, biUnion_insert, biUnion_singleton, image_union, hA₁ _ hfeet₁,
        hA₁ _ hfeet₁]
  have hfst₂ : (W₂.graph.figure.map k₂).1 =
      (⋃ k, rod (L (G₁.keep (G₁₂.keep k))) (Ioo 1 2) (lU (G₁.keep (G₁₂.keep k)))) ∪
        (rod (L a) (Ioo 1 2) (lU a) ∪ rod (L c) (Ioo 1 2) (lU c)) ∪
        (rod (L b) (Ioc 1 (5 / 4)) (lU b) ∪ rod (L d) (Ioc 1 (5 / 4)) (lU d)) ∪
      (Figure.image (𝓡∂ (2 + 1)) (arcChart X b d (k₂ ∘ p₂) (1 / 4)) (columnFigure E')).1 := by
    rw [hfig₂, handleFigure, ← hcol₂, ← image_pair (fun i => X.mark i (lU i))]
    refine Eq.trans (image_union _ _ _) (congrArg (· ∪ _) ?_)
    refine Eq.trans (image_union _ _ _) (congrArg₂ (· ∪ ·) ?_ ?_)
    · rw [verticalPart_marks X p₂ _ lU _ fun i _ t ht => hd₂ i t ht, hr₂, biUnion_union,
        biUnion_range, biUnion_insert, biUnion_singleton, image_union, image_union, image_iUnion,
        hA₂ _ Subset.rfl, hA₂ _ Subset.rfl, e₁]
      exact congrArg (· ∪ _) (iUnion_congr fun k => by rw [comp_apply, hA₂ _ Subset.rfl, e₁])
    · rw [verticalPart_marks X p₂ _ lU _ fun i _ t ht => hd₂ i t (hfeet₂ ht), biUnion_insert,
        biUnion_singleton, image_union, hA₂ _ hfeet₂, hA₂ _ hfeet₂, e₂]
  refine Prod.ext ?_ ?_
  · have hsep : Z.graph.figure.1 =
        {z ∈ Z.graph.figure.1 | z.1 ∉ range (k₁ ∘ W₁.toBordismB.outEnd)} ∪
          {z ∈ Z.graph.figure.1 | z.1 ∈ range (k₁ ∘ W₁.toBordismB.outEnd)} := by
      ext z
      simp only [mem_union, mem_ofPred_eq]
      tauto
    have hl : ∀ (i : U.index) (W : C), rod (L i) (Ioo 0 2) W =
        rod (L i) (Ioo 0 1) W ∪ rod (L i) {1} W ∪ rod (L i) (Ioo 1 2) W := fun i W => by
      rw [← rod_union, ← rod_union, Ioo_union_right zero_lt_one,
        Ioc_union_Ioo_eq_Ioo zero_le_one one_lt_two]
    have hlo : ∀ (i : U.index) (W : C), rod (L i) (Ioc 0 (5 / 4)) W =
        rod (L i) (Ioo 0 1) W ∪ rod (L i) {1} W ∪ rod (L i) (Ioc 1 (5 / 4)) W := fun i W => by
      rw [← rod_union, ← rod_union, Ioo_union_right zero_lt_one,
        Ioc_union_Ioc_eq_Ioc zero_le_one (by norm_num)]
    have hhi : ∀ (i : U.index) (W : C), rod (L i) (Ico (3 / 4) 2) W =
        rod (L i) (Ico (3 / 4) 1) W ∪ rod (L i) {1} W ∪ rod (L i) (Ioo 1 2) W := fun i W => by
      rw [← rod_union, ← rod_union, Ico_union_right (by norm_num),
        Icc_union_Ioo_eq_Ico (by norm_num) one_lt_two]
    have hs : (⋃ i, rod (L i) {1} (lU i)) =
        (⋃ k, rod (L (G₁.keep (G₁₂.keep k))) {1} (lU (G₁.keep (G₁₂.keep k)))) ∪
          ((rod (L a) {1} (lU a) ∪ rod (L c) {1} (lU c)) ∪
            (rod (L b) {1} (lU b) ∪ rod (L d) {1} (lU d))) := by
      rw [← biUnion_univ, hr, biUnion_union, biUnion_union, biUnion_range, biUnion_insert,
        biUnion_singleton, biUnion_insert, biUnion_singleton]
      rfl
    rw [hsep, hseam, hfst, hfst₁, hfst₂, hs]
    change _ = ((⋃ k, rod (L (G₁.keep (G₁₂.keep k))) (Ioo 0 2) (lU (G₁.keep (G₁₂.keep k)))) ∪
      (rod (L b) (Ioc 0 (5 / 4)) (lU b) ∪ rod (L d) (Ioc 0 (5 / 4)) (lU d)) ∪
      (rod (L a) (Ico (3 / 4) 2) (lU a) ∪ rod (L c) (Ico (3 / 4) 2) (lU c))) ∪
      (Figure.image (𝓡∂ (2 + 1)) (arcChart X a c (k₁ ∘ p₁) (1 / 4) ∘ CGP.UnitBall.flipHeight)
        (columnFigure E)).1 ∪
      (Figure.image (𝓡∂ (2 + 1)) (arcChart X b d (k₂ ∘ p₂) (1 / 4)) (columnFigure E')).1
    rw [iUnion_congr fun k => hl (G₁.keep (G₁₂.keep k)) _, iUnion_union_distrib,
      iUnion_union_distrib, hlo, hlo, hhi, hhi]
    ac_rfl
  · have key : ∀ {M : Type} [TopologicalSpace M]
        [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] (f : M → Z.toBordismB.carrier)
        (A A' A'' : BordismFigure C M), A.2 = ∅ → A'.2 = ∅ →
        (BordismFigure.map f (A ⊔ A' ⊔ A'')).2 = (BordismFigure.map f A'').2 :=
      fun f A A' A'' h h' => by
        change (fun w => (f ∘ w.1, w.2)) '' (A.2 ∪ A'.2 ∪ A''.2) = _
        rw [h, h', empty_union, empty_union]
        rfl
    rw [hsnd, hfig₁, hfig₂, cohandleFigure, handleFigure]
    refine (congrArg₂ (· ∪ ·) (key _ _ _ _ rfl rfl) (key _ _ _ _ rfl rfl)).trans ?_
    rw [hcol₁, hcol₂]
    exact congrArg (· ∪ _) (empty_union _).symm

end BordismPresentation.ModularFunctor

end
