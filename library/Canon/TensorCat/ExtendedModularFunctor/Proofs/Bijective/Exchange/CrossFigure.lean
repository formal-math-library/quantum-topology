/-
The figure of a handle cobordism followed by a reversed one.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.SeamFigure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.Lines
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.CompositeFigure

/-!
# A handle followed by a reversed handle

In the gluing of a handle cobordism and a reversed handle cobordism along their glued surface each
circle of that surface has a line up through the first piece and down through the second.  The
figure consists of the ribbons on these lines, the short ribbons at the feet and the two columns.

## Main definitions

* `BordismPresentation.ModularFunctor.crossLine`: the lines through both pieces.

## Main results

* `BordismPresentation.ModularFunctor.regular_crossLine`.
* `BordismPresentation.ModularFunctor.figure_handle_cohandle`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Manifold
open CGP.UnitBall (flipHeight)

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S S' T : ParametrizedSurface} {a b : S.index} {a' b' : S'.index}
  {G : Gluing S a b T} {G' : Gluing S' a' b' T} {X : SmoothModel S} {X' : SmoothModel S'}
  {Y : SmoothModel T}

/-- The coordinates about the line over the circle `k` of the glued surface: those of `Q` up to
the height `1`, then those of `Q'`. -/
def crossLine {Z : Type*} (G : Gluing S a b T) (G' : Gluing S' a' b' T) (X : SmoothModel S)
    (X' : SmoothModel S') (Q : X.surface.carrier × ℝ → Z) (Q' : X'.surface.carrier × ℝ → Z)
    (k : T.index) : ℂ × ℝ → Z :=
  joinLine (discCoord X (G.keep k) Q) (discCoord X' (G'.keep k) Q')

section Space

variable {B : BordismB X.surface Y.surface} {B' : BordismB Y.surface X'.surface}
  {Z : BordismB X.surface X'.surface} {j : B.carrier → Z.carrier} {j' : B'.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier}
  {q' : X'.surface.carrier × ℝ → B'.carrier}
  (hg : BordismB.IsGluing B B' Z j j') (hq : IsHandleMap G X Y B q (1 / 4))
  (hq' : IsHandleMap G' X' Y (BordismB.reverse B') q' (1 / 4))

include hg hq hq'

/-- Near the seam the coordinates about the lines are the two-sided collar. -/
theorem eventually_bicollar_eq_crossLine (k : T.index) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (1 / 4)) :
    ∀ᶠ w in 𝓝 (z, (1 : ℝ)), bicollar B B' j j' (w.2 - 1, Y.disc k w.1) =
      crossLine G G' X X' (j ∘ q) (j' ∘ fun x => q' (x.1, 1 - x.2)) k w := by
  obtain ⟨ε, hε, h₁⟩ := hq.eq_outCollar
  obtain ⟨ε', hε', h₂⟩ := hq'.eq_outCollar
  filter_upwards [(isOpen_ball.prod (isOpen_Ioo (a := 1 - min ε 1) (b := 1 + min ε' 1))).mem_nhds
    (show (z, (1 : ℝ)) ∈ _ from ⟨hz, by linarith [lt_min hε one_pos],
      by linarith [lt_min hε' one_pos]⟩)] with w hw
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have e₁ := min_le_left ε 1
  have e₂ := min_le_left ε' 1
  rcases le_or_gt w.2 1 with h | h
  · have e := h₁ k w.1 hw1 (1 - w.2) ⟨by linarith, by linarith⟩
    rw [sub_sub_cancel] at e
    rw [crossLine, joinLine, if_pos h, IsGluing.bicollar_of_nonpos (by linarith), neg_sub]
    exact congrArg j e.symm
  · have e := h₂ k w.1 hw1 (w.2 - 1) ⟨by linarith, by linarith⟩
    rw [crossLine, joinLine, if_neg (not_le.2 h), hg.bicollar_of_nonneg (by linarith)]
    exact congrArg j' e.symm

/-- The coordinates about the lines through both pieces are regular. -/
theorem regular_crossLine (k : T.index) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      (crossLine G G' X X' (j ∘ q) (j' ∘ fun x => q' (x.1, 1 - x.2)) k) p := by
  obtain ⟨z, H⟩ := p
  obtain ⟨hz, hH0, hH2⟩ := hp
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
  rcases lt_trichotomy H 1 with hH | rfl | hH
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
        (hq.regular_disc (G.keep k) (p := (z, H)) ⟨hz, hH0, hH⟩)
        (hg.isLocalDiffeomorphAt_left _ fun h => ?_)) ?_
    · obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h
      exact hq.disc_notMem_range_outEnd hz1 ⟨hH0.le, hH.le⟩ (Or.inl hH) ⟨y, hy.symm⟩
    · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
        (show (z, H).2 < (1 : ℝ) from hH)] with p hp
      exact (if_pos (le_of_lt hp)).symm
  · have hL : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun p : ℂ × ℝ => (p.2 - 1, Y.disc k p.1)) (z, 1) := by
      have h0 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
          (fun p : ℂ × ℝ => (p.2 - 1, p.1)) (z, 1) :=
        ({ toFun := fun p => (p.2 - 1, p.1)
           invFun := fun p => (p.2, p.1 + 1)
           left_inv := fun p => Prod.ext rfl (sub_add_cancel p.2 1)
           right_inv := fun p => Prod.ext (add_sub_cancel_right p.1 1) rfl
           contMDiff_toFun := ((contDiff_snd.sub contDiff_const).contMDiff).prodMk
             contDiff_fst.contMDiff
           contMDiff_invFun := contMDiff_snd.prodMk_space
             ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst) } :
          (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)⟯ (ℝ × ℂ)).isLocalDiffeomorph _
      exact IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Y.surface.carrier)
        (g := Prod.map id (Y.disc k)) h0
        (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap
          (Y.smooth k z (ball_subset_ball (by norm_num) hz)))
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier hL
        (g := bicollar B B' j j')
        (by rw [sub_self]; exact hg.isLocalDiffeomorphAt_bicollar (Y.disc k z)))
      (eventually_bicollar_eq_crossLine hg hq hq' k hz)
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
        ((liftDiffeo (-1)).isLocalDiffeomorph (z, H))
        (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
          (hq'.regular_discCoord_down (G'.keep k) (p := (z, H + -1)) ⟨hz, by linarith, by linarith⟩)
          (hg.isLocalDiffeomorphAt_right _ fun h => ?_))) ?_
    · obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h
      exact hq'.disc_notMem_range_outEnd hz1 (t := 1 - (H + -1))
        ⟨by linarith, by linarith⟩ (Or.inl (by linarith)) ⟨y, hy.symm⟩
    · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show (1 : ℝ) < (z, H).2 from hH)] with p hp
      exact (if_neg (not_le.2 hp)).symm

end Space

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {lS : S.index → C} {lS' : S'.index → C} {l : T.index → C} {V V' P P' : C}
  {E : RibbonDiagramB C (.of (V, true)) (.of (V', false))}
  {E' : RibbonDiagramB C (.of (P', false)) (.of (P, true))}
  {W : DecoratedCobordism (X.decorate lS) (Y.decorate l)}
  {W' : DecoratedCobordism (Y.decorate l) (X'.decorate lS')}
  {Z : DecoratedCobordism (X.decorate lS) (X'.decorate lS')}
  {j : W.toBordismB.carrier → Z.toBordismB.carrier}
  {j' : W'.toBordismB.carrier → Z.toBordismB.carrier}
  {q : X.surface.carrier × ℝ → W.toBordismB.carrier}
  {q' : X'.surface.carrier × ℝ → W'.toBordismB.carrier}

/-- **The figure of a handle followed by a reversed handle.** -/
theorem figure_handle_cohandle (hq : IsHandleMap G X Y W.toBordismB q (1 / 4))
    (hfig : W.graph.figure = handleFigure X a b q (range G.keep) lS (1 / 4) E)
    (hq' : IsHandleMap G' X' Y (BordismB.reverse W'.toBordismB) q' (1 / 4))
    (hfig' : W'.graph.figure = cohandleFigure X' a' b' q' (range G'.keep) lS' (1 / 4) E')
    (hV : lS a = V) (hV' : lS b = V') (hP : lS' a' = P) (hP' : lS' b' = P')
    (hl : ∀ k, lS (G.keep k) = l k) (hl' : ∀ k, lS' (G'.keep k) = l k)
    (hg : BordismB.IsGluing W.toBordismB W'.toBordismB Z.toBordismB j j')
    (hsupp : Z.graph.support = j '' W.graph.support ∪ j' '' W'.graph.support)
    (hfst : {z ∈ Z.graph.figure.1 | z.1 ∉ range (j ∘ W.toBordismB.outEnd)} =
      (W.graph.figure.map j).1 ∪ (W'.graph.figure.map j').1)
    (hsnd : Z.graph.figure.2 = (W.graph.figure.map j).2 ∪ (W'.graph.figure.map j').2) :
    Z.graph.figure =
      (((⋃ k, rod (crossLine G G' X X' (j ∘ q) (j' ∘ fun x => q' (x.1, 1 - x.2)) k) (Ioo 0 2)
          (l k)) ∪
        (rod (discCoord X a (j ∘ q)) (Ioc 0 (1 / 4)) V ∪
          rod (discCoord X b (j ∘ q)) (Ioc 0 (1 / 4)) V') ∪
        (rod (discCoord X' a' (j' ∘ fun x => q' (x.1, 1 - x.2))) (Ico (3 / 4) 1) P ∪
          rod (discCoord X' b' (j' ∘ fun x => q' (x.1, 1 - x.2))) (Ico (3 / 4) 1) P')), ∅) ⊔
      Figure.image (𝓡∂ (2 + 1)) (arcChart X a b (j ∘ q) (1 / 4)) (columnFigure E) ⊔
      Figure.image (𝓡∂ (2 + 1)) (arcChart X' a' b' (j' ∘ q') (1 / 4) ∘ flipHeight)
        (columnFigure E') := by
  subst hV hV' hP hP'
  set L : T.index → ℂ × ℝ → Z.toBordismB.carrier :=
    fun k => crossLine G G' X X' (j ∘ q) (j' ∘ fun x => q' (x.1, 1 - x.2)) k with hLdef
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4) := mem_ball_self (by norm_num)
  have hj : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w := fun w =>
    (hg.contMDiff_left w).mdifferentiableAt (by simp)
  have hj' : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j' w := fun w =>
    (hg.contMDiff_right w).mdifferentiableAt (by simp)
  have hd : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (discCoord X i q) (0, t) := fun i t ht =>
    (hq.regular_disc i (p := ((0 : ℂ), t)) ⟨h0, ht⟩).mdifferentiableAt (by simp)
  have hd' : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (discCoord X' i fun x => q' (x.1, 1 - x.2))
        (0, t) := fun i t ht =>
    (hq'.regular_discCoord_down i (p := ((0 : ℂ), t)) ⟨h0, ht⟩).mdifferentiableAt (by simp)
  have hdL : ∀ k, ∀ H ∈ Ioo (0 : ℝ) 2,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (L k) (0, H) := fun k H hH =>
    (regular_crossLine hg hq hq' k (p := ((0 : ℂ), H)) ⟨h0, hH⟩).mdifferentiableAt (by simp)
  have hnhd : ∀ t ∈ Ioo (0 : ℝ) 1,
      ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝 ((0 : ℂ), t) := fun t ht =>
    (isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨h0, ht⟩
  have hlow : Ioc (0 : ℝ) (1 / 4) ⊆ Ioo 0 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hhigh : Ico (3 / 4 : ℝ) 1 ⊆ Ioo 0 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  -- the ribbons of the first piece
  have hA : ∀ (i : S.index) (I : Set ℝ), I ⊆ Ioo 0 1 → ∀ V : C,
      (fun z => (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Z.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord X i q) I V = rod (discCoord X i (j ∘ q)) I V := fun i I hI V => by
    rw [image_rod (Γ' := discCoord X i (j ∘ q)) (φ := id) (fun t _ => hj _)
      (fun t ht => hd i t (hI ht))
      (fun t ht => (hj _).comp ((0 : ℂ), t) (hd i t (hI ht)))
      (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩) fun t _ => Eventually.of_forall fun _ => rfl,
      image_id]
  have hA' : ∀ (i : S'.index) (I : Set ℝ), I ⊆ Ioo 0 1 → ∀ V : C,
      (fun z => (⟨j' z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j' z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j' z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Z.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord X' i fun x => q' (x.1, 1 - x.2)) I V =
      rod (discCoord X' i (j' ∘ fun x => q' (x.1, 1 - x.2))) I V := fun i I hI V => by
    rw [image_rod (Γ' := discCoord X' i (j' ∘ fun x => q' (x.1, 1 - x.2))) (φ := id)
      (fun t _ => hj' _) (fun t ht => hd' i t (hI ht))
      (fun t ht => (hj' _).comp ((0 : ℂ), t) (hd' i t (hI ht)))
      (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩) fun t _ => Eventually.of_forall fun _ => rfl,
      image_id]
  -- the lines
  have hK : ∀ k, rod (discCoord X (G.keep k) (j ∘ q)) (Ioo 0 1) (l k) =
      rod (L k) (Ioo 0 1) (l k) := fun k => by
    rw [rod_comp (Γ := discCoord X (G.keep k) (j ∘ q)) (Γ' := L k) (φ := id)
      (fun t ht => (hj _).comp ((0 : ℂ), t) (hd _ t ht))
      (fun t ht => hdL k t ⟨ht.1, by linarith [ht.2]⟩)
      (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩)
      fun t ht => eventually_of_mem (hnhd t ht) fun w hw => (if_pos hw.2.2.le).symm, image_id]
  have hK' : ∀ k, rod (discCoord X' (G'.keep k) (j' ∘ fun x => q' (x.1, 1 - x.2))) (Ioo 0 1)
      (l k) = rod (L k) (Ioo 1 2) (l k) := fun k => by
    rw [rod_comp (Γ := discCoord X' (G'.keep k) (j' ∘ fun x => q' (x.1, 1 - x.2))) (Γ' := L k)
      (φ := fun t => t + 1)
      (fun t ht => (hj' _).comp ((0 : ℂ), t) (hd' _ t ht))
      (fun t ht => hdL k _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t _ => ⟨1, one_pos, (hasDerivAt_id t).add_const 1⟩)
      fun t ht => eventually_of_mem (hnhd t ht) fun w hw => ?_,
      image_add_const_Ioo, show (0 : ℝ) + 1 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
    refine Eq.trans ?_ (if_neg (not_le.2 (show 1 < w.2 + 1 by linarith [hw.2.1]))).symm
    exact congrArg (fun t => discCoord X' (G'.keep k) (j' ∘ fun x => q' (x.1, 1 - x.2)) (w.1, t))
      (add_sub_cancel_right w.2 1).symm
  -- the seam
  have hseamd : ∀ k, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
      (fun p => bicollar W.toBordismB W'.toBordismB j j' (p.2, Y.disc k p.1)) (0, 0) :=
    fun k => by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2))
        (fun p : ℂ × ℝ => (p.2, Y.disc k p.1)) ((0 : ℂ), (0 : ℝ)) :=
      differentiableAt_snd.mdifferentiableAt.prodMk
        (MDifferentiableAt.comp (g := Y.disc k) (f := Prod.fst) ((0 : ℂ), (0 : ℝ))
          ((Y.isLocalDiffeomorphAt_disc k
            (mem_ball_self (by norm_num) : (0 : ℂ) ∈ _)).mdifferentiableAt (by simp))
          differentiableAt_fst.mdifferentiableAt)
    exact ((hg.contMDiff_bicollar _).mdifferentiableAt (by simp)).comp ((0 : ℂ), (0 : ℝ)) h1
  have hseam : {z ∈ Z.graph.figure.1 | z.1 ∈ range (j ∘ W.toBordismB.outEnd)} =
      ⋃ k, rod (L k) {1} (l k) := by
    refine (DecoratedCobordism.figure_seam hg Z.graph hsupp hfst).trans
      ((ribbonsOver_marks Y _ l 0 hseamd).trans (iUnion_congr fun k => ?_))
    refine (rod_comp (Γ' := L k) (φ := fun t => t + 1)
      (fun t ht => (show t = 0 from ht) ▸ hseamd k)
      (fun t ht => by
        obtain rfl : t = 0 := ht
        exact hdL k _ ⟨by norm_num, by norm_num⟩)
      (fun t _ => ⟨1, one_pos, (hasDerivAt_id t).add_const 1⟩) (fun t ht => ?_)).trans
      (congrArg (fun I => rod (L k) I (l k))
        (show (fun t : ℝ => t + 1) '' {0} = ({1} : Set ℝ) by rw [image_singleton, zero_add]))
    obtain rfl : t = 0 := ht
    have h := ((continuous_fst.prodMk
      (continuous_snd.add (continuous_const (y := (1 : ℝ))))).tendsto'
      ((0 : ℂ), (0 : ℝ)) ((0 : ℂ), (1 : ℝ)) (by simp)).eventually
      (eventually_bicollar_eq_crossLine hg hq hq' k h0)
    filter_upwards [h] with w hw
    exact (congrArg
      (fun t => bicollar W.toBordismB W'.toBordismB j j' (t, Y.disc k w.1))
      (add_sub_cancel_right w.2 1).symm).trans hw
  -- the columns
  have hsub : arcNhd ⊆ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2 :=
    prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) (by norm_num))
  have hcol : BordismFigure.map j
      (Figure.image (𝓡∂ (2 + 1)) (arcChart X a b q (1 / 4)) (columnFigure E)) =
      Figure.image (𝓡∂ (2 + 1)) (arcChart X a b (j ∘ q) (1 / 4)) (columnFigure E) :=
    map_arcColumn X E (fun p hp => (hq.regular_arc p (hsub hp)).mdifferentiableAt (by simp))
      (fun p _ => hj _) fun p _ => apply_ite j _ _ _
  have hcol' : BordismFigure.map j'
      (Figure.image (𝓡∂ (2 + 1)) (arcChart X' a' b' q' (1 / 4) ∘ flipHeight) (columnFigure E')) =
      Figure.image (𝓡∂ (2 + 1)) (arcChart X' a' b' (j' ∘ q') (1 / 4) ∘ flipHeight)
        (columnFigure E') :=
    map_arcCocolumn X' E' (fun p hp => (hq'.regular_arc p (hsub hp)).mdifferentiableAt (by simp))
      (fun p _ => hj' _) fun p _ => apply_ite j' _ _ _
  -- the pieces
  have hfeet : ({X.mark a (lS a), X.mark b (lS b)} : Set _) =
      (fun i => X.mark i (lS i)) '' {a, b} := by rw [image_pair]
  have hfeet' : ({X'.mark a' (lS' a'), X'.mark b' (lS' b')} : Set _) =
      (fun i => X'.mark i (lS' i)) '' {a', b'} := by rw [image_pair]
  have hfst₁ : (W.graph.figure.map j).1 = (⋃ k, rod (L k) (Ioo 0 1) (l k)) ∪
      (rod (discCoord X a (j ∘ q)) (Ioc 0 (1 / 4)) (lS a) ∪
        rod (discCoord X b (j ∘ q)) (Ioc 0 (1 / 4)) (lS b)) ∪
      (Figure.image (𝓡∂ (2 + 1)) (arcChart X a b (j ∘ q) (1 / 4)) (columnFigure E)).1 := by
    rw [hfig, handleFigure, hfeet, ← hcol]
    refine Eq.trans (image_union _ _ _) (congrArg (· ∪ _) ?_)
    refine Eq.trans (image_union _ _ _) (congrArg₂ (· ∪ ·) ?_ ?_)
    · rw [verticalPart_marks X q _ lS _ fun i _ t ht => hd i t ht, biUnion_range, image_iUnion]
      exact iUnion_congr fun k => by rw [hA _ _ Subset.rfl, hl, hK]
    · rw [verticalPart_marks X q _ lS _ fun i _ t ht => hd i t (hlow ht), biUnion_insert,
        biUnion_singleton, image_union, hA _ _ hlow, hA _ _ hlow]
  have hfst₂ : (W'.graph.figure.map j').1 = (⋃ k, rod (L k) (Ioo 1 2) (l k)) ∪
      (rod (discCoord X' a' (j' ∘ fun x => q' (x.1, 1 - x.2))) (Ico (3 / 4) 1) (lS' a') ∪
        rod (discCoord X' b' (j' ∘ fun x => q' (x.1, 1 - x.2))) (Ico (3 / 4) 1) (lS' b')) ∪
      (Figure.image (𝓡∂ (2 + 1)) (arcChart X' a' b' (j' ∘ q') (1 / 4) ∘ flipHeight)
        (columnFigure E')).1 := by
    rw [hfig', cohandleFigure, hfeet', ← hcol']
    refine Eq.trans (image_union _ _ _) (congrArg (· ∪ _) ?_)
    refine Eq.trans (image_union _ _ _) (congrArg₂ (· ∪ ·) ?_ ?_)
    · rw [verticalPart_marks X' (fun x => q' (x.1, 1 - x.2)) _ lS' _ fun i _ t ht => hd' i t ht,
        biUnion_range, image_iUnion]
      exact iUnion_congr fun k => by rw [hA' _ _ Subset.rfl, hl', hK']
    · rw [verticalPart_marks X' (fun x => q' (x.1, 1 - x.2)) _ lS' _
        fun i _ t ht => hd' i t (hhigh ht), biUnion_insert,
        biUnion_singleton, image_union, hA' _ _ hhigh, hA' _ _ hhigh]
  refine Prod.ext ?_ ?_
  · have hsep : Z.graph.figure.1 =
        {z ∈ Z.graph.figure.1 | z.1 ∉ range (j ∘ W.toBordismB.outEnd)} ∪
          {z ∈ Z.graph.figure.1 | z.1 ∈ range (j ∘ W.toBordismB.outEnd)} := by
      ext z
      simp only [mem_union, mem_ofPred_eq]
      tauto
    rw [hsep, hseam, hfst, hfst₁, hfst₂]
    show _ = ((((_ : Set _) ∪ (_ ∪ _)) ∪ (_ ∪ _)) ∪ _) ∪ _
    have hl3 : (⋃ k, rod (L k) (Ioo 0 2) (l k)) = (⋃ k, rod (L k) (Ioo 0 1) (l k)) ∪
        (⋃ k, rod (L k) {1} (l k)) ∪ ⋃ k, rod (L k) (Ioo 1 2) (l k) := by
      rw [← iUnion_union_distrib, ← iUnion_union_distrib]
      refine iUnion_congr fun k => ?_
      rw [← rod_union, ← rod_union, Ioo_union_right zero_lt_one,
        Ioc_union_Ioo_eq_Ioo zero_le_one one_lt_two]
    rw [hl3]
    ac_rfl
  · rw [hsnd, hfig, hfig', handleFigure, cohandleFigure]
    show (BordismFigure.map j _).2 ∪ (BordismFigure.map j' _).2 = (∅ ∪ _) ∪ _
    rw [← hcol, ← hcol', empty_union]
    show _ '' ((∅ ∪ ∅) ∪ _) ∪ _ '' ((∅ ∪ ∅) ∪ _) = _
    simp only [empty_union]
    rfl

end BordismPresentation.ModularFunctor

end
