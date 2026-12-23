/-
The exchange homeomorphism along the graph.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.Ends
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.Lines

/-!
# The exchange homeomorphism along the graph

The exchange homeomorphism is regular along the lines and the two arcs, and carries the graph of
the reversed handle followed by the handle onto that of the handle followed by the reversed handle.

## Main results

* `BordismPresentation.ModularFunctor.ExchangeData.map_figure`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The height over the axis of a fold has positive derivative. -/
theorem exists_hasDerivAt_axisHeight (s : ℝ) : ∃ k > (0 : ℝ), HasDerivAt axisHeight k s := by
  have hw : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨k, hk, hk'⟩ := exists_hasDerivAt_shiftUp (l := 13 / 16) hw (axisHeight s)
  exact ⟨k⁻¹, inv_pos.2 hk, hk'.of_local_left_inverse
    contDiff_axisHeight.continuous.continuousAt hk.ne'
    (Eventually.of_forall fun y => (shiftIso (13 / 16) hw).apply_symm_apply y)⟩

/-- The height over the axis carries `[3/4, 2)` onto `[3/4, 1)`. -/
theorem image_axisHeight : axisHeight '' Ico (3 / 4 : ℝ) 2 = Ico (3 / 4) 1 := by
  show (shiftIso (13 / 16) (show (0 : ℝ) < 1 / 16 by norm_num)).symm '' Ico (3 / 4 : ℝ) 2 = _
  rw [OrderIso.image_Ico]
  show Ico (axisHeight (3 / 4)) (axisHeight 2) = _
  rw [axisHeight_of_le (by norm_num), axisHeight_two]

/-- The turned height carries `(0, 5/4]` onto `(0, 1/4]`. -/
theorem image_turnedHeight :
    (fun s => 1 - axisHeight (2 - s)) '' Ioc (0 : ℝ) (5 / 4) = Ioc 0 (1 / 4) := by
  rw [show (fun s => 1 - axisHeight (2 - s)) '' Ioc (0 : ℝ) (5 / 4) =
      (fun t => 1 - t) '' (axisHeight '' ((fun s => 2 - s) '' Ioc (0 : ℝ) (5 / 4))) by
        rw [image_image, image_image],
    image_const_sub_Ioc, show (2 : ℝ) - 5 / 4 = 3 / 4 by norm_num, sub_zero, image_axisHeight,
    image_const_sub_Ico]
  norm_num

/-- The change of the height on the lines over the feet of the reversed handle. -/
def axisLine : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) :=
  (heightDiffeo (13 / 16) (show (0 : ℝ) < 1 / 16 by norm_num)).symm

/-- The change of the height on the lines over the feet of the handle. -/
def turnedLine : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) :=
  ((lineFlip.trans (liftDiffeo 1)).trans axisLine).trans lineFlip

/-- The values of the change of the height on the lines over the feet of the handle. -/
theorem turnedLine_apply (p : ℂ × ℝ) : turnedLine p = (p.1, 1 - axisHeight (2 - p.2)) := by
  show (p.1, 1 - axisHeight (1 - p.2 + 1)) = _
  rw [show 1 - p.2 + 1 = 2 - p.2 by ring]

variable {U S₁ S₂ T : ParametrizedSurface} {a c b d : U.index} {b₁ d₁ : S₁.index}
  {a₂ c₂ : S₂.index} {G₁ : Gluing U a c S₁} {G₁₂ : Gluing S₁ b₁ d₁ T} {G₂ : Gluing U b d S₂}
  {G₂₁ : Gluing S₂ a₂ c₂ T} {X : SmoothModel U} {X₁ Y₁ : SmoothModel S₁}
  {X₂ Y₂ : SmoothModel S₂} {Y : SmoothModel T}
  {B₁ : BordismB X.surface Y₁.surface} {B₂ : BordismB X.surface Y₂.surface}
  {B₁₂ : BordismB X₁.surface Y.surface} {B₂₁ : BordismB X₂.surface Y.surface}
  {Z : BordismB Y₁.surface Y₂.surface} {Z' : BordismB X₁.surface X₂.surface}
  {k₁ : B₁.carrier → Z.carrier} {k₂ : B₂.carrier → Z.carrier}
  {j₁ : B₁₂.carrier → Z'.carrier} {j₂ : B₂₁.carrier → Z'.carrier}
  {p₁ : X.surface.carrier × ℝ → B₁.carrier} {p₂ : X.surface.carrier × ℝ → B₂.carrier}
  {q₁ : X₁.surface.carrier × ℝ → B₁₂.carrier} {q₂ : X₂.surface.carrier × ℝ → B₂₁.carrier}
  {D : U.index → ℂ → U.surface.carrier} {F : Z.carrier → Z'.carrier}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {V V' P P' : C}

/-- A point of the heights of an arc away from the feet is off the incoming end. -/
theorem IsHandleMap.arcMap_notMem_range_inEnd {S : ParametrizedSurface} {e e' : S.index}
    {S' : ParametrizedSurface} {G : Gluing S e e' S'} {X : SmoothModel S} {Y : SmoothModel S'}
    {B : BordismB X.surface Y.surface} {q : X.surface.carrier × ℝ → B.carrier} {r : ℝ}
    (hq : IsHandleMap G X Y B q r) {p : ℂ × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 2) :
    arcMap X e e' q p ∉ range B.inEnd := by
  simp only [arcMap]
  split_ifs with h
  · exact hq.notMem_range_inEnd (p := (_, p.2)) ⟨hp.1, h⟩
  · exact hq.notMem_range_inEnd (p := (_, 2 - p.2))
      ⟨by linarith [hp.2], by linarith [not_le.1 h]⟩

/-- A point of an arc near the axis is off the outgoing end. -/
theorem IsHandleMap.arcMap_notMem_range_outEnd {S : ParametrizedSurface} {e e' : S.index}
    {S' : ParametrizedSurface} {G : Gluing S e e' S'} {X : SmoothModel S} {Y : SmoothModel S'}
    {B : BordismB X.surface Y.surface} {q : X.surface.carrier × ℝ → B.carrier} {r : ℝ}
    (hq : IsHandleMap G X Y B q r) {p : ℂ × ℝ} (hz : p.1 ∈ ball (0 : ℂ) 1)
    (hp : p.2 ∈ Ioo (0 : ℝ) 2) : arcMap X e e' q p ∉ range B.outEnd := by
  have he : e ∉ range G.keep ∧ e' ∉ range G.keep :=
    ⟨by rintro ⟨j, hj⟩; exact (keep_ne_glued G j).1 hj,
      by rintro ⟨j, hj⟩; exact (keep_ne_glued G j).2 hj⟩
  simp only [arcMap]
  split_ifs with h
  · exact hq.disc_notMem_range_outEnd hz ⟨hp.1.le, h⟩ (Or.inr he.1)
  · exact hq.disc_notMem_range_outEnd
      (mem_ball_zero_iff.2 ((norm_seamReflection _).trans_lt (mem_ball_zero_iff.1 hz)))
      ⟨by linarith [hp.2], by linarith [not_le.1 h]⟩ (Or.inr he.2)

namespace ExchangeData

variable (h : ExchangeData G₁ G₁₂ G₂ G₂₁ D k₁ k₂ j₁ j₂ p₁ p₂ q₁ q₂ (1 / 4))
  (hF : ∀ x, ∀ s ∈ Icc (0 : ℝ) 2, F (backForth (k₁ ∘ p₁) (k₂ ∘ p₂) (x, s)) =
    foldedMap G₁ G₂ D X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) (x, s))
  (hL : ∀ i, ∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ)
    (𝓡∂ (2 + 1)) ∞ (discCoord X i (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))) p)
  (hC : ∀ k, ∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ)
    (𝓡∂ (2 + 1)) ∞
      (crossLine G₁₂ G₂₁ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ fun x => q₂ (x.1, 1 - x.2)) k) p)

include h

/-- The lines over the feet of the handle of the second space are regular. -/
theorem regular_footUp (j : S₁.index) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (discCoord X₁ j (j₁ ∘ q₁)) p :=
  IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z'.carrier (h.map₁₂.regular_disc j hp)
    (h.gluing'.isLocalDiffeomorphAt_left _ fun hm => by
      obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 hm
      exact h.map₁₂.disc_notMem_range_outEnd (ball_subset_ball (by norm_num) hp.1)
        ⟨hp.2.1.le, hp.2.2.le⟩ (Or.inl hp.2.2) ⟨y, hy.symm⟩)

/-- The lines over the feet of the reversed handle of the second space are regular. -/
theorem regular_footDown (j : S₂.index) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      (discCoord X₂ j (j₂ ∘ fun x => q₂ (x.1, 1 - x.2))) p :=
  IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z'.carrier (h.map₂₁.regular_discCoord_down j hp)
    (h.gluing'.isLocalDiffeomorphAt_right _ fun hm => by
      obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 hm
      exact h.map₂₁.disc_notMem_range_outEnd (i := j) (z := p.1) (t := 1 - p.2)
        (ball_subset_ball (by norm_num) hp.1) ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
        (Or.inl (by linarith [hp.2.1])) ⟨y, hy.symm⟩)

/-- The arcs of the four pieces are regular. -/
theorem regular_arcs {p : ℂ × ℝ} (hp : p ∈ arcNhd) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (arcMap X a c (k₁ ∘ p₁)) p ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (arcMap X b d (k₂ ∘ p₂)) p ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (arcMap X₁ b₁ d₁ (j₁ ∘ q₁)) p ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (arcMap X₂ a₂ c₂ (j₂ ∘ q₂)) p := by
  have hp2 : p.2 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hpr : p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2 := ⟨hp.1, hp2⟩
  have hz : p.1 ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hp.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show arcMap X a c (k₁ ∘ p₁) = k₁ ∘ arcMap X a c p₁ from
      funext fun w => (apply_ite k₁ _ _ _).symm]
    refine IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier (h.map₁.regular_arc p hpr)
      (h.gluing.isLocalDiffeomorphAt_left _ fun hm => ?_)
    obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 hm
    exact h.map₁.arcMap_notMem_range_inEnd hp2 ⟨y, hy.symm⟩
  · rw [show arcMap X b d (k₂ ∘ p₂) = k₂ ∘ arcMap X b d p₂ from
      funext fun w => (apply_ite k₂ _ _ _).symm]
    refine IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier (h.map₂.regular_arc p hpr)
      (h.gluing.isLocalDiffeomorphAt_right _ fun hm => ?_)
    obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 hm
    exact h.map₂.arcMap_notMem_range_inEnd hp2 ⟨y, hy.symm⟩
  · rw [show arcMap X₁ b₁ d₁ (j₁ ∘ q₁) = j₁ ∘ arcMap X₁ b₁ d₁ q₁ from
      funext fun w => (apply_ite j₁ _ _ _).symm]
    refine IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z'.carrier (h.map₁₂.regular_arc p hpr)
      (h.gluing'.isLocalDiffeomorphAt_left _ fun hm => ?_)
    obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 hm
    exact h.map₁₂.arcMap_notMem_range_outEnd hz hp2 ⟨y, hy.symm⟩
  · rw [show arcMap X₂ a₂ c₂ (j₂ ∘ q₂) = j₂ ∘ arcMap X₂ a₂ c₂ q₂ from
      funext fun w => (apply_ite j₂ _ _ _).symm]
    refine IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z'.carrier (h.map₂₁.regular_arc p hpr)
      (h.gluing'.isLocalDiffeomorphAt_right _ fun hm => ?_)
    obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 hm
    exact h.map₂₁.arcMap_notMem_range_outEnd hz hp2 ⟨y, hy.symm⟩

include hF hL hC

/-- **The exchange carries graph to graph**, and is regular along it. -/
theorem map_figure (lk : T.index → C) (E : RibbonDiagramB C (.of (V', false)) (.of (V, true)))
    (E' : RibbonDiagramB C (.of (P, true)) (.of (P', false))) {A : BordismFigure C Z.carrier}
    (hA : A =
      ((((⋃ k, rod (discCoord X (G₁.keep (G₁₂.keep k)) (backForth (k₁ ∘ p₁) (k₂ ∘ p₂)))
            (Ioo 0 2) (lk k)) ∪
          (rod (discCoord X b (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))) (Ioc 0 (5 / 4)) P ∪
            rod (discCoord X d (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))) (Ioc 0 (5 / 4)) P') ∪
          (rod (discCoord X a (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))) (Ico (3 / 4) 2) V ∪
            rod (discCoord X c (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))) (Ico (3 / 4) 2) V'), ∅) :
        BordismFigure C Z.carrier) ⊔
        Figure.image (𝓡∂ (2 + 1)) (arcChart X a c (k₁ ∘ p₁) (1 / 4) ∘ CGP.UnitBall.flipHeight)
          (columnFigure E) ⊔
        Figure.image (𝓡∂ (2 + 1)) (arcChart X b d (k₂ ∘ p₂) (1 / 4)) (columnFigure E'))) :
    (∀ x ∈ Sigma.fst '' A.1 ∪ ⋃ w ∈ A.2, range w.1,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F x) ∧
    BordismFigure.map F A =
      (((⋃ k, rod (crossLine G₁₂ G₂₁ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ fun x => q₂ (x.1, 1 - x.2)) k)
          (Ioo 0 2) (lk k)) ∪
        (rod (discCoord X₁ b₁ (j₁ ∘ q₁)) (Ioc 0 (1 / 4)) P ∪
          rod (discCoord X₁ d₁ (j₁ ∘ q₁)) (Ioc 0 (1 / 4)) P') ∪
        (rod (discCoord X₂ a₂ (j₂ ∘ fun x => q₂ (x.1, 1 - x.2))) (Ico (3 / 4) 1) V ∪
          rod (discCoord X₂ c₂ (j₂ ∘ fun x => q₂ (x.1, 1 - x.2))) (Ico (3 / 4) 1) V')), ∅) ⊔
      Figure.image (𝓡∂ (2 + 1)) (arcChart X₁ b₁ d₁ (j₁ ∘ q₁) (1 / 4)) (columnFigure E') ⊔
      Figure.image (𝓡∂ (2 + 1)) (arcChart X₂ a₂ c₂ (j₂ ∘ q₂) (1 / 4) ∘ CGP.UnitBall.flipHeight)
        (columnFigure E) := by
  subst hA
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4) := mem_ball_self (by norm_num)
  have hsmall : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / 4) → ‖z‖ ≤ 1 / 2 := fun hz =>
    (mem_ball_zero_iff.1 hz).le.trans (by norm_num)
  have hnhd : ∀ s ∈ Ioo (0 : ℝ) 2, ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2 ∈ 𝓝 ((0 : ℂ), s) :=
    fun s hs => (isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨h0, hs⟩
  have hbt : Ioc (0 : ℝ) (5 / 4) ⊆ Ioo 0 2 := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hat : Ico (3 / 4 : ℝ) 2 ⊆ Ioo 0 2 := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hbm : ∀ s ∈ Ioc (0 : ℝ) (5 / 4), 1 - axisHeight (2 - s) ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    have := image_turnedHeight.subset (mem_image_of_mem _ hs)
    exact ⟨this.1, by linarith [this.2]⟩
  have ham : ∀ s ∈ Ico (3 / 4 : ℝ) 2, axisHeight s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    have := image_axisHeight.subset (mem_image_of_mem _ hs)
    exact ⟨by linarith [this.1], this.2⟩
  -- the homeomorphism on the lines
  have hek : ∀ k, ∀ s ∈ Ioo (0 : ℝ) 2, ∀ᶠ p in 𝓝 ((0 : ℂ), s),
      F (discCoord X (G₁.keep (G₁₂.keep k)) (backForth (k₁ ∘ p₁) (k₂ ∘ p₂)) p) =
        crossLine G₁₂ G₂₁ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ fun x => q₂ (x.1, 1 - x.2)) k p := fun k s hs =>
    eventually_of_mem (hnhd s hs) fun p hp =>
      h.apply_keep hF k ((hsmall hp.1).trans (by norm_num)) (Ioo_subset_Icc_self hp.2)
  have heb : ∀ j, j = b₁ ∨ j = d₁ → ∀ s ∈ Ioo (0 : ℝ) 2, ∀ᶠ p in 𝓝 ((0 : ℂ), s),
      F (discCoord X (G₁.keep j) (backForth (k₁ ∘ p₁) (k₂ ∘ p₂)) p) =
        discCoord X₁ j (j₁ ∘ q₁) (p.1, 1 - axisHeight (2 - p.2)) := fun j hj s hs =>
    eventually_of_mem (hnhd s hs) fun p hp =>
      h.apply_line_b hF hj (hsmall hp.1) (Ioo_subset_Icc_self hp.2)
  have hea : ∀ j, j = a₂ ∨ j = c₂ → ∀ s ∈ Ioo (0 : ℝ) 2, ∀ᶠ p in 𝓝 ((0 : ℂ), s),
      F (discCoord X (G₂.keep j) (backForth (k₁ ∘ p₁) (k₂ ∘ p₂)) p) =
        discCoord X₂ j (j₂ ∘ fun x => q₂ (x.1, 1 - x.2)) (p.1, axisHeight p.2) := fun j hj s hs =>
    eventually_of_mem (hnhd s hs) fun p hp =>
      h.apply_line_a hF hj (hsmall hp.1) (Ioo_subset_Icc_self hp.2)
  -- regularity
  have hFk : ∀ k, ∀ s ∈ Ioo (0 : ℝ) 2, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F
      (discCoord X (G₁.keep (G₁₂.keep k)) (backForth (k₁ ∘ p₁) (k₂ ∘ p₂)) (0, s)) := fun k s hs =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hL _ (0, s) ⟨h0, hs⟩)
      (hC k (0, s) ⟨h0, hs⟩) (hek k s hs)
  have hdb : ∀ s, ∃ k > (0 : ℝ), HasDerivAt (fun s => 1 - axisHeight (2 - s)) k s := fun s => by
    obtain ⟨k, hk, hk'⟩ := exists_hasDerivAt_axisHeight (2 - s)
    exact ⟨k, hk, by simpa using (hk'.comp s ((hasDerivAt_id' s).const_sub 2)).const_sub 1⟩
  have hFb : ∀ j, j = b₁ ∨ j = d₁ → ∀ s ∈ Ioc (0 : ℝ) (5 / 4),
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F
        (discCoord X (G₁.keep j) (backForth (k₁ ∘ p₁) (k₂ ∘ p₂)) (0, s)) := fun j hj s hs =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hL _ (0, s) ⟨h0, hbt hs⟩)
      (j' := discCoord X₁ j (j₁ ∘ q₁) ∘ turnedLine)
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z'.carrier (turnedLine.isLocalDiffeomorph (0, s))
        (h.regular_footUp j (p := turnedLine ((0 : ℂ), s))
          ⟨h0, by rw [turnedLine_apply]; exact hbm s hs⟩))
      ((heb j hj s (hbt hs)).mono fun p hp => by
        rw [Function.comp_apply, turnedLine_apply]; exact hp)
  have hFa : ∀ j, j = a₂ ∨ j = c₂ → ∀ s ∈ Ico (3 / 4 : ℝ) 2,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F
        (discCoord X (G₂.keep j) (backForth (k₁ ∘ p₁) (k₂ ∘ p₂)) (0, s)) := fun j hj s hs =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hL _ (0, s) ⟨h0, hat hs⟩)
      (j' := discCoord X₂ j (j₂ ∘ fun x => q₂ (x.1, 1 - x.2)) ∘ axisLine)
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z'.carrier (axisLine.isLocalDiffeomorph (0, s))
        (h.regular_footDown j (p := ((0 : ℂ), axisHeight s)) ⟨h0, ham s hs⟩))
      (hea j hj s (hat hs))
  have hFac : ∀ p ∈ arcNhd, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F
      (arcMap X a c (k₁ ∘ p₁) p) := fun p hp =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (h.regular_arcs hp).1
      (h.regular_arcs hp).2.2.2
      (eventually_of_mem (isOpen_arcNhd.mem_nhds hp) fun w hw => h.apply_arc_ac hF hw)
  have hFbd : ∀ p ∈ arcNhd, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F
      (arcMap X b d (k₂ ∘ p₂) p) := fun p hp =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (h.regular_arcs hp).2.1
      (h.regular_arcs hp).2.2.1
      (eventually_of_mem (isOpen_arcNhd.mem_nhds hp) fun w hw => h.apply_arc_bd hF hw)
  refine ⟨?_, ?_⟩
  · rintro x (⟨z, (((hz | (hz | hz)) | (hz | hz)) | hz) | hz, rfl⟩ | hx)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      obtain ⟨s, hs, e⟩ := exists_fst_of_mem_rod hk
      exact e ▸ hFk k s hs
    · obtain ⟨s, hs, e⟩ := exists_fst_of_mem_rod hz
      exact e ▸ h.keep_b₁ ▸ hFb b₁ (Or.inl rfl) s hs
    · obtain ⟨s, hs, e⟩ := exists_fst_of_mem_rod hz
      exact e ▸ h.keep_d₁ ▸ hFb d₁ (Or.inr rfl) s hs
    · obtain ⟨s, hs, e⟩ := exists_fst_of_mem_rod hz
      exact e ▸ h.keep_a₂ ▸ hFa a₂ (Or.inl rfl) s hs
    · obtain ⟨s, hs, e⟩ := exists_fst_of_mem_rod hz
      exact e ▸ h.keep_c₂ ▸ hFa c₂ (Or.inr rfl) s hs
    · obtain ⟨w, hw, rfl⟩ := hz
      exact hFac _ (arcPlace_mem_arcNhd (flipHeight_mem_column (columnSlab_subset_column hw.2)))
    · obtain ⟨w, hw, rfl⟩ := hz
      exact hFbd _ (arcPlace_mem_arcNhd (columnSlab_subset_column hw.2))
    · obtain ⟨w, hw, s, rfl⟩ := mem_iUnion₂.1 hx
      rcases hw with (hw | hw) | hw
      · exact absurd hw (notMem_empty w)
      · obtain ⟨w₀, hw₀, -, hs⟩ := hw
        obtain ⟨s', hs'⟩ : w.1 s ∈
            range ((arcChart X a c (k₁ ∘ p₁) (1 / 4) ∘ CGP.UnitBall.flipHeight) ∘ w₀.1) :=
          hs.range_eq ▸ mem_range_self s
        exact hs' ▸ hFac _
          (arcPlace_mem_arcNhd (flipHeight_mem_column (mem_column_of_mem_cocoupon hw₀ s')))
      · obtain ⟨w₀, hw₀, -, hs⟩ := hw
        obtain ⟨s', hs'⟩ : w.1 s ∈ range (arcChart X b d (k₂ ∘ p₂) (1 / 4) ∘ w₀.1) :=
          hs.range_eq ▸ mem_range_self s
        exact hs' ▸ hFbd _ (arcPlace_mem_arcNhd (mem_column_of_mem_coupon hw₀ s'))
  · have hd : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 2, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
        (discCoord X i (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))) (0, s) := fun i s hs =>
      (hL i (0, s) ⟨h0, hs⟩).mdifferentiableAt (by simp)
    have hm : ∀ {x}, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F x →
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F x := fun hx =>
      hx.mdifferentiableAt (by simp)
    have ek : ∀ k (W : C), (fun z => (⟨F z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Z'.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord X (G₁.keep (G₁₂.keep k)) (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))) (Ioo 0 2) W =
        rod (crossLine G₁₂ G₂₁ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ fun x => q₂ (x.1, 1 - x.2)) k)
          (Ioo 0 2) W := fun k W => by
      rw [image_rod (φ := id) (fun s hs => hm (hFk k s hs)) (fun s hs => hd _ s hs)
        (fun s hs => (hC k (0, s) ⟨h0, hs⟩).mdifferentiableAt (by simp))
        (fun s _ => ⟨1, one_pos, hasDerivAt_id s⟩) (fun s hs => hek k s hs), image_id]
    have eb : ∀ j, j = b₁ ∨ j = d₁ → ∀ W : C,
        (fun z => (⟨F z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Z'.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord X (G₁.keep j) (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))) (Ioc 0 (5 / 4)) W =
        rod (discCoord X₁ j (j₁ ∘ q₁)) (Ioc 0 (1 / 4)) W := fun j hj W => by
      rw [image_rod (Γ' := discCoord X₁ j (j₁ ∘ q₁)) (φ := fun s => 1 - axisHeight (2 - s))
        (fun s hs => hm (hFb j hj s hs)) (fun s hs => hd _ s (hbt hs))
        (fun s hs => (h.regular_footUp j (p := ((0 : ℂ), 1 - axisHeight (2 - s)))
          ⟨h0, hbm s hs⟩).mdifferentiableAt (by simp))
        (fun s _ => hdb s) (fun s hs => heb j hj s (hbt hs)), image_turnedHeight]
    have ea : ∀ j, j = a₂ ∨ j = c₂ → ∀ W : C,
        (fun z => (⟨F z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Z'.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord X (G₂.keep j) (backForth (k₁ ∘ p₁) (k₂ ∘ p₂))) (Ico (3 / 4) 2) W =
        rod (discCoord X₂ j (j₂ ∘ fun x => q₂ (x.1, 1 - x.2))) (Ico (3 / 4) 1) W :=
      fun j hj W => by
      rw [image_rod (Γ' := discCoord X₂ j (j₂ ∘ fun x => q₂ (x.1, 1 - x.2))) (φ := axisHeight)
        (fun s hs => hm (hFa j hj s hs)) (fun s hs => hd _ s (hat hs))
        (fun s hs => (h.regular_footDown j (p := ((0 : ℂ), axisHeight s))
          ⟨h0, ham s hs⟩).mdifferentiableAt (by simp))
        (fun s _ => exists_hasDerivAt_axisHeight s) (fun s hs => hea j hj s (hat hs)),
        image_axisHeight]
    have ecol := map_arcCocolumn (j := F) X (X' := X₂) (c := a₂) (d := c₂) (q' := j₂ ∘ q₂) E
      (fun p hp => (h.regular_arcs hp).1.mdifferentiableAt (by simp))
      (fun p hp => hm (hFac p hp)) (fun p hp => h.apply_arc_ac hF hp)
    have ecol' := map_arcColumn (j := F) X (Y := X₁) (c := b₁) (d := d₁) (q' := j₁ ∘ q₁) E'
      (fun p hp => (h.regular_arcs hp).2.1.mdifferentiableAt (by simp))
      (fun p hp => hm (hFbd p hp)) (fun p hp => h.apply_arc_bd hF hp)
    have hmap : ∀ A A' : BordismFigure C Z.carrier,
        BordismFigure.map F (A ⊔ A') = BordismFigure.map F A ⊔ BordismFigure.map F A' :=
      fun A A' => Prod.ext (image_union _ _ _) (image_union _ _ _)
    rw [hmap, hmap, ecol, ecol', sup_right_comm]
    refine congrArg (fun A : BordismFigure C Z'.carrier => A ⊔ _ ⊔ _)
      (Prod.ext ?_ (image_empty _))
    refine (image_union _ _ _).trans (congrArg₂ (· ∪ ·) ((image_union _ _ _).trans
      (congrArg₂ (· ∪ ·) ?_ ?_)) ?_)
    · rw [image_iUnion]
      exact iUnion_congr fun k => ek k (lk k)
    · rw [image_union, ← eb b₁ (Or.inl rfl) P, ← eb d₁ (Or.inr rfl) P', h.keep_b₁, h.keep_d₁]
    · rw [image_union, ← ea a₂ (Or.inl rfl) V, ← ea c₂ (Or.inr rfl) V', h.keep_a₂, h.keep_c₂]

end ExchangeData

end BordismPresentation.ModularFunctor

end
