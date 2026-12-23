/-
The figure of a gluing of two handle cobordisms.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.SeamFigure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.CompositeMap

/-!
# A gluing of two handle cobordisms has the figure of two handles

The lines over the marked points of the first piece go on through the seam into the second, so in
the coordinates of the cylinder with two handles the graph of the gluing is the lines over the
circles which stay and two columns with short feet.

## Main results

* `BordismPresentation.ModularFunctor.IsHandle.exists_isDoubleHandleMap`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S₁ T : ParametrizedSurface} {a b c d : S.index} {c₁ d₁ : S₁.index}
  {G₁ : Gluing S a b S₁} {G₁₂ : Gluing S₁ c₁ d₁ T} {X : SmoothModel S} {X₁ : SmoothModel S₁}
  {Y : SmoothModel T} {lS : S.index → C} {l₁ : S₁.index → C} {l : T.index → C}
  {V V' U U' : C} {E : RibbonDiagramB C (.of (V, true)) (.of (V', false))}
  {E' : RibbonDiagramB C (.of (U, true)) (.of (U', false))}
  {W₁ : DecoratedCobordism (X.decorate lS) (X₁.decorate l₁)}
  {W₂ : DecoratedCobordism (X₁.decorate l₁) (Y.decorate l)}
  {Z : DecoratedCobordism (X.decorate lS) (Y.decorate l)}

/-- **A gluing of two handle cobordisms has the figure of two handles.** -/
theorem IsHandle.exists_isDoubleHandleMap (hW₁ : IsHandle G₁ X X₁ E W₁)
    (hW₂ : IsHandle G₁₂ X₁ Y E' W₂) (hZ : W₁.IsGluing W₂ Z) (hc : G₁.keep c₁ = c)
    (hd : G₁.keep d₁ = d) :
    ∃ Q, IsDoubleHandleMap X Y (G₁.keep ∘ G₁₂.keep) (G₁₂.toFun ∘ G₁.toFun) a b c d
        Z.toBordismB Q ∧
      Z.graph.figure = doubleFigure Q (G₁.keep ∘ G₁₂.keep) l a b c d E E' := by
  obtain ⟨hV, hV', hkeep₁, -, q₁, hq₁, hfig₁⟩ := hW₁
  obtain ⟨hU, hU', hkeep₂, -, q₂, hq₂, hfig₂⟩ := hW₂
  obtain ⟨j₁, j₂, hg, hsupp, hfst, hsnd, -⟩ := hZ
  obtain ⟨Q, δ, hδ, hδ2, hQ, hf₁, hf₂, hf₃⟩ := hq₁.exists_isDoubleHandleMap hg hq₂ hc hd
  refine ⟨Q, hQ, ?_⟩
  subst hV hV' hU hU'
  obtain rfl : l = fun k => l₁ (G₁₂.keep k) := funext fun k => (hkeep₂ k).symm
  set L : S₁.index → ℂ × ℝ → Z.toBordismB.carrier :=
    fun j => compositeLine G₁ X X₁ j₁ j₂ q₁ q₂ j with hLdef
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4) := mem_ball_self (by norm_num)
  have hj₁ : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ w := fun w =>
    (hg.contMDiff_left w).mdifferentiableAt (by simp)
  have hj₂ : ∀ w, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ w := fun w =>
    (hg.contMDiff_right w).mdifferentiableAt (by simp)
  have hd₁ : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (discCoord X i q₁) (0, t) := fun i t ht =>
    (hq₁.regular_disc i (p := ((0 : ℂ), t)) ⟨h0, ht⟩).mdifferentiableAt (by simp)
  have hd₂ : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (discCoord X₁ j q₂) (0, t) := fun j t ht =>
    (hq₂.regular_disc j (p := ((0 : ℂ), t)) ⟨h0, ht⟩).mdifferentiableAt (by simp)
  have hdQ : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (discCoord X i Q) (0, t) := fun i t ht =>
    (hQ.regular i (0, t) ⟨h0, ht⟩).mdifferentiableAt (by simp)
  have hdL : ∀ j, ∀ H ∈ Ioo (0 : ℝ) 2,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (L j) (0, H) := fun j H hH =>
    (regular_compositeLine hg hq₁ hq₂ j (p := ((0 : ℂ), H)) ⟨h0, hH⟩).mdifferentiableAt (by simp)
  have hnhd : ∀ t ∈ Ioo (0 : ℝ) 1,
      ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝 ((0 : ℂ), t) := fun t ht =>
    (isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨h0, ht⟩
  have hfeet : Ioc (0 : ℝ) (1 / 4) ⊆ Ioo 0 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  -- the ribbons of the first piece
  have hA₁ : ∀ j, (fun z => (⟨j₁ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : Z.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
      rod (discCoord X (G₁.keep j) q₁) (Ioo 0 1) (lS (G₁.keep j)) =
      rod (L j) (Ioo 0 1) (l₁ j) := fun j => by
    rw [image_rod (Γ' := L j) (φ := id) (fun t _ => hj₁ _) (fun t ht => hd₁ _ t ht)
      (fun t ht => hdL j t ⟨ht.1, by linarith [ht.2]⟩) (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩)
      fun t ht => eventually_of_mem (hnhd t ht) fun w hw =>
        (compositeLine_of_le (p := w) j hw.2.2.le).symm, image_id, hkeep₁]
  have hB₁ : ∀ i, i = a ∨ i = b → ∀ W : C,
      (fun z => (⟨j₁ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Z.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord X i q₁) (Ioc 0 (1 / 4)) W = rod (discCoord X i Q) (Ioc 0 (1 / 4)) W :=
    fun i hi W => by
      rw [image_rod (Γ' := discCoord X i Q) (φ := id) (fun t _ => hj₁ _)
        (fun t ht => hd₁ _ t (hfeet ht)) (fun t ht => hdQ i t (hfeet ht))
        (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩)
        fun t ht => eventually_of_mem (hnhd t (hfeet ht)) fun w hw =>
          (hf₁ i hi w.1 hw.1 w.2 (Ioo_subset_Icc_self hw.2)).symm, image_id]
  -- the ribbons of the second piece
  have hlift : ∀ (j : S₁.index) (I : Set ℝ), I ⊆ Ioo 0 1 → ∀ W : C,
      (fun z => (⟨j₂ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : Z.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord X₁ j q₂) I W = rod (L j) ((fun t => t + 1) '' I) W := fun j I hI W => by
    refine image_rod (φ := fun t => t + 1) (fun t _ => hj₂ _) (fun t ht => hd₂ _ t (hI ht))
      (fun t ht => hdL j _ ⟨by linarith [(hI ht).1], by linarith [(hI ht).2]⟩)
      (fun t _ => ⟨1, one_pos, (hasDerivAt_id t).add_const 1⟩)
      fun t ht => eventually_of_mem (hnhd t (hI ht)) fun w hw => ?_
    refine Eq.trans ?_ (compositeLine_of_gt (p := (w.1, w.2 + 1)) j
      (show 1 < w.2 + 1 by linarith [hw.2.1])).symm
    exact congrArg (fun t => j₂ (q₂ (X₁.disc j w.1, t))) (add_sub_cancel_right w.2 1).symm
  -- the ribbons on the seam
  have hseamd : ∀ j, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
      (fun p => bicollar W₁.toBordismB W₂.toBordismB j₁ j₂ (p.2, X₁.disc j p.1)) (0, 0) :=
    fun j => by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2))
        (fun p : ℂ × ℝ => (p.2, X₁.disc j p.1)) ((0 : ℂ), (0 : ℝ)) :=
      differentiableAt_snd.mdifferentiableAt.prodMk
        (MDifferentiableAt.comp (g := X₁.disc j) (f := Prod.fst) ((0 : ℂ), (0 : ℝ))
          ((X₁.isLocalDiffeomorphAt_disc j
            (mem_ball_self (by norm_num) : (0 : ℂ) ∈ _)).mdifferentiableAt (by simp))
          differentiableAt_fst.mdifferentiableAt)
    exact ((hg.contMDiff_bicollar _).mdifferentiableAt (by simp)).comp ((0 : ℂ), (0 : ℝ)) h1
  have hseam : {z ∈ Z.graph.figure.1 | z.1 ∈ range (j₁ ∘ W₁.toBordismB.outEnd)} =
      ⋃ j, rod (L j) {1} (l₁ j) := by
    refine (DecoratedCobordism.figure_seam hg Z.graph hsupp hfst).trans
      ((ribbonsOver_marks X₁ _ l₁ 0 hseamd).trans (iUnion_congr fun j => ?_))
    refine (rod_comp (Γ' := L j) (φ := fun t => t + 1)
      (fun t ht => (show t = 0 from ht) ▸ hseamd j)
      (fun t ht => by
        obtain rfl : t = 0 := ht
        exact hdL j _ ⟨by norm_num, by norm_num⟩)
      (fun t _ => ⟨1, one_pos, (hasDerivAt_id t).add_const 1⟩) (fun t ht => ?_)).trans
      (congrArg (fun I => rod (L j) I (l₁ j))
        (show (fun t : ℝ => t + 1) '' {0} = ({1} : Set ℝ) by rw [image_singleton, zero_add]))
    obtain rfl : t = 0 := ht
    have h := ((continuous_fst.prodMk
      (continuous_snd.add (continuous_const (y := (1 : ℝ))))).tendsto'
      ((0 : ℂ), (0 : ℝ)) ((0 : ℂ), (1 : ℝ)) (by simp)).eventually
      (eventually_bicollar_eq_compositeLine hg hq₁ hq₂ j h0)
    filter_upwards [h] with w hw
    exact (congrArg
      (fun t => bicollar W₁.toBordismB W₂.toBordismB j₁ j₂ (t, X₁.disc j w.1))
      (add_sub_cancel_right w.2 1).symm).trans hw
  -- the lines in the cylinder with two handles
  have hlines : ∀ k, rod (discCoord X (G₁.keep (G₁₂.keep k)) Q) (Ioo 0 1) (l₁ (G₁₂.keep k)) =
      rod (L (G₁₂.keep k)) (Ioo 0 2) (l₁ (G₁₂.keep k)) := fun k => by
    have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, topShift δ t ∈ Ioo (0 : ℝ) 2 := fun t ht =>
      ⟨ht.1.trans_le (le_shiftUp t).1,
        (strictMono_topShift hδ ht.2).trans_eq (topShift_one hδ)⟩
    have himg : topShift δ '' Ioo (0 : ℝ) 1 = Ioo 0 2 := by
      rw [← topShift_one hδ]
      nth_rewrite 2 [← topShift_of_le hδ (show (0 : ℝ) ≤ 1 - 3 * δ / 4 by linarith)]
      exact (shiftIso (1 - 3 * δ / 4) (show (0 : ℝ) < δ / 2 by positivity)).image_Ioo 0 1
    rw [rod_comp (Γ' := L (G₁₂.keep k)) (φ := topShift δ) (fun t ht => hdQ _ t ht)
      (fun t ht => hdL _ _ (hmem t ht))
      (fun t _ => exists_hasDerivAt_shiftUp (by positivity) t)
      fun t ht => eventually_of_mem (hnhd t ht) fun w hw =>
        hf₂ k w.1 hw.1 w.2 (Ioo_subset_Icc_self hw.2), himg]
  have hfootlines : ∀ j, j = c₁ ∨ j = d₁ → ∀ W : C,
      rod (discCoord X (G₁.keep j) Q) (Ioc 0 (1 / 4)) W = rod (L j) (Ioc 0 (5 / 4)) W :=
    fun j hj W => by
    have himg : footShift '' Ioc (0 : ℝ) (1 / 4) = Ioc 0 (5 / 4) := by
      rw [show footShift '' Ioc (0 : ℝ) (1 / 4) = Ioc (footShift 0) (footShift (1 / 4)) from
        (shiftIso (1 / 16) (show (0 : ℝ) < 1 / 8 by norm_num)).image_Ioc 0 (1 / 4),
        footShift_of_le (by norm_num), footShift_of_ge (by norm_num)]
      norm_num
    rw [rod_comp (Γ' := L j) (φ := footShift) (fun t ht => hdQ _ t (hfeet ht))
      (fun t ht => hdL _ _ ⟨ht.1.trans_le (le_shiftUp t).1, by
        have h := (le_shiftUp (l := 1 / 16) (w := 1 / 8) t).2
        show shiftUp (1 / 16) (1 / 8) t < 2
        linarith [ht.2]⟩)
      (fun t _ => exists_hasDerivAt_shiftUp (by norm_num) t)
      fun t ht => eventually_of_mem (hnhd t (hfeet ht)) fun w hw =>
        hf₃ j hj w.1 hw.1 w.2 (Ioo_subset_Icc_self hw.2), himg]
  -- the columns
  have hsub : arcNhd ⊆ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2 :=
    prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) (by norm_num))
  have hrefl : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / 4) →
      seamReflection z ∈ ball (0 : ℂ) (1 / 4) := fun hz => by
    simpa [norm_seamReflection] using hz
  have hcol₁ : BordismFigure.map j₁
      (Figure.image (𝓡∂ (2 + 1)) (arcChart X a b q₁ (1 / 4)) (columnFigure E)) =
      Figure.image (𝓡∂ (2 + 1)) (arcChart X a b Q (1 / 4)) (columnFigure E) := by
    refine map_arcColumn X E (fun p hp => (hq₁.regular_arc p (hsub hp)).mdifferentiableAt
      (by simp)) (fun p _ => hj₁ _) fun p hp => ?_
    obtain ⟨hz, hu⟩ := hp
    simp only [arcMap]
    split_ifs with h
    · exact (hf₁ a (Or.inl rfl) _ hz _ ⟨by linarith [hu.1], h⟩).symm
    · exact (hf₁ b (Or.inr rfl) _ (hrefl hz) _
        ⟨by linarith [hu.2], by linarith [not_le.1 h]⟩).symm
  have hcol₂ : BordismFigure.map j₂
      (Figure.image (𝓡∂ (2 + 1)) (arcChart X₁ c₁ d₁ q₂ (1 / 4)) (columnFigure E')) =
      Figure.image (𝓡∂ (2 + 1)) (arcChart X c d Q (1 / 4)) (columnFigure E') := by
    refine map_arcColumn X₁ E' (fun p hp => (hq₂.regular_arc p (hsub hp)).mdifferentiableAt
      (by simp)) (fun p _ => hj₂ _) fun p hp => ?_
    obtain ⟨hz, hu⟩ := hp
    simp only [arcMap]
    split_ifs with h
    · rw [← hc]
      refine Eq.symm ((hf₃ c₁ (Or.inl rfl) _ hz p.2 ⟨by linarith [hu.1], h⟩).trans ?_)
      rw [footShift_of_ge hu.1.le]
      exact (compositeLine_of_gt (p := (p.1, p.2 + 1)) c₁
        (show 1 < p.2 + 1 by linarith [hu.1])).trans
        (congrArg (fun t => j₂ (q₂ (X₁.disc c₁ p.1, t))) (add_sub_cancel_right p.2 1))
    · rw [← hd]
      refine Eq.symm ((hf₃ d₁ (Or.inr rfl) _ (hrefl hz) (2 - p.2)
        ⟨by linarith [hu.2], by linarith [not_le.1 h]⟩).trans ?_)
      rw [footShift_of_ge (by linarith [hu.2])]
      exact (compositeLine_of_gt (p := (seamReflection p.1, 2 - p.2 + 1)) d₁
        (show 1 < 2 - p.2 + 1 by linarith [hu.2])).trans
        (congrArg (fun t => j₂ (q₂ (X₁.disc d₁ (seamReflection p.1), t)))
          (add_sub_cancel_right (2 - p.2) 1))
  -- all circles of the glued surface in the middle
  have hsplit : ∀ f : S₁.index →
      Set (Σ x : Z.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C),
      (⋃ j, f j) = (⋃ k, f (G₁₂.keep k)) ∪ (f c₁ ∪ f d₁) := fun f => by
    have h : range G₁₂.keep ∪ {c₁, d₁} = univ := by
      rw [G₁₂.range_keep, compl_union_self]
    rw [← biUnion_univ, ← h, biUnion_union, biUnion_range, biUnion_insert, biUnion_singleton]
  -- the marks
  have hfeet₁ : ({X.mark a (lS a), X.mark b (lS b)} : Set _) =
      (fun i => X.mark i (lS i)) '' {a, b} := by
    rw [image_pair]
  have hfeet₂ : ({X₁.mark c₁ (l₁ c₁), X₁.mark d₁ (l₁ d₁)} : Set _) =
      (fun i => X₁.mark i (l₁ i)) '' {c₁, d₁} := by
    rw [image_pair]
  have hfst₁ : (W₁.graph.figure.map j₁).1 = (⋃ j, rod (L j) (Ioo 0 1) (l₁ j)) ∪
      (rod (discCoord X a Q) (Ioc 0 (1 / 4)) (lS a) ∪ rod (discCoord X b Q)
        (Ioc 0 (1 / 4)) (lS b)) ∪
      (Figure.image (𝓡∂ (2 + 1)) (arcChart X a b Q (1 / 4)) (columnFigure E)).1 := by
    rw [hfig₁, handleFigure, hfeet₁, ← hcol₁]
    refine Eq.trans (image_union _ _ _) (congrArg (· ∪ _) ?_)
    refine Eq.trans (image_union _ _ _) (congrArg₂ (· ∪ ·) ?_ ?_)
    · rw [verticalPart_marks X q₁ _ lS _ fun i _ t ht => hd₁ i t ht, biUnion_range, image_iUnion]
      exact iUnion_congr hA₁
    · rw [verticalPart_marks X q₁ _ lS _ fun i _ t ht => hd₁ i t (hfeet ht), biUnion_insert,
        biUnion_singleton, image_union, hB₁ a (Or.inl rfl), hB₁ b (Or.inr rfl)]
  have hfst₂ : (W₂.graph.figure.map j₂).1 =
      (⋃ k, rod (L (G₁₂.keep k)) (Ioo 1 2) (l₁ (G₁₂.keep k))) ∪
      (rod (L c₁) (Ioc 1 (5 / 4)) (l₁ c₁) ∪ rod (L d₁) (Ioc 1 (5 / 4)) (l₁ d₁)) ∪
      (Figure.image (𝓡∂ (2 + 1)) (arcChart X c d Q (1 / 4)) (columnFigure E')).1 := by
    have e₁ : (fun t : ℝ => t + 1) '' Ioo 0 1 = Ioo 1 2 := by
      rw [image_add_const_Ioo]
      norm_num
    have e₂ : (fun t : ℝ => t + 1) '' Ioc 0 (1 / 4) = Ioc 1 (5 / 4) := by
      rw [image_add_const_Ioc]
      norm_num
    rw [hfig₂, handleFigure, hfeet₂, ← hcol₂]
    refine Eq.trans (image_union _ _ _) (congrArg (· ∪ _) ?_)
    refine Eq.trans (image_union _ _ _) (congrArg₂ (· ∪ ·) ?_ ?_)
    · rw [verticalPart_marks X₁ q₂ _ l₁ _ fun i _ t ht => hd₂ i t ht, biUnion_range, image_iUnion]
      exact iUnion_congr fun k => by rw [hlift _ _ Subset.rfl, e₁]
    · rw [verticalPart_marks X₁ q₂ _ l₁ _ fun i _ t ht => hd₂ i t (hfeet ht), biUnion_insert,
        biUnion_singleton, image_union, hlift _ _ hfeet, hlift _ _ hfeet, e₂]
  have hsnd' : ∀ {M N : Type} [TopologicalSpace M]
      [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [TopologicalSpace N]
      [ChartedSpace (EuclideanHalfSpace (2 + 1)) N] (f : M → N)
      (A A' A'' : BordismFigure C M), A.2 = ∅ → A'.2 = ∅ →
      (BordismFigure.map f (A ⊔ A' ⊔ A'')).2 = ∅ ∪ (∅ ∪ (BordismFigure.map f A'').2) :=
    fun f A A' A'' h h' => by
      show (fun w => (f ∘ w.1, w.2)) '' (A.2 ∪ A'.2 ∪ A''.2) = _
      rw [h, h', empty_union, empty_union, empty_union, empty_union]
      rfl
  refine Prod.ext ?_ ?_
  · have hsep : Z.graph.figure.1 =
        {z ∈ Z.graph.figure.1 | z.1 ∉ range (j₁ ∘ W₁.toBordismB.outEnd)} ∪
          {z ∈ Z.graph.figure.1 | z.1 ∈ range (j₁ ∘ W₁.toBordismB.outEnd)} := by
      ext z
      simp only [mem_union, mem_ofPred_eq]
      tauto
    rw [hsep, hseam, hfst, hfst₁, hfst₂, hsplit, hsplit]
    show _ = (⋃ k, rod (discCoord X (G₁.keep (G₁₂.keep k)) Q) (Ioo 0 1) (l₁ (G₁₂.keep k))) ∪
      ((rod (discCoord X a Q) (Ioc 0 (1 / 4)) (lS a) ∪ rod (discCoord X b Q)
        (Ioc 0 (1 / 4)) (lS b)) ∪
        (Figure.image (𝓡∂ (2 + 1)) (arcChart X a b Q (1 / 4)) (columnFigure E)).1) ∪
      ((rod (discCoord X c Q) (Ioc 0 (1 / 4)) (l₁ c₁) ∪
          rod (discCoord X d Q) (Ioc 0 (1 / 4)) (l₁ d₁)) ∪
        (Figure.image (𝓡∂ (2 + 1)) (arcChart X c d Q (1 / 4)) (columnFigure E')).1)
    have hl3 : ∀ (j : S₁.index) (W : C), rod (L j) (Ioo 0 2) W =
        rod (L j) (Ioo 0 1) W ∪ rod (L j) {1} W ∪ rod (L j) (Ioo 1 2) W := fun j W => by
      rw [← rod_union, ← rod_union, Ioo_union_right zero_lt_one,
        Ioc_union_Ioo_eq_Ioo zero_le_one one_lt_two]
    have hl4 : ∀ (j : S₁.index) (W : C), rod (L j) (Ioc 0 (5 / 4)) W =
        rod (L j) (Ioo 0 1) W ∪ rod (L j) {1} W ∪ rod (L j) (Ioc 1 (5 / 4)) W := fun j W => by
      rw [← rod_union, ← rod_union, Ioo_union_right zero_lt_one,
        Ioc_union_Ioc_eq_Ioc zero_le_one (by norm_num)]
    have ec : rod (discCoord X c Q) (Ioc 0 (1 / 4)) (l₁ c₁) =
        rod (L c₁) (Ioo 0 1) (l₁ c₁) ∪ rod (L c₁) {1} (l₁ c₁) ∪
          rod (L c₁) (Ioc 1 (5 / 4)) (l₁ c₁) :=
      (hc ▸ hfootlines c₁ (Or.inl rfl) _).trans (hl4 _ _)
    have ed : rod (discCoord X d Q) (Ioc 0 (1 / 4)) (l₁ d₁) =
        rod (L d₁) (Ioo 0 1) (l₁ d₁) ∪ rod (L d₁) {1} (l₁ d₁) ∪
          rod (L d₁) (Ioc 1 (5 / 4)) (l₁ d₁) :=
      (hd ▸ hfootlines d₁ (Or.inr rfl) _).trans (hl4 _ _)
    have ek : (⋃ k, rod (discCoord X (G₁.keep (G₁₂.keep k)) Q) (Ioo 0 1) (l₁ (G₁₂.keep k))) =
        (⋃ k, rod (L (G₁₂.keep k)) (Ioo 0 1) (l₁ (G₁₂.keep k))) ∪
          (⋃ k, rod (L (G₁₂.keep k)) {1} (l₁ (G₁₂.keep k))) ∪
          ⋃ k, rod (L (G₁₂.keep k)) (Ioo 1 2) (l₁ (G₁₂.keep k)) :=
      (iUnion_congr fun k => (hlines k).trans (hl3 _ _)).trans
        (by rw [iUnion_union_distrib, iUnion_union_distrib])
    rw [ek, ec, ed]
    ac_rfl
  · rw [hsnd, hfig₁, hfig₂, handleFigure, handleFigure]
    refine (congrArg₂ (· ∪ ·) (hsnd' _ _ _ _ rfl rfl)
      (hsnd' _ _ _ _ rfl rfl)).trans ?_
    rw [hcol₁, hcol₂, empty_union, empty_union, empty_union, empty_union]
    show _ = ∅ ∪ (∅ ∪ (Figure.image (𝓡∂ (2 + 1)) (arcChart X a b Q (1 / 4)) (columnFigure E)).2) ∪
      (∅ ∪ (Figure.image (𝓡∂ (2 + 1)) (arcChart X c d Q (1 / 4)) (columnFigure E')).2)
    rw [empty_union, empty_union, empty_union]

end BordismPresentation.ModularFunctor

end
