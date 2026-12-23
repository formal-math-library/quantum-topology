/-
Tests for the dual graph and the dual tree of a two-sided subset.
-/
import Canon.Lemmas.Links2.DualTree.Cuts
import Canon.Lemmas.Links2.DualTree.Examples
import Canon.Lemmas.Links2.DualTree.Separation
import Canon.Published2.DualTree.Basic

/-!
# Tests for the dual graph and the dual tree
-/

namespace Published2.DualTree.BasicSanity

open Set Topology

variable {X : Type*} [TopologicalSpace X] {S : Set X}
  (c c' : ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)))

/-! ### The sides of a component -/

/-- Value: the side at the level `t` of the component of a point `x` is the component of
`c (x, t)`. -/
theorem side_coe (x : S) {t : ℝ} (ht : t ≠ 0) (h : c.toFun (x, t) ∈ Sᶜ) :
    side c t ht x = ((⟨c.toFun (x, t), h⟩ : (Sᶜ : Set X)) : ConnectedComponents (Sᶜ : Set X)) :=
  rfl

/-- The bicollar of `S` leaves `S` at every level other than zero. -/
theorem notMem_of_ne_zero (x : S) {t : ℝ} (ht : t ≠ 0) : c.toFun (x, t) ∈ Sᶜ := fun h =>
  ht (congrArg Prod.snd (c.isOpenEmbedding.injective (c.zero ⟨_, h⟩).symm))

/-- Two levels of the same sign give the same side. -/
theorem side_eq_of_mul_pos {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hst : 0 < s * t) :
    side c s hs = side c t ht := by
  funext e
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe e
  rw [side_coe c x hs (notMem_of_ne_zero c x hs), side_coe c x ht (notMem_of_ne_zero c x ht),
    ConnectedComponents.coe_eq_coe']
  have h0 : ∀ r ∈ uIcc s t, r ≠ 0 := by
    rintro r ⟨h1, h2⟩ rfl
    rcases mul_pos_iff.1 hst with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact absurd h1 (not_le.2 (lt_min h3 h4))
    · exact absurd h2 (not_le.2 (max_lt h3 h4))
  let f : uIcc s t → (Sᶜ : Set X) := fun r => ⟨c.toFun (x, r), notMem_of_ne_zero c x (h0 r r.2)⟩
  have hf : Continuous f := by fun_prop
  have : PreconnectedSpace (uIcc s t) := Subtype.preconnectedSpace isPreconnected_uIcc
  exact (isPreconnected_range hf).subset_connectedComponent
    (mem_range_self (⟨t, right_mem_uIcc⟩ : uIcc s t))
    (mem_range_self (⟨s, left_mem_uIcc⟩ : uIcc s t))

/-- A side of a component with respect to one bicollar is one of its two sides with respect to any
other. -/
theorem side_mem_sides {t : ℝ} (ht : t ≠ 0) (e : ConnectedComponents S) :
    side c' t ht e ∈ s(side c (-1) (by norm_num) e, side c 1 one_ne_zero e) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe e
  -- near level zero the second bicollar runs inside the first
  have h1 : (fun r : ℝ => c'.toFun (x, r)) ⁻¹' range c.toFun ∈ 𝓝 (0 : ℝ) := by
    refine (c.isOpenEmbedding.isOpen_range.preimage (by fun_prop)).mem_nhds ⟨(x, 0), ?_⟩
    exact (c.zero x).trans (c'.zero x).symm
  obtain ⟨ε, hε, hεr⟩ := Metric.mem_nhds_iff.1 h1
  -- a level of the sign of `t` in this range
  obtain ⟨r, hr, htr⟩ : ∃ r ∈ Metric.ball (0 : ℝ) ε, 0 < t * r := by
    rcases ht.lt_or_gt with h | h
    · refine ⟨-(ε / 2), ?_, by nlinarith⟩
      rw [mem_ball_zero_iff, norm_neg, Real.norm_of_nonneg (by positivity)]
      exact half_lt_self hε
    · refine ⟨ε / 2, ?_, by positivity⟩
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)]
      exact half_lt_self hε
  have hr0 : r ≠ 0 := fun h => by simp [h] at htr
  -- the second bicollar in the coordinates of the first
  let k := c.isOpenEmbedding.isEmbedding.toHomeomorph
  let φ : Metric.ball (0 : ℝ) ε → S × ℝ := fun s => k.symm ⟨c'.toFun (x, s), hεr s.2⟩
  have hφ : Continuous φ := by fun_prop
  have hk : ∀ s, c.toFun (φ s) = c'.toFun (x, s) := fun s =>
    congrArg Subtype.val (k.apply_symm_apply ⟨c'.toFun (x, s), hεr s.2⟩)
  have h0 : φ ⟨0, Metric.mem_ball_self hε⟩ = (x, 0) := c.isOpenEmbedding.injective <|
    (hk _).trans ((c'.zero x).trans (c.zero x).symm)
  have : PreconnectedSpace (Metric.ball (0 : ℝ) ε) :=
    Subtype.preconnectedSpace (Real.ball_eq_Ioo (0 : ℝ) ε ▸ isPreconnected_Ioo)
  have h2 : ((φ ⟨r, hr⟩).1 : ConnectedComponents S) = x := by
    rw [ConnectedComponents.coe_eq_coe']
    refine (isPreconnected_range (continuous_fst.comp hφ)).subset_connectedComponent
      ⟨⟨0, Metric.mem_ball_self hε⟩, congrArg Prod.fst h0⟩ (mem_range_self _)
  have h3 : (φ ⟨r, hr⟩).2 ≠ 0 := fun h => notMem_of_ne_zero c' x hr0 <| by
    rw [← hk ⟨r, hr⟩, ← Prod.mk.eta (p := φ ⟨r, hr⟩), h, c.zero]
    exact Subtype.coe_prop _
  have h4 : side c' t ht x = side c (φ ⟨r, hr⟩).2 h3 x := calc
    side c' t ht x = side c' r hr0 x := congrFun (side_eq_of_mul_pos c' ht hr0 htr) _
    _ = side c (φ ⟨r, hr⟩).2 h3 (φ ⟨r, hr⟩).1 := congrArg _ (Subtype.ext (hk ⟨r, hr⟩).symm)
    _ = side c (φ ⟨r, hr⟩).2 h3 x := congrArg _ h2
  rw [h4, Sym2.mem_iff]
  rcases h3.lt_or_gt with h | h
  · exact Or.inl (congrFun (side_eq_of_mul_pos c h3 (by norm_num) (by linarith)) _)
  · exact Or.inr (congrFun (side_eq_of_mul_pos c h3 one_ne_zero (by linarith)) _)

/-- The dual graph does not depend on the bicollar. -/
theorem dualGraph_eq : dualGraph c = dualGraph c' := by
  have h : ∀ (d d' : ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)))
      (e : ConnectedComponents S), ∀ v ∈ s(side d (-1) (by norm_num) e, side d 1 one_ne_zero e),
      v ∈ s(side d' (-1) (by norm_num) e, side d' 1 one_ne_zero e) := by
    intro d d' e v hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    exacts [side_mem_sides d' d _ e, side_mem_sides d' d _ e]
  refine Graph.ext rfl fun e v w => ?_
  change s(_, _) = _ ↔ s(_, _) = _
  rw [Sym2.ext fun v => ⟨h c c' e v, h c' c e v⟩]

/-- A component of the complement is an end of the component `e` of `S` if and only if it meets the
product neighbourhood of `e`. -/
theorem inc_dualGraph_iff {e : ConnectedComponents S} {v : ConnectedComponents (Sᶜ : Set X)} :
    (dualGraph c).Inc e v ↔
      ∃ (x : S) (t : ℝ) (h : c.toFun (x, t) ∈ Sᶜ), .mk x = e ∧ .mk ⟨c.toFun (x, t), h⟩ = v := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe e
  constructor
  · rintro ⟨w, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨-, rfl⟩
    exacts [⟨x, -1, notMem_of_ne_zero c x (by norm_num), rfl, rfl⟩,
      ⟨x, 1, notMem_of_ne_zero c x one_ne_zero, rfl, rfl⟩]
  · rintro ⟨y, t, h, hy, rfl⟩
    have ht : t ≠ 0 := by
      rintro rfl
      exact h ((c.zero y).symm ▸ y.2)
    rw [← side_coe c y ht h, hy]
    rcases ht.lt_or_gt with h1 | h1
    · rw [side_eq_of_mul_pos c ht (t := -1) (by norm_num) (by linarith)]
      exact ⟨_, rfl⟩
    · rw [side_eq_of_mul_pos c ht one_ne_zero (by linarith)]
      exact ⟨_, Sym2.eq_swap⟩

/-! ### The dual graph in a simply connected space -/

/-- If the space is connected and locally path-connected and the product neighbourhood of `S` is
closed, then the dual graph is connected. -/
theorem connected_dualGraph [ConnectedSpace X] [LocallyPathConnectedSpace X]
    (hc : IsClosed (c.toFun '' (univ ×ˢ Icc (-1 : ℝ) 1))) :
    (dualGraph c).toSimpleGraph.Connected := by
  have := locallyPathConnectedSpace_of_bicollar c
  have hS := isClosed_of_isClosed_image c hc
  have : LocallyPathConnectedSpace (Sᶜ : Set X) := hS.isOpen_compl.locallyPathConnectedSpace
  -- a set of vertices that contains both or none of the ends of each edge is open in `X`
  have key : ∀ R : Set (ConnectedComponents (Sᶜ : Set X)),
      (∀ e, side c (-1) (by norm_num) e ∈ R ↔ side c 1 one_ne_zero e ∈ R) →
      IsOpen {y | (∀ h : y ∈ Sᶜ, ((⟨y, h⟩ : (Sᶜ : Set X)) : ConnectedComponents _) ∈ R) ∧
        ∀ h : y ∈ S, side c 1 one_ne_zero ((⟨y, h⟩ : S) : ConnectedComponents S) ∈ R} := by
    intro R hR
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    by_cases hyS : y ∈ S
    · have h1 : IsOpen (c.toFun '' (connectedComponent (⟨y, hyS⟩ : S) ×ˢ univ)) :=
        c.isOpenEmbedding.isOpenMap _ (isOpen_connectedComponent.prod isOpen_univ)
      filter_upwards [h1.mem_nhds ⟨(⟨y, hyS⟩, 0), ⟨mem_connectedComponent, trivial⟩, c.zero _⟩]
      rintro _ ⟨⟨x, t⟩, ⟨hx, -⟩, rfl⟩
      have h2 := hy.2 hyS
      rw [← ConnectedComponents.coe_eq_coe'.2 hx] at h2
      rcases eq_or_ne t 0 with rfl | ht
      · rw [c.zero]
        exact ⟨fun h => (h x.2).elim, fun _ => h2⟩
      · refine ⟨fun h => ?_, fun h => (notMem_of_ne_zero c x ht h).elim⟩
        rw [← side_coe c x ht h]
        rcases ht.lt_or_gt with h3 | h3
        · rw [side_eq_of_mul_pos c ht (t := -1) (by norm_num) (by linarith)]
          exact (hR _).2 h2
        · rwa [side_eq_of_mul_pos c ht one_ne_zero (by linarith)]
    · have h1 : IsOpen (Subtype.val '' connectedComponent (⟨y, hyS⟩ : (Sᶜ : Set X))) :=
        hS.isOpen_compl.isOpenMap_subtype_val _ isOpen_connectedComponent
      filter_upwards [h1.mem_nhds ⟨_, mem_connectedComponent, rfl⟩]
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨fun h => ?_, fun h => (z.2 h).elim⟩
      rw [ConnectedComponents.coe_eq_coe'.2 hz]
      exact hy.1 hyS
  have hne : Nonempty (dualGraph c).vertexSet := by
    obtain ⟨y⟩ := (inferInstance : Nonempty X)
    by_cases hy : y ∈ S
    · exact ⟨⟨side c 1 one_ne_zero ((⟨y, hy⟩ : S) : ConnectedComponents S), trivial⟩⟩
    · exact ⟨⟨((⟨y, hy⟩ : (Sᶜ : Set X)) : ConnectedComponents _), trivial⟩⟩
  refine SimpleGraph.connected_iff _ |>.2 ⟨fun v w => ?_, hne⟩
  -- the set of vertices that `v` is connected to
  let R : Set (ConnectedComponents (Sᶜ : Set X)) :=
    {u | (dualGraph c).toSimpleGraph.Reachable v ⟨u, trivial⟩}
  have hR : ∀ e, side c (-1) (by norm_num) e ∈ R ↔ side c 1 one_ne_zero e ∈ R := by
    intro e
    by_cases h : side c (-1) (by norm_num) e = side c 1 one_ne_zero e
    · rw [h]
    · have h1 : (dualGraph c).toSimpleGraph.Adj ⟨side c (-1) (by norm_num) e, trivial⟩
          ⟨side c 1 one_ne_zero e, trivial⟩ := ⟨fun h2 => h (congrArg Subtype.val h2), e, rfl⟩
      exact ⟨fun h2 => h2.trans h1.reachable, fun h2 => h2.trans h1.symm.reachable⟩
  have h1 := key R hR
  have h2 := key Rᶜ fun e => not_congr (hR e)
  obtain ⟨⟨v⟩, hv⟩ := v
  obtain ⟨⟨w⟩, hw⟩ := w
  have h3 := isPreconnected_univ.subset_isClopen ⟨⟨?_⟩, h1⟩
    ⟨v.1, trivial, fun _ => SimpleGraph.Reachable.refl _, fun h => (v.2 h).elim⟩ (mem_univ w.1)
  · exact h3.1 w.2
  · convert h2 using 1
    ext y
    by_cases hy : y ∈ S <;> simp [hy]

/-- If the space is simply connected and locally path-connected and the product neighbourhood of `S`
is closed, then the dual graph is a tree. -/
theorem isTree_dualGraph [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hc : IsClosed (c.toFun '' (univ ×ˢ Icc (-1 : ℝ) 1))) :
    (dualGraph c).Simple ∧ (dualGraph c).toSimpleGraph.IsTree := by
  have := locallyPathConnectedSpace_of_bicollar c
  -- each component `e` of `S` separates the space into two parts
  have h1 : ∀ e : ConnectedComponents S, ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
      A ∪ B = (Subtype.val '' ((↑) ⁻¹' {e} : Set S))ᶜ ∧
      (∀ x : S, (x : ConnectedComponents S) = e → ∀ t > 0, c.toFun (x, t) ∈ A) ∧
      ∀ x : S, (x : ConnectedComponents S) = e → ∀ t < 0, c.toFun (x, t) ∈ B := by
    intro e
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe e
    rw [connectedComponents_preimage_singleton]
    obtain ⟨A, B, hA, hB, hAB, hAB', h2, h3⟩ := exists_separation c isOpen_connectedComponent
      isPreconnected_connectedComponent
      (isClosed_image_of_isClopen c hc isClopen_connectedComponent)
    exact ⟨A, B, hA, hB, hAB, hAB', fun y hy => h2 y (ConnectedComponents.coe_eq_coe'.1 hy),
      fun y hy => h3 y (ConnectedComponents.coe_eq_coe'.1 hy)⟩
  choose A B hA hB hAB hAB' hpos hneg using h1
  -- a connected set that does not meet `e` lies in one of them
  have h1 : ∀ (e : ConnectedComponents S) (T : Set X), IsPreconnected T →
      (∀ x : S, (x : X) ∈ T → (x : ConnectedComponents S) ≠ e) → T ⊆ A e ∨ T ⊆ B e := by
    refine fun e T hT h => hT.subset_or_subset (hA e) (hB e) (hAB e) ?_
    rw [hAB' e]
    rintro _ hx ⟨x, hxe, rfl⟩
    exact h x hx hxe
  -- the vertices in the part on the positive side of `e`
  let C : ConnectedComponents S → Set (ConnectedComponents (Sᶜ : Set X)) :=
    fun e => {v | ∃ z : (Sᶜ : Set X), (z : ConnectedComponents _) = v ∧ (z : X) ∈ A e}
  have hC : ∀ e (z : (Sᶜ : Set X)), (z : ConnectedComponents _) ∈ C e ↔ (z : X) ∈ A e := by
    refine fun e z => ⟨?_, fun h => ⟨z, rfl, h⟩⟩
    rintro ⟨z', hz, hz'⟩
    have hz1 : (z' : X) ∈ Subtype.val '' connectedComponent z :=
      ⟨z', ConnectedComponents.coe_eq_coe'.1 hz, rfl⟩
    rcases h1 e (Subtype.val '' connectedComponent z)
      (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
      (fun x ⟨y, _, hy⟩ => (y.2 (hy ▸ x.2)).elim) with h | h
    · exact h ⟨z, mem_connectedComponent, rfl⟩
    · exact (disjoint_left.1 (hAB e) hz' (h hz1)).elim
  -- `e` leads from one part to the other, and no other component of `S` does
  have h2 : ∀ e v w, (dualGraph c).IsLink e v w → (v ∈ C e ↔ w ∉ C e) := by
    intro e v w h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe e
    have h4 : side c 1 one_ne_zero x ∈ C x := (hC _ _).2 (hpos _ x rfl 1 one_pos)
    have h5 : side c (-1) (by norm_num) x ∉ C x := fun h =>
      disjoint_left.1 (hAB _) ((hC _ _).1 h) (hneg _ x rfl (-1) (by norm_num))
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have h3 : ∀ e f v w, f ≠ e → (dualGraph c).IsLink f v w → (v ∈ C e ↔ w ∈ C e) := by
    intro e f v w hfe h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe f
    have h4 : side c (-1) (by norm_num) x ∈ C e ↔ side c 1 one_ne_zero x ∈ C e := by
      refine (hC e ⟨_, notMem_of_ne_zero c x (by norm_num)⟩).trans
        (Iff.trans ?_ (hC e ⟨_, notMem_of_ne_zero c x one_ne_zero⟩).symm)
      have h5 : Continuous fun t : ℝ => c.toFun (x, t) := by fun_prop
      have h6 : ∀ y : S, (y : X) ∈ range (fun t : ℝ => c.toFun (x, t)) →
          (y : ConnectedComponents S) ≠ e := by
        rintro y ⟨t, hy⟩
        obtain rfl : x = y :=
          congrArg Prod.fst (c.isOpenEmbedding.injective (hy.trans (c.zero y).symm))
        exact hfe
      rcases h1 e _ (isPreconnected_range h5) h6 with h | h
      · exact iff_of_true (h (mem_range_self _)) (h (mem_range_self _))
      · exact iff_of_false (fun h' => disjoint_left.1 (hAB e) h' (h (mem_range_self _)))
          fun h' => disjoint_left.1 (hAB e) h' (h (mem_range_self _))
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h4, h4.symm]
  exact ⟨simple_of_cuts h2 h3, connected_dualGraph c hc, isAcyclic_of_cuts h2 h3⟩

/-! ### The dual tree -/

variable {E : Type*} [TopologicalSpace E] {p : E → X} (hp : IsCoveringMap p)

/-- If `S` is compact, the space `X` is Hausdorff and its covering space `E` is simply connected and
locally path-connected, then the dual tree is a tree. -/
theorem isTree_dualTree [T2Space X] (hS : IsCompact S) [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] :
    (dualTree c hp).Simple ∧ (dualTree c hp).toSimpleGraph.IsTree := by
  refine isTree_dualGraph (liftBicollar c hp) ?_
  change IsClosed (liftMap hp c '' _)
  rw [image_liftMap]
  have := isCompact_iff_compactSpace.1 hS
  exact ((isCompact_univ.prod isCompact_Icc).image c.toFun.continuous).isClosed.preimage
    hp.continuous

/-- For the trivial covering the dual tree is the dual graph. -/
theorem dualTree_id (hid : IsCoveringMap (id : X → X)) : dualTree c hid = dualGraph c :=
  dualGraph_eq _ c

/-- The bicollar of the preimage lies over the bicollar of `S`, and is the only one that does. -/
theorem liftBicollar_unique
    (h : ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C((p ⁻¹' S : Set E), E))) :
    (∀ y t, p (h.toFun (y, t)) = c.toFun (⟨p y, y.2⟩, t)) ↔ h = liftBicollar c hp := by
  constructor
  · intro hh
    obtain ⟨f, hf, h0⟩ := h
    have : f = liftMap hp c := DFunLike.coe_injective
      (eq_liftMap hp c f.continuous (fun a => hh a.1 a.2) h0)
    subst this
    rfl
  · rintro rfl y t
    exact proj_liftMap hp c (y, t)

/-- The dual tree is invariant under the covering transformations. -/
theorem isLink_dualTree_map {g : E → E} (hg : Continuous g) (hgp : ∀ y, p (g y) = p y)
    (h₁ : MapsTo g (p ⁻¹' S) (p ⁻¹' S)) (h₂ : MapsTo g (p ⁻¹' S)ᶜ (p ⁻¹' S)ᶜ)
    {e : ConnectedComponents (p ⁻¹' S : Set E)} {v w : ConnectedComponents ((p ⁻¹' S)ᶜ : Set E)}
    (h : (dualTree c hp).IsLink e v w) :
    (dualTree c hp).IsLink ((hg.restrict h₁).connectedComponentsMap e)
      ((hg.restrict h₂).connectedComponentsMap v) ((hg.restrict h₂).connectedComponentsMap w) := by
  -- the bicollar is invariant
  have h3 : ∀ (y : (p ⁻¹' S : Set E)) t,
      liftMap hp c (h₁.restrict g _ _ y, t) = g (liftMap hp c (y, t)) := fun y t => by
    refine congrFun (hp.eq_of_comp_eq (g₁ := fun t : ℝ => liftMap hp c (h₁.restrict g _ _ y, t))
      (g₂ := fun t => g (liftMap hp c (y, t))) (by fun_prop) (by fun_prop) ?_ 0 ?_) t
    · funext t
      simp only [Function.comp_apply, hgp, proj_liftMap]
      exact congrArg (fun x => c.toFun (x, t)) (Subtype.ext (hgp y))
    · rw [liftMap_zero, liftMap_zero]
      rfl
  have h4 : ∀ t (ht : t ≠ 0), side (liftBicollar c hp) t ht
      ((hg.restrict h₁).connectedComponentsMap e) =
      (hg.restrict h₂).connectedComponentsMap (side (liftBicollar c hp) t ht e) := by
    intro t ht
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe e
    exact congrArg _ (Subtype.ext (h3 y t))
  exact (congrArg₂ (fun a b => s(a, b)) (h4 _ _) (h4 _ _)).trans (congrArg (Sym2.map _) h)

/-! ### Examples -/

/-- Example: the dual graph of a point of the line has one edge, which joins two vertices, the
negative and the positive numbers. -/
theorem dualGraph_linePoint :
    ConnectedComponents.mk (α := ({0}ᶜ : Set ℝ)) ⟨-1, by simp⟩ ≠ .mk ⟨1, by simp⟩ ∧
    ∀ e, (dualGraph linePoint).IsLink e (.mk ⟨-1, by simp⟩) (.mk ⟨1, by simp⟩) := by
  constructor
  · rw [Ne, ConnectedComponents.coe_eq_coe']
    intro h
    have h1 := (isPreconnected_connectedComponent.image _
      continuous_subtype_val.continuousOn).Icc_subset ⟨_, h, rfl⟩ ⟨_, mem_connectedComponent, rfl⟩
    obtain ⟨x, -, hx⟩ := h1 (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
    exact x.2 hx
  · intro e
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe e
    rfl

/-- Example: the dual graph of a point of the circle has one edge and one vertex, so the edge is a
loop. -/
theorem dualGraph_circlePoint (e v) : (dualGraph circlePoint).IsLoopAt e v := by
  have h : ({0}ᶜ : Set (AddCircle (1 : ℝ))) = (↑) '' Ioo (0 : ℝ) 1 := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨y, hy, rfl⟩ := (AddCircle.coe_image_Ico_eq (1 : ℝ) 0).symm ▸ mem_univ x
      rw [zero_add] at hy
      exact ⟨y, ⟨lt_of_le_of_ne hy.1 fun h => hx (h ▸ AddCircle.coe_zero _), hy.2⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact mem_compl_of_mem_Ioo 0 (by simpa using hy)
  have : PreconnectedSpace ({0}ᶜ : Set (AddCircle (1 : ℝ))) := Subtype.preconnectedSpace <|
    h ▸ isPreconnected_Ioo.image _ (AddCircle.continuous_mk' 1).continuousOn
  exact congrArg₂ (fun a b => s(a, b)) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Example: the dual tree of a point of the circle, for the covering of the circle by the line, is
a line.  The edge of the integer `n` joins the component of `n - 1 / 2` to that of `n + 1 / 2`. -/
theorem dualTree_circlePoint (n : ℤ) (h h' h'') :
    (dualTree circlePoint (AddCircle.isCoveringMap_coe (1 : ℝ))).IsLink (.mk ⟨n, h⟩)
      (.mk ⟨n - 1 / 2, h'⟩) (.mk ⟨n + 1 / 2, h''⟩) := by
  have h1 : ∀ t, liftMap (AddCircle.isCoveringMap_coe (1 : ℝ)) circlePoint (⟨n, h⟩, t) =
      n + Real.arctan t / Real.pi := by
    refine congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
      (g₁ := fun t => liftMap (AddCircle.isCoveringMap_coe (1 : ℝ)) circlePoint (⟨n, h⟩, t))
      (by fun_prop) (by fun_prop) (funext fun t => ?_) 0 ?_)
    · refine (proj_liftMap (AddCircle.isCoveringMap_coe (1 : ℝ)) circlePoint _).trans ?_
      rw [Function.comp_apply, AddCircle.coe_add, show ((n : ℝ) : AddCircle (1 : ℝ)) = 0 from h,
        zero_add]
      rfl
    · rw [liftMap_zero, Real.arctan_zero, zero_div, add_zero]
  have h2 : Real.arctan 1 / Real.pi = 1 / 4 := by
    rw [Real.arctan_one, div_div_cancel_left' Real.pi_ne_zero, one_div]
  have h3 : n + Real.arctan (-1) / Real.pi ∈ Ioo ((n - 1 : ℤ) : ℝ) ((n - 1 : ℤ) + 1) := by
    rw [Real.arctan_neg, neg_div, h2]
    constructor <;> push_cast <;> linarith
  have h4 : n + Real.arctan 1 / Real.pi ∈ Ioo (n : ℝ) (n + 1) := by
    rw [h2]
    constructor <;> linarith
  have h5 : (n : ℝ) - 1 / 2 ∈ Ioo ((n - 1 : ℤ) : ℝ) ((n - 1 : ℤ) + 1) := by
    constructor <;> push_cast <;> linarith
  have h6 : (n : ℝ) + 1 / 2 ∈ Ioo (n : ℝ) (n + 1) := by constructor <;> linarith
  refine congrArg₂ (fun a b => s(a, b)) (Eq.trans ?_ (mk_eq_mk _ h3 h5))
    (Eq.trans ?_ (mk_eq_mk _ h4 h6))
  · exact congrArg ConnectedComponents.mk (Subtype.ext (h1 (-1)))
  · exact congrArg ConnectedComponents.mk (Subtype.ext (h1 1))

end Published2.DualTree.BasicSanity
