/-
The handle map of a gluing made in one part of a disjoint union.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.CylinderLine
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Union

/-!
# Handles in disjoint unions

Let a gluing be made in the first part of a disjoint union.  A handle map of the gluing and the
lines of a cylinder over the second part give together a handle map of the gluing of the union
between the models of the unions, and its figure is the union of the figures of both.

## Main definitions

* `BordismPresentation.ModularFunctor.unionMap Φ q c`: the two maps together.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.union`.
* `BordismPresentation.ModularFunctor.IsHandleMap.figure_union`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR
open DGGPR.Spanning RibbonGraphB Metric Set Filter Function Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- Two maps of products with the line, one on each part, followed by `Φ`. -/
def unionMap {A A' K K' Q : Type*} (Φ : K ⊕ K' → Q) (q : A × ℝ → K) (c : A' × ℝ → K')
    (p : (A ⊕ A') × ℝ) : Q :=
  Φ (Sum.map (fun x => q (x, p.2)) (fun z => c (z, p.2)) p.1)

variable {S S' R U U' : ParametrizedSurface} {a b : S.index} {G : Gluing S a b S'}
  {P : Union S R U} {P' : Union S' R U'}
  {G' : Gluing U (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) U'}
  {X : SmoothModel S} {Y : SmoothModel S'} {Z : SmoothModel R}

/-- The body of a union lies over the bodies of the parts. -/
theorem mem_body_of_homeo_inl {x : U.surface.carrier} (hx : x ∈ U.body) {y : S.surface.carrier}
    (h : P.homeo x = .inl y) : y ∈ S.body := fun hy => by
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hy
  refine hx (mem_iUnion.2 ⟨P.indexEquiv.symm (.inl i), z, hz, P.homeo.injective ?_⟩)
  rw [h, P.disc_inl i z (ball_subset_closedBall hz)]

/-- The seam reflection keeps the closed unit disc. -/
theorem seamReflection_mem_closedBall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    seamReflection z ∈ closedBall (0 : ℂ) 1 := by
  simpa [seamReflection] using hz

/-- Corresponding points of a union are the corresponding points of the first part. -/
theorem capPair_union_iff {x y : X.surface.carrier ⊕ Z.surface.carrier} :
    CapPair (unionModel P X Z) (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) x y ↔
      ∃ x₁ y₁, x = .inl x₁ ∧ y = .inl y₁ ∧ CapPair X a b x₁ y₁ := by
  constructor
  · rintro ⟨z, hz, rfl, rfl⟩
    exact ⟨_, _, unionHomeo_disc_inl P X Z a hz,
      unionHomeo_disc_inl P X Z b (seamReflection_mem_closedBall hz), z, hz, rfl, rfl⟩
  · rintro ⟨_, _, rfl, rfl, z, hz, rfl, rfl⟩
    exact ⟨z, hz, (unionHomeo_disc_inl P X Z a hz).symm,
      (unionHomeo_disc_inl P X Z b (seamReflection_mem_closedBall hz)).symm⟩

variable {B₁ : BordismB X.surface Y.surface} {N : BordismB Z.surface Z.surface}
  {B : BordismB (unionModel P X Z).surface (unionModel P' Y Z).surface}
  {q : X.surface.carrier × ℝ → B₁.carrier} {c : Z.surface.carrier × ℝ → N.carrier}
  (Φ : (B₁.sum N).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier)

/-- Near a point over the first part the map is that of the handle. -/
theorem eventually_unionMap_inl (i : S.index) {p : ℂ × ℝ} (hp : p.1 ∈ ball (0 : ℂ) 1) :
    ∀ᶠ w in 𝓝 p, discCoord (unionModel P X Z) (P.indexEquiv.symm (.inl i)) (unionMap Φ q c) w =
      Φ (.inl (discCoord X i q w)) := by
  filter_upwards [(isOpen_ball.preimage continuous_fst).mem_nhds hp] with w hw
  show unionMap Φ q c (unionHomeo P X Z (U.disc _ w.1), w.2) = _
  rw [unionHomeo_disc_inl P X Z i (ball_subset_closedBall hw)]
  rfl

/-- Near a point over the second part the map is that of the cylinder. -/
theorem eventually_unionMap_inr (i : R.index) {p : ℂ × ℝ} (hp : p.1 ∈ ball (0 : ℂ) 1) :
    ∀ᶠ w in 𝓝 p, discCoord (unionModel P X Z) (P.indexEquiv.symm (.inr i)) (unionMap Φ q c) w =
      Φ (.inr (discCoord Z i c w)) := by
  filter_upwards [(isOpen_ball.preimage continuous_fst).mem_nhds hp] with w hw
  show unionMap Φ q c (unionHomeo P X Z (U.disc _ w.1), w.2) = _
  rw [unionHomeo_disc_inr P X Z i (ball_subset_closedBall hw)]
  rfl

/-- Near a point of the arc the map is that of the handle. -/
theorem eventually_unionMap_arc {p : ℂ × ℝ} (hp : p.1 ∈ ball (0 : ℂ) 1) :
    ∀ᶠ w in 𝓝 p, arcMap (unionModel P X Z) (P.indexEquiv.symm (.inl a))
      (P.indexEquiv.symm (.inl b)) (unionMap Φ q c) w = Φ (.inl (arcMap X a b q w)) := by
  filter_upwards [(isOpen_ball.preimage continuous_fst).mem_nhds hp] with w hw
  have hw' := ball_subset_closedBall hw
  simp only [arcMap]
  split_ifs
  · show unionMap Φ q c (unionHomeo P X Z (U.disc _ w.1), w.2) = _
    rw [unionHomeo_disc_inl P X Z a hw']
    rfl
  · show unionMap Φ q c (unionHomeo P X Z (U.disc _ (seamReflection w.1)), 2 - w.2) = _
    rw [unionHomeo_disc_inl P X Z b (seamReflection_mem_closedBall hw')]
    rfl

/-- The inclusion of the first part followed by `Φ` is regular. -/
theorem isLocalDiffeomorphAt_comp_inl (x : B₁.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (fun y => Φ (.inl y)) x :=
  (isLocalDiffeomorphAt_inl (I := 𝓡∂ (2 + 1)) (M' := N.carrier) x).comp (𝓡∂ (2 + 1)) B.carrier
    (Φ.isLocalDiffeomorph _)

/-- The inclusion of the second part followed by `Φ` is regular. -/
theorem isLocalDiffeomorphAt_comp_inr (x : N.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (fun y => Φ (.inr y)) x :=
  (isLocalDiffeomorphAt_inr (I := 𝓡∂ (2 + 1)) (M := B₁.carrier) x).comp (𝓡∂ (2 + 1)) B.carrier
    (Φ.isLocalDiffeomorph _)

variable (hfun : ∀ x ∈ U.body, P'.homeo (G'.toFun x) = Sum.map G.toFun id (P.homeo x))
  (hkeep : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k))

include hkeep in
/-- The circles of the first part which stay. -/
theorem keep_union_inl (j : S'.index) :
    G'.keep (P'.indexEquiv.symm (.inl j)) = P.indexEquiv.symm (.inl (G.keep j)) :=
  P.indexEquiv.injective (by simp [hkeep])

include hkeep in
/-- The circles of the second part stay. -/
theorem keep_union_inr (i : R.index) :
    G'.keep (P'.indexEquiv.symm (.inr i)) = P.indexEquiv.symm (.inr i) :=
  P.indexEquiv.injective (by simp [hkeep])

include hfun hkeep in
/-- **A handle map and the lines of a cylinder give a handle map of the union.** -/
theorem IsHandleMap.union (hq : IsHandleMap G X Y B₁ q (1 / 4)) (hc : IsCylinderLine Z N c)
    (hin : ∃ ε > (0 : ℝ), ∀ p, p.1.1 0 < ε → Φ ((B₁.sum N).inCollar p) = B.inCollar p)
    (hout : ∃ ε > (0 : ℝ), ∀ p, p.1.1 0 < ε → Φ ((B₁.sum N).outCollar p) = B.outCollar p) :
    IsHandleMap G' (unionModel P X Z) (unionModel P' Y Z) B (unionMap Φ q c) (1 / 4) := by
  obtain ⟨ε, hε, hin⟩ := hin
  obtain ⟨ε', hε', hout⟩ := hout
  have hu : ∀ {t : ℝ}, 0 ≤ t → (halfLineMk t).1 0 = t := fun h => halfLineCoord_mk_of_nonneg h
  have hball : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / 4) → z ∈ ball (0 : ℂ) 1 := fun h =>
    ball_subset_ball (by norm_num) h
  have hhalf : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / 4) → z ∈ ball (0 : ℂ) (1 / 2) := fun h =>
    ball_subset_ball (by norm_num) h
  have hbot : ∀ x, Φ ((B₁.sum N).inEnd x) = B.inEnd x := fun x =>
    hin (halfLineMk 0, x) ((hu le_rfl).trans_lt hε)
  have htop : ∀ x, Φ ((B₁.sum N).outEnd x) = B.outEnd x := fun x =>
    hout (halfLineMk 0, x) ((hu le_rfl).trans_lt hε')
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity, part by part
    set π : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
    have hπ : ∀ {A : Type} [TopologicalSpace A],
        Continuous fun p : A × ℝ => (p.1, π p.2) := fun {A} _ =>
      continuous_fst.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
    have hq' : Continuous fun p : X.surface.carrier × ℝ => q (p.1, π p.2) :=
      hq.continuousOn.comp_continuous hπ fun p => ⟨trivial, (projIcc 0 1 zero_le_one p.2).2⟩
    refine (Φ.continuous.comp ((hq'.sumMap (hc.continuous.comp hπ)).comp
      Homeomorph.sumProdDistrib.continuous)).continuousOn.congr fun p hp => ?_
    obtain ⟨x | z, t⟩ := p <;>
      · show _ = Φ _
        simp [unionMap, π, projIcc_of_mem _ hp.2]
  · intro w _
    rcases h : Φ.symm w with w₁ | w₂
    · obtain ⟨⟨x, t⟩, ht, e⟩ := hq.surjOn (mem_univ w₁)
      exact ⟨(.inl x, t), ⟨trivial, ht.2⟩, by
        rw [← Φ.apply_symm_apply w, h, ← e]; rfl⟩
    · obtain ⟨⟨x, t⟩, ht, e⟩ := hc.surjOn (mem_univ w₂)
      exact ⟨(.inr x, t), ⟨trivial, ht.2⟩, by
        rw [← Φ.apply_symm_apply w, h, ← e]; rfl⟩
  · rintro ⟨x | z, t⟩ ⟨-, ht⟩ ⟨x' | z', t'⟩ ⟨-, ht'⟩
    · refine ((Φ.injective.eq_iff).trans Sum.inl_injective.eq_iff).trans
        ((hq.eq_iff (x, t) ⟨trivial, ht⟩ (x', t') ⟨trivial, ht'⟩).trans (or_congr ?_ ?_))
      · exact ⟨fun e => congrArg (fun p : X.surface.carrier × ℝ => (Sum.inl p.1, p.2)) e,
          fun e => Prod.ext (Sum.inl.inj (congrArg Prod.fst e))
            (congrArg (fun p : _ × ℝ => p.2) e :)⟩
      · simp [capPair_union_iff]
    · refine (Φ.injective.eq_iff).trans ⟨fun e => absurd e Sum.inl_ne_inr, ?_⟩
      rintro (e | ⟨-, -, h | h⟩)
      · exact congrArg Prod.fst e |> fun e => absurd e Sum.inl_ne_inr
      · obtain ⟨_, _, -, e, -⟩ := capPair_union_iff.1 h
        exact absurd e Sum.inr_ne_inl
      · obtain ⟨_, _, e, -⟩ := capPair_union_iff.1 h
        exact absurd e Sum.inr_ne_inl
    · refine (Φ.injective.eq_iff).trans ⟨fun e => absurd e Sum.inr_ne_inl, ?_⟩
      rintro (e | ⟨-, -, h | h⟩)
      · exact congrArg Prod.fst e |> fun e => absurd e Sum.inr_ne_inl
      · obtain ⟨_, _, e, -⟩ := capPair_union_iff.1 h
        exact absurd e Sum.inr_ne_inl
      · obtain ⟨_, _, -, e, -⟩ := capPair_union_iff.1 h
        exact absurd e Sum.inr_ne_inl
    · refine ((Φ.injective.eq_iff).trans Sum.inr_injective.eq_iff).trans ⟨fun e => Or.inl ?_, ?_⟩
      · exact congrArg (fun p : Z.surface.carrier × ℝ => (Sum.inr p.1, p.2))
          (hc.injOn (x₁ := (z, t)) ⟨trivial, ht⟩ (x₂ := (z', t')) ⟨trivial, ht'⟩ e)
      · rintro (e | ⟨-, -, h | h⟩)
        · have e₁ : z = z' := Sum.inr.inj (congrArg Prod.fst e)
          have e₂ : t = t' := congrArg Prod.snd e
          subst e₁ e₂
          rfl
        all_goals
          obtain ⟨_, _, e, -⟩ := capPair_union_iff.1 h
          exact absurd e Sum.inr_ne_inl
  · rintro (x | z)
    · exact (congrArg Φ (congrArg Sum.inl (hq.bottom x))).trans (hbot (.inl x))
    · exact (congrArg Φ (congrArg Sum.inr (hc.bottom z))).trans (hbot (.inr z))
  · intro x hx
    show unionMap Φ q c (unionHomeo P X Z x, 1) = B.outEnd (unionHomeo P' Y Z (G'.toFun x))
    refine Eq.trans ?_ (htop _)
    rw [show unionHomeo P' Y Z (G'.toFun x) =
      Y.homeo.sumCongr Z.homeo (Sum.map G.toFun id (P.homeo x)) from
        congrArg (Y.homeo.sumCongr Z.homeo) (hfun x hx)]
    rcases h : P.homeo x with y | z
    · rw [show unionHomeo P X Z x = .inl (X.homeo y) from congrArg (X.homeo.sumCongr Z.homeo) h]
      exact congrArg Φ (congrArg Sum.inl (hq.top_body y (mem_body_of_homeo_inl hx h)))
    · rw [show unionHomeo P X Z x = .inr (Z.homeo z) from congrArg (X.homeo.sumCongr Z.homeo) h]
      exact congrArg Φ (congrArg Sum.inr (hc.top (Z.homeo z)))
  · intro k z hz
    show unionMap Φ q c (unionHomeo P X Z (U.disc (G'.keep k) z), 1) =
      B.outEnd (unionHomeo P' Y Z (U'.disc k z))
    obtain ⟨j | i, rfl⟩ := P'.indexEquiv.symm.surjective k
    · rw [keep_union_inl hkeep, unionHomeo_disc_inl P X Z _ hz, unionHomeo_disc_inl P' Y Z _ hz]
      exact (congrArg Φ (congrArg Sum.inl (hq.top_disc j z hz))).trans (htop (.inl _))
    · rw [keep_union_inr hkeep, unionHomeo_disc_inr P X Z _ hz, unionHomeo_disc_inr P' Y Z _ hz]
      exact (congrArg Φ (congrArg Sum.inr (hc.top _))).trans (htop (.inr _))
  · obtain ⟨δ, hδ, h₁⟩ := hq.eq_inCollar
    obtain ⟨δ', hδ', h₂⟩ := hc.eq_inCollar
    refine ⟨min (min δ δ') ε, by positivity, fun k z hz t ht => ?_⟩
    obtain ⟨⟨l₁, l₂⟩, l₃⟩ : (t < δ ∧ t < δ') ∧ t < ε := by simpa [lt_min_iff] using ht.2
    show unionMap Φ q c (unionHomeo P X Z (U.disc k z), t) =
      B.inCollar (halfLineMk t, unionHomeo P X Z (U.disc k z))
    refine Eq.trans ?_ (hin (halfLineMk t, _) ((hu ht.1).trans_lt l₃))
    obtain ⟨j | i, rfl⟩ := P.indexEquiv.symm.surjective k
    · rw [unionHomeo_disc_inl P X Z _ (ball_subset_closedBall (hball hz))]
      exact congrArg Φ (congrArg Sum.inl (h₁ j z hz t ⟨ht.1, l₁⟩))
    · rw [unionHomeo_disc_inr P X Z _ (ball_subset_closedBall (hball hz))]
      exact congrArg Φ (congrArg Sum.inr (h₂ _ t ⟨ht.1, l₂⟩))
  · obtain ⟨δ, hδ, h₁⟩ := hq.eq_outCollar
    obtain ⟨δ', hδ', h₂⟩ := hc.eq_outCollar
    refine ⟨min (min δ δ') ε', by positivity, fun k z hz t ht => ?_⟩
    obtain ⟨⟨l₁, l₂⟩, l₃⟩ : (t < δ ∧ t < δ') ∧ t < ε' := by simpa [lt_min_iff] using ht.2
    show unionMap Φ q c (unionHomeo P X Z (U.disc (G'.keep k) z), 1 - t) =
      B.outCollar (halfLineMk t, unionHomeo P' Y Z (U'.disc k z))
    refine Eq.trans ?_ (hout (halfLineMk t, _) ((hu ht.1).trans_lt l₃))
    obtain ⟨j | i, rfl⟩ := P'.indexEquiv.symm.surjective k
    · rw [keep_union_inl hkeep, unionHomeo_disc_inl P X Z _ (ball_subset_closedBall (hball hz)),
        unionHomeo_disc_inl P' Y Z _ (ball_subset_closedBall (hball hz))]
      exact congrArg Φ (congrArg Sum.inl (h₁ j z hz t ⟨ht.1, l₁⟩))
    · rw [keep_union_inr hkeep, unionHomeo_disc_inr P X Z _ (ball_subset_closedBall (hball hz)),
        unionHomeo_disc_inr P' Y Z _ (ball_subset_closedBall (hball hz))]
      exact congrArg Φ (congrArg Sum.inr (h₂ _ t ⟨ht.1, l₂⟩))
  · intro k p hp
    obtain ⟨j | i, rfl⟩ := P'.indexEquiv.symm.surjective k
    · rw [keep_union_inl hkeep]
      exact isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) B.carrier (hq.regular_keep j p hp)
          (isLocalDiffeomorphAt_comp_inl Φ _))
        (Filter.EventuallyEq.symm
          (eventually_unionMap_inl (q := q) (c := c) Φ (G.keep j) (hball hp.1)))
    · rw [keep_union_inr hkeep]
      exact isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) B.carrier (hc.regular i p ⟨hhalf hp.1, hp.2⟩)
          (isLocalDiffeomorphAt_comp_inr Φ _))
        (Filter.EventuallyEq.symm (eventually_unionMap_inr (q := q) (c := c) Φ i (hball hp.1)))
  · intro p hp
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) B.carrier (hq.regular_arc p hp)
        (isLocalDiffeomorphAt_comp_inl Φ _))
      (Filter.EventuallyEq.symm (eventually_unionMap_arc (a := a) (b := b) (q := q) (c := c) Φ
        (hball hp.1)))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {V V' : C}

include hkeep in
/-- **The figure of the union** of a handle figure and straight ribbons is a handle figure. -/
theorem IsHandleMap.figure_union (hq : IsHandleMap G X Y B₁ q (1 / 4)) (hc : IsCylinderLine Z N c)
    {lS : S.index → C} {m : R.index → C} (E : RibbonDiagramB C (.of (V, true)) (.of (V', false)))
    (hV : lS a = V) (hV' : lS b = V') {n : U.index → C} (hn : n = unionLab P lS m) :
    handleFigure (unionModel P X Z) (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b))
        (unionMap Φ q c) (range G'.keep) n (1 / 4) E =
      ((BordismFigure.map (fun y => Φ (.inl y))
            (handleFigure X a b q (range G.keep) lS (1 / 4) E)).1 ∪
          (BordismFigure.map (fun y => Φ (.inr y))
            (⋃ i, rod (discCoord Z i c) (Ioo 0 1) (m i), ∅)).1,
        (BordismFigure.map (fun y => Φ (.inl y))
            (handleFigure X a b q (range G.keep) lS (1 / 4) E)).2 ∪
          (BordismFigure.map (fun y => Φ (.inr y))
            ((⋃ i, rod (discCoord Z i c) (Ioo 0 1) (m i), ∅) : BordismFigure C N.carrier)).2) := by
  subst hn
  have hl₁ : ∀ i, unionLab P lS m (P.indexEquiv.symm (.inl i)) = lS i := fun i => by
    simp [unionLab]
  have hl₂ : ∀ i, unionLab P lS m (P.indexEquiv.symm (.inr i)) = m i := fun i => by
    simp [unionLab]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4) := mem_ball_self (by norm_num)
  have h1 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hfeet : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) (1 / 4) → t ∈ Ioo (0 : ℝ) 1 := fun ht =>
    ⟨ht.1, ht.2.trans_lt (by norm_num)⟩
  have hd : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (discCoord X i q) (0, t) := fun i t ht =>
    (hq.regular_disc i (p := ((0 : ℂ), t)) ⟨h0, ht⟩).mdifferentiableAt (by simp)
  have hdc : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (discCoord Z i c) (0, t) := fun i t ht =>
    (hc.regular i ((0 : ℂ), t) ⟨mem_ball_self (by norm_num), ht⟩).mdifferentiableAt (by simp)
  have hjl : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
      (fun y => Φ (Sum.inl y)) (x : B₁.carrier) := fun x =>
    (isLocalDiffeomorphAt_comp_inl Φ x).mdifferentiableAt (by simp)
  have hjr : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
      (fun y => Φ (Sum.inr y)) (x : N.carrier) := fun x =>
    (isLocalDiffeomorphAt_comp_inr Φ x).mdifferentiableAt (by simp)
  have hul : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
      (discCoord (unionModel P X Z) (P.indexEquiv.symm (.inl i)) (unionMap Φ q c)) (0, t) :=
    fun i t ht => ((hjl _).comp ((0 : ℂ), t) (hd i t ht)).congr_of_eventuallyEq
      (eventually_unionMap_inl Φ i h1)
  have hur : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
      (discCoord (unionModel P X Z) (P.indexEquiv.symm (.inr i)) (unionMap Φ q c)) (0, t) :=
    fun i t ht => ((hjr _).comp ((0 : ℂ), t) (hdc i t ht)).congr_of_eventuallyEq
      (eventually_unionMap_inr Φ i h1)
  have hu : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
      (discCoord (unionModel P X Z) k (unionMap Φ q c)) (0, t) := fun k t ht => by
    obtain ⟨i | i, rfl⟩ := P.indexEquiv.symm.surjective k
    exacts [hul i t ht, hur i t ht]
  have hA : ∀ i (H : Set ℝ), H ⊆ Ioo 0 1 → ∀ W : C,
      (fun z => (⟨Φ (.inl z.1), mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (fun y => Φ (.inl y)) z.1 z.2.1,
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (fun y => Φ (.inl y)) z.1 z.2.2.1, z.2.2.2⟩ :
          Σ x : B.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord X i q) H W =
      rod (discCoord (unionModel P X Z) (P.indexEquiv.symm (.inl i)) (unionMap Φ q c)) H W := by
    intro i H hH W
    rw [image_rod (j := fun y => Φ (Sum.inl y)) (φ := id) (fun t _ => hjl _)
      (fun t ht => hd i t (hH ht)) (fun t ht => hul i t (hH ht))
      (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩)
      (fun t _ => (eventually_unionMap_inl Φ i h1).mono fun w hw => hw.symm), image_id]
  have hB : ∀ i, (fun z => (⟨Φ (.inr z.1),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (fun y => Φ (.inr y)) z.1 z.2.1,
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (fun y => Φ (.inr y)) z.1 z.2.2.1, z.2.2.2⟩ :
          Σ x : B.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord Z i c) (Ioo 0 1) (m i) =
      rod (discCoord (unionModel P X Z) (P.indexEquiv.symm (.inr i)) (unionMap Φ q c)) (Ioo 0 1)
        (m i) := by
    intro i
    rw [image_rod (j := fun y => Φ (Sum.inr y)) (φ := id) (fun t _ => hjr _) (hdc i) (hur i)
      (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩)
      (fun t _ => (eventually_unionMap_inr Φ i h1).mono fun w hw => hw.symm), image_id]
  have hcol : BordismFigure.map (fun y => Φ (.inl y))
      (Figure.image (𝓡∂ (2 + 1)) (arcChart X a b q (1 / 4)) (columnFigure E)) =
      Figure.image (𝓡∂ (2 + 1)) (arcChart (unionModel P X Z) (P.indexEquiv.symm (.inl a))
        (P.indexEquiv.symm (.inl b)) (unionMap Φ q c) (1 / 4)) (columnFigure E) :=
    map_arcColumn X E (fun p hp => (hq.regular_arc p
      ⟨hp.1, Ioo_subset_Ioo (by norm_num) (by norm_num) hp.2⟩).mdifferentiableAt (by simp))
      (fun p _ => hjl _) fun p hp =>
      ((eventually_unionMap_arc Φ (ball_subset_ball (by norm_num) hp.1)).self_of_nhds).symm
  refine Prod.ext ?_ ?_
  · show (verticalPart _ _ _).1 ∪ (verticalPart _ _ _).1 ∪ _ =
      (BordismFigure.map (fun y => Φ (.inl y))
          (handleFigure X a b q (range G.keep) lS (1 / 4) E)).1 ∪ _
    rw [show ({(unionModel P X Z).mark (P.indexEquiv.symm (.inl a)) V,
          (unionModel P X Z).mark (P.indexEquiv.symm (.inl b)) V'} : Set _) =
        (fun i => (unionModel P X Z).mark i (unionLab P lS m i)) ''
          {P.indexEquiv.symm (.inl a), P.indexEquiv.symm (.inl b)} by
      rw [image_pair, hl₁, hl₁, hV, hV'],
      verticalPart_marks (unionModel P X Z) _ _ _ _ fun i _ t ht => hu i t ht,
      verticalPart_marks (unionModel P X Z) _ _ _ _ fun i _ t ht => hu i t (hfeet ht),
      biUnion_range, biUnion_pair, ← hcol, hl₁, hl₁, ← hA a _ (fun t ht => hfeet ht),
      ← hA b _ (fun t ht => hfeet ht), ← P'.indexEquiv.symm.surjective.iUnion_comp, iUnion_sum]
    simp only [keep_union_inl hkeep, keep_union_inr hkeep, hl₁, hl₂, ← hA _ _ Subset.rfl, ← hB,
      ← image_iUnion]
    rw [handleFigure, show ({X.mark a V, X.mark b V'} : Set _) =
        (fun i => X.mark i (lS i)) '' {a, b} by rw [image_pair, hV, hV']]
    show _ = (_ '' ((verticalPart _ _ _).1 ∪ (verticalPart _ _ _).1 ∪ _)) ∪ _
    rw [verticalPart_marks X _ _ _ _ fun i _ t ht => hd i t ht,
      verticalPart_marks X _ _ _ _ fun i _ t ht => hd i t (hfeet ht), biUnion_range, biUnion_pair,
      image_union, image_union, image_union]
    show _ = _ ∪ _ '' (⋃ i, rod (discCoord Z i c) (Ioo 0 1) (m i))
    ac_rfl
  · show ∅ ∪ ∅ ∪ _ = _ '' (∅ ∪ ∅ ∪ _) ∪ _ '' ∅
    rw [empty_union, empty_union, image_empty, union_empty]
    simp only [empty_union]
    exact (congrArg Prod.snd hcol).symm

end BordismPresentation.ModularFunctor

end
