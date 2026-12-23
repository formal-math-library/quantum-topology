/-
Cobordisms with two handles in one cylinder.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.PartGraph
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Rod
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Square

/-!
# Two handles in one cylinder

A double handle map shows a bordism as the cylinder over a smooth model with the corresponding
points of two pairs of top discs identified.  Two decorated cobordisms shown in this way with the
same pairs, with the figure of two handles, differ by the cylinder of the identity between the
models of their outgoing ends: the homeomorphism of the spaces which commutes with the maps is
regular along the graph and is the identity of the surfaces on the ends.

## Main definitions

* `BordismPresentation.ModularFunctor.IsDoubleHandleMap X Y k g a b c d B q`.
* `BordismPresentation.ModularFunctor.doubleFigure`: the figure of two handles.

## Main results

* `BordismPresentation.ModularFunctor.IsDoubleHandleMap.comp_cylinderMor_eq`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Manifold AlgebraicTopology

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {X : SmoothModel S} {Y : SmoothModel T}

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The figure of one handle on the pair `a`, `b`: short ribbons at the feet and the column. -/
def pairFigure {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
    (q : X.surface.carrier × ℝ → W) (a b : S.index) {V V' : C}
    (E : RibbonDiagramB C (.of (V, true)) (.of (V', false))) : BordismFigure C W :=
  (rod (discCoord X a q) (Ioc 0 (1 / 4)) V ∪ rod (discCoord X b q) (Ioc 0 (1 / 4)) V', ∅) ⊔
    Figure.image (𝓡∂ (2 + 1)) (arcChart X a b q (1 / 4)) (columnFigure E)

/-- The figure of two handles: the lines over the circles `k j` with the labels `l j` and the
figures of the two pairs. -/
def doubleFigure {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
    (q : X.surface.carrier × ℝ → W) (k : T.index → S.index) (l : T.index → C)
    (a b c d : S.index) {V V' U U' : C} (E : RibbonDiagramB C (.of (V, true)) (.of (V', false)))
    (E' : RibbonDiagramB C (.of (U, true)) (.of (U', false))) : BordismFigure C W :=
  (⋃ j, rod (discCoord X (k j) q) (Ioo 0 1) (l j), ∅) ⊔ pairFigure q a b E ⊔ pairFigure q c d E'

omit [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
variable (X Y) in
/-- The map `q` shows `B` as the cylinder over `X` with the top discs of `a`, `b` and those of
`c`, `d` identified, the top mapped to the outgoing end by `g` and the circles `k`. -/
structure IsDoubleHandleMap (k : T.index → S.index) (g : S.surface.carrier → T.surface.carrier)
    (a b c d : S.index) (B : BordismB X.surface Y.surface)
    (q : X.surface.carrier × ℝ → B.carrier) : Prop where
  /-- The map is continuous on the cylinder. -/
  continuousOn : ContinuousOn q (univ ×ˢ Icc 0 1)
  /-- It is onto. -/
  surjOn : SurjOn q (univ ×ˢ Icc 0 1) univ
  /-- It identifies exactly the corresponding points of the top discs of the two pairs. -/
  eq_iff : ∀ p ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1,
    ∀ p' ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1,
      q p = q p' ↔ p = p' ∨ p.2 = 1 ∧ p'.2 = 1 ∧
        ((CapPair X a b p.1 p'.1 ∨ CapPair X a b p'.1 p.1) ∨
          (CapPair X c d p.1 p'.1 ∨ CapPair X c d p'.1 p.1))
  /-- The bottom is the incoming end. -/
  bottom : ∀ x, q (x, 0) = B.inEnd x
  /-- The surface is mapped onto the glued surface. -/
  image_body : g '' S.body = T.body
  /-- The top outside the open discs is the glued surface in the outgoing end. -/
  top_body : ∀ x ∈ S.body, q (X.homeo x, 1) = B.outEnd (Y.homeo (g x))
  /-- The top discs of the other circles are their discs in the outgoing end. -/
  top_disc : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, q (X.disc (k j) z, 1) = B.outEnd (Y.disc j z)
  /-- Near the marked points below the map is the incoming collar. -/
  eq_inCollar : ∃ δ > (0 : ℝ), ∀ i, ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ t ∈ Ico 0 δ,
    q (X.disc i z, t) = B.inCollar (halfLineMk t, X.disc i z)
  /-- Near the marked points above the map is the outgoing collar. -/
  eq_outCollar : ∃ δ > (0 : ℝ), ∀ j, ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ t ∈ Ico 0 δ,
    q (X.disc (k j) z, 1 - t) = B.outCollar (halfLineMk t, Y.disc j z)
  /-- The map is regular along the lines over the marked points. -/
  regular : ∀ i, ∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 1,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (discCoord X i q) p
  /-- The coordinates about the first arc are regular. -/
  regular_arc_fst : ∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (arcMap X a b q) p
  /-- The coordinates about the second arc are regular. -/
  regular_arc_snd : ∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (arcMap X c d q) p

variable {k : T.index → S.index} {g : S.surface.carrier → T.surface.carrier} {a b c d : S.index}

/-- The two pairs may be named in either order. -/
theorem IsDoubleHandleMap.symm {B : BordismB X.surface Y.surface}
    {q : X.surface.carrier × ℝ → B.carrier} (h : IsDoubleHandleMap X Y k g a b c d B q) :
    IsDoubleHandleMap X Y k g c d a b B q :=
  { h with
    eq_iff := fun p hp p' hp' => (h.eq_iff p hp p' hp').trans
      (or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl or_comm)))
    regular_arc_fst := h.regular_arc_snd
    regular_arc_snd := h.regular_arc_fst }

/-- The figure of two handles does not depend on their order. -/
theorem doubleFigure_comm {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] (q : X.surface.carrier × ℝ → W)
    (l : T.index → C) {V V' U U' : C} (E : RibbonDiagramB C (.of (V, true)) (.of (V', false)))
    (E' : RibbonDiagramB C (.of (U, true)) (.of (U', false))) :
    doubleFigure q k l a b c d E E' = doubleFigure q k l c d a b E' E :=
  sup_right_comm _ _ _

variable {lS : S.index → C} {l : T.index → C} {V V' U U' : C}
  {E : RibbonDiagramB C (.of (V, true)) (.of (V', false))}
  {E' : RibbonDiagramB C (.of (U, true)) (.of (U', false))}
  {Y' : SmoothModel T} {M : DecoratedCobordism (X.decorate lS) (Y.decorate l)}
  {M' : DecoratedCobordism (X.decorate lS) (Y'.decorate l)}
  {q : X.surface.carrier × ℝ → M.toBordismB.carrier}
  {q' : X.surface.carrier × ℝ → M'.toBordismB.carrier}

omit a b c d k g lS l V V' U U' E E' M M' q q' in
/-- A weighted cylinder of the identity between two models carries the Lagrangian subspaces. -/
theorem carriesLagrangians_of_represents_id {Y Y' : SmoothModel T} {l : T.index → C}
    {d : Y.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y'.surface.carrier} {n : ℤ}
    (hd : Y.Represents Y' (σ := _root_.Equiv.refl T.index) ⟨Homeomorph.refl _, isDiscHomeo_refl⟩ d)
    {A : DecoratedCobordism (Y.decorate l) (Y'.decorate l)} (hA : IsWeightedCylinder A d n) :
    CarriesLagrangians A := by
  have he : (Y.decorate l).lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      (⟨d, d.continuous⟩ : C(Y.surface.carrier, Y'.surface.carrier))) =
      (Y'.decorate l).lagrangian := by
    refine (hd.comap_lagrangian T.lagrangian).trans ?_
    rw [show ((Homeomorph.refl T.surface.carrier : T.surface.carrier ≃ₜ T.surface.carrier) :
      C(T.surface.carrier, T.surface.carrier)) = ContinuousMap.id _ from rfl,
      singularCohomologyB.map_id, Submodule.comap_id]
    rfl
  refine ⟨(hA.pushLagrangian_eq _).trans he, (hA.pullLagrangian_eq _).trans ?_⟩
  rw [← he]
  exact Submodule.map_comap_eq_of_surjective (CGP.surjective_map_of_leftInverse
    (⟨d, d.continuous⟩ : C(Y.surface.carrier, Y'.surface.carrier))
    ⟨d.symm, d.symm.continuous⟩ d.symm_apply_apply) _

/-- **Two cobordisms with the same two handles differ by a change of model.** -/
theorem IsDoubleHandleMap.comp_cylinderMor_eq
    (h : IsDoubleHandleMap X Y k g a b c d M.toBordismB q)
    (h' : IsDoubleHandleMap X Y' k g a b c d M'.toBordismB q')
    (hfig : M.graph.figure = doubleFigure q k l a b c d E E')
    (hfig' : M'.graph.figure = doubleFigure q' k l a b c d E E')
    (hw : M.weight = M'.weight) (hM : M.IsAdmissible) (hM' : M'.IsAdmissible) :
    (Cob.homMk (S := (⟨X.decorate lS⟩ : Cob (cobordismLaws C))) (T := ⟨Y.decorate l⟩) M hM ≫
        cylinderMor Y Y' (Morphism.id T) l) =
      Cob.homMk (S := (⟨X.decorate lS⟩ : Cob (cobordismLaws C))) (T := ⟨Y'.decorate l⟩) M' hM' := by
  -- the homeomorphism
  have hc : ∀ {Z : Type} [TopologicalSpace Z] {Q : X.surface.carrier × ℝ → Z},
      ContinuousOn Q (univ ×ˢ Icc 0 1) →
      Continuous fun p : X.surface.carrier × Icc (0 : ℝ) 1 => Q (p.1, p.2) :=
    fun hQ => hQ.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) fun p => ⟨trivial, p.2.2⟩
  obtain ⟨F, hF⟩ := exists_homeomorph_of_eq_iff (hc h.continuousOn) (hc h'.continuousOn)
    (fun w => by
      obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := h.surjOn (mem_univ w)
      exact ⟨(x, ⟨t, ht⟩), rfl⟩)
    (fun w => by
      obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := h'.surjOn (mem_univ w)
      exact ⟨(x, ⟨t, ht⟩), rfl⟩)
    (Homeomorph.refl _)
    (fun u v => by
      rw [h.eq_iff _ ⟨trivial, u.2.2⟩ _ ⟨trivial, v.2.2⟩]
      exact (h'.eq_iff _ ⟨trivial, u.2.2⟩ _ ⟨trivial, v.2.2⟩).symm)
  replace hF : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, F (q (x, t)) = q' (x, t) :=
    fun x t ht => hF (x, ⟨t, ht⟩)
  -- in the coordinates about the lines and the arcs
  have hline : ∀ i, ∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 1,
      ∀ᶠ p' in 𝓝 p, F (discCoord X i q p') = discCoord X i q' p' := fun i p hp => by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds (⟨trivial, hp.2⟩ :
      p ∈ (univ : Set ℂ) ×ˢ Ioo (0 : ℝ) 1)] with p' hp'
    exact hF _ _ (Ioo_subset_Icc_self hp'.2)
  have harcAt : ∀ a b : S.index, ∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2,
      F (arcMap X a b q p) = arcMap X a b q' p := fun a b p hp => by
    obtain ⟨hp0, hp2⟩ := hp.2
    unfold arcMap
    split_ifs with h1
    · exact hF _ _ ⟨hp0.le, h1⟩
    · exact hF _ _ ⟨by linarith, by linarith [not_le.1 h1]⟩
  have hregLine : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F (discCoord X i q (0, t)) :=
    fun i t ht => isLocalDiffeomorphAt_of_eventually_comp_eq
      (h.regular i _ ⟨mem_ball_self (by norm_num), ht⟩)
      (h'.regular i _ ⟨mem_ball_self (by norm_num), ht⟩)
      (hline i _ ⟨mem_ball_self (by norm_num), ht⟩)
  have hsub : arcNhd ⊆ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2 :=
    prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) (by norm_num))
  have hregArc : ∀ a b : S.index,
      (∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (arcMap X a b q) p) →
      (∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (arcMap X a b q') p) →
      ∀ p ∈ arcNhd,
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F (arcMap X a b q p) :=
    fun a b hr hr' p hp => isLocalDiffeomorphAt_of_eventually_comp_eq (hr p (hsub hp))
      (hr' p (hsub hp))
      (eventually_of_mem ((isOpen_ball.prod isOpen_Ioo).mem_nhds (hsub hp))
        fun p' hp' => harcAt a b p' hp')
  -- the figure
  have hrod : ∀ i, ∀ I ⊆ Ioo (0 : ℝ) 1, ∀ V : C,
      (fun z => (⟨F z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : M'.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
        rod (discCoord X i q) I V = rod (discCoord X i q') I V := fun i I hI V => by
    rw [image_rod (φ := id) (fun t ht => (hregLine i t (hI ht)).mdifferentiableAt (by simp))
      (fun t ht => (h.regular i _ ⟨mem_ball_self (by norm_num), hI ht⟩).mdifferentiableAt
        (by simp))
      (fun t ht => (h'.regular i _ ⟨mem_ball_self (by norm_num), hI ht⟩).mdifferentiableAt
        (by simp))
      (fun t _ => ⟨1, one_pos, hasDerivAt_id t⟩)
      (fun t ht => hline i _ ⟨mem_ball_self (by norm_num), hI ht⟩), image_id]
  have hfeet : Ioc (0 : ℝ) (1 / 4) ⊆ Ioo 0 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hpair : ∀ (a b : S.index) {V V' : C}
      (E : RibbonDiagramB C (.of (V, true)) (.of (V', false))),
      (∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (arcMap X a b q) p) →
      (∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (arcMap X a b q') p) →
      (pairFigure q a b E).map F = pairFigure q' a b E := fun a b _ _ E hr hr' => by
    rw [pairFigure, pairFigure, BordismFigure.map_sup,
      map_arcColumn X (Y := X) (c := a) (d := b) (q' := q') E
        (fun p hp => (hr p (hsub hp)).mdifferentiableAt (by simp))
        (fun p hp => (hregArc a b hr hr' p hp).mdifferentiableAt (by simp))
        fun p hp => harcAt a b p (hsub hp)]
    refine congrArg (· ⊔ _) (Prod.ext ?_ (image_empty _))
    show _ '' (_ ∪ _) = _
    rw [image_union, hrod a _ hfeet, hrod b _ hfeet]
  have hmap : M.graph.figure.map F = M'.graph.figure := by
    rw [hfig, hfig', doubleFigure, doubleFigure, BordismFigure.map_sup, BordismFigure.map_sup,
      hpair a b E h.regular_arc_fst h'.regular_arc_fst,
      hpair c d E' h.regular_arc_snd h'.regular_arc_snd]
    refine congrArg (fun A => A ⊔ _ ⊔ _) (Prod.ext ?_ (image_empty _))
    show _ '' (⋃ _, _) = _
    rw [image_iUnion]
    exact iUnion_congr fun j => hrod _ _ Subset.rfl _
  -- regularity at the graph
  have hreg : ∀ x ∈ M.graph.support, (𝓡∂ (2 + 1)).IsInteriorPoint x →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F x := by
    intro x hx hi
    have hne : x ∉ range M.toBordismB.inEnd ∪ range M.toBordismB.outEnd := fun hx' => by
      refine ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 ?_) hi
      show x ∈ (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier
      rw [← M.toBordismB.range_boundaryMap]
      simpa [BordismB.boundaryMap, BordismB.inEnd, BordismB.outEnd] using hx'
    obtain (hx' | ⟨y, -, hy⟩) | ⟨y, -, hy⟩ := hx
    rotate_left
    · exact absurd (Or.inl ⟨y, hy⟩) hne
    · exact absurd (Or.inr ⟨y, hy⟩) hne
    rw [M.graph.iUnion_chart_image_support_eq, hfig] at hx'
    have hcol : ∀ (a b : S.index) {V V' : C}
        (E : RibbonDiagramB C (.of (V, true)) (.of (V', false))),
        (∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2,
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (arcMap X a b q) p) →
        (∀ p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2,
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (arcMap X a b q') p) →
        ((∃ z ∈ (pairFigure q a b E).1, z.1 = x) ∨
          ∃ w ∈ (pairFigure q a b E).2, x ∈ range w.1) →
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F x := by
      intro a b _ _ E hr hr' hz
      rcases hz with ⟨z, hz, rfl⟩ | ⟨w, hw, hxw⟩
      · rcases hz with (hz | hz) | ⟨w, hw, rfl⟩
        · obtain ⟨t, ht, e⟩ := exists_fst_of_mem_rod hz
          exact e ▸ hregLine a t (hfeet ht)
        · obtain ⟨t, ht, e⟩ := exists_fst_of_mem_rod hz
          exact e ▸ hregLine b t (hfeet ht)
        · exact hregArc a b hr hr' _ (arcPlace_mem_arcNhd (columnSlab_subset_column hw.2))
      · obtain ⟨w₀, hw₀, -, hs⟩ := hw.resolve_left (notMem_empty _)
        rw [hs.range_eq] at hxw
        obtain ⟨s, rfl⟩ := hxw
        exact hregArc a b hr hr' _ (arcPlace_mem_arcNhd (mem_column_of_mem_coupon hw₀ s))
    rcases hx' with ⟨z, hz, rfl⟩ | hxw
    · rcases hz with (hz | hz) | hz
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
        obtain ⟨t, ht, e⟩ := exists_fst_of_mem_rod hj
        exact e ▸ hregLine _ t ht
      · exact hcol a b E h.regular_arc_fst h'.regular_arc_fst (Or.inl ⟨z, hz, rfl⟩)
      · exact hcol c d E' h.regular_arc_snd h'.regular_arc_snd (Or.inl ⟨z, hz, rfl⟩)
    · obtain ⟨w, (hw | hw) | hw, hxw⟩ := mem_iUnion₂.1 hxw
      · exact absurd hw (notMem_empty _)
      · exact hcol a b E h.regular_arc_fst h'.regular_arc_fst (Or.inr ⟨w, hw, hxw⟩)
      · exact hcol c d E' h.regular_arc_snd h'.regular_arc_snd (Or.inr ⟨w, hw, hxw⟩)
  -- the ends
  have hin₀ : ∀ y, F (M.toBordismB.inEnd y) = M'.toBordismB.inEnd y := fun y =>
    (congrArg F (h.bottom y)).symm.trans ((hF y 0 ⟨le_rfl, zero_le_one⟩).trans (h'.bottom y))
  have hout₀ : ∀ y, F (M.toBordismB.outEnd y) = M'.toBordismB.outEnd
      (readHomeo Y Y' (σ := _root_.Equiv.refl T.index) ⟨Homeomorph.refl _, isDiscHomeo_refl⟩
        y) := fun y => by
    obtain ⟨y₀, rfl⟩ := Y.homeo.surjective y
    have hy₀ : readHomeo Y Y' (σ := _root_.Equiv.refl T.index)
        ⟨Homeomorph.refl _, isDiscHomeo_refl⟩ (Y.homeo y₀) = Y'.homeo y₀ :=
      congrArg Y'.homeo (Y.homeo.symm_apply_apply y₀)
    rw [hy₀]
    by_cases hy : y₀ ∈ T.body
    · rw [← h.image_body] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact (congrArg F (h.top_body x hx)).symm.trans
        ((hF _ 1 ⟨zero_le_one, le_rfl⟩).trans (h'.top_body x hx))
    · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hy)
      have hz' := ball_subset_closedBall hz
      exact (congrArg F (h.top_disc j z hz')).symm.trans
        ((hF _ 1 ⟨zero_le_one, le_rfl⟩).trans (h'.top_disc j z hz'))
  obtain ⟨f, A, hf, hA⟩ := exists_cylinder_represents X X
    (σ := _root_.Equiv.refl S.index) ⟨Homeomorph.refl _, isDiscHomeo_refl⟩ 0 lS
  obtain ⟨e, B, he, hB⟩ := exists_cylinder_represents Y Y'
    (σ := _root_.Equiv.refl T.index) ⟨Homeomorph.refl _, isDiscHomeo_refl⟩ 0 l
  have hread : ∀ x : X.surface.carrier, readHomeo X X (σ := _root_.Equiv.refl S.index)
      ⟨Homeomorph.refl _, isDiscHomeo_refl⟩ x = x := fun x => X.homeo.apply_symm_apply x
  have hin : IsEndMatched M.toBordismB.inCollar M'.toBordismB.inCollar F f
      (MarkedPoint.pt '' (X.decorate lS).marks) := by
    obtain ⟨δ₁, hδ₁, h₁⟩ := h.eq_inCollar
    obtain ⟨δ₂, hδ₂, h₂⟩ := h'.eq_inCollar
    rw [SmoothModel.image_pt_marks]
    refine hf.isEndMatched
      (fun x => (hin₀ x).trans (congrArg _ (hread x).symm)) (r := 1 / 4) (by norm_num)
      (by norm_num) (lt_min (lt_min hδ₁ hδ₂) one_pos) fun i z hz t ht => ?_
    obtain ⟨⟨ht₁, ht₂⟩, ht₃⟩ : (t < δ₁ ∧ t < δ₂) ∧ t < 1 := by simpa [lt_min_iff] using ht.2
    rw [← h₁ i z hz t ⟨ht.1, ht₁⟩, hF _ t ⟨ht.1, ht₃.le⟩, h₂ i z hz t ⟨ht.1, ht₂⟩]
    rfl
  have hout : IsEndMatched M.toBordismB.outCollar M'.toBordismB.outCollar F e
      (MarkedPoint.pt '' (Y.decorate l).marks) := by
    obtain ⟨δ₁, hδ₁, h₁⟩ := h.eq_outCollar
    obtain ⟨δ₂, hδ₂, h₂⟩ := h'.eq_outCollar
    rw [SmoothModel.image_pt_marks]
    refine he.isEndMatched hout₀ (r := 1 / 4) (by norm_num)
      (by norm_num) (lt_min (lt_min hδ₁ hδ₂) one_pos) fun j z hz t ht => ?_
    obtain ⟨⟨ht₁, ht₂⟩, ht₃⟩ : (t < δ₁ ∧ t < δ₂) ∧ t < 1 := by simpa [lt_min_iff] using ht.2
    rw [← h₁ j z hz t ⟨ht.1, ht₁⟩, hF _ (1 - t) ⟨by linarith, by linarith [ht.1]⟩,
      h₂ j z hz t ⟨ht.1, ht₂⟩]
    rfl
  have hcomp : ∀ x : M.toBordismB.carrier, ¬ Disjoint (connectedComponent x)
      (range M.toBordismB.inEnd ∪ range M.toBordismB.outEnd) := fun w => by
    obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := h.surjOn (mem_univ w)
    have hpre : IsPreconnected ((fun s => q (x, s)) '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ (h.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨trivial, hs⟩)
    exact not_disjoint_iff.2 ⟨_, hpre.subset_connectedComponent ⟨t, ht, rfl⟩
      ⟨0, ⟨le_rfl, zero_le_one⟩, h.bottom x⟩, Or.inl ⟨x, rfl⟩⟩
  obtain ⟨ψ, hψ, hi, ho, hfigψ⟩ := exists_diffeomorph_over_ends M M' F hf.preserves he.preserves
    hin hout hreg hmap hcomp
  have hAid : Cob.homMk (S := (⟨X.decorate lS⟩ : Cob (cobordismLaws C))) (T := ⟨X.decorate lS⟩)
      A hA.isAdmissible = 𝟙 _ :=
    (cylinderMor_eq_homMk (Morphism.id S) lS rfl hf hA).symm.trans (cylinderMor_id X lS)
  have key := homMk_square_of_diffeomorph_of_weight hM hM' hf.preserves (hf.image_marks lS)
    he.preserves (he.image_marks l) ψ hψ hi ho hfigψ hA hB fun P Q hP hQ => by
      rw [(carriesLagrangians_of_represents_id he hB).weight_isGluing_right hP,
        (carriesLagrangians_of_represents_id hf hA).weight_isGluing_left hQ, hA.2, hB.2, hw,
        add_zero, zero_add]
  rw [hAid] at key
  rw [cylinderMor_eq_homMk (Morphism.id T) l rfl he hB]
  exact key.symm.trans (Category.id_comp _)

end BordismPresentation.ModularFunctor

end
