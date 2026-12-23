/-
Tests for excision surgery along a pair of tori.
-/
import Canon.TopologicalTheories.Excision.Setting
import Canon.Lemmas.TopologicalTheories.Excision.TorusExample
import Canon.Lemmas.TopologicalTheories.Excision.TorusAway
import Canon.Lemmas.TopologicalTheories.Excision.TorusLinkAway
import Canon.Lemmas.TopologicalTheories.Excision.TorusBare
import Canon.Lemmas.TopologicalTheories.Excision.TorusClasses
import Canon.Lemmas.TopologicalTheories.Excision.WinkLink
import Canon.Lemmas.GaugeAnalysis.ExcisionEvenExample
import Canon.Lemmas.InstantonFloer.TransverseSurface
import Canon.Lemmas.InstantonFloer.CollarSurface
import Canon.Lemmas.InstantonFloer.SurfaceOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Tests for excision along tori

Two three-tori are cut and reglued into one.  The surgery really exchanges the sides of the tori:
the identity is no excision.  A reversed orientation spoils a collar.  Each torus is a transverse
surface which misses the link and meets `ω` an odd number of times, a component missing tori, link
and `ω` breaks the non-integral hypothesis, as a bare three-torus beside the two does and one in
which surfaces meet link and `ω` only evenly, and every excision is a Floer excision in the
library's sense.  An arc between two circles is the 1-manifold of a twisted link, and of none with
the circles left out, and no such 1-manifold runs across the link.  The classes dual to the tori of
the example are neither zero alone nor all classes.  Euclidean space and a one-point link give no
twisted link, and a surgery that turns over a component away from the tori is no excision.  Smooth
functions stay smooth under the surgery and on the collars.
-/

noncomputable section

namespace FarTopology.Excision.SettingSanity

open scoped Manifold ContDiff Topology
open Set Topology
open InstantonWeb
open TorusModel

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair

/-- Two three-tori, each crossed by one circle, go to one three-torus crossed by one circle. -/
example : TorusExcision pairLink torusLink := torusExample

/-- The same surgery undone: one three-torus goes to two. -/
example : TorusExcision torusLink pairLink := torusExample.symm

/-- A collar that preserves orientation in the coordinates of angles and height is positive. -/
theorem isPositiveCollar_of_preservesAt {X : TwistedLink} {c : TorusLine → X.Y}
    {f : Coord 3 → X.Y} (hc : ∀ q, (c ∘ torusCoord) q = f q)
    (hf : ∀ q, spaceOrientation.PreservesAt X.orientation f q) : IsPositiveCollar X c :=
  isPositiveCollar_collar hc hf

/-- A twisted link with its orientation reversed. -/
def reversed (X : TwistedLink) : TwistedLink where
  Y := X.Y
  orientation := -X.orientation
  link := X.link
  curve := X.curve
  isSmoothLink := X.isSmoothLink
  isLinkLocus := X.isLinkLocus

/-- A positive collar is not positive for the reversed orientation. -/
theorem not_isPositiveCollar_reversed {X : TwistedLink} {c : TorusLine → X.Y}
    (h : IsPositiveCollar X c) : ¬ IsPositiveCollar (reversed X) c := fun h' => by
  have h1 := h 0
  have h2 := h' 0
  simp only [Manifold.frameSign] at h1 h2
  split_ifs at h1 h2 with e1 e2
  · obtain ⟨b, hb, ho⟩ := e1
    obtain ⟨b', hb', ho'⟩ := e2
    obtain rfl : b' = b := DFunLike.coe_injective (hb'.trans hb.symm)
    exact Module.Ray.ne_neg_self _ (ho.symm.trans ho')
  all_goals norm_num at *

/-- The same collars are no collar pair in the reversed manifold. -/
theorem not_isCollarPair_reversed :
    ¬ IsCollarPair (reversed torusLink) {(1, 1)} collar' := fun h =>
  not_isPositiveCollar_reversed (X := torusLink) (isCollarPair_collar'.1 0).2.2.1 (h.1 0).2.2.1

/-- The surgery really exchanges the tori: with equal collars the identity is no excision. -/
theorem cut_ne_id {X : TwistedLink} (D : TorusExcision X X) (h : D.collar' = D.collar) :
    D.cut ≠ id := fun hid => by
  have h1 := D.cut_pos 0 (1, 1) 1 one_pos
  rw [hid, h] at h1
  exact disjoint_left.1 D.isCollarPair.2 ⟨_, rfl⟩ ⟨_, h1.symm⟩

/-- The 1-manifold crosses each torus. -/
theorem nonempty_feet {X X' : TwistedLink} (D : TorusExcision X X') : D.feet.Nonempty :=
  Finset.card_pos.1 D.odd_feet.pos

/-- The standard torus is orientable. -/
theorem nonempty_rOrientation_standardTorus :
    Nonempty (TopManifold.ROrientation ℤ 2 (Circle × Circle)) :=
  InstantonFloer.nonempty_rOrientation_of_homeomorph
    ((((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).prodCongr
      (AddCircle.homeomorphCircle one_ne_zero)).symm).trans Homeomorph.finTwoArrow.symm)
    InstantonFloer.nonempty_rOrientation_torus

/-- Every point of the standard torus is in a plane that is an open part of it. -/
theorem exists_plane (τ : Circle × Circle) :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → Circle × Circle, IsOpenEmbedding ψ ∧ τ ∈ range ψ :=
  ⟨Prod.map (fun h => Circle.exp (heightAngle 2 (Complex.arg (τ.1 : ℂ)) h))
      (fun h => Circle.exp (heightAngle 2 (Complex.arg (τ.2 : ℂ)) h)) ∘
        Homeomorph.finTwoArrow ∘ EuclideanSpace.equiv (Fin 2) ℝ,
    ((isOpenEmbedding_heightAngle two_pos le_rfl _).prodMap
      (isOpenEmbedding_heightAngle two_pos le_rfl _)).comp
        (Homeomorph.finTwoArrow.isOpenEmbedding.comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isOpenEmbedding),
    0, Prod.ext (by simp [heightAngle, Circle.exp_arg]) (by simp [heightAngle, Circle.exp_arg])⟩

/-- Each torus is an oriented surface that misses the link and meets `ω` transversely in an odd
number of points. -/
theorem exists_isTransverseSurface {X X' : TwistedLink} (D : TorusExcision X X') (i : Fin 2) :
    ∃ S ⊆ range (D.collar i), Disjoint S X.link ∧
      ∃ G, InstantonFloer.IsTransverseSurface X.curve S G ∧ Odd G.card := by
  obtain ⟨hc, -, -, hK, hF⟩ := D.isCollarPair.1 i
  obtain ⟨S, hS⟩ := InstantonFloer.exists_isTransverseSurface_of_collar hc exists_plane
    nonempty_rOrientation_standardTorus
  obtain ⟨G, hG, hcard⟩ := hS X.curve D.feet hF
  have h0 : ∀ A, D.collar i ⁻¹' A = ∅ → Disjoint S A := fun A hA => by
    obtain ⟨G', hG', hc'⟩ := hS A ∅ (by simpa using hA)
    rw [disjoint_left]
    intro y hy hyA
    have hm := (hG'.mem_iff ⟨y, hy⟩).2 hyA
    simp [Finset.card_eq_zero.1 hc'] at hm
  refine ⟨S, fun y hy => by_contra fun hy' => ?_, h0 _ (preimage_eq_empty hK.symm), G, hG,
    hcard ▸ D.odd_feet⟩
  exact disjoint_left.1 (h0 (range (D.collar i))ᶜ (by simp)) hy hy'

/-- The surgery keeps the tori's own points: the old tori are the surfaces of height zero. -/
theorem mem_tori_iff {X X' : TwistedLink} (D : TorusExcision X X') (i : Fin 2)
    (p : Circle × Circle) (s : ℝ) : D.collar i (p, s) ∈ D.tori ↔ s = 0 := by
  refine ⟨fun h => by_contra fun hs => D.isCollarPair.notMem_coreTori i p hs h, ?_⟩
  rintro rfl
  exact mem_iUnion.2 ⟨i, p, rfl⟩

/-- The tori of the surgery back are the new tori. -/
theorem tori_symm {X X' : TwistedLink} (D : TorusExcision X X') (y : X'.Y) :
    y ∈ D.symm.tori ↔ ∃ i p, D.collar' i (p, 0) = y := by
  simp [TorusExcision.tori, TorusExcision.symm, coreTori]

/-- Undoing twice gives the surgery. -/
theorem symm_symm {X X' : TwistedLink} (D : TorusExcision X X') : D.symm.symm = D := rfl

/-- Going there and back changes nothing off the tori. -/
theorem symm_cut_cut {X X' : TwistedLink} (D : TorusExcision X X') {y : X.Y} (hy : y ∉ D.tori) :
    D.symm.cut (D.cut y) = y := D.uncut_cut y hy

/-- The identification is smooth: smooth functions on the new manifold become smooth functions on
the old one off the tori. -/
theorem contMDiffOn_comp_cut {X X' : TwistedLink} (D : TorusExcision X X') {f : X'.Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f ∘ D.cut) D.toriᶜ :=
  hf.comp_contMDiffOn D.contMDiffOn_cut

/-- The collars are smooth: on them smooth functions become smooth functions of the angles and the
height. -/
theorem contMDiff_comp_collar {X X' : TwistedLink} (D : TorusExcision X X') (i : Fin 2)
    {f : X.Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (f ∘ D.collar i) :=
  hf.comp (D.isCollarPair.1 i).2.1

/-- In the example both copies meet the tori, so the non-integral hypothesis holds. -/
theorem isNonIntegralAway_example : torusExample.IsNonIntegralAway := by
  intro y hy
  obtain ⟨k, p, rfl⟩ := exists_copy y
  have hz : copy k (mk (angles p).1 (angles p).2.1 1) ∈ torusExample.tori :=
    (mem_coreTori_collar_iff k _).2 (by rw [angles_mk])
  refine absurd hz (disjoint_left.1 hy ?_)
  have hc : IsPreconnected (range fun u : Circle => copy k (mk (angles p).1 (angles p).2.1 u)) :=
    isPreconnected_range ((contMDiff_copy k).continuous.comp
      (continuous_mk.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))))
  exact hc.subset_connectedComponent ⟨(angles p).2.2, by simp [mk_angles]⟩ ⟨1, rfl⟩

/-- With one more three-torus, crossed by its circle and left alone by the surgery, the hypothesis
holds and has something to say: that component misses the tori. -/
theorem isNonIntegralAway_nonvacuous :
    awayExample.IsNonIntegralAway ∧
      ∃ y, Disjoint (connectedComponent y) awayExample.tori :=
  ⟨isNonIntegralAway_awayExample, Sum.inr (mk 1 1 1), disjoint_connectedComponent_inr _⟩

/-- Some excision with a component away from the tori satisfies the hypothesis: it does not ask
that every component meet the tori. -/
theorem exists_isNonIntegralAway_away :
    ∃ (X X' : TwistedLink) (D : TorusExcision X X'),
      D.IsNonIntegralAway ∧ ∃ y, Disjoint (connectedComponent y) D.tori :=
  ⟨_, _, awayExample, isNonIntegralAway_nonvacuous⟩

/-- A twisted link with a knot: the knot lies in a component away from the tori, is carried to
the new knot, and gives that component the non-integral condition. -/
theorem link_example :
    knotExample.IsNonIntegralAway ∧ tripleKnot.link.Nonempty ∧
      knotExample.cut '' tripleKnot.link = doubleKnot.link :=
  ⟨isNonIntegralAway_knotExample, ⟨Sum.inr (mk 1 1 1), mk 1 1 1, by simp [axis, angles_mk], rfl⟩,
    knotExample.image_link⟩

/-- A component that misses the tori, the link and `ω` breaks the non-integral hypothesis. -/
theorem not_isNonIntegralAway {X X' : TwistedLink} (D : TorusExcision X X') {y : X.Y}
    (hT : Disjoint (connectedComponent y) D.tori)
    (hK : Disjoint (connectedComponent y) X.link)
    (hw : Disjoint (connectedComponent y) X.curve) : ¬ D.IsNonIntegralAway := fun h => by
  obtain ⟨S, hS, ⟨F, hF, hodd⟩ | ⟨-, G, hG, hodd⟩⟩ := h y hT
  · obtain ⟨x, hx⟩ := Finset.card_pos.1 hodd.pos
    exact disjoint_left.1 hK (hS x.2) ((hF.mem_iff x).1 hx)
  · obtain ⟨x, hx⟩ := Finset.card_pos.1 hodd.pos
    exact disjoint_left.1 hw (hS x.2) ((hG.mem_iff x).1 hx)

/-- A surface met once by the link is enough on a component that misses the tori. -/
theorem isNonIntegralAway_of_meets_link {X X' : TwistedLink} (D : TorusExcision X X')
    (h : ∀ y, Disjoint (connectedComponent y) D.tori → ∃ S ⊆ connectedComponent y,
      ∃ F, InstantonFloer.IsTransverseSurface X.link S F ∧ F.card = 1) :
    D.IsNonIntegralAway := fun y hy => by
  obtain ⟨S, hS, F, hF, h1⟩ := h y hy
  exact ⟨S, hS, Or.inl ⟨F, hF, h1 ▸ odd_one⟩⟩

/-- Every excision is a Floer excision in the sense of the library. -/
theorem isFloerExcision {X X' : TwistedLink} (D : TorusExcision X X') :
    InstantonFloer.IsFloerExcision X.link X.curve X'.link X'.curve D.collar D.collar' D.cut := by
  let e : {y : X.Y // y ∉ coreTori D.collar} ≃ₜ {y : X'.Y // y ∉ coreTori D.collar'} :=
    { toFun := fun y => ⟨D.cut y, D.mapsTo_cut y.2⟩
      invFun := fun y => ⟨D.uncut y, D.mapsTo_uncut y.2⟩
      left_inv := fun y => Subtype.ext (D.uncut_cut y y.2)
      right_inv := fun y => Subtype.ext (D.cut_uncut y y.2)
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.1
        D.contMDiffOn_cut.continuousOn).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.1
        D.contMDiffOn_uncut.continuousOn).subtype_mk _ }
  have hopen : IsOpen (coreTori D.collar')ᶜ :=
    (isClosed_iUnion_of_finite fun i => (isCompact_range
      ((D.isCollarPair'.1 i).1.continuous.comp (by fun_prop))).isClosed).isOpen_compl
  refine ⟨X.isLinkLocus, X'.isLinkLocus, fun i => ⟨(D.isCollarPair.1 i).1,
    (D.isCollarPair'.1 i).1, preimage_eq_empty (D.isCollarPair.1 i).2.2.2.1.symm⟩,
    D.isCollarPair.2, D.isCollarPair'.2, hopen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding,
    ?_, D.cut_neg, D.cut_pos, D.image_link.symm, D.cut_mem_curve_iff,
    D.feet, D.odd_feet, fun i => ⟨(D.isCollarPair.1 i).2.2.2.2, (D.isCollarPair'.1 i).2.2.2.2⟩⟩
  exact Subset.antisymm (image_subset_iff.2 D.mapsTo_cut) fun y hy =>
    ⟨D.uncut y, D.mapsTo_uncut hy, D.cut_uncut y hy⟩

/-- A third three-torus with neither link nor `ω`, left alone by the surgery, makes an excision
for which the hypothesis fails. -/
theorem exists_not_isNonIntegralAway :
    ∃ (X X' : TwistedLink) (D : TorusExcision X X'), ¬ D.IsNonIntegralAway :=
  ⟨_, _, bareExample, not_isNonIntegralAway_bareExample⟩

open GaugeAnalysis.EvenExample in
/-- Parity matters: it is not enough that on each component away from the tori some surface off
the link meets `ω`. -/
theorem isNonIntegralAway_needs_odd :
    ¬ ∀ (X X' : TwistedLink) (D : TorusExcision X X'),
      (∀ y, Disjoint (connectedComponent y) D.tori → ∃ S ⊆ connectedComponent y,
        Disjoint S X.link ∧
          ∃ G, InstantonFloer.IsTransverseSurface X.curve S G ∧ G.Nonempty) →
      D.IsNonIntegralAway := fun h =>
  not_isNonIntegralAway_evenExample (h _ _ evenExample meets_curve_evenExample)

open GaugeAnalysis.EvenExample InstantonFloer.TorusWink Manifold.FlatTorus in
/-- Parity matters for the link too: it is not enough that on each component away from the tori
some surface meets the link. -/
theorem isNonIntegralAway_needs_odd_link :
    ¬ ∀ (X X' : TwistedLink) (D : TorusExcision X X'),
      (∀ y, Disjoint (connectedComponent y) D.tori → ∃ S ⊆ connectedComponent y,
        ∃ F, InstantonFloer.IsTransverseSurface X.link S F ∧ F.Nonempty) →
      D.IsNonIntegralAway := fun h => by
  classical
  refine not_isNonIntegralAway_evenExample (h _ _ evenExample ?_)
  rintro (y | p) hy
  · exact absurd hy (not_disjoint_connectedComponent_inl y)
  · obtain ⟨G, hG, hcard⟩ := exists_surface_inr (C₁ := tripleEven.link)
      (InstantonFloer.TorusSlice.isTransverseSurface 0 0 (r := 1 / 2) (by norm_num) le_rfl link
        {⟨proj (pt 0 0), rfl⟩, ⟨proj (pt 0 (1 / 2)), rfl⟩} fun y _ _ _ => by
          simp only [Finset.mem_insert, Finset.mem_singleton, or_and_right, exists_or,
            exists_eq_left, Fin.forall_fin_two]
          exact or_congr (and_congr eq_comm eq_comm) (and_congr eq_comm eq_comm))
      fun q => by simp
    exact ⟨_, connectedComponent_inr p ▸ image_subset_range _ _, G, hG,
      Finset.card_pos.1 (hcard ▸ Finset.card_pos.2 (Finset.insert_nonempty _ _))⟩

open GaugeAnalysis.EvenExample in
/-- Missing the link matters: it is not enough that on each component away from the tori some
surface, through the link or not, meets `ω` an odd number of times. -/
theorem isNonIntegralAway_needs_off_link :
    ¬ ∀ (X X' : TwistedLink) (D : TorusExcision X X'),
      (∀ y, Disjoint (connectedComponent y) D.tori → ∃ S ⊆ connectedComponent y,
        ∃ G, InstantonFloer.IsTransverseSurface X.curve S G ∧ Odd G.card) →
      D.IsNonIntegralAway := fun h =>
  not_isNonIntegralAway_evenExample (h _ _ evenExample meets_curve_odd_evenExample)

/-- Two parallel circles of the three-torus and an arc between them form a twisted link whose
1-manifold has its two ends on the link. -/
theorem arc_example :
    (WinkModel.winkLink.curve ∩ WinkModel.winkLink.link).ncard = 2 := by
  rw [WinkModel.curve_inter_link, ncard_pair]
  intro h
  obtain ⟨k, hk⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 h 1
  simp only [InstantonFloer.TorusWink.pt_apply_one] at hk
  have h2 : ((2 * k : ℤ) : ℝ) = 1 := by push_cast; linarith
  norm_cast at h2
  omega

/-- The boundary of `ω` is on the link: no twisted link has that arc and the empty link. -/
theorem not_exists_arc_without_link :
    ¬ ∃ (X : TwistedLink) (e : X.Y ≃ₜ Manifold.FlatTorus 3),
      X.link = ∅ ∧ e '' X.curve = InstantonFloer.TorusWink.arc := by
  rintro ⟨X, e, hK, hC⟩
  have h0 : Manifold.FlatTorus.proj (InstantonFloer.TorusWink.pt 0 0) ∈
      InstantonFloer.TorusWink.arc :=
    InstantonFloer.TorusWink.proj_pt_mem_arc ⟨le_rfl, by norm_num⟩
  rw [← hC] at h0
  obtain ⟨x, hx, hxe⟩ := h0
  obtain ⟨φ, -, hxφ, hφ⟩ := X.isLinkLocus.2.1 x ⟨hx, by simp [hK]⟩
  refine InstantonFloer.TorusWink.not_exists_chart_arc_end
    ⟨e.symm.toOpenPartialHomeomorph.trans φ, ?_, fun y hy => ?_⟩
  · simp [← hxe, hxφ]
  · have hy' : e.symm y ∈ φ.source := by simpa using hy
    rw [← hC]
    refine Iff.trans ?_ (hφ _ hy')
    exact ⟨fun ⟨z, hz, hze⟩ => by simp [← hze, hz], fun h => ⟨_, h, e.apply_symm_apply y⟩⟩

/-- The 1-manifold of a triple ends where it meets the link: in no chart it runs straight across a
point of the link. -/
theorem not_curve_across_link (X : TwistedLink) {k : X.Y} (hk : k ∈ X.curve ∩ X.link)
    {φ : OpenPartialHomeomorph X.Y (EuclideanSpace ℝ (Fin 3))} (hφ : k ∈ φ.source) :
    ¬ ∀ y ∈ φ.source, y ∈ X.curve ↔ φ y 1 = 0 ∧ φ y 2 = 0 := by
  intro h
  obtain ⟨ψ, -, hψ, hl⟩ := X.isLinkLocus.2.2 k hk
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => φ k + t • EuclideanSpace.single 0 1
  have hγ : Continuous γ := by fun_prop
  have h0 : γ 0 = φ k := by simp [γ]
  have hU : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ φ.target ∩ φ.symm ⁻¹' ψ.source := by
    refine hγ.continuousAt.eventually_mem ?_
    rw [h0]
    refine Filter.inter_mem (φ.open_target.mem_nhds (φ.map_source hφ)) ?_
    refine (φ.continuousAt_symm (φ.map_source hφ)).preimage_mem_nhds ?_
    rw [φ.left_inv hφ]
    exact ψ.open_source.mem_nhds hψ
  obtain ⟨ε, hε, hU⟩ := Metric.eventually_nhds_iff_ball.1 hU
  have hI : ∀ t ∈ Icc (-(ε / 2)) (ε / 2), γ t ∈ φ.target ∧ φ.symm (γ t) ∈ ψ.source :=
    fun t ht => hU t (by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
  have hC : ∀ t ∈ Icc (-(ε / 2)) (ε / 2), φ.symm (γ t) ∈ X.curve := fun t ht => by
    rw [h _ (φ.map_target (hI t ht).1), φ.right_inv (hI t ht).1]
    have := (h k hφ).1 hk.1
    simpa [γ] using this
  let g : ℝ → ℝ := fun t => ψ (φ.symm (γ t)) 1
  have hg : ∀ t ∈ Icc (-(ε / 2)) (ε / 2), 0 ≤ g t := fun t ht =>
    ((hl _ (hI t ht).2).2.1 (hC t ht)).2.2
  have hg0 : g 0 = 0 := by
    show ψ (φ.symm (γ 0)) 1 = 0
    rw [h0, φ.left_inv hφ]
    exact ((hl k hψ).1.1 hk.2).1
  have hgc : ContinuousOn g (Icc (-(ε / 2)) (ε / 2)) := by
    refine (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn ?_
    refine ψ.continuousOn.comp (φ.continuousOn_symm.comp hγ.continuousOn fun t ht => (hI t ht).1)
      fun t ht => (hI t ht).2
  have hgi : InjOn g (Icc (-(ε / 2)) (ε / 2)) := fun s hs t ht hst => by
    have e : ψ (φ.symm (γ s)) = ψ (φ.symm (γ t)) := by
      have h1 := (hl _ (hI s hs).2).2.1 (hC s hs)
      have h2 := (hl _ (hI t ht).2).2.1 (hC t ht)
      ext i
      fin_cases i
      · exact h1.1.trans h2.1.symm
      · exact hst
      · exact h1.2.1.trans h2.2.1.symm
    have e := φ.symm.injOn (hI s hs).1 (hI t ht).1 (ψ.injOn (hI s hs).2 (hI t ht).2 e)
    simpa [γ] using congrArg (· 0) e
  have hm : (0 : ℝ) ∈ Icc (-(ε / 2)) (ε / 2) := ⟨by linarith, by linarith⟩
  have hl' : -(ε / 2) ∈ Icc (-(ε / 2)) (ε / 2) := left_mem_Icc.2 (by linarith)
  have hr : ε / 2 ∈ Icc (-(ε / 2)) (ε / 2) := right_mem_Icc.2 (by linarith)
  rcases hgc.strictMonoOn_of_injOn_Icc' (by linarith) hgi with hs | hs
  · exact absurd (hs hl' hm (by linarith)) (by rw [hg0]; exact (hg _ hl').not_gt)
  · exact absurd (hs hm hr (by linarith)) (by rw [hg0]; exact (hg _ hr).not_gt)

/-- The group `φ` of the example: a class dual to the tori is one on a circle that crosses them
once, and some class is not dual to them. -/
theorem tori_dualClasses :
    (∃ s ∈ dualClasses torusExample.tori, s.1 _ crossingLoop = 1) ∧
      ∃ s : signClasses Pair, s ∉ dualClasses torusExample.tori :=
  ⟨exists_mem_dualClasses_tori, exists_notMem_dualClasses_tori⟩

/-- The coordinates are the two angles and the height. -/
theorem torusCoord_height : (torusCoord (EuclideanSpace.single 2 1)).2 = 1 := by
  simp [torusCoord]

/-- The link of a triple is closed. -/
theorem isClosed_link (X : TwistedLink) : IsClosed X.link := by
  obtain ⟨n, e, he, -, hK⟩ := X.isSmoothLink
  rw [← hK]
  exact isClosed_iUnion_of_finite fun i =>
    (isCompact_range (he i).isEmbedding.continuous).isClosed

/-- The 1-manifold of a triple is closed. -/
theorem isClosed_curve (X : TwistedLink) : IsClosed X.curve := X.isLinkLocus.1

/-- The 3-manifold of a triple is smooth: any two of its charts differ by a smooth function. -/
theorem contDiffOn_chart_change (X : TwistedLink)
    {e e' : OpenPartialHomeomorph X.Y (EuclideanSpace ℝ (Fin 3))} (he : e ∈ atlas _ X.Y)
    (he' : e' ∈ atlas _ X.Y) : ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  have h := (contDiffGroupoid ∞ (𝓡 3)).compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  simpa [contDiffPregroupoid] using h.1

/-- The 3-manifold of a triple is closed: none is Euclidean space. -/
theorem not_exists_link_on_space :
    ¬ ∃ X : TwistedLink, Nonempty (X.Y ≃ₜ EuclideanSpace ℝ (Fin 3)) := by
  rintro ⟨X, ⟨e⟩⟩
  have := e.compactSpace
  exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 3)))
    inferInstance

/-- The link of a triple consists of circles: it is no single point. -/
theorem not_exists_point_link : ¬ ∃ (X : TwistedLink) (y : X.Y), X.link = {y} := by
  rintro ⟨X, y, hy⟩
  obtain ⟨n, e, he, -, hK⟩ := X.isSmoothLink
  rw [hy] at hK
  obtain ⟨i, -⟩ := mem_iUnion.1 (hK.ge (mem_singleton y))
  have h : ∀ u, e i u = y := fun u => hK.le (mem_iUnion.2 ⟨i, u, rfl⟩)
  exact Circle.exp_pi_ne_one ((he i).isEmbedding.injective ((h _).trans (h 1).symm))

/-- Two three-tori with their circles, the second with the reversed orientation. -/
def doubleTurned : TwistedLink :=
  { doubleLink with orientation := orientation.sum (-orientation) }

/-- The surgery cannot turn over a component away from the tori: cutting and regluing two
three-tori and leaving a third alone is no excision when the third is reversed. -/
theorem not_exists_excision_turned : ¬ ∃ D : TorusExcision tripleLink doubleTurned,
    D.collar = (fun k p => Sum.inl (TorusModel.collar k p)) ∧
      D.cut = Sum.map TorusModel.cut id := by
  rintro ⟨D, hc, hcut⟩
  have hy : (Sum.inr (mk 1 1 1) : Triple) ∉ coreTori D.collar := by
    rw [hc]
    exact (notMem_coreTori_inl_iff _).2 trivial
  have h := D.preserves_cut _ hy
  rw [hcut] at h
  obtain ⟨A, hA, hA'⟩ := (Manifold.Orientation.preservesAt_sumMap_inr_iff
    pairOrientation orientation orientation (-orientation) TorusModel.cut id (mk 1 1 1)).1 h
  obtain ⟨B, hB, hB'⟩ := Manifold.Orientation.preservesAt_id orientation (mk 1 1 1)
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact Module.Ray.ne_neg_self _ (hB'.symm.trans hA')

end FarTopology.Excision.SettingSanity

end
