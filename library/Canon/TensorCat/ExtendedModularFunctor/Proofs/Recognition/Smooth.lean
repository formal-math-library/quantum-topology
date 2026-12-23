/-
Homeomorphisms of decorated cobordisms replaced by diffeomorphisms over given diffeomorphisms of
the ends.
-/
import Canon.DGGPR.Proofs.LawsHold.Support
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.BordismPresentation.Model.Proofs.HomeoSmoothing
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Recognition.Absorb

/-!
# Recognising decorated cobordisms by a homeomorphism

Let a homeomorphism of the manifolds of two decorated cobordisms be a local diffeomorphism along
the graph, carry figure to figure, and on each end be topologically isotopic, relative to a
neighbourhood of the marked points over which it respects the collars, to a given diffeomorphism.
Then a diffeomorphism of the cobordisms is the product with the given diffeomorphisms near the
ends and carries figure to figure.

## Main definitions

* `BordismPresentation.ModularFunctor.IsEndMatched`: the hypothesis at one end.

## Main results

* `BordismPresentation.ModularFunctor.exists_diffeomorph_over_ends`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB CategoryTheory MonoidalCategory DGGPR Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The map `g` carries the end of the collar `c` to that of `c'` by the last member of a path of
homeomorphisms that starts at `f`, and over an open set containing `P`, on which the path is
constant, it respects the collars. -/
def IsEndMatched {X X' F F' : Type*} [TopologicalSpace F] [TopologicalSpace F']
    (c : EuclideanHalfSpace 1 × F → X) (c' : EuclideanHalfSpace 1 × F' → X') (g : X → X')
        (f : F → F') (P : Set F) : Prop :=
  ∃ (H : C(unitInterval × F, F')) (U : Set F) (δ : ℝ),
    (∀ s, Bijective fun x => H (s, x)) ∧ (∀ x, H (0, x) = f x) ∧
    (∀ x, g (c (halfLineMk 0, x)) = c' (halfLineMk 0, H (1, x))) ∧
    IsOpen U ∧ P ⊆ U ∧ (∀ s, ∀ x ∈ U, H (s, x) = H (1, x)) ∧ 0 < δ ∧
    ∀ p : EuclideanHalfSpace 1 × F, halfLineCoord p.1 < δ → p.2 ∈ U → g (c p) = c' (p.1, H (1, p.2))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' S S' : DecoratedSurface C}

/-- **Recognition.**  A homeomorphism of the manifolds of decorated cobordisms which is regular
along the graph, carries figure to figure and matches the ends with diffeomorphisms `f`, `g` up
to isotopy gives a diffeomorphism over `f` and `g` which carries figure to figure. -/
theorem exists_diffeomorph_over_ends (M : DecoratedCobordism R S) (M' : DecoratedCobordism R' S')
    (F : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier)
    {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R'.surface.carrier}
    (hf : R.surface.orientation.Preserves R'.surface.orientation f)
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    (hg : S.surface.orientation.Preserves S'.surface.orientation g)
    (hin : IsEndMatched M.toBordismB.inCollar M'.toBordismB.inCollar F f
      (MarkedPoint.pt '' R.marks))
    (hout : IsEndMatched M.toBordismB.outCollar M'.toBordismB.outCollar F g
      (MarkedPoint.pt '' S.marks))
    (hreg : ∀ x ∈ M.graph.support, (𝓡∂ (2 + 1)).IsInteriorPoint x →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F x)
    (hfig : M.graph.figure.map F = M'.graph.figure)
    (hcomp : ∀ x : M.toBordismB.carrier, ¬ (Disjoint (connectedComponent x)
      (range M.toBordismB.inEnd ∪ range M.toBordismB.outEnd))) :
    ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier,
      M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × R.surface.carrier, p.1.1 0 < ε →
        ψ (M.toBordismB.inCollar p) = M'.toBordismB.inCollar (p.1, f p.2)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
        ψ (M.toBordismB.outCollar p) = M'.toBordismB.outCollar (p.1, g p.2)) ∧
      M.graph.figure.map ψ = M'.graph.figure := by
  classical
  let W := M.toBordismB
  let W' := M'.toBordismB
  have hsupp := CobordismGraph.isClosed_support M.graph
  by_contra hG
  obtain ⟨H, U, δ, hH, hH0, hH1, hU, hPU, hfix, hδ, hagree⟩ := hin
  obtain ⟨K, V, η, hK, hK0, hK1, hV, hQV, hfix', hη, hagree'⟩ := hout
  -- the part of the outgoing collar that the first step keeps
  set A : Set W.carrier := W.outCollar '' ((halfLineMk '' Icc 0 η) ×ˢ univ) with hA
  have hAc : IsClosed A :=
    (((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image
      W.continuous_outCollar).isClosed
  have hmemA : ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord p.1 ≤ η → W.outCollar
      p ∈ A :=
    fun p hp => ⟨p, ⟨⟨halfLineCoord p.1, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩,
      trivial⟩, rfl⟩
  obtain ⟨F₁, ⟨ε₁, hε₁, hF₁in⟩, hF₁⟩ := exists_homeomorph_eq_collar
    W.isOpenEmbedding_inCollar W'.isOpenEmbedding_inCollar F H hH hH1 (hsupp.union hAc) hU
    (fun x hx => hx.elim (fun h => hPU ((M.graph.inEnd_mem_support_iff x).1 h))
      fun ⟨q, _, hq⟩ => absurd hq.symm (W.inCollar_ne_outCollar _ q))
    hfix hδ hagree
  have hF₁A : ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord p.1 ≤ η →
      F₁ (W.outCollar p) = F (W.outCollar p) := fun p hp =>
    (hF₁ _ (Or.inr (hmemA p hp))).self_of_nhds
  set B : Set W.carrier := W.inCollar '' ((halfLineMk '' Icc 0 (ε₁ / 2)) ×ˢ univ) with hB
  have hBc : IsClosed B :=
    (((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image
      W.continuous_inCollar).isClosed
  have hmemB : ∀ p : EuclideanHalfSpace 1 × R.surface.carrier, halfLineCoord p.1 ≤ ε₁ / 2 →
      W.inCollar p ∈ B :=
    fun p hp => ⟨p, ⟨⟨halfLineCoord p.1, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩,
      trivial⟩, rfl⟩
  obtain ⟨F₂, ⟨ε₂, hε₂, hF₂out⟩, hF₂⟩ := exists_homeomorph_eq_collar
    W.isOpenEmbedding_outCollar W'.isOpenEmbedding_outCollar F₁ K hK
    (fun x => by
      rw [hF₁A _ (by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact hη.le)]
      exact hK1 x)
    (hsupp.union hBc) hV
    (fun x hx => hx.elim (fun h => hQV ((M.graph.outEnd_mem_support_iff x).1 h))
      fun ⟨q, _, hq⟩ => absurd hq (W.inCollar_ne_outCollar q _))
    hfix' hη (fun p hp hpV => by rw [hF₁A p hp.le]; exact hagree' p hp hpV)
  have hF₂in : ∀ p : EuclideanHalfSpace 1 × R.surface.carrier, halfLineCoord p.1 ≤ ε₁ / 2 →
      F₂ (W.inCollar p) = W'.inCollar (p.1, f p.2) := fun p hp => by
    rw [(hF₂ _ (Or.inr (hmemB p hp))).self_of_nhds, hF₁in p (hp.trans_lt (half_lt_self hε₁)), hH0]
  have hF₂out' : ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord p.1 < ε₂ →
      F₂ (W.outCollar p) = W'.outCollar (p.1, g p.2) := fun p hp => by rw [hF₂out p hp, hK0]
  have hF₂eq : ∀ x ∈ M.graph.support, F₂ =ᶠ[𝓝 x] F := fun x hx =>
    (hF₂ x (Or.inl hx)).trans (hF₁ x (Or.inl hx))
  -- interior points
  have hbd : ∀ x, ¬ (𝓡∂ (2 + 1)).IsInteriorPoint x ↔
      (∃ y, W.inEnd y = x) ∨ ∃ y, W.outEnd y = x := fun x => by
    rw [← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
    show x ∈ (𝓡∂ (2 + 1)).boundary W.carrier ↔ _
    rw [← W.range_boundaryMap]
    simp [BordismB.boundaryMap, BordismB.inEnd, BordismB.outEnd]
  have hbd' : ∀ x, ¬ (𝓡∂ (2 + 1)).IsInteriorPoint x ↔
      (∃ y, W'.inEnd y = x) ∨ ∃ y, W'.outEnd y = x := fun x => by
    rw [← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
    show x ∈ (𝓡∂ (2 + 1)).boundary W'.carrier ↔ _
    rw [← W'.range_boundaryMap]
    simp [BordismB.boundaryMap, BordismB.inEnd, BordismB.outEnd]
  have hF₂inEnd : ∀ y, F₂ (W.inEnd y) = W'.inEnd (f y) := fun y =>
    hF₂in (halfLineMk 0, y) (by rw [halfLineCoord_mk_of_nonneg le_rfl]; positivity)
  have hF₂outEnd : ∀ y, F₂ (W.outEnd y) = W'.outEnd (g y) := fun y =>
    hF₂out' (halfLineMk 0, y) (by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact hε₂)
  have hint : ∀ x, (𝓡∂ (2 + 1)).IsInteriorPoint x ↔ (𝓡∂ (2 + 1)).IsInteriorPoint (F₂ x) := by
    intro x
    refine not_iff_not.1 ((hbd x).trans (Iff.trans ?_ (hbd' (F₂ x)).symm))
    constructor
    · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact Or.inl ⟨f y, (hF₂inEnd y).symm⟩
      · exact Or.inr ⟨g y, (hF₂outEnd y).symm⟩
    · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
      · exact Or.inl ⟨f.symm y, F₂.injective (by rw [hF₂inEnd, f.apply_symm_apply, hy])⟩
      · exact Or.inr ⟨g.symm y, F₂.injective (by rw [hF₂outEnd, g.apply_symm_apply, hy])⟩
  -- regularity near the ends
  have hregIn : ∀ p : EuclideanHalfSpace 1 × R.surface.carrier, halfLineCoord p.1 < ε₁ / 2 →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F₂ (W.inCollar p) := fun p hp => by
    refine isLocalDiffeomorphAt_of_eventually_comp_eq
      (j' := W'.inCollar ∘ (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr f)
      (W.isLocalDiffeomorph_inCollar p)
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W'.carrier
        (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr f).isLocalDiffeomorph p)
        (W'.isLocalDiffeomorph_inCollar _)) ?_
    filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds hp] with q hq
    exact hF₂in q (le_of_lt hq)
  have hregOut : ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord p.1 < ε₂ →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F₂ (W.outCollar p) := fun p hp => by
    refine isLocalDiffeomorphAt_of_eventually_comp_eq
      (j' := W'.outCollar ∘ (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr g)
      (W.isLocalDiffeomorph_outCollar p)
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W'.carrier
        (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr g).isLocalDiffeomorph p)
        (W'.isLocalDiffeomorph_outCollar _)) ?_
    filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds hp] with q hq
    exact hF₂out' q hq
  have hregAll : ∀ x ∈ M.graph.support ∪ (range W.inEnd ∪ range W.outEnd),
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F₂ x := by
    intro x hx
    by_cases hi : (𝓡∂ (2 + 1)).IsInteriorPoint x
    · rcases hx with hx | hx
      · exact isLocalDiffeomorphAt_congr_of_eventuallyEq (hreg x hx hi) (hF₂eq x hx).symm
      · refine absurd hi ((hbd x).2 ?_)
        exact hx.imp id id
    · rcases (hbd x).1 hi with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact hregIn _ (by rw [halfLineCoord_mk_of_nonneg le_rfl]; positivity)
      · exact hregOut _ (by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact hε₂)
  -- a closed neighbourhood which is kept
  have hopen : IsOpen {x | IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F₂ x} :=
    isOpen_iff_mem_nhds.2 fun x ⟨Φ, hx, he⟩ =>
      mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, he⟩
  have hends : IsClosed (M.graph.support ∪ (range W.inEnd ∪ range W.outEnd)) :=
    hsupp.union ((isCompact_range W.inEnd.continuous).isClosed.union
      (isCompact_range W.outEnd.continuous).isClosed)
  obtain ⟨O, hO, hSO, hOR⟩ := normal_exists_closure_subset hends hopen hregAll
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_eqOn_of_boundary
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 3 by simp) F₂ hint
    (isClosed_closure (s := O)) (fun x hx => subset_closure (hSO (Or.inr ((hbd x).1 hx))))
    hOR
  have hΦeq : ∀ x ∈ M.graph.support ∪ (range W.inEnd ∪ range W.outEnd), Φ =ᶠ[𝓝 x] F₂ :=
    fun x hx => eventually_of_mem (hO.mem_nhds (hSO hx)) fun y hy => hΦ (subset_closure hy)
  -- the collars
  have hcol : ∀ {N N' : ClosedOrientedManifold 2} (c : EuclideanHalfSpace 1 × N.carrier → W.carrier)
      (c' : EuclideanHalfSpace 1 × N'.carrier → W'.carrier) (d : N.carrier → N'.carrier) {ε : ℝ}, 0
          < ε →
      Continuous c → (∀ p, halfLineCoord p.1 < ε → F₂ (c p) = c' (p.1, d p.2)) →
      (∀ y, c (halfLineMk 0, y) ∈ range W.inEnd ∪ range W.outEnd) →
      ∃ ε' : ℝ, 0 < ε' ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε' → Φ (c p) = c'
          (p.1, d p.2) := by
    intro N N' c c' d ε hε hc hF hz
    obtain ⟨τ, hτ, hdepth⟩ : ∃ τ > (0 : ℝ), ∀ p : EuclideanHalfSpace 1 × N.carrier,
        halfLineCoord p.1 < τ → c p ∈ O := by
      obtain ⟨τ, hτ, h⟩ := exists_depth_le (c := id) continuous_id
        (K := (c ⁻¹' O)ᶜ) (hO.preimage hc).isClosed_compl isOpen_empty
        (fun y hy => hy (hSO (Or.inr (hz y))))
      exact ⟨τ, hτ, fun p hp => by_contra fun hO' => h p hp.le hO'⟩
    refine ⟨min ε τ, lt_min hε hτ, fun p hp => ?_⟩
    rw [hΦ (subset_closure (hdepth p (hp.trans_le (min_le_right _ _))))]
    exact hF p (hp.trans_le (min_le_left _ _))
  obtain ⟨εa, hεa, hΦin⟩ := hcol W.inCollar W'.inCollar f (half_pos hε₁) W.continuous_inCollar
    (fun p hp => hF₂in p hp.le) (fun y => Or.inl ⟨y, rfl⟩)
  obtain ⟨εb, hεb, hΦout⟩ := hcol W.outCollar W'.outCollar g hε₂ W.continuous_outCollar hF₂out'
    (fun y => Or.inr ⟨y, rfl⟩)
  refine hG ⟨Φ, ?_, ⟨εa, hεa, hΦin⟩, ⟨εb, hεb, hΦout⟩, ?_⟩
  · -- orientation
    have hd : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Φ x := fun x =>
      Φ.mdifferentiable (by simp) x
    have hat : ∀ y ∈ range W.inEnd ∪ range W.outEnd,
        W.orientation.PreservesAt W'.orientation Φ y := by
      rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · have hdr : MDifferentiable ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
            (Prod.map id f : EuclideanHalfSpace 1 × R.surface.carrier → EuclideanHalfSpace 1 ×
                R'.surface.carrier) :=
          mdifferentiable_id.prodMap (f.mdifferentiable (by simp))
        have hp : (BordismB.halfLine.prod R.surface.orientation).PreservesAt W'.orientation
            (Φ ∘ W.inCollar) (halfLineMk 0, y) := by
          refine (Orientation.PreservesAt.comp (f := (Prod.map id f : EuclideanHalfSpace 1 ×
              R.surface.carrier → _))
            (x := (halfLineMk 0, y)) (W'.preserves_inCollar (halfLineMk 0, f y))
            (Orientation.Preserves.prodMap
              (Orientation.preservesAt_id BordismB.halfLine) hf mdifferentiable_id
              (f.mdifferentiable (by simp)) (halfLineMk 0, y))
            ((W'.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
            (hdr _)).congr_of_eventuallyEq ?_
          filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
            continuous_const).mem_nhds (show halfLineCoord (halfLineMk 0) < εa by
              rwa [halfLineCoord_mk_of_nonneg le_rfl])] with q hq
          exact (hΦin q hq).symm
        exact Orientation.PreservesAt.of_comp_right (j := W.inCollar) (w := (halfLineMk 0, y))
          (W.preserves_inCollar _) hp (hd _)
          ((W.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
      · have hdr : MDifferentiable ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
            (Prod.map id g : EuclideanHalfSpace 1 × S.surface.carrier → EuclideanHalfSpace 1 ×
                S'.surface.carrier) :=
          mdifferentiable_id.prodMap (g.mdifferentiable (by simp))
        have hp : (BordismB.halfLine.prod S.surface.orientation).PreservesAt (-W'.orientation)
            (Φ ∘ W.outCollar) (halfLineMk 0, y) := by
          refine (Orientation.PreservesAt.comp (f := (Prod.map id g : EuclideanHalfSpace 1 ×
              S.surface.carrier → _))
            (x := (halfLineMk 0, y)) (W'.reverses_outCollar (halfLineMk 0, g y))
            (Orientation.Preserves.prodMap
              (Orientation.preservesAt_id BordismB.halfLine) hg mdifferentiable_id
              (g.mdifferentiable (by simp)) (halfLineMk 0, y))
            ((W'.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
            (hdr _)).congr_of_eventuallyEq ?_
          filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
            continuous_const).mem_nhds (show halfLineCoord (halfLineMk 0) < εb by
              rwa [halfLineCoord_mk_of_nonneg le_rfl])] with q hq
          exact (hΦout q hq).symm
        exact Orientation.preservesAt_neg_neg_iff.1 (Orientation.PreservesAt.of_comp_right
          (j := W.outCollar) (w := (halfLineMk 0, y)) (W.reverses_outCollar _) hp (hd _)
          ((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)))
    intro x
    obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.1 (hcomp x)
    exact Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) isPreconnected_connectedComponent (fun z _ => Φ.isLocalDiffeomorph z)
      hy (hat y hy') mem_connectedComponent
  · -- the figure
    rw [← hfig]
    have hev : ∀ x ∈ M.graph.support, Φ =ᶠ[𝓝 x] F := fun x hx =>
      (hΦeq x (Or.inl hx)).trans (hF₂eq x hx)
    refine Prod.ext (image_congr fun z hz => ?_) (image_congr fun w hw => ?_)
    · have e := hev z.1 (CobordismGraph.fst_mem_of_mem_figure M.graph hz).1
      refine figurePoint_ext e.self_of_nhds ?_ ?_ _ <;>
        (rw [e.mfderiv_eq]; rfl)
    · refine Prod.ext (funext fun q => ?_) rfl
      have hq : w.1 q ∈ M.graph.support := Or.inl (Or.inl (by
        rw [M.graph.iUnion_chart_image_support_eq]
        exact Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)))
      exact (hev _ hq).self_of_nhds

end BordismPresentation.ModularFunctor

end
