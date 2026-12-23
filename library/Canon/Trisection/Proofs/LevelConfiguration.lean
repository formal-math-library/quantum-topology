/-
A diagram of a manifold gives a configuration in the boundary of the model.
-/
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Trisection.Proofs.Configuration
import Canon.Trisection.Proofs.LevelSurface

/-!
# The level configuration of a diagram

The map of the model onto the first piece carries the two faces of the piece back to the sides of
the surface in the boundary of the model: they are smooth handlebodies and the curves of the
first two colours bound discs in them.

## Main results

* `HandleCalculus.IsDiagramTube.exists_levelConfiguration`.
-/

open Set Metric Topology Filter Function Module
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus


/-- The boundary of the model with an orientation of choice. -/
@[reducible]
def orientedBoundary (k : ℕ)
    (o : Manifold.Orientation (𝓡 3) (PieceSplitting.boundary k).carrier) :
    Canon.ClosedOrientedManifold 3 where
  carrier := (PieceSplitting.boundary k).carrier
  orientation := o.toOther

/-- A closed set with a homeomorphism onto the standard handlebody and an open thickening of the
boundary is a smooth handlebody. -/
theorem isSmoothHandlebody_of_thickening {S M : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
      [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
    {c : S × (EuclideanSpace ℝ (Fin 1)) → M} (hc : IsOpenEmbedding c)
    (hcl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ c) {A B : Set M} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : A ∪ B = univ) (hinter : A ∩ B = range fun x => c (x, 0))
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hAmem : ∀ x w, c (x, w) ∈ A ↔ 0 ≤ s * w 0)
    (η : A ≃ₜ Manifold3.handlebody g)
    (hη : ∀ y : A, (y : M) ∈ B ↔ (η y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)) :
    Manifold3.IsSmoothHandlebody g A := by
  let L : ℝ ≃L[ℝ] (EuclideanSpace ℝ (Fin 1)) :=
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 (-s) (by rcases hs with rfl | rfl <;> norm_num))
      : ℝ ≃L[ℝ] ℝ)).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm |>.trans
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 1 => ℝ).symm
  have hL : ∀ t : ℝ, L t 0 = -s * t := fun t => by simp [L]
  have hfront : frontier A = range fun x => c (x, 0) := by
    rw [hA.frontier_eq, ← hinter]
    ext y
    refine ⟨fun hy => ⟨hy.1, ?_⟩, fun hy => ⟨hy.1, fun hi => ?_⟩⟩
    · by_contra hyB
      exact hy.2 (interior_maximal (fun z hz => (hAB.ge (mem_univ z)).resolve_right hz)
        hB.isOpen_compl hyB)
    · obtain ⟨x, rfl⟩ := hinter.subset hy
      have ht : Tendsto (fun t : ℝ => c (x, L t)) (𝓝[>] 0) (𝓝 (c (x, 0))) :=
        ((hc.continuous.comp (continuous_const.prodMk L.continuous)).tendsto' 0 _
          (by simp)).mono_left nhdsWithin_le_nhds
      obtain ⟨t, htA, htpos⟩ := ((ht.eventually (isOpen_interior.mem_nhds hi)).and
        self_mem_nhdsWithin).exists
      have h0 := (hAmem x (L t)).1 (interior_subset htA)
      rw [hL] at h0
      rcases hs with rfl | rfl <;> nlinarith [htpos]
  have hu : Bridge.IsSideBicollar A fun z : S × ℝ => c (z.1, L z.2) :=
    { isClosed := hA
      isLocalDiffeomorph := fun z => IsLocalDiffeomorphAt.comp (𝓡 3) M
        (((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph.prodMap
          L.toDiffeomorph.isLocalDiffeomorph) z) (hcl _)
      injective := fun z w e => by
        have := hc.injective e
        simp only [Prod.mk.injEq] at this
        exact Prod.ext this.1 (L.injective this.2)
      mem_iff := fun p t => by
        rw [hAmem, hL]
        rcases hs with rfl | rfl <;> constructor <;> intro h' <;> linarith
      frontier_eq := by simp [hfront] }
  refine Bridge.isSmoothHandlebody_of_isSideBicollar hu η fun y => ?_
  rw [← hη, hfront, ← hinter]
  exact and_iff_right y.2

namespace IsDiagramTube

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}

/-- The first piece of a diagram gives a level configuration in the boundary of its model, whose
thickened surface is the axis of the corner chart and whose sides go to the other two pieces. -/
theorem exists_levelConfiguration (h : IsDiagramTube T X Φ piece) {f : (EuclideanSpace ℝ (Fin 4)) →
    X.carrier}
    {e : T.surface.carrier × (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 4))}
    (hf : ContinuousOn f (Trisection.model (T.k 0)))
    (hfi : InjOn f (Trisection.model (T.k 0))) (hfim : f '' Trisection.model (T.k 0) = piece 0)
    (hel : IsLocalDiffeomorphOn ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ e (univ ×ˢ Trisection.halfDisc))
    (hei : InjOn e (univ ×ˢ Trisection.halfDisc))
    (hem : ∀ x w, w ∈ Trisection.halfDisc → e (x, w) ∈ Trisection.model (T.k 0) ∧
      (e (x, w) ∈ frontier (Trisection.model (T.k 0)) ↔ w 1 = 0))
    (hfe : ∀ x r θ, 0 ≤ r → r < 1 → 0 ≤ θ → θ ≤ π →
      f (e (x, Trisection.polar r θ)) = Φ (x, Trisection.polar r (2 * θ / 3))) :
    ∃ (o : Manifold.Orientation (𝓡 3) (PieceSplitting.boundary (T.k 0)).carrier)
      (c : T.surface.carrier × (EuclideanSpace ℝ (Fin 1)) → (PieceSplitting.boundary (T.k
        0)).carrier),
      (∀ x w, PieceSplitting.incl (c (x, w)) = e (x, horizontal (shrink 1 w))) ∧
        IsLevelConfiguration T (orientedBoundary (T.k 0) o) c
          fun a => (fun y => f (PieceSplitting.incl y)) ⁻¹' piece (![2, 1] a) := by
  have := h.compactSpace_surface
  have := h.connectedSpace_surface
  have : T2Space T.surface.carrier :=
    (h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (0 :
      (EuclideanSpace ℝ (Fin 2))))).t2Space
  obtain ⟨c, hco, hcl, hce⟩ := exists_levelSurface hel hei hem
  -- the map of the boundary into the piece
  set j : (PieceSplitting.boundary (T.k 0)).carrier → X.carrier :=
    fun y => f (PieceSplitting.incl y) with hj
  have hinM : ∀ y : (PieceSplitting.boundary (T.k 0)).carrier,
      PieceSplitting.incl y ∈ Trisection.model (T.k 0) := fun y =>
    (Model.isClosed_model _).frontier_subset (PieceSplitting.range_incl ▸ mem_range_self y)
  have hjc : Continuous j := hf.comp_continuous PieceSplitting.continuous_incl hinM
  have hji : Injective j := fun y z hyz =>
    PieceSplitting.incl_injective (hfi (hinM y) (hinM z) hyz)
  have hj0 : ∀ y, j y ∈ piece 0 := fun y => hfim ▸ mem_image_of_mem f (hinM y)
  have hsurj : ∀ p ∈ piece 0, p ∈ piece 1 ∪ piece 2 → ∃ y, j y = p := fun p hp hp' => by
    obtain ⟨q, hq, rfl⟩ := hfim.ge hp
    obtain ⟨y, hy⟩ := PieceSplitting.range_incl.ge
      ((h.mem_frontier_model_iff 0 hf hfi hfim hq).2 hp')
    exact ⟨y, congrArg f hy⟩
  have hcov : ∀ y, j y ∈ piece 1 ∪ piece 2 := fun y =>
    (h.mem_frontier_model_iff 0 hf hfi hfim (hinM y)).1 (PieceSplitting.range_incl ▸ mem_range_self
      y)
  have hjc' : ∀ x w, (j (c (x, w)) ∈ piece 2 ↔ 0 ≤ w 0) ∧ (j (c (x, w)) ∈ piece 1 ↔ w 0 ≤ 0) := by
    intro x w
    have hpos : 0 < 1 * (√(1 + ‖w‖ ^ 2))⁻¹ := by positivity
    have h2 := h.map_horizontal hfe x (norm_shrink_lt one_pos w)
    rw [← hce] at h2
    simp only [hj, shrink, PiLp.smul_apply, smul_eq_mul] at h2 ⊢
    exact ⟨h2.1.trans (mul_nonneg_iff_of_pos_left hpos), h2.2.trans
      ⟨fun h3 => not_lt.1 fun h4 => (mul_pos hpos h4).not_ge h3,
        mul_nonpos_of_nonneg_of_nonpos hpos.le⟩⟩
  have hcenter : ∀ x, j (c (x, 0)) = Φ (x, 0) := fun x => by
    have h0 : shrink 1 (0 : (EuclideanSpace ℝ (Fin 1))) = 0 := by simp [shrink]
    have hp : ∀ θ, Trisection.polar 0 θ = (0 : (EuclideanSpace ℝ (Fin 2))) := fun θ => by
      ext i; fin_cases i <;> simp [Trisection.polar]
    simpa [hj, hce, h0, hp] using hfe x 0 0 le_rfl one_pos le_rfl Real.pi_pos.le
  have hinter : j ⁻¹' piece 2 ∩ j ⁻¹' piece 1 = range fun x => c (x, 0) := by
    ext y
    constructor
    · rintro ⟨h2, h1⟩
      obtain ⟨⟨x, w⟩, ⟨-, rfl : w = 0⟩, hx⟩ := h.inter_eq.subset ⟨⟨hj0 y, h1⟩, h2⟩
      exact ⟨x, hji ((hcenter x).trans hx)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(hjc' x 0).1.2 le_rfl, (hjc' x 0).2.2 le_rfl⟩
  -- the faces read in the boundary
  have hclosed : ∀ d, IsClosed (j ⁻¹' piece d) := fun d => (h.isClosed_piece d).preimage hjc
  have hface : ∀ d, d = (1 : Fin 3) ∨ d = 2 → ∃ η : ↥(j ⁻¹' piece d) ≃ₜ ↥(piece d ∩ piece 0),
      ∀ y, (η y : X.carrier) = j y := fun d hd => by
    have : CompactSpace ↥(j ⁻¹' piece d) := isCompact_iff_compactSpace.1 (hclosed d).isCompact
    refine ⟨Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun y => ⟨j y, y.2, hj0 y⟩) ⟨fun a b hab =>
        Subtype.ext (hji (congrArg Subtype.val hab)), fun p => ?_⟩)
      ((hjc.comp continuous_subtype_val).subtype_mk _), fun y => rfl⟩
    obtain ⟨y, hy⟩ := hsurj p p.2.2 (by rcases hd with rfl | rfl
                                        exacts [Or.inl p.2.1, Or.inr p.2.1])
    exact ⟨⟨y, show j y ∈ piece d from hy ▸ p.2.1⟩, Subtype.ext hy⟩
  -- the orientation
  let ob := Manifold.Orientation.ofOther (PieceSplitting.boundary (T.k 0)).orientation
  have hcb : ∀ q, Bijective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) c q) := fun q =>
    ((hcl q).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hc1 : ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) 1 c := hcl.contMDiff.of_le (by simp)
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡 3) (PieceSplitting.boundary (T.k 0)).carrier,
      (T.surface.orientation.prod (Manifold.Orientation.euclidean 1)).Preserves o c := by
    rcases Manifold.Orientation.eq_or_eq_neg
      (T.surface.orientation.prod (Manifold.Orientation.euclidean 1)) (ob.comap c hc1 hcb) with
      he | he
    · exact ⟨ob, he ▸ Manifold.Orientation.preserves_comap ob c hc1 hcb⟩
    · refine ⟨-ob, ?_⟩
      rw [he, ← Manifold.Orientation.comap_neg]
      exact Manifold.Orientation.preserves_comap _ c hc1 hcb
  refine ⟨o, c, hce, ⟨⟨Diffeomorph.refl (𝓡 3) _ ∞⟩, hco, hcl, ?_, ?_, hinter,
    fun x w => (hjc' x w).1, fun x w => (hjc' x w).2, fun a => ?_, fun a i => ?_⟩⟩
  · exact ho
  · exact eq_univ_of_forall fun y => (hcov y).symm
  · fin_cases a
    · obtain ⟨η, hη⟩ := hface 2 (Or.inr rfl)
      obtain ⟨ν, hν⟩ := h.face 0
      exact isSmoothHandlebody_of_thickening hco hcl (hclosed 2) (hclosed 1)
        (eq_univ_of_forall fun y => (hcov y).symm) hinter (Or.inl rfl)
        (fun x w => by rw [one_mul]; exact (hjc' x w).1) (η.trans ν)
        fun y => (by rw [mem_preimage, ← hη y] : _ ↔ (η y : X.carrier) ∈ piece 1).trans (hν (η y))
    · obtain ⟨η, hη⟩ := hface 1 (Or.inl rfl)
      obtain ⟨ν, hν⟩ := h.face 1
      let sw : ↥(piece 1 ∩ piece 0) ≃ₜ ↥(piece (1 + 2) ∩ piece 1) :=
        Homeomorph.setCongr (inter_comm _ _)
      exact isSmoothHandlebody_of_thickening hco hcl (hclosed 1) (hclosed 2)
        (eq_univ_of_forall hcov) ((inter_comm _ _).trans hinter) (Or.inr rfl)
        (fun x w => by rw [neg_one_mul, neg_nonneg]; exact (hjc' x w).2)
        (η.trans (sw.trans ν))
        fun y => (by rw [mem_preimage, ← hη y]; rfl :
          _ ↔ (sw (η y) : X.carrier) ∈ piece (1 + 1)).trans (hν (sw (η y)))
  · obtain ⟨F, hFe, hFr, hFb, hFc⟩ := h.disc (Fin.castSucc a) i
    have hmem : ∀ z, F z ∈ piece (![2, 1] a) ∧ F z ∈ piece 0 := fun z => by
      have := hFr (mem_range_self z)
      fin_cases a
      exacts [this, this.symm]
    have hmem' : ∀ z, ∃ y, j y = F z := fun z => hsurj _ (hmem z).2 (by
      have := (hmem z).1
      fin_cases a
      exacts [Or.inr this, Or.inl this])
    choose G hG using hmem'
    have hje : IsEmbedding j := (hjc.isClosedEmbedding hji).isEmbedding
    refine ⟨G, hje.of_comp_iff.1 (by rwa [show j ∘ G = F from funext hG]), ?_, fun z => ?_,
      fun z u hzu => hji ((hG z).trans ((hFc z u hzu).trans (hcenter _).symm))⟩
    · rintro _ ⟨z, rfl⟩
      show j (G z) ∈ piece (![2, 1] a)
      rw [hG]
      exact (hmem z).1
    · rw [← hinter, mem_inter_iff, mem_preimage, mem_preimage, hG, ← hFb]
      have h1 := (hmem z).1
      fin_cases a
      · exact and_iff_right h1
      · exact and_iff_left h1

end IsDiagramTube

end HandleCalculus

end
