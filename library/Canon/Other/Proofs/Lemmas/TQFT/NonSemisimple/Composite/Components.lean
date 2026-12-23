import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Embedding
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.ClopenPart
import Canon.Other.Proofs.TQFT.NonSemisimple.ClosedValue

/-!
# The pieces of a component decomposition

The pieces of a component decomposition of a closed decorated cobordism are its connected
components: the graph of each piece is carried onto the part of the graph in its component, and
each piece is an admissible triple.

## Main results

* `Canon.DecoratedCobordism.numEnds_eq_zero`
* `Canon.DecoratedCobordism.IsComponentDecomposition.range_eq`
* `Canon.DecoratedCobordism.IsComponentDecomposition.exists_part`
* `Canon.DecoratedCobordism.IsComponentDecomposition.isAdmissible`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo]

/-- The graph of a closed decorated cobordism has no free end. -/
theorem numEnds_eq_zero
    (C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)) :
    C.graph.numEnds = 0 := by
  have := Fintype.card_congr C.endEquiv
  rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin] at this
  exact this

namespace IsComponentDecomposition

variable {C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)} {n : ℕ}
  {Y : Fin n → ColouredTriple r} {ι : ∀ i, (Y i).manifold.carrier → C.Carrier}

theorem connectedSpace (h : C.IsComponentDecomposition Y ι) (i : Fin n) :
    ConnectedSpace (Y i).manifold.carrier :=
  h.1 i

theorem isLocalDiffeomorph (h : C.IsComponentDecomposition Y ι) (i : Fin n) :
    IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (ι i) :=
  h.2.1 i

theorem isOrientationPreserving (h : C.IsComponentDecomposition Y ι) (i : Fin n) :
    IsOrientationPreserving (Y i).manifold.orientation C.bordism.orientation (ι i) :=
  h.2.2.1 i

theorem exists_apply_eq (h : C.IsComponentDecomposition Y ι) (p : C.Carrier) :
    ∃ i x, ι i x = p := by
  obtain ⟨⟨i, x⟩, hx⟩ := h.2.2.2.1.2 p
  exact ⟨i, x, hx⟩

theorem eq_of_apply_eq (h : C.IsComponentDecomposition Y ι) {i k : Fin n}
    {x : (Y i).manifold.carrier} {y : (Y k).manifold.carrier} (he : ι i x = ι k y) : i = k :=
  congrArg Sigma.fst (h.2.2.2.1.1 (a₁ := ⟨i, x⟩) (a₂ := ⟨k, y⟩) he)

theorem injective (h : C.IsComponentDecomposition Y ι) (i : Fin n) : Injective (ι i) :=
  fun a b he ↦ eq_of_heq (Sigma.mk.inj (h.2.2.2.1.1 (a₁ := ⟨i, a⟩) (a₂ := ⟨i, b⟩) he)).2

theorem isClopen_range (h : C.IsComponentDecomposition Y ι) (i : Fin n) :
    IsClopen (range (ι i)) := by
  refine ⟨?_, (h.isLocalDiffeomorph i).isOpen_range⟩
  rw [← isOpen_compl_iff]
  have hc : (range (ι i))ᶜ = ⋃ k ∈ ({i}ᶜ : Set (Fin n)), range (ι k) := by
    ext p
    obtain ⟨k, x, rfl⟩ := h.exists_apply_eq p
    simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff]
    exact ⟨fun hp ↦ ⟨k, fun e ↦ hp (e ▸ ⟨x, rfl⟩), x, rfl⟩,
      fun ⟨l, hl, y, hy⟩ ⟨z, hz⟩ ↦ hl (h.eq_of_apply_eq (hy.trans hz.symm))⟩
  rw [hc]
  exact isOpen_biUnion fun k _ ↦ (h.isLocalDiffeomorph k).isOpen_range

/-- Each piece is the whole component of each of its points. -/
theorem range_eq (h : C.IsComponentDecomposition Y ι) (i : Fin n)
    (x : (Y i).manifold.carrier) : range (ι i) = connectedComponent (ι i x) := by
  have := h.connectedSpace i
  exact Subset.antisymm
    ((isPreconnected_range (h.isLocalDiffeomorph i).contMDiff.continuous).subset_connectedComponent
      ⟨x, rfl⟩)
    ((h.isClopen_range i).connectedComponent_subset ⟨x, rfl⟩)

theorem isOpenEmbedding (h : C.IsComponentDecomposition Y ι) (i : Fin n) :
    Topology.IsOpenEmbedding (ι i) :=
  .of_continuous_injective_isOpenMap (h.isLocalDiffeomorph i).contMDiff.continuous (h.injective i)
    (h.isLocalDiffeomorph i).isOpenMap

theorem injective_mfderiv (h : C.IsComponentDecomposition Y ι) (i : Fin n)
    (x : (Y i).manifold.carrier) : Injective (mfderiv (𝓡 3) (collarModel 2) (ι i) x) :=
  (bijective_differential (h.isLocalDiffeomorph i x) (by simp)).injective

/-- A piece's graph covers what the graph of the cobordism covers in its component. -/
theorem strandsAlong_eq (h : C.IsComponentDecomposition Y ι) (i : Fin n) :
    (Y i).graph.strandsAlong (collarModel 2) (ι i) univ =
      C.graph.strandsAlong (collarModel 2) id (range (ι i)) := by
  obtain ⟨-, -, -, -, -, -, hs, -⟩ := id h
  ext q
  constructor
  · intro hq
    obtain ⟨e, t, ht, -, he⟩ := hs.symm.subset (mem_iUnion.2 ⟨i, hq⟩)
    refine ⟨e, t, ht, ?_, he⟩
    obtain ⟨e', t', -, -, he'⟩ := hq
    exact ⟨_, ((congrArg (fun p ↦ p.2.1.proj) (he.symm.trans he')).symm :)⟩
  · rintro ⟨e, t, ht, ⟨x, hx⟩, rfl⟩
    obtain ⟨k, e', t', ht', -, he'⟩ := mem_iUnion.1 (hs.subset ⟨e, t, ht, trivial, rfl⟩)
    obtain rfl : k = i :=
      h.eq_of_apply_eq (((congrArg (fun p ↦ p.2.1.proj) he').symm.trans hx.symm) :)
    exact ⟨e', t', ht', trivial, he'⟩

/-- A piece has the coupons of the cobordism that lie in its component. -/
theorem couponsAlong_eq (h : C.IsComponentDecomposition Y ι) (i : Fin n) :
    (Y i).graph.couponsAlong (ι i) =
      C.graph.couponsAlong id ∩ {q | ∀ p, q.2 p ∈ range (ι i)} := by
  obtain ⟨-, -, -, -, -, hc, -⟩ := id h
  ext q
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨hc.symm.subset (mem_iUnion.2 ⟨i, c, rfl⟩), fun p ↦ ⟨_, rfl⟩⟩
  · rintro ⟨hq, hp⟩
    obtain ⟨k, c, rfl⟩ := mem_iUnion.1 (hc.subset hq)
    obtain ⟨x, hx⟩ := hp ⟨0, left_mem_Icc.2 zero_le_one⟩
    obtain rfl : k = i := h.eq_of_apply_eq hx.symm
    exact ⟨c, rfl⟩

/-- Some closed graph covers what the graph of the cobordism covers in a component, and the graph
of the piece is carried onto it. -/
theorem exists_part (h : C.IsComponentDecomposition Y ι) (i : Fin n) :
    ∃ P : ClosedEmbeddedRibbonGraph (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) (collarModel 2) C.Carrier,
      P.1.strandsAlong (collarModel 2) id univ =
          C.graph.strandsAlong (collarModel 2) id (range (ι i)) ∧
        P.1.couponsAlong id = C.graph.couponsAlong id ∩ {q | ∀ p, q.2 p ∈ range (ι i)} ∧
        EmbeddedRibbonGraph.IsCarriedBy (ι i) (Y i).graph P.1 := by
  obtain ⟨P, -, hs, hc⟩ := ClosedEmbeddedRibbonGraph.exists_strandsAlong_eq
    ⟨C.graph, C.numEnds_eq_zero⟩ (h.isClopen_range i)
  exact ⟨P, hs, hc, EmbeddedRibbonGraph.isCarriedBy_of_strandsAlong_eq
    (h.isLocalDiffeomorph i).contMDiff (h.injective i) (h.injective_mfderiv i)
    ((h.strandsAlong_eq i).trans hs.symm) ((h.couponsAlong_eq i).trans hc.symm)⟩

/-- The image of a piece's graph is the part of the graph of the cobordism in its component. -/
theorem apply_mem_image_iff (h : C.IsComponentDecomposition Y ι) (i : Fin n)
    (x : (Y i).manifold.carrier) : ι i x ∈ C.graph.image ↔ x ∈ (Y i).graph.image := by
  obtain ⟨-, -, -, -, him, -⟩ := id h
  rw [him, mem_iUnion]
  exact ⟨fun ⟨k, y, hy, he⟩ ↦ by
    obtain rfl := h.eq_of_apply_eq he
    exact h.injective k he ▸ hy, fun hx ↦ ⟨i, x, hx, rfl⟩⟩

/-- Each strand of a piece goes onto a strand of the cobordism of the same colour, its parameter
changed increasingly. -/
theorem exists_strand (h : C.IsComponentDecomposition Y ι) (i : Fin n)
    (e : (Y i).graph.Strand) :
    ∃ (e' : C.graph.Strand) (ρ : ℝ → ℝ), StrictMono ρ ∧ Continuous ρ ∧
      MapsTo ρ ((Y i).graph.domain e) (C.graph.domain e') ∧
      C.graph.strandColour e' = (Y i).graph.strandColour e ∧
      ∀ t ∈ (Y i).graph.domain e, ι i ((Y i).graph.curve e t) = C.graph.curve e' (ρ t) := by
  obtain ⟨Q, fL, fE, fC, -, hl, he, hq, hlc, hec, hcl⟩ :=
    ClosedEmbeddedRibbonGraph.exists_part ⟨C.graph, C.numEnds_eq_zero⟩ (h.isClopen_range i)
  have hcar : EmbeddedRibbonGraph.IsCarriedBy (ι i) (Y i).graph Q.1 :=
    EmbeddedRibbonGraph.isCarriedBy_of_strandsAlong_eq
      (h.isLocalDiffeomorph i).contMDiff (h.injective i) (h.injective_mfderiv i)
      ((h.strandsAlong_eq i).trans
        (EmbeddedRibbonGraph.strandsAlong_of_pieces fL fE (h.isClopen_range i) hl he hlc hec).symm)
      ((h.couponsAlong_eq i).trans
        (EmbeddedRibbonGraph.couponsAlong_of_pieces fC (h.isClopen_range i) hq hcl).symm)
  obtain ⟨e₁, ρ, hρ, hρc, hD, hcol, hcur⟩ := hcar.exists_strand e
  rcases e₁ with k | k
  · exact ⟨.inl (fL k).1, ρ, hρ, hρc, hD, (hlc k).symm.trans hcol, fun t ht ↦
      (hcur t ht).trans (congrArg (fun b : ℝ → _ ↦ (b (ρ t)).proj) (hl k))⟩
  · exact ⟨.inr (fE k).1, ρ, hρ, hρc, hD, (hec k).symm.trans hcol, fun t ht ↦
      (hcur t ht).trans (congrArg (fun b : ℝ → _ ↦ (b (ρ t)).proj) (he k))⟩

/-- The class of a piece gives each meridian the degree of the colour. -/
theorem isCompatible (h : C.IsComponentDecomposition Y ι) (i : Fin n) : (Y i).IsCompatible := by
  intro e γ hγ
  obtain ⟨-, -, -, -, -, -, -, hclass⟩ := id h
  obtain ⟨j, hj, hω⟩ := hclass i
  obtain ⟨e', ρ, hρ, hρc, hD, hcol, hcur⟩ := h.exists_strand i e
  rw [hω, singularHomologyMap_loopHomologyClass, ← hcol]
  exact C.omega_meridian e' (j.comp γ) (hγ.map_isLocalDiffeomorph (h.isLocalDiffeomorph i)
    (h.injective i) (h.isOrientationPreserving i) (h.apply_mem_image_iff i) hρ hρc hD hcur
    fun w ↦ hj (γ w))

/-- Each piece is an admissible triple. -/
theorem isAdmissible (h : C.IsComponentDecomposition Y ι) (i : Fin n) : (Y i).IsAdmissible := by
  refine ⟨h.isCompatible i, fun x ↦ ?_⟩
  have := h.connectedSpace i
  have hx : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
  obtain ⟨-, -, -, -, -, -, hs, hclass⟩ := id h
  rcases C.admissible (ι i x) (disjoint_left.2 fun p _ hp ↦ by
      obtain ⟨q, -⟩ := hp
      exact IsEmpty.false (α := Empty) q) with ⟨e, hP, he⟩ | ⟨γ, hγ, hm⟩
  · rw [← h.range_eq i x] at he
    have h0 : (0 : ℝ) ∈ C.graph.domain e := by
      rcases e with e | e
      · trivial
      · exact left_mem_Icc.2 zero_le_one
    obtain ⟨e', t, -, -, hq⟩ := (h.strandsAlong_eq i).symm.subset ⟨e, 0, h0, he, rfl⟩
    refine Or.inl ⟨e', (show C.graph.strandColour e = (Y i).graph.strandColour e' from
      congrArg Prod.fst hq) ▸ hP, hx.symm ▸ trivial⟩
  · refine Or.inr ?_
    have hmem : ∀ w, (γ w : C.Carrier) ∈ range (ι i) := fun w ↦ by
      have : PreconnectedSpace Circle :=
        (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
      rw [h.range_eq i x, connectedComponent_eq hγ]
      exact (isPreconnected_range (continuous_subtype_val.comp γ.continuous)
        ).subset_connectedComponent ⟨1, rfl⟩ ⟨w, rfl⟩
    choose l hl using hmem
    have hl' : ∀ w, l w ∈ (Y i).graph.imageᶜ := fun w hw ↦
      (γ w).2 (hl w ▸ (h.apply_mem_image_iff i _).2 hw)
    have hlc : Continuous l := (h.isOpenEmbedding i).isEmbedding.continuous_iff.2
      ((continuous_subtype_val.comp γ.continuous).congr fun w ↦ (hl w).symm)
    refine ⟨⟨fun w ↦ ⟨l w, hl' w⟩, hlc.subtype_mk hl'⟩, hx.symm ▸ trivial, fun m he ↦ hm m ?_⟩
    obtain ⟨j, hj, hω⟩ := hclass i
    rw [hω, singularHomologyMap_loopHomologyClass] at he
    rwa [show j.comp _ = γ from ContinuousMap.ext fun w ↦ Subtype.ext ((hj _).trans (hl w))] at he

end IsComponentDecomposition

end Canon.DecoratedCobordism

end
