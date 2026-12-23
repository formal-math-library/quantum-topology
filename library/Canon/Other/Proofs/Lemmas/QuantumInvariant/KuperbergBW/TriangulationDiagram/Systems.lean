import Canon.Other.Proofs.Floer.Heegaard.Diagram
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.MergeSlabs
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.OfSlabs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Bodies
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Curves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.LowerSlabs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Regions
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.UpperSlabs

/-!
# The two systems of curves of a triangulation

The triangles outside a tree of the graph of tetrahedra cut the body near the triangles and
tetrahedra into a ball, as the slabs of the others join its cells along a tree. In the same way
the edges outside a tree of the graph of vertices cut the other body. So their circles are two
maximal systems of cuts of the middle level.

## Main results

* `exists_cutVertices`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

namespace Kuperberg.TriangulationDiagram

open OrderedSimplicialComplex Floer.Heegaard

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)}
  [ChartedSpace E2 (Surface T)] [IsManifold (𝓡 2) ∞ (Surface T)]
  {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
  (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M)
  (hM : IsTopologicalManifoldWithBoundary 3 M) (hb : manifoldBoundary 3 M = ∅)

omit [ChartedSpace E2 (Surface T)] [IsManifold (𝓡 2) ∞ (Surface T)] in
include f hM in
/-- The middle level of a connected manifold is connected. -/
theorem connectedSpace_surface : ConnectedSpace (Surface T) := by
  obtain ⟨τ⟩ := (triangleGraph_connected T f hM).nonempty
  have hpre := isPreconnected_compl_lowerCircles (∅ : Set (T.Simplex 2)) fun x y => by
    obtain ⟨p⟩ := (triangleGraph_connected T f hM).preconnected x y
    induction p with
    | nil => exact .refl
    | cons h _ ih =>
      obtain ⟨-, ⟨s, hs⟩ | ⟨s, hs⟩⟩ := h
      · exact .head ⟨s, notMem_empty s, by rw [hs]⟩ ih
      · exact .head ⟨s, notMem_empty s, by rw [hs, Sym2.eq_swap]⟩ ih
  exact {
    toPreconnectedSpace := ⟨by simpa using hpre⟩
    toNonempty := ⟨surfacePoint (τ, 1) ⟨(1, 1), by norm_num⟩⟩ }

omit [ChartedSpace E2 (Surface T)] [IsManifold (𝓡 2) ∞ (Surface T)] in
theorem image_compl_collar_zero {g : ℕ} (S : Fin g → Set (Surface T)) :
    (lowerBody T ∩ upperBody T) \ ⋃ i, (fun x : Surface T => collar T (x, 0)) '' S i =
      (fun x : Surface T => collar T (x, 0)) '' (⋃ i, S i)ᶜ := by
  rw [← range_collar_zero, ← image_iUnion, ← image_univ, ← image_sdiff (fun a b h =>
    congrArg Prod.fst (isOpenEmbedding_collar.injective h)), compl_eq_univ_sdiff]

variable (A : T.Simplex 2 → SimpleClosedCurve (𝓡 2) (Surface T))
  (B : T.Simplex 1 → SimpleClosedCurve (𝓡 2) (Surface T))
  (hA : ∀ s, (A s).range = lowerCircle s) (hB : ∀ e, (B e).range = upperCircle e)

omit [IsManifold (𝓡 2) ∞ (Surface T)] in
include f hM hb hA in
/-- The circles of triangles which leave a tree cut the lower body into a ball. -/
theorem exists_cuttingMap_lower {g : ℕ} {τ : Fin g → T.Simplex 2} (hτ : Injective τ)
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => ∃ s, s ∉ Set.range τ ∧
      s((triangleEnds T s).1, (triangleEnds T s).2) = s(a, b)) x y)
    (hbr : ∀ s, s ∉ Set.range τ → ¬Relation.ReflTransGen (fun a b => ∃ s', s' ∉ Set.range τ ∧
      s' ≠ s ∧ s((triangleEnds T s').1, (triangleEnds T s').2) = s(a, b))
        (triangleEnds T s).1 (triangleEnds T s).2) :
    IsCutSystem (A ∘ τ) ∧ Nonempty (CuttingMap (lowerBody T) (lowerBody T ∩ upperBody T)
      fun i => (fun x : Surface T => collar T (x, 0)) '' ((A ∘ τ) i).range) ∧
      BoundsDiscSystem (lowerBody T) (lowerBody T ∩ upperBody T)
        fun i => (fun x : Surface T => collar T (x, 0)) '' ((A ∘ τ) i).range := by
  classical
  obtain ⟨τ₀⟩ := (triangleGraph_connected T f hM).nonempty
  have : Nontrivial (Fin n) :=
    ⟨⟨τ₀.1 0, τ₀.1 1, fun h => absurd (τ₀.injective h) (by decide)⟩⟩
  have hU : (⋃ i, ((A ∘ τ) i).range) = ⋃ s ∈ Set.range τ, lowerCircle s := by
    simp [hA]
  have hpre : IsPreconnected (⋃ i, ((A ∘ τ) i).range)ᶜ :=
    hU ▸ isPreconnected_compl_lowerCircles _ hc
  set x₀ := surfacePoint (τ₀, 1) ⟨(1, 1), by norm_num⟩
  have hx₀ : x₀ ∈ lowerRegion τ₀ :=
    (surfacePoint_mem_lowerRegion_iff _ _ _).2 ⟨by norm_num, rfl⟩
  refine ⟨⟨fun i j hij => ?_, ⟨x₀, ?_⟩, hpre⟩, ?_⟩
  · simp only [comp_apply, hA]
    exact pairwise_disjoint_lowerCircle fun h => hij (hτ h)
  · simp only [mem_compl_iff, mem_iUnion, comp_apply, hA, not_exists]
    exact fun i => Set.disjoint_left.1 (disjoint_lowerRegion_lowerCircle τ₀ (τ i)) hx₀
  set no := (Fintype.equivFin (T.Simplex 2)).symm
  set σ' : Fin g → Fin (Fintype.card (T.Simplex 2)) := no.symm ∘ τ
  have hσ' : Injective σ' := no.symm.injective.comp hτ
  obtain ⟨hUm, hUb⟩ := isTopologicalManifoldWithBoundary_lowerBody f hb
  have h := slabsInBody_lowerSlab no hUm hUb
  have hball := h.forall_nonempty_homeomorph_of_forest
    (v := fun p => sideTet (no p.1) p.2) (nonempty_homeomorph_component_lowerSlab no)
    (fun p q z w hw => by
      have hp := slabFace_lowerSlab_mem no p.1 p.2 z
      rw [connectedComponentIn_lowerSlab no hp] at hw
      by_contra hne
      exact Set.disjoint_left.1 (pairwise_disjoint_lowerCell hne) hw
        (slabFace_lowerSlab_mem no q.1 q.2 w))
    hσ' (Finset.univ.filter fun i => i ∉ Set.range σ').toList (by simp)
    (fun l₁ j l₂ hl => not_eqvGen_of_bridges (ends := triangleEnds T)
      (P := fun s => s ∉ Set.range τ) hbr no.injective (fun p => sideTet (no p.1) p.2)
          (fun i => rfl) (Finset.nodup_toList _)
      (fun i hi => by
        simp only [Finset.mem_toList, Finset.mem_filter] at hi
        rintro ⟨k, hk⟩
        exact hi.2 ⟨k, by simp [σ', hk]⟩) hl)
  have hrim : ∀ i, (lowerSlab ∘ no ∘ σ') i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} =
      (fun x : Surface T => collar T (x, 0)) '' ((A ∘ τ) i).range := fun i => by
    simp only [comp_apply, hA, σ', Equiv.apply_symm_apply]
    exact lowerSlab_image_rim (τ i)
  have h' := h.comp hσ'
  refine ⟨h'.nonempty_cuttingMap ⟨collar T (x₀, 0), ?_⟩ hball ?_ hrim, _,
    fun i => ⟨h'.isEmbedding i, h'.range_subset i, h'.mem_iff i, hrim i⟩, h'.disjoint, hball⟩
  · exact (collar_mem_lowerBody_iff _).2 le_rfl
  · rw [image_compl_collar_zero]
    exact hpre.image _ ((isOpenEmbedding_collar.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn)

omit [IsManifold (𝓡 2) ∞ (Surface T)] in
include f hM hb hB in
/-- The circles of edges which leave a tree cut the upper body into a ball. -/
theorem exists_cuttingMap_upper {g : ℕ}
    {σ : Fin g → T.Simplex 1} (hσ : Injective σ)
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => ∃ e, e ∉ Set.range σ ∧
      s((edgeEnds T e).1, (edgeEnds T e).2) = s(a, b)) x y)
    (hbr : ∀ e, e ∉ Set.range σ → ¬Relation.ReflTransGen (fun a b => ∃ e', e' ∉ Set.range σ ∧
      e' ≠ e ∧ s((edgeEnds T e').1, (edgeEnds T e').2) = s(a, b))
        (edgeEnds T e).1 (edgeEnds T e).2) :
    IsCutSystem (B ∘ σ) ∧ Nonempty (CuttingMap (upperBody T) (lowerBody T ∩ upperBody T)
      fun i => (fun x : Surface T => collar T (x, 0)) '' ((B ∘ σ) i).range) ∧
      BoundsDiscSystem (upperBody T) (lowerBody T ∩ upperBody T)
        fun i => (fun x : Surface T => collar T (x, 0)) '' ((B ∘ σ) i).range := by
  classical
  obtain ⟨τ₀⟩ := (triangleGraph_connected T f hM).nonempty
  have hU : (⋃ i, ((B ∘ σ) i).range) = ⋃ e ∈ Set.range σ, upperCircle e := by
    simp [hB]
  have hpre : IsPreconnected (⋃ i, ((B ∘ σ) i).range)ᶜ :=
    hU ▸ isPreconnected_compl_upperCircles f hM _ hc
  set x₀ := surfacePoint (τ₀, 1) ⟨(1, 1), by norm_num⟩
  have hx₀ : x₀ ∈ upperRegion (vertexAt (T := T) (τ₀, 1) 0) :=
    (surfacePoint_mem_upperRegion_iff _ _ _).2 ⟨by norm_num, rfl⟩
  refine ⟨⟨fun i j hij => ?_, ⟨x₀, ?_⟩, hpre⟩, ?_⟩
  · simp only [comp_apply, hB]
    exact pairwise_disjoint_upperCircle fun h => hij (hσ h)
  · simp only [mem_compl_iff, mem_iUnion, comp_apply, hB, not_exists]
    exact fun i => Set.disjoint_left.1 (disjoint_upperRegion_upperCircle _ (σ i)) hx₀
  let γ := fun e => (nonempty_homeomorph_upperCircle (T := T) e).some
  set no := (Fintype.equivFin (T.Simplex 1)).symm
  set σ' : Fin g → Fin (Fintype.card (T.Simplex 1)) := no.symm ∘ σ
  have hσ' : Injective σ' := no.symm.injective.comp hσ
  obtain ⟨hUm, hUb⟩ := isTopologicalManifoldWithBoundary_upperBody f hb
  have h := slabsInBody_upperSlab γ no hUm hUb
  have hball := h.forall_nonempty_homeomorph_of_forest
    (v := fun p => (no p.1).1 (if p.2 then 0 else 1)) (nonempty_component_homeomorph f hM hb γ no)
    (fun p q z w hw => by
      have hp := range_slabFace_upperSlab_subset γ no p.1 p.2 ⟨z, rfl⟩
      rw [connectedComponentIn_slabComplement_upperSlab γ no
        (isPreconnected_upperCell f hM hb _) hp] at hw
      by_contra hne
      exact Set.disjoint_left.1 (pairwise_disjoint_upperCell hne) hw
        (range_slabFace_upperSlab_subset γ no q.1 q.2 ⟨w, rfl⟩))
    hσ' (Finset.univ.filter fun i => i ∉ Set.range σ').toList (by simp)
    (fun l₁ j l₂ hl => not_eqvGen_of_bridges (ends := edgeEnds T)
      (P := fun e => e ∉ Set.range σ) hbr no.injective
        (fun p => (no p.1).1 (if p.2 then 0 else 1)) (fun i => rfl) (Finset.nodup_toList _)
      (fun i hi => by
        simp only [Finset.mem_toList, Finset.mem_filter] at hi
        rintro ⟨k, hk⟩
        exact hi.2 ⟨k, by simp [σ', hk]⟩) hl)
  have hrim : ∀ i, (upperSlab γ no ∘ σ') i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} =
      (fun x : Surface T => collar T (x, 0)) '' ((B ∘ σ) i).range := fun i => by
    simp only [comp_apply, hB]
    refine (image_upperSlab_middle γ no (σ' i)).trans ?_
    rw [show no (σ' i) = σ i from no.apply_symm_apply _]
  have h' := h.comp hσ'
  refine ⟨h'.nonempty_cuttingMap ⟨collar T (x₀, 0), ?_⟩ hball ?_ hrim, _,
    fun i => ⟨h'.isEmbedding i, h'.range_subset i, h'.mem_iff i, hrim i⟩, h'.disjoint, hball⟩
  · exact (collar_mem_upperBody_iff _).2 le_rfl
  · rw [image_compl_collar_zero]
    exact hpre.image _ ((isOpenEmbedding_collar.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn)

include f hM hb hA hB in
/-- The circles of the triangles and of the edges left out by two trees are maximal systems of
cuts, along which the two bodies cut into balls. -/
theorem exists_cutVertices (o : ManifoldOrientation (𝓡 2) (Surface T)) :
    ∃ (g : ℕ) (σ : Fin g → T.Simplex 1) (τ : Fin g → T.Simplex 2) (a b : CutVertex g (Surface T)),
      Injective σ ∧ Injective τ ∧
      g + Fintype.card (T.Simplex 0) = Fintype.card (T.Simplex 1) + 1 ∧
      g + Fintype.card (T.Simplex 3) = Fintype.card (T.Simplex 2) + 1 ∧
      a.curve = A ∘ τ ∧ b.curve = B ∘ σ ∧
      Nonempty (CuttingMap (lowerBody T) (lowerBody T ∩ upperBody T)
        fun i => (fun x : Surface T => collar T (x, 0)) '' (a.curve i).range) ∧
      BoundsDiscSystem (lowerBody T) (lowerBody T ∩ upperBody T)
        (fun i => (fun x : Surface T => collar T (x, 0)) '' (a.curve i).range) ∧
      Nonempty (CuttingMap (upperBody T) (lowerBody T ∩ upperBody T)
        fun i => (fun x : Surface T => collar T (x, 0)) '' (b.curve i).range) ∧
      BoundsDiscSystem (upperBody T) (lowerBody T ∩ upperBody T)
        fun i => (fun x : Surface T => collar T (x, 0)) '' (b.curve i).range := by
  obtain ⟨g, σ, τ, hσ, hτ, h1, h2, hσc, hσb, hτc, hτb⟩ := exists_tree_cotree T f hM hb
  obtain ⟨hA', ⟨P⟩, hP⟩ := exists_cuttingMap_lower f hM hb A hA hτ hτc hτb
  obtain ⟨hB', ⟨Q⟩, hQ⟩ := exists_cuttingMap_upper f hM hb B hB hσ hσc hσb
  let S : ClosedOrientedManifold 2 := { carrier := Surface T, orientation := o }
  have : ConnectedSpace S.carrier := connectedSpace_surface f hM
  have hemb : IsEmbedding fun x : Surface T => collar T (x, 0) :=
    isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  exact ⟨g, σ, τ,
    ⟨A ∘ τ, hA', fun γ hγ =>
      CuttingMap.not_isPreconnected_compl_sdiff (S := S) hemb range_collar_zero hA' P γ hγ⟩,
    ⟨B ∘ σ, hB', fun γ hγ =>
      CuttingMap.not_isPreconnected_compl_sdiff (S := S) hemb range_collar_zero hB' Q γ hγ⟩,
    hσ, hτ, h1, h2, rfl, rfl, ⟨P⟩, hP, ⟨Q⟩, hQ⟩

end Kuperberg.TriangulationDiagram

end Canon
