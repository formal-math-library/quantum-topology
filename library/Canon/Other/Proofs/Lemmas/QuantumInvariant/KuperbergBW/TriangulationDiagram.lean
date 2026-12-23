import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CuttingTransport
import Canon.Other.Proofs.Lemmas.Manifold.SplittingImage
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Code
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Oriented
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.PositiveChart
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Systems
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# The diagram of an oriented triangulation

An oriented triangulation of a connected closed oriented three-manifold gives an oriented surface
in it with one circle for each triangle and one for each edge, the crossing code of which is that of
the state sum, two cut systems among the circles which cut the two sides into balls, and an
orientation in which a positive frame of the surface followed by a normal from the side of the
triangles to that of the edges is positive.

## Main results

* `Kuperberg.exists_triangulationDiagram`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Kuperberg

open TriangulationDiagram Floer.Heegaard

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)}

/-- An oriented triangulation gives an oriented surface in the manifold with the circles of the
triangles and edges, their crossing code, and two cut systems among them cutting the two sides
into balls; a homeomorphism carrying the middle surface of a node to it and keeping the sides
preserves orientation. -/
theorem exists_triangulationDiagram
    {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M.carrier)
    (hf : T.IsOrientedTriangulation f M.orientation) :
    ∃ (F : ClosedOrientedManifold 2) (_ : ConnectedSpace F.carrier) (g m m' c : ℕ)
      (A : Fin m' → SimpleClosedCurve (𝓡 2) F.carrier)
      (B : Fin m → SimpleClosedCurve (𝓡 2) F.carrier)
      (point : Fin c ≃ T.Simplex 2 × Fin 3) (edgeNo : Fin m ≃ T.Simplex 1)
      (triNo : Fin m' ≃ T.Simplex 2) (upper : Fin m → List (Fin c))
      (lower : Fin m' → List (Fin c)) (s : Fin c → Bool) (tA tB : Fin c → ℝ)
      (a b : CutVertex g F.carrier) (σ : Fin g → Fin m) (τ : Fin g → Fin m')
      (ι : F.carrier → M.carrier) (U V : Set M.carrier),
      (Pairwise fun i j => Disjoint (A i).range (A j).range) ∧
      (Pairwise fun i j => Disjoint (B i).range (B j).range) ∧
      (∀ i j, (A j).IsTransverse (B i)) ∧
      IsCrossingCode F.orientation A B upper lower s tA tB ∧
      (∀ i p, p ∈ upper i ↔ triangleSide (point p) = edgeNo i) ∧
      (∀ i, ∀ p ∈ upper i, IsWireStep T (point p) (point ((upper i).formPerm p))) ∧
      (∀ j, lower j =
        [point.symm (triNo j, 0), point.symm (triNo j, 2), point.symm (triNo j, 1)]) ∧
      (∀ p, s p = decide ((point p).2 ≠ 1)) ∧
      (∀ i, A (τ i) = a.curve i) ∧ (∀ i, B (σ i) = b.curve i) ∧
      g + Fintype.card (T.Simplex 0) = m + 1 ∧
      IsEmbedding ι ∧ IsClosed U ∧ IsClosed V ∧ U ∪ V = univ ∧ range ι = U ∩ V ∧
      Nonempty (CuttingMap U (U ∩ V) fun i => ι '' (a.curve i).range) ∧
      Nonempty (CuttingMap V (U ∩ V) fun i => ι '' (b.curve i).range) ∧
      BoundsDiscSystem U (U ∩ V) (fun i => ι '' (a.curve i).range) ∧
      BoundsDiscSystem V (U ∩ V) (fun i => ι '' (b.curve i).range) ∧
      ∀ (M' : ClosedOrientedManifold 3) (N : SplittingNode M')
        (φ : F.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier) (Ψ : M'.carrier ≃ₜ M.carrier),
        IsOrientationPreserving F.orientation N.middle.surface.orientation φ →
        (∀ p, Ψ (N.middle.collar (φ p, 0)) = ι p) → Ψ '' closure N.middle.lowSide = U →
        Ψ '' N.middle.lowSideᶜ = V →
        AreOrientedHomeomorphic M'.orientation M.orientation := by
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  have hint : manifoldInterior 3 M.carrier = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hM : IsTopologicalManifoldWithBoundary 3 M.carrier :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint
  have hb : manifoldBoundary 3 M.carrier = ∅ := manifoldBoundary_eq_empty_iff.2 hint
  let point := (Fintype.equivFin (T.Simplex 2 × Fin 3)).symm
  let edgeNo := (Fintype.equivFin (T.Simplex 1)).symm
  let triNo := (Fintype.equivFin (T.Simplex 2)).symm
  obtain ⟨tA, tB, hcode⟩ := exists_isCrossingCode_circles point edgeNo triNo
  let A : T.Simplex 2 → SimpleClosedCurve (𝓡 2) (Surface T) := fun s => (lowerLoop s).curve
  let B : T.Simplex 1 → SimpleClosedCurve (𝓡 2) (Surface T) := fun e => (upperLoop e).curve
  have hA : ∀ s, (A s).range = lowerCircle s := range_curve_lowerLoop
  have hB : ∀ e, (B e).range = upperCircle e := range_curve_upperLoop
  obtain ⟨g, σ, τ, a, b, -, -, hg, -, ha, hb', ⟨PU⟩, hU, ⟨PV⟩, hV⟩ :=
    exists_cutVertices f hM hb A B hA hB (surfaceOrientation T)
  obtain ⟨hUc, hVc, huv⟩ := isClosed_image_bodies_and_union (T := T) f
  have hι : ∀ s : Set (Surface T),
      f '' ((fun x => collar T (x, 0)) '' s) = (fun x => f (collar T (x, 0))) '' s := fun s =>
    image_image _ _ _
  have he : ∀ c : Fin g → Set (Surface T), (fun i => f '' ((fun x => collar T (x, 0)) '' c i)) =
      fun i => (fun x => f (collar T (x, 0))) '' c i := fun c => funext fun i => hι (c i)
  have hi : f '' lowerBody T ∩ f '' upperBody T = f '' (lowerBody T ∩ upperBody T) :=
    (image_inter f.injective).symm
  refine ⟨surfaceManifold T, connectedSpace_surface f hM, g, _, _, _, A ∘ triNo, B ∘ edgeNo, point,
    edgeNo, triNo, _, _, _, tA, tB, a, b, edgeNo.symm ∘ σ, triNo.symm ∘ τ,
    fun x => f (collar T (x, 0)), f '' lowerBody T, f '' upperBody T, fun i j h => ?_,
    fun i j h => ?_, fun i j => isTransverse_circles _ _, hcode,
    fun i p => mem_map_wireList T point,
    fun i p hp => isWireStep_formPerm_map_wireList T point hp, fun _ => rfl, fun _ => rfl,
    fun i => ?_, fun i => ?_, hg, isEmbedding_comp_collar_zero f, hUc, hVc, huv,
    range_comp_collar_zero f, ?_, ?_, ?_, ?_, fun M' N φ Ψ hφ hιΨ hlow hhigh => ?_⟩
  · show Disjoint (A _).range (A _).range
    rw [hA, hA]
    exact pairwise_disjoint_lowerCircle (triNo.injective.ne h)
  · show Disjoint (B _).range (B _).range
    rw [hB, hB]
    exact pairwise_disjoint_upperCircle (edgeNo.injective.ne h)
  · rw [ha]; exact congrArg A (triNo.apply_symm_apply _)
  · rw [hb']; exact congrArg B (edgeNo.apply_symm_apply _)
  · rw [hi]
    exact he (fun i => (a.curve i).range) ▸
      (⟨PU.transport f.continuous.continuousOn f.injective.injOn⟩ : Nonempty (CuttingMap _ _ _))
  · rw [hi]
    exact he (fun i => (b.curve i).range) ▸
      (⟨PV.transport f.continuous.continuousOn f.injective.injOn⟩ : Nonempty (CuttingMap _ _ _))
  · rw [hi]
    exact he (fun i => (a.curve i).range) ▸ hU.imageHomeomorph f
  · rw [hi]
    exact he (fun i => (b.curve i).range) ▸ hV.imageHomeomorph f
  · obtain ⟨c, p, hp, hcp, hcs, hcs', hco, hK⟩ := exists_positiveChart hf
    exact SplittingNode.areOrientedHomeomorphic_of_collar (F := surfaceManifold T) hφ hιΨ hlow hhigh
      hp hcp hcs hcs' hco (isOpenEmbedding_comp_collar f) (fun _ => rfl)
      (fun q t => (comp_collar_mem_image_lowerBody_iff f (q, t)).1)
      (fun q t => (comp_collar_mem_image_upperBody_iff f (q, t)).1) hK

end Canon.Kuperberg

end
