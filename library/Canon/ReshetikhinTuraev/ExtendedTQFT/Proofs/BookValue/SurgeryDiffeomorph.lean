/-
Two results of surgery on one framed link are diffeomorphic.
-/
import Canon.Bridge.Proofs.Surgery.Presentation
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Manifold.Orientation.ModelChange
import Canon.Surgery.UnknotCharacterisation.Proofs.Diffeomorph

/-!
# The result of surgery up to diffeomorphism

A result of surgery on a framed link is charted over any model.  Two results of surgery on the same
framed link, one of them charted over `ℝ³`, are related by a diffeomorphism which preserves the
orientations.

## Main results

* `Manifold.exists_diffeomorph_preserves_euclideanSpace`: a manifold without boundary over any model
  is diffeomorphic to one over Euclidean space, orientation included.
* `Kirby.IsSurgery.exists_diffeomorph`: the two results of surgery.
-/

open Module
open scoped Manifold ContDiff

namespace Manifold

/-- **Euclidean charts** for an oriented manifold without boundary over any model of dimension
`n`. -/
theorem exists_diffeomorph_preserves_euclideanSpace {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {n : ℕ} (hn : finrank ℝ E = n) {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] (o : Orientation I M) :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M')
      (_ : IsManifold (𝓡 n) ∞ M') (o' : Orientation (𝓡 n) M') (F : M ≃ₘ^∞⟮I, 𝓡 n⟯ M'),
      o.Preserves o' F := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hn, finrank_euclideanSpace_fin])
  let ψ := (interiorModel I).trans L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ∀ k : WithTop ℕ∞, ContMDiffOn I (𝓡 n) k ψ ψ.source := fun k =>
    contMDiffOn_of_model_eq ψ.continuousOn L.contDiff.contDiffOn (Set.subset_univ _) fun _ _ => rfl
  have hψ' : ∀ k : WithTop ℕ∞, ContMDiffOn (𝓡 n) I k ψ.symm ψ.target := fun k =>
    contMDiffOn_of_model_eq ψ.continuousOn_symm L.symm.contDiff.contDiffOn
      (Set.subset_univ _) fun x hx => I.right_inv (interior_subset hx.2)
  have h : ∀ x : M, chartAt H x x ∈ ψ.source := fun x =>
    ⟨chartAt_mem_source_interiorModel I M x, Set.mem_univ _⟩
  have := ModelChange.isManifold I (𝓡 n) (hψ ∞) (hψ' ∞) M h
  exact ⟨ModelChange ψ M h, inferInstance, inferInstance, this,
    ModelChange.orientation (hψ 1) (hψ' 1) o, ModelChange.diffeomorph I (𝓡 n) (hψ ∞) (hψ' ∞) M h,
    ModelChange.preserves_equiv (hψ 1) (hψ' 1) o⟩

end Manifold

namespace Kirby

/-- **Two results of surgery on one framed link** are related by a diffeomorphism which preserves
the orientations. -/
theorem IsSurgery.exists_diffeomorph {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Type}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (h : IsSurgery L M o) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] {p : Manifold.Orientation I N}
    (h' : IsSurgery L N p) : ∃ F : M ≃ₘ^∞⟮𝓡 3, I⟯ N, o.Preserves p F := by
  obtain ⟨N', _, _, _, p', F, hF⟩ :=
    Manifold.exists_diffeomorph_preserves_euclideanSpace h'.finrank_eq p
  have : T2Space N' := F.toHomeomorph.symm.isEmbedding.t2Space
  have := h.compactSpace
  have := h.connectedSpace
  obtain ⟨e, he⟩ := h.exists_homeomorphPreserves (h'.of_diffeomorphic ⟨F, hF⟩)
  obtain ⟨G, hG⟩ := Manifold3.diffeomorphic_of_homeomorphPreserves he
  exact ⟨G.trans F.symm, hG.diffeomorph_trans (Manifold.Orientation.Preserves.diffeomorph_symm hF)⟩

end Kirby
