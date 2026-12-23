/-
Dehn filling of a compact oriented manifold does not increase the Turaev–Viro invariants.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.EulerBoundary
import Canon.TuraevViro.GromovNorm.Proofs.DehnFilling
import Canon.TuraevViro.GromovNorm.Statements

/-!
# The Turaev–Viro invariants of a Dehn filling

## Main results

* `TuraevViro.norm_invariantOdd_le_of_isDehnFilling_proved`
-/

noncomputable section

open scoped Manifold

namespace TuraevViro

/-- A homeomorphism of the boundary onto `k` tori gives boundary tori. -/
theorem nonempty_boundaryTori {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}
    (e : ↥(TopManifold.boundary 3 M) ≃ₜ Fin k × (Circle × Circle)) :
    Nonempty (Manifold3.BoundaryTori M k) := by
  have hf : Topology.IsEmbedding fun p => (e.symm p : M) :=
    Topology.IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  refine ⟨⟨fun i p => e.symm (i, p), fun i => hf.comp (isEmbedding_prodMkRight i),
    fun i j hij => Set.disjoint_left.2 ?_, ?_⟩⟩
  · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (congrArg Prod.fst (hf.injective hq)).symm
  · rw [← TopManifold.boundary_eq_modelBoundary]
    ext x
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨fun ⟨i, p, h⟩ => h ▸ (e.symm (i, p)).2, fun hx =>
      ⟨_, _, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩⟩

/-- **The Turaev–Viro invariants do not increase under Dehn filling.**

Catalogue: qt-thm-w-turaevviro-invariants-do-not-increase-under-dehn
Route: the squared norm of the quantum vector, Theorem 3.7 of the source, is
`Canon.IsFramedLinkTubes.so3TuraevViroSum_exterior_eq_sum`, a sum of squared values on coloured
cores. Departure: the source fills one torus at a time by its Theorem 5.2, an inequality of Cauchy
and Schwarz for gluings along tori, with the invariants of disjoint unions and the value of the
solid torus. None of the three is needed here: all tori are filled at once and smoothed
(`Manifold3.IsDehnFilling.exists_tubesModel`), and the sum for the filling has fewer terms
(`Canon.IsFramedLinkTubes.exists_invariantSO3_le_of_embedding`); the powers of two are compared by
Mayer–Vietoris
(`SingularHomology.TubeRemoval.finrank_homology_two_sub_closedComponents_exterior_mono`). -/
theorem norm_invariantOdd_le_of_isDehnFilling_proved (M' : TopManifold.OrientedManifold.{0} 3)
    [CompactSpace M'.carrier] (hne : (TopManifold.boundary 3 M'.carrier).Nonempty)
    (htori : Manifold3.HasToroidalBoundary M'.carrier) {ι : Type} [Finite ι]
    (tori : ι → Set M'.carrier) (slope : ι → Circle → M'.carrier) {M : Type} [TopologicalSpace M]
    (hM : Manifold3.IsDehnFilling M'.carrier tori slope M) (T' : GluedTetrahedra M'.carrier)
    (T : GluedTetrahedra M) (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    (∀ A : ℂˣ, (A : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / r) →
      ((T.invariantSO3 r A).im = 0 ∧ 0 ≤ (T.invariantSO3 r A).re) ∧
        ((T'.invariantSO3 r A).im = 0 ∧ 0 ≤ (T'.invariantSO3 r A).re) ∧
          ‖T.invariantSO3 r A‖ ≤ ‖T'.invariantSO3 r A‖) ∧
    ((T.invariantOdd r).im = 0 ∧ 0 ≤ (T.invariantOdd r).re) ∧
      ((T'.invariantOdd r).im = 0 ∧ 0 ≤ (T'.invariantOdd r).re) ∧
        ‖T.invariantOdd r‖ ≤ ‖T'.invariantOdd r‖ := by
  have := M'.isTopologicalManifold.2.1
  obtain ⟨-, -, ⟨_⟩⟩ :=
    TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 M'.isTopologicalManifold
  obtain ⟨k, ⟨e⟩⟩ := htori
  obtain ⟨B⟩ := nonempty_boundaryTori e
  obtain ⟨μ⟩ := M'.orientation.nonempty_rOrientation
  obtain ⟨x, hx⟩ := hne
  exact norm_invariantOdd_le_of_boundaryTori (e ⟨x, hx⟩).1.pos B μ tori slope hM T' T r hr h3

end TuraevViro

end
