import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Port.InvarianceOfDomain.Statements

/-!
# Invariance of domain for manifolds: proofs

The proofs of `TopManifold.isOpenMap_of_injective_of_euclidean` and
`TopManifold.isOpen_image_and_interior_of_injOn`.
-/

open Set Topology

namespace TopManifold

universe u v

/-- A continuous injective map between spaces locally homeomorphic to `ℝⁿ` is open.

Route: Brouwer's invariance of domain in `ℝⁿ`, read in a chart around a point and one around its
image, through `TopManifold.isOpenMap_of_injective_of_euclidean_charts`. -/
theorem isOpenMap_of_injective_of_euclidean_proved {n : ℕ} {X : Type u} {M : Type v}
    [TopologicalSpace X] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {g : X → M} (hg : Continuous g) (hinj : Function.Injective g) : IsOpenMap g :=
  isOpenMap_of_injective_of_euclidean_charts (n := n)
    (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩) (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩)
    hg hinj

/-- A point with a chart in `ℝⁿ` is an interior point: a ball about its image pulls back to a
neighbourhood homeomorphic to `ℝⁿ`. -/
theorem mem_manifoldInterior_of_mem_chart_source {n : ℕ} {M : Type u} [TopologicalSpace M] {y : M}
    {ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hy : y ∈ ψ.source) :
    y ∈ Topology.manifoldInterior n M := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ψ.open_target _ (ψ.map_source hy)
  set ρ := OpenPartialHomeomorph.univBall (ψ y) r
  set e := ρ.trans ψ.symm
  have hsrc : e.source = univ := eq_univ_of_forall fun z =>
    have hz : z ∈ ρ.source := by simp [ρ]
    ⟨hz, hball (OpenPartialHomeomorph.univBall_target (ψ y) hr ▸ ρ.map_source hz)⟩
  have he : e 0 = y := by
    simp [e, ρ, OpenPartialHomeomorph.univBall_apply_zero, hy]
  exact ⟨e.target, e.open_target, he ▸ e.map_source (hsrc.symm ▸ mem_univ 0),
    ⟨e.toHomeomorphSourceTarget.symm.trans
      ((Homeomorph.setCongr hsrc).trans (Homeomorph.Set.univ _))⟩⟩

/-- An injective continuous image of an open subset of `ℝⁿ` in an `n`-manifold with boundary is
open and consists of interior points.

Route: a point of the image with a chart onto the half-space sending it to the bounding hyperplane
would give an open subset of `ℝⁿ` through that hyperplane inside the half-space, by invariance of
domain; so every point has a chart in `ℝⁿ`, in which invariance of domain gives openness
(`TopManifold.isOpen_image_and_exists_chart_of_injOn`); such a point is an interior point
(`TopManifold.mem_manifoldInterior_of_mem_chart_source`) and is not a boundary point. The order instances of `Disjoint` are written out as in the statement, as the imports of
the proof make Lean pick other terms for them. -/
theorem isOpen_image_and_interior_of_injOn_proved {n : ℕ} {M : Type u} [TopologicalSpace M]
    (hM : IsTopologicalManifold n M) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → M} (hf : ContinuousOn f U) (hinj : Set.InjOn f U) :
    IsOpen (f '' U) ∧ f '' U ⊆ Topology.manifoldInterior n M ∧
      ∀ [NeZero n], @Disjoint (Set M)
        (@ChainCompletePartialOrder.toPartialOrder _
          (@ChainCompletePartialOrder.instOfCompleteLattice _
            (@CompleteBooleanAlgebra.toCompleteLattice _
              (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra _
                Set.instCompleteAtomicBooleanAlgebra))))
        (@HeytingAlgebra.toOrderBot _
          (@Order.Frame.toHeytingAlgebra _
            (@CompleteDistribLattice.toFrame _
              (@CompleteBooleanAlgebra.toCompleteDistribLattice _
                (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra _
                  Set.instCompleteAtomicBooleanAlgebra)))))
        (f '' U) (boundary n M) :=
  have h := isOpen_image_and_exists_chart_of_injOn hM hU hf hinj
  ⟨h.1, fun y hy => (h.2 y hy).elim fun _ => mem_manifoldInterior_of_mem_chart_source, fun {_} => disjoint_left.2 fun y hy ⟨Φ, hΦ, h0⟩ =>
    (h.2 y hy).elim fun Ψ hΨ => Brouwer.halfSpace_coord_ne_zero_of_mem_source Ψ Φ hΨ hΦ h0⟩

end TopManifold
