/-
Properties of admissible diagrams that moves preserve.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Connect
import Canon.Sutured.Floer.Proofs.DetectionAssembly

/-!
# Properties kept by single moves

A property of admissible diagrams that single moves and diffeomorphisms keep in both directions
holds for all of them once it holds for one.  So to know that every coherent system gives a group
`A` it suffices that single moves keep this and that one diagram has it.  Whether a fixed `A` is
kept is the right question: a single system need not have a partner on another diagram, as systems
may be mixed over generators that no disc joins.

## Main definitions

* `FarFloer.Sutured.HasGroup`: every system on the diagram gives the group for generic paths.
* `FarFloer.Sutured.IsKeptByMoves`: single moves and diffeomorphisms keep a property.

## Main results

* `FarFloer.Sutured.IsKeptByMoves.holds`: the induction along the moves.
-/

open scoped Manifold ContDiff
open Set Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- All data and all coherent systems on the diagram give the group `A` for generic paths. -/
def HasGroup (A : Type) [AddCommGroup A] (D : BalancedDiagram γ) : Prop :=
  ∀ [Nonempty D.Surface] (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
    (or : T.Orientations), T.HoldsForGenericPath fun J => Nonempty (T.homology J or univ ≃+ A)

/-- Single admissible moves and diffeomorphisms of admissible diagrams keep the property `P` in
both directions. -/
structure IsKeptByMoves (P : BalancedDiagram γ → Prop) : Prop where
  /-- A single move keeps the property. -/
  move : ∀ ⦃D D'⦄, BalancedDiagram.IsAdmissibleMove D D' → (P D ↔ P D')
  /-- A diffeomorphism keeps the property. -/
  diffeomorphic : ∀ ⦃D D' : BalancedDiagram γ⦄, D.IsAdmissible → D'.IsAdmissible →
    D.AreDiffeomorphic D' → (P D ↔ P D')

/-- **A property kept by moves holds for all admissible diagrams once it holds for one.** -/
theorem IsKeptByMoves.holds {P : BalancedDiagram γ → Prop} (hP : IsKeptByMoves P)
    {E : BalancedDiagram γ} (hE : E.IsAdmissible) (h : P E) {D : BalancedDiagram γ}
    (hD : D.IsAdmissible) : P D := by
  obtain ⟨D', hchain, hdiff⟩ := Moves.exists_admissibleMoves D E hD hE
  have key : D'.IsAdmissible ∧ (P D ↔ P D') := by
    clear hdiff
    induction hchain with
    | refl => exact ⟨hD, Iff.rfl⟩
    | tail _ hstep ih => exact ⟨hstep.2.1, ih.2.trans (hP.move hstep)⟩
  exact key.2.2 ((hP.diffeomorphic key.1 hE hdiff).2 h)

end FarFloer.Sutured

end
