import Canon.QuantumTeichmuller.PtolemyGroupoid.Statements
import Canon.Cluster.QuantumIntertwiner.Proofs
import Canon.Lemmas.QuantumTeichmuller.PtolemyRelations
import Canon.Lemmas.FurtherTheory.PtolemyTransport

/-!
# Proof of the Ptolemy groupoid relations of the quantum Teichmüller flip operators
-/

noncomputable section

open CategoryTheory

namespace QuantumTeichmuller

open FareySet FareySet.IdealTriangulation Cluster

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {G : Type*} {C : Type*}
  [Group G] [CircularOrder C] [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

attribute [local instance] FintypeCat.fintype

/-- Composites of flips and relabellings have unitary operators, proportional when their ends
agree. -/
theorem ptolemyOperator_unitary_and_proportional {ι : Type} [Fintype ι] [DecidableEq ι] [Finite ι]
    {ħ : ℝ}
    (hħ : 0 < ħ) {T T' : FareySet.IdealTriangulation G p cusp ι} (c c' : Quiver.Path T T') :
    (Function.Bijective (ptolemyOperator ħ c) ∧ ∀ h, ‖ptolemyOperator ħ c h‖ = ‖h‖) ∧
      ∃ l : Circle, ptolemyOperator ħ c = (l : ℂ) • ptolemyOperator ħ c' := by
  obtain rfl : ‹Fintype ι› = Fintype.ofFinite ι := Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq ι› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  obtain ⟨hu, -, hs, -, -⟩ := saturatedModularGroupoid_projective_unitary_representation_proved hħ
  have e := FurtherTheory.quantumIntertwiner_forwardPath ħ c
  have e' := FurtherTheory.quantumIntertwiner_forwardPath ħ c'
  refine ⟨?_, ?_⟩
  · rw [← e]
    exact hu _ _ (FurtherTheory.forwardPath c)
  · rw [← e, ← e']
    exact hs _ _ _ _ (FurtherTheory.map_forwardPath_eq c c')

-- With these imports `Paths` would get its quiver through `ReflQuiver`; the statement has it
-- through `CategoryStruct`.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The quantum Teichmüller flip operators satisfy the Ptolemy groupoid relations up to
scalars.**

Route: Fock and Goncharov show that the pentagon of flips acts trivially on the quantum spaces and
apply their Theorem 5.4, on the intertwiners of such transformations. Departure: the relations come
from those of the saturated cluster modular groupoid, their Theorem 5.5
(`Cluster.saturatedModularGroupoid_projective_unitary_representation_proved`). A flip is a mutation
of the signed adjacency matrix (`FareySet.IdealTriangulation.IsFlip.signedAdjacency_eq`), and the
rectangle and pentagon of flips are polygon relations of feeds
(`FareySet.IdealTriangulation.flipRelations_feed`). By
`FareySet.IdealTriangulation.existsUnique_feedTransport` any two composites with the same ends
give one morphism of feeds, so proportionality is proved for all of them at once, without an
induction over the relations of the Ptolemy groupoid. -/
theorem ptolemyOperator_projective_unitary_representation_proved {ι₀ : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι₀ g n) (_hn : 1 ≤ n) (_hgn : 2 < 2 * g + n) {ħ : ℝ}
    (hħ : 0 < ħ) :
    (∀ (T : FareySet.IdealTriangulation G p cusp (Fin (6 * g + 3 * n - 6)))
        (k : Fin (6 * g + 3 * n - 6)),
      (¬ T.IsFoldedEdge k ↔ ∃! T', T.IsFlip T' k) ∧
        (T.IsFoldedEdge k → ∀ T', ¬ T.IsFlip T' k) ∧
        ∀ T', T.IsFlip T' k → T'.IsFlip T k ∧
          T'.signedAdjacency = Cluster.matrixMutation id T.signedAdjacency k ∧
          ∀ σ : Equiv.Perm (Fin (6 * g + 3 * n - 6)),
            (T.reindex σ.symm).IsFlip (T'.reindex σ.symm) (σ k)) ∧
    (∀ (T : FareySet.IdealTriangulation G p cusp (Fin (6 * g + 3 * n - 6)))
        (i j : Fin (6 * g + 3 * n - 6)),
      i ≠ j → ¬ T.IsFoldedEdge i → ¬ T.IsFoldedEdge j →
        (T.cornerCount i j = 0 → T.cornerCount j i = 0 →
          ∃ T₁ T₂ T₃, T.IsFlip T₁ i ∧ T₁.IsFlip T₃ j ∧ T.IsFlip T₂ j ∧ T₂.IsFlip T₃ i) ∧
        (T.cornerCount i j + T.cornerCount j i = 1 →
          ∃ T₁ T₂ T₃ T₄, T.IsFlip T₁ i ∧ T₁.IsFlip T₂ j ∧ T₂.IsFlip T₃ i ∧ T₃.IsFlip T₄ j ∧
            T₄.IsFlip (T.reindex (Equiv.swap i j).symm) i)) ∧
    (∀ (T T' : FareySet.IdealTriangulation G p cusp (Fin (6 * g + 3 * n - 6)))
        (c : Quiver.Path T T'),
      Function.Bijective (ptolemyOperator ħ c) ∧ ∀ h, ‖ptolemyOperator ħ c h‖ = ‖h‖) ∧
    (∀ (T T' : FareySet.IdealTriangulation G p cusp (Fin (6 * g + 3 * n - 6)))
        (c c' : (Paths.of _).obj T ⟶ (Paths.of _).obj T'),
      PtolemyRel c c' → ∃ l : Circle, ptolemyOperator ħ c = (l : ℂ) • ptolemyOperator ħ c') ∧
    (∀ (T T' : FareySet.IdealTriangulation G p cusp (Fin (6 * g + 3 * n - 6)))
        (c c' : (Paths.of _).obj T ⟶ (Paths.of _).obj T'),
      (Quotient.functor PtolemyRel).map c = (Quotient.functor PtolemyRel).map c' →
        ∃ l : Circle, ptolemyOperator ħ c = (l : ℂ) • ptolemyOperator ħ c') ∧
    ∀ (T T' T'' : FareySet.IdealTriangulation G p cusp (Fin (6 * g + 3 * n - 6)))
      (c₁ : (Paths.of _).obj T ⟶ (Paths.of _).obj T')
      (c₂ : (Paths.of _).obj T' ⟶ (Paths.of _).obj T'')
      (c : (Paths.of _).obj T ⟶ (Paths.of _).obj T''),
      (Quotient.functor PtolemyRel).map c =
          (Quotient.functor PtolemyRel).map c₁ ≫ (Quotient.functor PtolemyRel).map c₂ →
        ∃ l : Circle, ptolemyOperator ħ c =
          (l : ℂ) • (ptolemyOperator ħ c₁ ∘L ptolemyOperator ħ c₂) := by
  have hin : ∀ (T : FareySet.IdealTriangulation G p cusp (Fin (6 * g + 3 * n - 6))) i,
      T.IsInnerEdge i := fun T i => T.isInnerEdge_of_isOfType hS.isOfType i
  refine ⟨fun T k => ?_, fun T i j hij hi hj => ⟨exists_flip_square (hin T) hij hi hj,
    exists_flip_pentagon (hin T) hij hi hj⟩, fun T T' c =>
      (ptolemyOperator_unitary_and_proportional hħ c c).1, fun T T' c c' _ =>
      (ptolemyOperator_unitary_and_proportional hħ c c').2, fun T T' c c' _ =>
      (ptolemyOperator_unitary_and_proportional hħ c c').2, fun T T' T'' c₁ c₂ c _ => ?_⟩
  · have := T.isFareyAction
    refine ⟨existsUnique_isFlip_iff (hin T k), fun h => h.not_isFlip, fun T' h =>
      ⟨h.symm, h.signedAdjacency_eq, fun σ => ?_⟩⟩
    have := h.reindex σ.symm
    rwa [Equiv.symm_symm] at this
  · obtain ⟨l, hl⟩ := (ptolemyOperator_unitary_and_proportional hħ c (c₁ ≫ c₂)).2
    exact ⟨l, hl.trans (congrArg _ (FurtherTheory.ptolemyOperator_comp ħ c₁ c₂))⟩

end QuantumTeichmuller
