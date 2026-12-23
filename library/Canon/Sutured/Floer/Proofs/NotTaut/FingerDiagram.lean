/-
An admissible diagram with a finger system for a manifold that is not taut.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.PieceEuler
import Canon.Bridge.Proofs.Sutured.NotTaut.SplitHeight
import Canon.Lemmas.FloerApplications.Sutured.NotTaut.PieceIndex
import Canon.Lemmas.Sutured.NotTaut.FingerExists
import Canon.Lemmas.Sutured.NotTaut.SpottedDiagram

/-!
# A finger system for a manifold that is not taut

A balanced sutured manifold with irreducible underlying manifold that is not taut has a diagram in
which some lower and some upper circles are disjoint and too many.  An isotopy gives spots, and
pushing fingers out of the closed pieces gives an admissible diagram with a finger system whose
pieces have capped Euler characteristic at most zero, whose defects agree along classes and whose
periodic classes have the indices of their combinations of piece domains.

## Main results

* `FarFloer.SuturedNotTaut.exists_fingerSystem_of_not_isTaut`: the diagram and the system.
-/

noncomputable section

open Set
open Manifold3 (circleSet)
open Sutured
open scoped Manifold ContDiff

namespace FarFloer.SuturedNotTaut

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **The finger diagram.**  An irreducible balanced sutured manifold that is not taut has an
admissible diagram with a finger system whose pieces have capped Euler characteristic at most
zero, in which defects agree along classes and periodic classes have the index of their
combination of piece domains. -/
theorem exists_fingerSystem_of_not_isTaut (hγ : γ.IsBalanced) (hM : Manifold3.IsIrreducible M)
    (hnt : ¬ γ.IsTaut) :
    ∃ (E : BalancedDiagram γ) (_ : Nonempty E.Surface) (Pl Pu : Finset (Fin E.size))
      (F : FingerSystem E Pl Pu), E.IsAdmissible ∧
      (∀ C, AlgebraicTopology.eulerCharacteristic ↥(F.piece C) +
        pieceEnds E.lower F.source Pl Pu (F.piece C) ≤ 0) ∧
      (∀ x y f μ, E.IsClassDomain x y f μ → ∀ C,
        F.defect (x : E.SymProduct) C = F.defect (y : E.SymProduct) C) ∧
      ∀ x f μ, E.IsClassDomain x x f μ → ∀ m : Fin F.count → ℤ,
        (∀ p ∉ circleSet E.lower ∪ circleSet E.upper, f p = ∑ C, m C * F.dom C p) →
          μ = ∑ C, m C * F.pieceIndex (x : E.SymProduct) C := by
  obtain ⟨D₀, P₀, Q₀, hcard₀, hsep₀⟩ := hγ.exists_separatedDiagram_of_not_isTaut hM hnt
  obtain ⟨D, Pl, Pu, hcard, hsep, spots, hspots, hdet⟩ := D₀.exists_spotted hcard₀ hsep₀
  have hne : Nonempty D.Surface := by
    obtain ⟨i, -⟩ : Pl.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      have := Pu.card_le_univ
      simp only [Finset.card_empty, Fintype.card_fin] at this hcard
      omega
    exact ⟨D.lower i 1⟩
  obtain ⟨L, hL, A, hcr, w', hgl, hlow, hA, hB, F, hsrc, -⟩ :=
    D.exists_fingerSystem hcard hsep hspots hdet
  let E := D.pushedDiagram hL A hcr hgl hlow hA hB
  have : Nonempty E.Surface := hne
  refine ⟨E, ‹_›, Pl, Pu, F, F.isAdmissible, fun C => ?_,
    fun x y f μ h C => defect_eq F h C, fun x f μ h m hm => index_eq_sum_pieceIndex F h m hm⟩
  have hC := F.piece_eq C
  have hcl := F.piece_closed C
  rw [hC] at hcl ⊢
  rw [hsrc] at hcl ⊢
  refine D.eulerCharacteristic_add_pieceEnds_nonpos hM hsep ?_ hcl
  intro h
  have hmem := F.piece_subset C (F.sample_mem C)
  refine hmem ?_
  show F.sample C ∈ (⋃ i ∈ Pl, range (E.lower i)) ∪ ⋃ j ∈ Pu, range (F.source j)
  rw [hsrc]
  exact h

end FarFloer.SuturedNotTaut

end
