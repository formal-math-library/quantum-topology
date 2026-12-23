import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Pinned

/-!
# Fillers along a motion of their boundary

Fillers of a cell times an edge over a fixed motion of boundaries restrict by weak equivalences to
the fillers over either end.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_fillersEnd`: restriction to one end.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {J : Type} [SmallCategory J] {Z A B : J ⥤ SSet.{0}} {i : A ⟶ B}

/-- The ends of a cylinder of diagrams are levelwise weak equivalences. -/
theorem isLevelwiseWeakEquivalence_insertAt (X : J ⥤ SSet.{0}) (v : Fin 2) :
    Canon.IsLevelwiseWeakEquivalence
      (Local.insertAt X (SSet.stdSimplex.obj₀Equiv.symm v : (Δ[1] : SSet.{0}) _⦋0⦌)) := fun j ↦ by
  match v with
  | 0 =>
    rw [show (Local.insertAt X _).app j = SSet.ι₀ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp [Local.insertAt]) (by simp [Local.insertAt])]
    exact (Canon.isWeakEquivalence_ι _).1
  | 1 =>
    rw [show (Local.insertAt X _).app j = SSet.ι₁ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp [Local.insertAt]) (by simp [Local.insertAt])]
    exact (Canon.isWeakEquivalence_ι _).2

variable (i) in
/-- The moving fillers over a motion `d` of boundaries, at one of its ends. -/
abbrev fillersEnd (d : (mapSpace (A ⋙ tensorRight Δ[1]) Z) _⦋0⦌) (v : Fin 2) :
    pullback (mapSpace.precomp (Functor.whiskerRight i (tensorRight Δ[1])) Z)
        (SSet.const (X := Δ[0]) d) ⟶
      pullback (mapSpace.precomp i Z) (SSet.const (X := Δ[0])
        ((mapSpace.precomp (Local.insertAt A (SSet.stdSimplex.obj₀Equiv.symm v)) Z).app _ d)) :=
  pullback.map _ _ _ _ (mapSpace.precomp (Local.insertAt B (SSet.stdSimplex.obj₀Equiv.symm v)) Z)
    (𝟙 _)
    (mapSpace.precomp (Local.insertAt A (SSet.stdSimplex.obj₀Equiv.symm v)) Z)
    (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp,
      Local.whiskerRight_insertAt])
    (by rw [SSet.const_comp, Category.id_comp])

/-- **Restriction of moving fillers to either end is a weak equivalence.** -/
theorem isWeakEquivalence_fillersEnd (hZ : IsInjectivelyFibrant Z) [Mono i]
    (d : (mapSpace (A ⋙ tensorRight Δ[1]) Z) _⦋0⦌) (v : Fin 2) :
    Canon.IsWeakEquivalence (fillersEnd i d v) := by
  have := Local.mono_whiskerRight i (Δ[1] : SSet.{0})
  have := Canon.mapSpace.fibration_precomp i hZ
  have := Canon.mapSpace.fibration_precomp (Functor.whiskerRight i (tensorRight Δ[1])) hZ
  have := Canon.mapSpace.kanComplex (X := A) hZ
  have := Canon.mapSpace.kanComplex (X := A ⋙ tensorRight Δ[1]) hZ
  have := Canon.kanComplex_point.{0}
  exact Canon.IsWeakEquivalence.pullback_map _ _
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (isLevelwiseWeakEquivalence_insertAt B v) hZ)
    (.id _)
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (isLevelwiseWeakEquivalence_insertAt A v) hZ)

end TangleGeneral.DimensionOne
