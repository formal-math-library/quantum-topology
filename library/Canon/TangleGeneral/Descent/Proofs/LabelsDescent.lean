import Canon.TangleGeneral.Descent.Proofs.NoLabels
import Canon.TangleGeneral.Descent.Proofs.ReadingDescent
import Canon.TangleGeneral.Slices.Proofs.LabelCountable
import Canon.TangleGeneral.Slices.Proofs.LabelCover
import Canon.TangleGeneral.Slices.Proofs.Setting

/-!
# Theories on the labels of slices are sections

Over an empty space both the theories and the sections of their values are a point, so reading is
a weak equivalence.  The pieces of the labels of slices form an open cover closed under
intersection of contractible or empty sets of a second countable space, so by descent reading on
the labels is a weak equivalence as soon as it is one on contractible open sets.

## Main results

* `TangleGeneral.Descent.isWeakEquivalence_reading_of_isEmpty`: the empty space.
* `TangleGeneral.Descent.isWeakEquivalence_reading_slicedPlane`: reading on labels of slices.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open TopologicalSpace HigherTangle TangleGeneral.Labels TangleGeneral.Local
open TangleGeneral.Glued (sectionSpace idPoint)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Descent

variable {r e n : ℕ} {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
  {X : Type} [TopologicalSpace X] (π : C(X, Planes r e n))

/-- **Over an empty space reading is an isomorphism**: both sides are a point. -/
theorem isIso_reading_of_isEmpty [IsEmpty X] : IsIso (reading c π) := by
  have := isIso_emptyLabelled_of_isEmpty π
  have : IsIso (Canon.mapSpace.precomp (emptyLabelled (pathStart π)) Z) :=
    ⟨Canon.mapSpace.precomp (inv (emptyLabelled (pathStart π))) Z,
      by rw [← Canon.mapSpace.precomp_comp, IsIso.inv_hom_id, Canon.mapSpace.precomp_id],
      by rw [← Canon.mapSpace.precomp_comp, IsIso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
  have : IsIso (pullback.snd (Canon.mapSpace.precomp (emptyLabelled (pathStart π)) Z)
      (SSet.const (X := Δ[0]) (Canon.mapSpace.ofHom c))) := inferInstance
  have hv : IsIso (pullback.snd (proj r c) (singPlanes π)) := by
    have : ∀ L, IsIso ((pullback.snd (proj r c) (singPlanes π)).app L) := fun L ↦ by
      have hL : IsEmpty ((singularSpace X).obj L) :=
        ⟨fun s ↦ isEmptyElim ((TopCat.of X).toSSetObjEquiv L s (stdSimplex.vertex 0))⟩
      exact (isIso_iff_bijective _).2 ⟨fun a ↦ hL.elim ((pullback.snd (proj r c) _).app L a),
        fun s ↦ hL.elim s⟩
    exact NatIso.isIso_of_isIso_app _
  exact isIso_of_isTerminal
    (SSet.stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd
      (Canon.mapSpace.precomp (emptyLabelled (pathStart π)) Z)
      (SSet.const (X := Δ[0]) (Canon.mapSpace.ofHom c)))).symm)
    (CartesianMonoidalCategory.isTerminalTensorUnit.ofIso (asIso (pullback.snd
      ((ihom (singularSpace X)).map (pullback.snd (proj r c) (singPlanes π)))
      (idPoint (singularSpace X)))).symm) _

/-- Over an empty space reading is a weak equivalence. -/
theorem isWeakEquivalence_reading_of_isEmpty [IsEmpty X] :
    HigherCat.IsWeakEquivalence (reading c π) :=
  have := isIso_reading_of_isEmpty c π
  HigherCat.isWeakEquivalence_of_isIso _

open TangleGeneral.Slices in
/-- **Reading on the labels of slices.** It is a weak equivalence when the two presheaves are
excisive and it is one on contractible open sets. -/
theorem isWeakEquivalence_reading_slicedPlane
    (hT : IsExcisive (theoriesPresheaf (labelPlane r e n) c))
    (hS : IsExcisive (valueSections c (labelPlane r e n)))
    (hcontr : ∀ (U : Opens (SlicedLabel r e n)) [ContractibleSpace (U : Set (SlicedLabel r e n))],
      HigherCat.IsWeakEquivalence (reading c ((labelPlane r e n).restrict (U : Set _)))) :
    HigherCat.IsWeakEquivalence (reading c (labelPlane r e n)) := by
  have : Nonempty {l : List ((unitInterval × unitInterval) × RealGrassmannian (r + e)
      (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n + 1)))) // CoversTimes l} :=
    let ⟨l, hl, _⟩ := exists_mem_pathPiece (ContinuousMap.const unitInterval
      (basePoint r e (n + 1)))
    ⟨⟨l, hl⟩⟩
  refine isWeakEquivalence_reading_of_cover c
    (W := fun l : {l : List ((unitInterval × unitInterval) × RealGrassmannian (r + e)
      (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n + 1)))) // CoversTimes l} ↦
      ⟨labelPiece l.1, isOpen_labelPiece l.1⟩) hT hS ?_ ?_ fun l ↦ ?_
  · exact fun z ↦ let ⟨l, hl, hz⟩ := exists_mem_labelPiece z; ⟨⟨l, hl⟩, hz⟩
  · exact fun l l' ↦ ⟨⟨l.1 ++ l'.1, l.2.append l'.1⟩,
      Opens.ext (labelPiece_append l.1 l'.1).symm⟩
  · by_cases h : (labelPiece (ι := inclTime r (e + n)) (B := basePoint r e (n + 1)) l.1).Nonempty
    · have := contractibleSpace_labelPiece (range_inclTime r (e + n)) (norm_lastVec r (e + n))
        l.2 h
      exact hcontr ⟨labelPiece l.1, isOpen_labelPiece l.1⟩
    · have : IsEmpty (labelPiece (ι := inclTime r (e + n)) (B := basePoint r e (n + 1)) l.1) :=
        ⟨fun z ↦ h ⟨z.1, z.2⟩⟩
      exact isWeakEquivalence_reading_of_isEmpty c _

end TangleGeneral.Descent
