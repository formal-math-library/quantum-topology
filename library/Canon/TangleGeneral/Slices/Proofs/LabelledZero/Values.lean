import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Restriction
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Theories

/-!
# Theories on coloured configurations, read on labelled tangles of dimension zero

The comparison with coloured configurations carries empty tangles to empty configurations, so it
restricts pointed maps out of coloured configurations to pointed maps out of labelled tangles of
dimension zero, by a weak equivalence into diagrams of Kan complexes.

## Main definitions

* `TangleGeneral.DimensionZero.colouredLabels a C x`: pointed maps on coloured configurations,
  read on labelled tangles.

## Main results

* `TangleGeneral.DimensionZero.isWeakEquivalence_colouredLabels`: it is a weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open InfinityCat HigherCat HigherBord HigherTangle TangleGeneral.Local
open TangleGeneral.Labels (emptyLabelled)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionZero

variable {P : Type} [TopologicalSpace P] {k : ℕ}
  (a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0)))))

/-- The empty tangles go to the empty configurations. -/
theorem emptyLabelled_toColoured :
    emptyLabelled a ≫ toColoured a = toPointDiagram _ ≫ emptyColoured P (k + 0) := by
  ext K L : 3
  refine ConcreteCategory.hom_ext _ _ fun I => ?_
  exact toColoured_empty K L I

variable (C : NUpleSimplicialSpace.{0} (k + 0)) (x : C.Obj)

/-- Pointed maps on coloured configurations, read on labelled tangles. -/
def colouredLabels :
    pointedMapSpace (emptyColoured P (k + 0)) C x ⟶ pointedMapSpace (emptyLabelled a) C x :=
  pointedMapSpace.map (toPointDiagram _) (toColoured a) (emptyLabelled_toColoured a) C x

/-- Reading is a weak equivalence into Kan levels. -/
theorem isWeakEquivalence_colouredLabels (hK : ∀ K, SSet.KanComplex (C.obj K)) :
    HigherCat.IsWeakEquivalence (colouredLabels a C x) :=
  Local.isWeakEquivalence_pointedMap _ _ _ hK
    (Bridge.isWeakEquivalence_precomp (fun K => IntN.isWeakEquivalence_toUnit _ K) hK)
    (Bridge.isWeakEquivalence_precomp (isWeakEquivalence_toColoured_app a) hK) x

end TangleGeneral.DimensionZero
