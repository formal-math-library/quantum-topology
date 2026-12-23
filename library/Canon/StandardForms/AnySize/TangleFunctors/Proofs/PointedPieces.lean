import Canon.StandardForms.AnySize.TangleFunctors.Proofs.CoherentPieces
import Canon.StandardForms.AnySize.TangleFunctors.Proofs.MonoidalPieces
import Canon.StandardForms.AnySize.Tangles

/-!
# Small pieces of a pointed delooping

A small set of simplices of a monoidal delooping with a base object lies in a small piece, the
pointed diagram of a small monoidal delooping, which has the adjoints that the large one has.

## Main definitions

* `StandardForms.AnySize.pointedDiagramMap i z`: the map of pointed diagrams over a map of spaces.

## Main results

* `StandardForms.AnySize.exists_liftedPiece_pointedDiagram`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat TangleGeneral.Freeness
open CartesianMonoidalCategory (toUnit)

noncomputable section

namespace StandardForms.AnySize

variable {m k : ℕ} {X : NUpleSimplicialSpace.{w} (m + k)}

section Map

variable {Z : NUpleSimplicialSpace.{0} (m + k)} (i : Z ⋙ SSet.uliftFunctor.{w, 0} ⟶ X) (z : Z.Obj)

/-- The map of pointed diagrams given by a map from the lift of a small space. -/
def pointedDiagramMap : pointedDiagram Z z ⋙ SSet.uliftFunctor.{w, 0} ⟶
    pointedDiagram X (NUpleSimplicialSpace.objMap i (ULift.up z)) :=
  eqToHom (arrowFunctor_comp _ _) ≫ arrowFunctor.homMk (toUnit _) i
    ((constAt_comp_map i (ULift.up z)).trans (NUpleSimplicialSpace.comp_constAt _ _).symm)

/-- At the end of the arrow the map of pointed diagrams is the given one. -/
theorem pointedDiagramMap_app_one (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    (pointedDiagramMap i z).app (1, K) = i.app K :=
  (congrArg (· ≫ i.app K) (eqToHom_app (arrowFunctor_comp _ _) ((1 : Fin 2), K))).trans
    (Category.id_comp _)

end Map

/-- **A small set of simplices of a pointed monoidal delooping lies in a small piece**, given by a
small pointed monoidal delooping, which has the adjoints that the large one has, and is an
`∞`-groupoid when the large one is. -/
theorem exists_liftedPiece_pointedDiagram (hX : IsKMonoidal m 0 X) (x : X.Obj)
    (T : Set (DiagramSimplex (pointedDiagram X x))) [Small.{0} T] :
    ∃ (Z : NUpleSimplicialSpace.{0} (m + k)) (z : Z.Obj),
      Nonempty (LiftedPiece T (pointedDiagram Z z)) ∧ IsKMonoidal m 0 Z ∧
      (∀ j, AdmitsAdjoints j X → AdmitsAdjoints j Z) ∧
      (IsEssentiallyConstant X → IsEssentiallyConstant Z) := by
  let T' : Set (DiagramSimplex X) := {s | ⟨(1, s.1), s.2⟩ ∈ T}
  have : Small.{0} T' := small_of_injective (β := T)
    (f := fun s => ⟨⟨(1, s.1.1), s.1.2⟩, s.2⟩) fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by cases h; rfl
  obtain ⟨S, hS, hT⟩ := exists_small_subDiagram
    (ι := (insert ⟨op (zeroIndex (m + k)), op ⦋0⦌, x⟩ T' : Set (DiagramSimplex X)))
    (fun s => (s.1.1, s.1.2.1)) fun s => s.1.2.2
  obtain ⟨Z, i, hi, hSi, hZ⟩ := exists_isKMonoidal_le (Nat.le_add_right m k) hX hS
  obtain ⟨⟨z⟩, rfl⟩ : ∃ z, NUpleSimplicialSpace.objMap i z = x :=
    hSi _ _ (hT ⟨_, Set.mem_insert _ _⟩)
  refine ⟨Z, z, ⟨pointedDiagramMap i z, ?_, ?_⟩, hZ⟩
  · rintro ⟨j, K⟩
    fin_cases j
    · exact ⟨fun s t _ => SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun a =>
        Subsingleton.elim (α := ULift PUnit) _ _⟩
    · exact (pointedDiagramMap_app_one i z K).symm ▸ hi K
  · rintro ⟨⟨j, K⟩, n, a⟩ ht
    fin_cases j
    · exact ⟨ULift.up PUnit.unit, rfl⟩
    · exact (pointedDiagramMap_app_one i z K).symm ▸
        hSi K n (hT ⟨⟨K, n, a⟩, Set.mem_insert_of_mem _ ht⟩)

end StandardForms.AnySize
