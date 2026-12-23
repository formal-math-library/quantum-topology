import Canon.TangleGeneral.Excision.Proofs.Stage.Bar
import Canon.TangleGeneral.Local.Proofs.Degrees

/-!
# Marked points and chains of marks

The diagonal of the simplicial diagram of marked points consists, in degree `n`, of the chains of
`n + 1` marks with one simplex of dimension `n` that satisfies the condition for each of them.

The file adapts `CobordismLow.Structured.Proofs.Stage.Points` from diagrams with a monoidal
direction to diagrams in `N` directions alone.

## Main definitions

* `TangleGeneral.Local.pointsToChains`: a chain of marked points as a chain of marks and
  a simplex.

## Main results

* `TangleGeneral.Local.exists_pointsToChains_iff`: the image.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

namespace TangleGeneral.Local

variable {N : ℕ} {X : Diagram N} {P : Type} [PartialOrder P] {V : StableMarking X P} {d : Index N}
  {L : SimplexCategoryᵒᵖ}

namespace MarkedPoint

/-- The mark of a marked point, as a functor. -/
def markFunctor : MarkedPoint V L d ⥤ P :=
  Monotone.functor (f := fun x ↦ x.mark) fun _ _ h ↦ h.2

/-- All points of a chain have the simplex of the first. -/
theorem fam_obj {n : ℕ} (z : ComposableArrows (MarkedPoint V L d) n) (i : Fin (n + 1)) :
    (z.obj i).fam = (z.obj 0).fam :=
  (leOfHom (z.map (homOfLE (Fin.zero_le i)))).1.symm

/-- Chains of marked points are determined by their marks and their simplex. -/
theorem chain_ext {n : ℕ} {z z' : ComposableArrows (MarkedPoint V L d) n}
    (h : (z.obj 0).fam = (z'.obj 0).fam) (h' : ∀ i, (z.obj i).mark = (z'.obj i).mark) : z = z' :=
  functor_ext (fun i ↦ (fam_obj z i).trans (h.trans (fam_obj z' i).symm)) h'

/-- A simplex of the diagonal of the marked points is a chain of marked points. -/
abbrev chainOf (z : ((diagonal.obj (pointDiagram V)).obj d).obj L) :
    ComposableArrows (MarkedPoint V L d) L.unop.len :=
  z

end MarkedPoint

open MarkedPoint (chainOf)

/-- A chain of marked points as the chain of its marks and its simplex. -/
noncomputable def pointsToChains (V : StableMarking X P) :
    diagonal.obj (pointDiagram V) ⟶ X ⋙ tensorLeft (nerve P) where
  app d :=
    { app := fun _ ↦ ↾fun z ↦
        ((nerveMap MarkedPoint.markFunctor).app _ z,
          ((chainOf z).obj 0).fam)
      naturality := fun L L' f ↦ by
        refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
        refine Prod.ext ?_ ?_
        · exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
        · exact congrArg ((X.obj d).map f) (MarkedPoint.fam_obj z _) }
  naturality d d' u := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine Prod.ext ?_ rfl
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _

/-- Chains of marked points are determined by their images. -/
theorem injective_pointsToChains (d : Index N) (L : SimplexCategoryᵒᵖ) :
    Function.Injective (((pointsToChains V).app d).app L) := fun _ _ e ↦
  MarkedPoint.chain_ext (congrArg Prod.snd e)
    fun i ↦ congrArg (fun p ↦ (p.1 : ComposableArrows P L.unop.len).obj i) e

/-- The images are the chains of marks with a simplex satisfying the condition for all of
them. -/
theorem exists_pointsToChains_iff {n : ℕ}
    (p : ((X ⋙ tensorLeft (nerve P)).obj d) _⦋n⦌) :
    (∃ z, ((pointsToChains V).app d).app (op ⦋n⦌) z = p) ↔
      ∀ i : Fin (n + 1), V.Holds p.2 (p.1.obj i) := by
  constructor
  · rintro ⟨z, rfl⟩ i
    have h : V.Holds ((chainOf z).obj i).fam
        ((chainOf z).obj i).mark :=
      ((chainOf z).obj i).holds
    rw [show ((chainOf z).obj i).fam = _ from
      MarkedPoint.fam_obj z _] at h
    exact h
  · intro h
    refine ⟨Monotone.functor (f := fun i ↦ (⟨p.2, p.1.obj i, h i⟩ : MarkedPoint V (op ⦋n⦌) d))
      fun i j hij ↦ ⟨rfl, leOfHom (p.1.map (homOfLE hij))⟩, ?_⟩
    refine Prod.ext ?_ rfl
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _

end TangleGeneral.Local
