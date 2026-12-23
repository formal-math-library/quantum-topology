import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectivelyFibrantLines
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.SliceSpread
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.StringSpace

/-!
# Fixing an index of grids keeps injective fibrancy

The indices in four directions are the pairs of an index in one direction and one in the other
three, so a diagram with one index fixed is a section of the diagram transported along this
equivalence.

## Main results

* `isInjectivelyFibrant_restrictIndices_insertFirst`,
  `isInjectivelyFibrant_restrictIndices_insertSecond`
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon

/-- An index in four directions is one in the first and one in the other three. -/
def splitAtFirst : SimplexCategory × MultiSimplex 3 ≌ MultiSimplex 4 where
  functor :=
    { obj := fun p ↦ (insertFirst p.1).obj p.2
      map := fun f ↦ Fin.cases f.1 (Fin.cases (f.2 0) (Fin.cases (f.2 1)
        (Fin.cases (f.2 2) fun i ↦ i.elim0)))
      map_id := fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_comp := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl }
  inverse :=
    { obj := fun k ↦ (k 0, ![k 1, k 2, k 3])
      map := fun f ↦ (f 0, Fin.cases (f 1) (Fin.cases (f 2) (Fin.cases (f 3) fun i ↦ i.elim0)))
      map_id := fun _ ↦ Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl)
      map_comp := fun _ _ ↦ Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl) }
  unitIso := NatIso.ofComponents
    (fun p ↦ Iso.prod (Iso.refl p.1) (Pi.isoMk fun i ↦ eqToIso (by fin_cases i <;> rfl)))
    fun f ↦ Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (funext fun i ↦ by fin_cases i <;> simp <;> rfl)
  counitIso := NatIso.ofComponents
    (fun k ↦ Pi.isoMk fun i ↦ eqToIso (by fin_cases i <;> rfl))
    fun f ↦ funext fun i ↦ by fin_cases i <;> simp <;> rfl
  functor_unitIso_comp _ := funext fun i ↦ by fin_cases i <;> simp <;> rfl

/-- An index in four directions is one in the second and one in the other three. -/
def splitAtSecond : SimplexCategory × MultiSimplex 3 ≌ MultiSimplex 4 where
  functor :=
    { obj := fun p ↦ (insertSecond p.1).obj p.2
      map := fun f ↦ Fin.cases (f.2 0) (Fin.cases f.1 (Fin.cases (f.2 1)
        (Fin.cases (f.2 2) fun i ↦ i.elim0)))
      map_id := fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_comp := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl }
  inverse :=
    { obj := fun k ↦ (k 1, ![k 0, k 2, k 3])
      map := fun f ↦ (f 1, Fin.cases (f 0) (Fin.cases (f 2) (Fin.cases (f 3) fun i ↦ i.elim0)))
      map_id := fun _ ↦ Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl)
      map_comp := fun _ _ ↦ Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl) }
  unitIso := NatIso.ofComponents
    (fun p ↦ Iso.prod (Iso.refl p.1) (Pi.isoMk fun i ↦ eqToIso (by fin_cases i <;> rfl)))
    fun f ↦ Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (funext fun i ↦ by fin_cases i <;> simp <;> rfl)
  counitIso := NatIso.ofComponents
    (fun k ↦ Pi.isoMk fun i ↦ eqToIso (by fin_cases i <;> rfl))
    fun f ↦ funext fun i ↦ by fin_cases i <;> simp <;> rfl
  functor_unitIso_comp _ := funext fun i ↦ by fin_cases i <;> simp <;> rfl

/-- The indices over finite pointed sets with one direction separated. -/
def gammaSplit (E : SimplexCategory × MultiSimplex 3 ≌ MultiSimplex 4) :
    SimplexCategoryᵒᵖ × (SegalGamma × (MultiSimplex 3)ᵒᵖ) ≌ SegalGamma × (MultiSimplex 4)ᵒᵖ :=
  ((CategoryTheory.prod.associativity _ _ _).symm.trans
    ((CategoryTheory.Prod.braiding _ _).prod CategoryTheory.Equivalence.refl)).trans
      ((CategoryTheory.prod.associativity _ _ _).trans
        (CategoryTheory.Equivalence.refl.prod
          ((prodOpEquiv SimplexCategory).symm.trans E.op)))

/-- A diagram with the first index fixed is injectively fibrant if the diagram is. -/
theorem isInjectivelyFibrant_restrictIndices_insertFirst {X : GammaSpace.{w} 4}
    (hX : IsInjectivelyFibrant X) (a : SimplexCategory) :
    IsInjectivelyFibrant (restrictIndices (insertFirst a) X) :=
  ((hX.comp_equivalence (gammaSplit splitAtFirst)).sectR (op a)).of_diagramIso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {x y} f ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg X.map (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ by
        fin_cases i <;> rfl))))

/-- A diagram with the second index fixed is injectively fibrant if the diagram is. -/
theorem isInjectivelyFibrant_restrictIndices_insertSecond {X : GammaSpace.{w} 4}
    (hX : IsInjectivelyFibrant X) (q : SimplexCategory) :
    IsInjectivelyFibrant (restrictIndices (insertSecond q) X) :=
  ((hX.comp_equivalence (gammaSplit splitAtSecond)).sectR (op q)).of_diagramIso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {x y} f ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg X.map (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ by
        fin_cases i <;> rfl))))

end BraidedDualizability.BrTensModel
