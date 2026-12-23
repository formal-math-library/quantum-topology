import Canon.CobordismGeneral.ClassifyingSpace.Proofs.BisimplicialDiagonal
import Canon.TangleGeneral.Local.Proofs.Prism

/-!
# Degreewise local projections of cosimplicial diagrams

The maps out of the products of the degrees of a cosimplicial diagram with the simplices form the
diagonal of the mapping spaces out of the degrees.

## Main definitions

* `TangleGeneral.Local.projection p`: the projection of the products with the simplices.
* `TangleGeneral.Local.degreeMaps D Z`: the mapping spaces out of the degrees.
* `TangleGeneral.Local.diagonalDegreeMapsIso D Z`: the maps out of the products are their diagonal.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ} {A : Diagram N} {D : SimplexCategory ⥤ Diagram N}

/-- A projection of the degrees to one diagram, times the simplices. -/
def projection (p : D ⟶ (Functor.const _).obj A) : prismed D ⟶ prism A where
  app m := Functor.whiskerRight (p.app m) (tensorRight (SSet.stdSimplex.obj m))
  naturality m m' g := by
    ext K l ⟨z, t⟩
    refine Prod.ext ?_ rfl
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (p.naturality g) K) l) z

variable (D) in
/-- The mapping spaces out of the degrees, as a simplicial space. -/
def degreeMaps (Z : Diagram N) : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj a := mapSpace (D.obj a.unop) Z
  map f := mapSpace.precomp (D.map f.unop) Z
  map_id a := (congrArg (mapSpace.precomp · Z) (D.map_id a.unop)).trans
    (Canon.mapSpace.precomp_id _ _)
  map_comp f g := (congrArg (mapSpace.precomp · Z) (D.map_comp g.unop f.unop)).trans
    (Canon.mapSpace.precomp_comp _ _ _)

variable (D) in
/-- The maps out of the products with the simplices are the diagonal of the mapping spaces. -/
def diagonalDegreeMapsIso (Z : Diagram N) :
    BisSet.diagonal.obj (Functor.uncurry.obj (degreeMaps D Z)) ≅ sing (prismed D) Z :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {L L'} θ ↦ by
    ext φ
    exact NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      rfl)

end TangleGeneral.Local
