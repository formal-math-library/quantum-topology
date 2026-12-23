import Canon.TangleGeneral.Glued.Proofs.FibreFamilies

/-!
# Members of families as pulled back maps

The member of a family of maps at a simplex `s` of the parameters is the family composed with the
graph of `s`.  So pulling back along the simplices of `T`, read in the parameters by `e : T ⟶ L`
and sent to a diagram by `f`, takes the members, along `e`, of restriction along `f`.

## Main results

* `TangleGeneral.Glued.member_app`: the members of a family.
* `TangleGeneral.Glued.SimplexFamily.pull_eq_member`: pulled maps as members.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open TangleGeneral.Local (Diagram prism member graphApp)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Glued

variable {N : ℕ} {T L : SSet.{0}} {X R Z : Diagram N}

/-- The map out of the product with a simplex given by a simplex of the parameters. -/
abbrev simplexOfParams (X : Diagram N) {m : SimplexCategory} (s : L.obj (op m)) :
    (prism X).obj m ⟶ X ⋙ tensorRight L :=
  Functor.whiskerLeft X ((tensoringRight SSet.{0}).map (SSet.yonedaEquiv.symm s))

/-- **The member of a family at a simplex** is composition with its graph. -/
theorem member_app (l : SimplexCategoryᵒᵖ)
    (z : (L ⊗ mapSpace (X ⋙ tensorRight L) Z).obj l) :
    (member X Z L).app l z = graphApp (simplexOfParams X (m := l.unop) z.1) ≫
      (z.2 : (X ⋙ tensorRight L) ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ Z) := by
  obtain ⟨s, ψ⟩ := z
  refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l' ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  obtain ⟨x, θ⟩ := y
  obtain ⟨a, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective θ
  change ((ψ : (X ⋙ tensorRight L) ⋙ tensorRight _ ⟶ Z).app j).app l'
      ((x, L.map a.op s), SSet.stdSimplex.objEquiv.symm (𝟙 l'.unop ≫ a)) =
    ((ψ : (X ⋙ tensorRight L) ⋙ tensorRight _ ⟶ Z).app j).app l'
      ((x, L.map a.op s), SSet.stdSimplex.objEquiv.symm a)
  rw [Category.id_comp]

/-- **Pulled maps are members**: along a family which reads `T` in the parameters by `e` and is
then `f`, pulling back is the members along `e` of restriction along `f`. -/
theorem SimplexFamily.pull_eq_member (F : SimplexFamily T (prism X) (prism R))
    (f : X ⋙ tensorRight L ⟶ R) (e : T ⟶ L)
    (h : ∀ m s, F.app m s = graphApp (simplexOfParams X (e.app (op m) s)) ≫ (prismMap f).app m) :
    F.pull Z = (e ▷ _ ≫ L ◁ mapSpace.precomp f Z ≫ member X Z L :
      T ⊗ mapSpace R Z ⟶ mapSpace X Z) := by
  refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  refine Eq.trans ?_ (member_app l (e.app l z.1, (mapSpace.precomp f Z).app l z.2)).symm
  exact (congrArg (· ≫ (z.2 : R ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ Z))
    (h l.unop z.1)).trans (Category.assoc _ _ _)

end TangleGeneral.Glued
