/-
Functors as homotopy coherent diagrams.
-/
import Canon.Published3.HomotopyCoherent.CoherentFunctor

/-!
# Functors as homotopy coherent diagrams

A diagram in a simplicial category that commutes strictly, that is a functor, is a homotopy coherent
diagram in which all homotopies are constant.

## Main definitions

* `Published3.CoherentFunctor.ofFunctor F`: the functor `F` as a homotopy coherent diagram.
-/

universe v u v' u'

namespace Published3.CoherentFunctor

open CategoryTheory SimplicialCategory

variable {P : Type u'} [Category.{v'} P] {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- There are paths from `i` to `j` only if `i ≤ j`. -/
theorem le_of_path {n : ℕ} {i j : ULift.{v} (Fin (n + 1))} {k : SimplexCategoryᵒᵖ}
    (x : (thickeningPaths i j).obj k) : i.down ≤ j.down :=
  ULift.down_le.2 (SimplicialThickening.Path.le (x.obj 0))

/-- The functor `F` from `P` to a simplicial category as a **homotopy coherent diagram** of shape
`P`: for a chain `p₀ ⟶ ⋯ ⟶ pₙ` of arrows of `P`, every path from `i` to `j` goes to the image under
`F` of the composite `pᵢ ⟶ pⱼ`, and the homotopies between these maps are constant.

See more: lurie-htt p.56
Convention: the source has a topological category in place of the simplicial one; its mapping spaces give a simplicial category by their singular simplicial sets. -/
def ofFunctor (F : P ⥤ C) : CoherentFunctor P C where
  obj := F.obj
  map σ i j :=
    { app k := ↾fun x => (eHomEquiv SSet (F.map (σ.map (homOfLE (le_of_path x))))).app k PUnit.unit
      naturality k l f := ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom
        ((eHomEquiv SSet (F.map (σ.map (homOfLE (le_of_path x))))).naturality f) PUnit.unit }
  map_id σ i := SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    have h := ConcreteCategory.congr_hom
      (congrArg (fun a => NatTrans.app a k) (eHomEquiv_id SSet (F.obj (σ.obj i.down)))) x
    refine Eq.trans ?_ h
    rw [← F.map_id, ← σ.map_id]
    rfl
  map_comp σ i j l := SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    have h := ConcreteCategory.congr_hom (congrArg (fun a => NatTrans.app a k)
      (eHomEquiv_comp SSet (F.map (σ.map (homOfLE (le_of_path x.1))))
        (F.map (σ.map (homOfLE (le_of_path x.2)))))) PUnit.unit
    refine Eq.trans ?_ h
    rw [← F.map_comp, ← σ.map_comp]
    rfl
  map_reindex _ _ _ _ := rfl

end Published3.CoherentFunctor
