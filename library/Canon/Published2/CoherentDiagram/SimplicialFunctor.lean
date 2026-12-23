import Canon.Lemmas.Links2.CoherentDiagram.Chain
import Canon.Lemmas.Links2.CoherentDiagram.Singular
import Canon.Published2.CoherentDiagram

/-!
# The simplicial functor of a homotopy coherent diagram

## Main definition

* `Published2.CoherentDiagram.toSimplicialFunctor F`
-/

universe v u

open CategoryTheory Published2.TopologicalThickening

namespace Published2.CoherentDiagram

/-- The **simplicial functor of a homotopy coherent diagram** `F` of shape `J` in the topological
category `C`: the simplicial functor from the simplicial thickening `ℭ[Δᴶ]` to `Sing C` that is
adjoint to the topological functor `F`.  It has the object `F j` at `j`.  An `n`-simplex of
morphisms from `i` to `j`, a chain `I₀ ⊆ … ⊆ Iₙ` of subsets of `[i, j]` that contain `i` and `j`,
goes to the `n`-simplex of morphisms from `F i` to `F j` whose point with the barycentric
coordinates `x₀, …, xₙ` is the value of `F` at the sum of the `x_r` times the indicator functions of
the `I_r`.  For `J = {0, …, n}` this identifies the homotopy coherent diagrams with the
`n`-simplices of the topological nerve of `C`.

See more: lurie-htt p.39-40
Convention: the morphism spaces of `C` may be any topological spaces, and the composition of `C` is continuous on their ordinary product; the source has compactly generated spaces with their own product, which is the ordinary one if that is compactly generated. -/
noncomputable def toSimplicialFunctor {J : Type v} [LinearOrder J] {C : Type u}
    [EnrichedCategory TopCat.{v} C] (F : CoherentDiagram J C) :
    EnrichedFunctor SSet.{v} (SimplicialThickening J) (SingularSimplicialCategory C) :=
  letI := topologicalThickening J
  { obj j := F.obj j.as
    map i j := chainMap i j ≫ TopCat.toSSet.map (F.map i.as j.as)
    map_id i := by
      ext n x
      refine (TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun y => ?_)
      exact (congrArg (F.map i.as i.as) (Cube.eq_id _)).trans
        (ConcreteCategory.congr_hom (F.map_id i.as) PUnit.unit)
    map_comp i j k := by
      ext n x
      refine (TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun y => ?_)
      refine (congrArg (F.map i.as k.as) (Cube.ofChain_comp x.1 x.2 _ (fun _ => rfl) y)).trans ?_
      refine (ConcreteCategory.congr_hom (F.map_comp i.as j.as k.as)
        (Cube.ofChain x.1 y, Cube.ofChain x.2 y)).trans ?_
      exact (singular_eComp_apply (C := C) (F.obj i.as) (F.obj j.as) (F.obj k.as) n
        ((chainMap i j ≫ TopCat.toSSet.map (F.map i.as j.as)).app n x.1)
        ((chainMap j k ≫ TopCat.toSSet.map (F.map j.as k.as)).app n x.2) y).symm }

end Published2.CoherentDiagram
