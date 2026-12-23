import Canon.Topology.Category.TopCat.DiagramHom
import Mathlib.Topology.Category.TopCat.Limits.Basic

universe u u₁ v₁

open CategoryTheory Opposite Limits

namespace TopCat

variable {I : Type u₁} [Category.{v₁} I] (X : I ⥤ TopCat.{u}) (Z : TopCat.{u})

/-- Where the diagram takes the value `∅`, `Hom(X, Z)` is a single point, for every space `Z`
(even empty): there is exactly one map out of the empty space.
Catalogue: ht-con-the-functor-hom-x-right-adjoint-to-x. -/
theorem diagramHom_obj_obj_unique_of_isEmpty (i : I) [IsEmpty (X.obj i)] :
    Nonempty (Unique (((diagramHom X).obj Z).obj (op i))) :=
  ⟨{ default := ⟨isEmptyElim, continuous_of_discreteTopology⟩
     uniq := fun _ => ContinuousMap.ext fun x => isEmptyElim x }⟩

/-- Where the diagram takes the value a point, `Hom(X, Z)` is homeomorphic to `Z`.
Catalogue: ht-con-the-functor-hom-x-right-adjoint-to-x. -/
theorem diagramHom_obj_obj_homeomorph_of_unique (i : I) [Unique (X.obj i)] :
    Nonempty ((((diagramHom X).obj Z).obj (op i)) ≃ₜ Z) :=
  ⟨Homeomorph.continuousMapOfUnique.symm⟩

/-- For a small diagram `X`, maps `colim X → Z` are exactly the maps of `Iᵒᵖ`-diagrams
from the constant point to `Hom(X, Z)`, i.e. `Top(colim X, Z) = lim_i Top(X i, Z)`, the case
`Ω = ∗` of the adjunction (`X ⊗ ∗ ≅ colim X`), which holds without local compactness. A compatible
family `X i → Z` is sent to the points of the mapping spaces; compatibility is naturality for the
precomposition action of `diagramHom X` in `i`.
See more: Dugger, A primer on homotopy colimits, Example 9.14(c) and (5.x).
Catalogue: ht-con-the-functor-hom-x-right-adjoint-to-x. -/
theorem diagramHom_colimit_hom_equiv {J : Type u} [SmallCategory J] (Y : J ⥤ TopCat.{u})
    (W : TopCat.{u}) :
    Nonempty ((colimit Y ⟶ W) ≃
      ((Functor.const Jᵒᵖ).obj (TopCat.of PUnit.{u + 1}) ⟶ (diagramHom Y).obj W)) :=
  ⟨(colimit.isColimit Y).homEquiv.trans
    { toFun α :=
        { app i := ofHom (ContinuousMap.const _ (α.app i.unop).hom)
          naturality i j f := by
            ext p : 2
            apply ContinuousMap.ext
            intro x
            exact (ConcreteCategory.congr_hom (α.naturality f.unop) x).symm }
      invFun β :=
        { app i := ofHom ((β.app (op i)).hom PUnit.unit)
          naturality i j f := by
            ext x
            have := congrArg (fun g => ((ConcreteCategory.hom g) PUnit.unit : C(Y.obj i, W)) x)
              (β.naturality f.op)
            exact this.symm }
      left_inv α := by ext; rfl
      right_inv β := by ext; rfl }⟩

end TopCat
