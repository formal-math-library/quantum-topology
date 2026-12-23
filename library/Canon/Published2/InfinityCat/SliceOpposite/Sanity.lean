import Canon.InfinityFoundations.MappingSpace
import Canon.Published2.InfinityCat.SliceOpposite

/-!
# Tests for the opposite of a slice

* A morphism `p l ⟶ c` of a cocone under `p` is sent to the opposite morphism `c ⟶ p l`.
* The object `x ⟶ y` of the slice under `x` is sent to the object `y ⟶ x` of the slice over `x`, and
  the isomorphism is compatible with the projections to `C` and `Cᵒᵖ`.
-/

namespace Published2.InfinityCat.SliceOppositeSanity

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite AugmentedSimplexCategory SSet
open InfinityFoundations Published2.OrdinalSum

variable {L L' C : SSet.{u}}

/-- The morphisms `p l ⟶ c` of a cocone `s` under `p` are sent to the opposite morphisms. -/
theorem sliceUnderOpIso_app {p : L ⟶ C} {q : L' ⟶ C.op} (e : L' ≅ L.op)
    (h : e.hom ≫ opFunctor.map p = q) (s : (sliceUnder p) _⦋0⦌) (l : L' _⦋0⦌) :
    ((sliceUnderOpIso e h).hom.app (op ⦋0⦌) (opObjEquiv.symm s)).1.app (op (WithInitial.of ⦋0⦌)) l =
      (opObjEquiv (X := C) (n := op ⦋1⦌)).symm
        (s.1.app (op (WithInitial.of ⦋0⦌)) (opObjEquiv (e.hom.app (op ⦋0⦌) l))) :=
  congrArg (opObjEquiv (X := C) (n := op ⦋1⦌)).symm
    (ConcreteCategory.congr_hom (C.map_id (op ⦋1⦌)) _)

variable (x : C _⦋0⦌)

/-- The cone of a simplex of the slice under `x`, read backwards, is the cone of its image. -/
theorem coneOver_sliceUnderVertexOpIso {n : SimplexCategoryᵒᵖ} (s : (sliceUnderVertex x).obj n) :
    coneOver ((sliceUnderVertexOpIso x).hom.app n (opObjEquiv.symm s)) =
      reverse C (WithInitial.of ⦋0⦌) (WithInitial.of n.unop) (coneUnder s) := by
  refine congrArg (fun σ ↦ reverse C (WithInitial.of ⦋0⦌) (WithInitial.of n.unop)
    (s.1.app (op (WithInitial.of ⦋0⦌)) σ)) ?_
  exact stdSimplex.objEquiv.injective (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)

/-- The object `x ⟶ y` of the slice under `x` goes to the object `y ⟶ x` of the slice over `x`. -/
theorem coneOver_sliceUnderVertexOpIso_vertex (s : (sliceUnderVertex x) _⦋0⦌) :
    coneOver ((sliceUnderVertexOpIso x).hom.app (op ⦋0⦌) (opObjEquiv.symm s)) =
      opObjEquiv.symm (coneUnder s) :=
  (coneOver_sliceUnderVertexOpIso x s).trans
    (congrArg opObjEquiv.symm (ConcreteCategory.congr_hom (C.map_id (op ⦋1⦌)) (coneUnder s)))

/-- The isomorphism lies over `Cᵒᵖ`. -/
theorem sliceUnderVertexOpIso_hom_forget :
    (sliceUnderVertexOpIso x).hom ≫ Export.sliceOverVertexForget (opObjEquiv.symm x) =
      opFunctor.map (sliceUnderVertexForget x) := by
  ext n s
  refine (coneOver_base _).trans (Eq.trans ?_ (congrArg opObjEquiv.symm (coneUnder_base _).symm))
  exact (congrArg (C.op.map (inl' n.unop ⦋0⦌).op) (coneOver_sliceUnderVertexOpIso x _)).trans
    (map_inl_reverse C (a := WithInitial.of ⦋0⦌) (b := WithInitial.of n.unop) _)

end Published2.InfinityCat.SliceOppositeSanity
