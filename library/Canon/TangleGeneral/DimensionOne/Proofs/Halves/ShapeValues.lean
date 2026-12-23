import Canon.TangleGeneral.Local.Proofs.Families

/-!
# Values on shapes at parameters

A shape in a diagram which moves with parameters gives, at each parameter and each map out of the
diagram, a value on the shape.  For maps of families over the same parameters, this is their
value on the shape taken next to its parameter.

## Main definitions

* `TangleGeneral.DimensionOne.overParameter`: a shape next to its parameter.
* `TangleGeneral.DimensionOne.valueAt`: the value on a shape at a parameter.

## Main results

* `TangleGeneral.DimensionOne.valueAt_precomp`, `TangleGeneral.DimensionOne.valueAt_comp`:
  values on shapes are natural in the shapes and in the diagram.
* `TangleGeneral.DimensionOne.lift_fst_valueAt`: the values of a family on a shape.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (mapSpace)
open CartesianMonoidalCategory (lift fst snd)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {J : Type} [SmallCategory J] {Z G W R : J ⥤ SSet.{0}} {S : SSet.{0}}

/-- A shape moving with parameters, next to its parameter. -/
def overParameter (y : R ⋙ tensorRight S ⟶ G) : R ⋙ tensorRight S ⟶ G ⋙ tensorRight S where
  app j := lift (y.app j) (snd (R.obj j) S)
  naturality {i j} f := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [← y.naturality f]
    · simp

/-- The value of a map on a shape at a parameter. -/
def valueAt (y : R ⋙ tensorRight S ⟶ G) : S ⊗ mapSpace G Z ⟶ mapSpace R Z :=
  mapSpace.tensorEquiv R Z S _ (mapSpace.precomp y Z)

/-- Values on shapes are natural in the shapes. -/
theorem valueAt_precomp {R' : J ⥤ SSet.{0}} (l : R' ⟶ R) (y : R ⋙ tensorRight S ⟶ G) :
    valueAt (Z := Z) y ≫ mapSpace.precomp l Z =
      valueAt (Functor.whiskerRight l (tensorRight S) ≫ y) := by
  rw [valueAt, valueAt, ← mapSpace.tensorEquiv_precomp, Canon.mapSpace.precomp_comp]

/-- Values on shapes are natural in the diagram. -/
theorem valueAt_comp {G' : J ⥤ SSet.{0}} (y : R ⋙ tensorRight S ⟶ G) (u : G ⟶ G') :
    valueAt (Z := Z) (y ≫ u) = S ◁ mapSpace.precomp u Z ≫ valueAt y := by
  rw [valueAt, valueAt, ← Local.tensorEquiv_precompose, Canon.mapSpace.precomp_comp]

/-- A simplex of maps acted on by an operator, at the identity simplex. -/
theorem map_idSimplex {X : J ⥤ SSet.{0}} {l m : SimplexCategoryᵒᵖ} (w : (mapSpace X Z).obj l)
    (f : l ⟶ m) (j : J) (x : (X.obj j).obj m) :
    (((mapSpace X Z).map f w).app j).app m (x, mapSpace.idSimplex m) =
      (w.app j).app m (x, SSet.stdSimplex.objEquiv.symm f.unop) := by
  change (w.app j).app m (x, (SSet.stdSimplex.map f.unop).app m (mapSpace.idSimplex m)) = _
  refine congrArg (fun t ↦ (w.app j).app m (x, t)) (SSet.stdSimplex.objEquiv.injective ?_)
  rw [Equiv.apply_symm_apply]
  exact Category.id_comp f.unop

/-- The members of families, pointwise. -/
theorem member_app_apply {l : SimplexCategoryᵒᵖ} (s : S.obj l)
    (w : (mapSpace (G ⋙ tensorRight S) Z).obj l) (j : J) (m : SimplexCategoryᵒᵖ)
    (g : (G.obj j).obj m) (t : (SSet.stdSimplex.obj (unop l)).obj m) :
    (((Local.member G Z S).app l (s, w)).app j).app m (g, t) =
      (w.app j).app m ((g, S.map (SSet.stdSimplex.objEquiv t).op s), t) := by
  refine (map_idSimplex w (SSet.stdSimplex.objEquiv t).op j
    (g, S.map (SSet.stdSimplex.objEquiv t).op s)).trans ?_
  simp

/-- The members, on a shape, are those on the shape next to its parameter. -/
theorem lift_fst_member_valueAt (y : R ⋙ tensorRight S ⟶ G) :
    lift (fst S (mapSpace (G ⋙ tensorRight S) Z)) (Local.member G Z S) ≫ valueAt y =
      mapSpace.tensorEquiv R Z S _ (mapSpace.precomp (overParameter y) Z) := by
  rw [valueAt, Local.tensorEquiv_eq_member, Local.tensorEquiv_eq_member]
  ext l ⟨s, w⟩
  refine NatTrans.ext (funext fun j ↦ NatTrans.ext (funext fun m ↦ ?_))
  ext ⟨r, t⟩
  exact ((member_app_apply s _ j m r t).trans (member_app_apply s w j m _ t)).trans
    (member_app_apply s _ j m r t).symm

/-- **The values of a family on a shape** are those on the shape next to its parameter. -/
theorem lift_fst_valueAt (y : R ⋙ tensorRight S ⟶ G) (h : G ⋙ tensorRight S ⟶ W) :
    lift (fst S (mapSpace W Z)) (mapSpace.tensorEquiv G Z S _ (mapSpace.precomp h Z)) ≫ valueAt y =
      mapSpace.tensorEquiv R Z S _ (mapSpace.precomp (overParameter y ≫ h) Z) := by
  have e : lift (fst S (mapSpace W Z)) (mapSpace.tensorEquiv G Z S _ (mapSpace.precomp h Z)) =
      S ◁ mapSpace.precomp h Z ≫
        lift (fst S (mapSpace (G ⋙ tensorRight S) Z)) (Local.member G Z S) := by
    rw [CartesianMonoidalCategory.comp_lift, Local.tensorEquiv_eq_member]
    simp
  rw [e, Category.assoc, lift_fst_member_valueAt, Canon.mapSpace.precomp_comp,
    Local.tensorEquiv_precompose]

end TangleGeneral.DimensionOne
