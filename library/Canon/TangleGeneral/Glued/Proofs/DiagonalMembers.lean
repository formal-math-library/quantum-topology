import Canon.TangleGeneral.Glued.Proofs.PrismedOver

/-!
# Members given on the diagonal

A family of diagrams over the simplices of `T` gets members of the products of a diagram with the
simplices from values on the diagonal: a value in the member over a simplex `x` of dimension `L`
for each simplex of dimension `L` of the diagram, natural in both.

## Main definitions

* `TangleGeneral.Glued.diagonalMembers`: the members.

## Main results

* `TangleGeneral.Glued.diagonalMembers_receive`: a receiver sends them to the map which it gives
  on the diagonal.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open TangleGeneral.Local (Diagram prism)

noncomputable section

namespace TangleGeneral.Glued

variable {N : ℕ} {T : SSet.{0}} {A R : Diagram N} (D : (Functor.Elements T)ᵒᵖ ⥤ Diagram N)
  (c : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ),
    (A.obj K).obj L → ∀ x : T.obj L, ((D.obj (element x)).obj K).obj L)
  (hL : ∀ K {L L' : SimplexCategoryᵒᵖ} (a : L ⟶ L') (z : (A.obj K).obj L) (x : T.obj L),
    ((D.obj (element x)).obj K).map a (c K L z x) =
      ((D.map (elementMap a rfl)).app K).app L' (c K L' ((A.obj K).map a z) (T.map a x)))
  (hK : ∀ {K K'} (g : K ⟶ K') L (z : (A.obj K).obj L) (x : T.obj L),
    ((D.obj (element x)).map g).app L (c K L z x) = c K' L ((A.map g).app L z) x)

/-- A value on the diagonal, in the member over a simplex. -/
def diagonalValue {M : SimplexCategoryᵒᵖ} (s : T.obj M) {K : (Fin N → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : (A.obj K).obj L) (θ : M ⟶ L) :
    ((D.obj (element s)).obj K).obj L :=
  ((D.map (elementMap θ rfl)).app K).app L (c K L z (T.map θ s))

/-- The values do not depend on the names of the images. -/
theorem diagonalValue_eq {M : SimplexCategoryᵒᵖ} {s : T.obj M} {K : (Fin N → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : (A.obj K).obj L) (θ : M ⟶ L) {x : T.obj L}
    (h : T.map θ s = x) :
    diagonalValue D c s z θ = ((D.map (elementMap θ h)).app K).app L (c K L z x) := by
  subst h
  rfl

/-- Operators on the members carry values to values. -/
theorem map_diagonalValue {M M' : SimplexCategoryᵒᵖ} (η : M ⟶ M') {s : T.obj M} {s' : T.obj M'}
    (h : T.map η s = s') {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (A.obj K).obj L) (θ : M' ⟶ L) :
    ((D.map (elementMap η h)).app K).app L (diagonalValue D c s' z θ) =
      diagonalValue D c s z (η ≫ θ) := by
  rw [diagonalValue_eq D c (s := s) z (η ≫ θ) (x := T.map θ s')
    (by rw [T.map_comp_apply, h])]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (D.map_comp (elementMap θ (show T.map θ s' = _ from rfl)) (elementMap η h)) K) L) _).symm

include hL in
/-- They commute with the maps of the simplices. -/
theorem diagonalValue_map {M : SimplexCategoryᵒᵖ} (s : T.obj M)
    {K : (Fin N → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ} (a : L ⟶ L')
    (z : (A.obj K).obj L) (θ : M ⟶ L) :
    ((D.obj (element s)).obj K).map a (diagonalValue D c s z θ) =
      diagonalValue D c s ((A.obj K).map a z) (θ ≫ a) := by
  rw [diagonalValue_eq D c (s := s) ((A.obj K).map a z) (θ ≫ a) (x := T.map a (T.map θ s))
    (T.map_comp_apply θ a s)]
  refine (NatTrans.naturality_apply ((D.map (elementMap θ rfl)).app K) a _).symm.trans ?_
  rw [hL K a z (T.map θ s)]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (D.map_comp (elementMap a (show T.map a (T.map θ s) = _ from rfl))
      (elementMap θ (show T.map θ s = _ from rfl))) K) L') _).symm

include hK in
/-- They commute with the maps of indices. -/
theorem diagonalValue_app {M : SimplexCategoryᵒᵖ} (s : T.obj M)
    {K K' : (Fin N → SimplexCategory)ᵒᵖ} (g : K ⟶ K') {L : SimplexCategoryᵒᵖ}
    (z : (A.obj K).obj L) (θ : M ⟶ L) :
    ((D.obj (element s)).map g).app L (diagonalValue D c s z θ) =
      diagonalValue D c s ((A.map g).app L z) θ := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((D.map (elementMap θ rfl)).naturality g) L) _).symm.trans ?_
  exact congrArg (((D.map (elementMap θ rfl)).app K').app L) (hK g L z (T.map θ s))

/-- **The members given by values on the diagonal.** -/
def diagonalMembers : elementDegree T ⋙ prism A ⟶ D where
  app e :=
    { app := fun _ ↦
        { app := fun _ ↦ ↾fun z ↦
            diagonalValue D c e.unop.2 z.1 (SSet.stdSimplex.objEquiv z.2).op
          naturality := fun _ _ a ↦ ConcreteCategory.hom_ext _ _ fun z ↦
            (diagonalValue_map D c hL e.unop.2 a z.1 (SSet.stdSimplex.objEquiv z.2).op).symm }
      naturality := fun _ _ g ↦ NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        (diagonalValue_app D c hK e.unop.2 g z.1 (SSet.stdSimplex.objEquiv z.2).op).symm) }
  naturality _ _ f := diagram_hom_ext fun _ _ z ↦
    (map_diagonalValue D c f.unop.val f.unop.property z.1
      (SSet.stdSimplex.objEquiv z.2).op).symm

/-- **A receiver sends the members to the map which it gives on the diagonal.** -/
theorem diagonalMembers_receive (f : D ⟶ (Functor.const _).obj R)
    (att : A ⋙ tensorRight T ⟶ R)
    (h : ∀ K L (z : (A.obj K).obj L) (x : T.obj L),
      ((f.app (element x)).app K).app L (c K L z x) = (att.app K).app L (z, x))
    (m : SimplexCategory) (s : T.obj (op m)) :
    (diagonalMembers D c hL hK).app (element s) ≫ f.app (element s) =
      simplexOfParams A s ≫ att := by
  refine diagram_hom_ext fun K L z ↦ ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (f.naturality (elementMap (SSet.stdSimplex.objEquiv z.2).op
      (show T.map (SSet.stdSimplex.objEquiv z.2).op s = _ from rfl))) K) L) _).trans ?_
  exact h K L z.1 (T.map (SSet.stdSimplex.objEquiv z.2).op s)

end TangleGeneral.Glued

end
