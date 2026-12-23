/-
The pairing of the vectors of words on standard spheres with caps.
-/
import Canon.Lemmas.TensorCat.Dual.BilinearLifting
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.WordSphere
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.BallPairing

/-!
# Caps on placed spheres

A cobordism to the empty surface gives a functional on the space of a surface.  The cap with a
coupon `φ` gives on the vector of `u` into a word `D⁻¹` times the trace of `φ ≫ u`, so these caps
tell the vectors apart.

## Main definitions

* `BordismPresentation.ModularFunctor.GraphTheory.closeFun`: the functional of a cobordism to the
  empty surface.
* `BordismPresentation.ModularFunctor.wordCap`: the cap with a coupon on a placed sphere.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.closeFun_wordCap_wordVec`.
* `BordismPresentation.ModularFunctor.HasInvariantValue.eq_of_forall_closeFun_wordVec`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB TensorCat Set

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

namespace GraphTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (Th : GraphTheory C) {X : Cob (cobordismLaws C)}

/-- The functional of a cobordism to the empty surface. -/
def closeFun (g : X ⟶ 𝟙_ (Cob (cobordismLaws C))) : Th.functor.obj X →ₗ[ℂ] ℂ :=
  (Th.functor.map g ≫ Th.monoidal.εIso.inv).hom.hom

/-- On the vector of a filling it is the value of the closed cobordism. -/
theorem closeFun_vector (f : 𝟙_ (Cob (cobordismLaws C)) ⟶ X)
    (g : X ⟶ 𝟙_ (Cob (cobordismLaws C))) :
    Th.closeFun g (Th.vector f) = Th.value (f ≫ g) := by
  show Th.monoidal.εIso.inv (Th.functor.map g (Th.vector f)) = _
  rw [map_vector, vector_closed, map_smul]
  have h : Th.monoidal.εIso.inv ((Th.monoidal.εIso.hom : _ ⟶ _) (1 : ℂ)) = (1 : ℂ) :=
    congrArg (fun φ : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ (FGModuleCat.{0} ℂ) => φ (1 : ℂ))
      Th.monoidal.εIso.hom_inv_id
  rw [h]
  exact mul_one (M := ℂ) _

end GraphTheory

variable {S : ParametrizedSurface} {n : ℕ}

/-- The drawing of a coupon from a row to nothing. -/
def capDrawing {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {Y : FreeMonoidalCategory (C × Bool)} (φ : RibbonDiagramB.obj Y ⟶ 𝟙_ C) :
    Diagram (RibbonDiagramB.boundary Y) (Boundary.empty : Boundary C) :=
  (RibbonDiagramB.isDrawn (RibbonDiagramB.coupon Y FreeMonoidalCategory.unit φ)).choose

theorem figure_capDrawing {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {Y : FreeMonoidalCategory (C × Bool)}
    (φ : RibbonDiagramB.obj Y ⟶ 𝟙_ C) :
    (capDrawing φ).figure = (RibbonDiagramB.coupon Y FreeMonoidalCategory.unit φ).figure :=
  (RibbonDiagramB.isDrawn (RibbonDiagramB.coupon Y FreeMonoidalCategory.unit φ)).choose_spec

/-- The cap with the coupon `φ` on the sphere placed at a word. -/
def wordCap {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (M : CGP.UnitBall.Model) (P : StandardSphere S n) (l : S.index → C)
    (φ : tensorWord (List.ofFn fun k => l (P.order k)) ⟶ 𝟙_ C) :
    (⟨(wordModel P).decorate l⟩ : Cob (cobordismLaws C)) ⟶ 𝟙_ _ :=
  Cob.ofIso (S := ⟨(wordModel P).decorate l⟩)
      (T := ⟨faceSphere (RibbonDiagramB.boundary (wordRow (List.ofFn fun k => l (P.order k))))⟩)
      ((wordPlacement n).placeIso P _ l (boundary_wordRow_ofFn P l)).symm ≫
    Cob.homMk (T := 𝟙_ _) (drawnCap M (capDrawing (eqToHom (obj_wordRow _) ≫ φ)))
      (isAdmissible_drawnCap M _)

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ} {D : ℂ}
    {Th : GraphTheory C}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The value of the caps.**  On the vector of `u` the cap with `φ` gives `D⁻¹` times the trace
of `φ` followed by `u`. -/
theorem HasInvariantValue.closeFun_wordCap_wordVec (h : IsModular ℂ θ)
    (hT : HasInvariantValue I D Th) (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (P : StandardSphere S n) (l : S.index → C) (hn : n ≠ 0)
    (u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (P.order k)))
    (φ : tensorWord (List.ofFn fun k => l (P.order k)) ⟶ 𝟙_ C) :
    Th.closeFun (wordCap M P l φ) (wordVec P l M hθ (allProjective h) hn u) =
      D⁻¹ * I.modTrace ⟨_, allProjective h _⟩ (φ ≫ u) := by
  set Y := wordRow (List.ofFn fun k => l (P.order k))
  set e := (wordPlacement n).placeIso P _ l (boundary_wordRow_ofFn P l)
  set W := Cob.homMk (S := (⟨faceSphere (RibbonDiagramB.boundary Y)⟩ : Cob (cobordismLaws C)))
    (T := 𝟙_ _) (drawnCap M (capDrawing (eqToHom (obj_wordRow _) ≫ φ))) (isAdmissible_drawnCap M _)
  refine ((congrArg _ (Th.map_vector _ _)).trans (Th.closeFun_vector _ _)).trans ?_
  have he : e.trans e.symm = SurfaceIso.refl _ :=
    SurfaceIso.ext_apply fun x => e.toDiffeomorph.symm_apply_apply x
  have hw : ∀ (A : 𝟙_ (Cob (cobordismLaws C)) ⟶ ⟨faceSphere (RibbonDiagramB.boundary Y)⟩),
      (A ≫ Cob.ofIso e) ≫ wordCap M P l φ = A ≫ W := fun A => by
    refine (Category.assoc _ _ _).trans (congrArg (A ≫ ·) ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ W) ((Cob.ofIso_comp_ofIso e e.symm).trans
      ((congrArg _ he).trans (Cob.ofIso_refl _)))).trans (Category.id_comp _)
  refine (congrArg Th.value (hw _)).trans ?_
  refine (hT.value_drawnBall_comp_drawnCap M h (ends_wordRow_ne_nil (ofFn_order_ne_nil P l hn)) _ _
    _ _ (figure_couponDrawing _ _) (figure_capDrawing _) _).trans (congrArg (D⁻¹ * ·) ?_)
  have key : ∀ (Z : C) (hZ : Z = tensorWord (List.ofFn fun k => l (P.order k))),
      I.modTrace ⟨Z, allProjective h Z⟩ ((eqToHom hZ ≫ φ) ≫ u ≫ eqToHom hZ.symm) =
        I.modTrace ⟨_, allProjective h _⟩ (φ ≫ u) := by
    rintro Z rfl
    simp
  refine Eq.trans ?_ (key _ (obj_wordRow _))
  congr 1
  simp only [ballExpr, RibbonDiagramB.eval, Linear.rightComp_apply, Category.id_comp,
    Category.comp_id,
    Category.assoc]
  exact (congrArg (fun x => (eqToHom (obj_wordRow _) ≫ φ) ≫ x) (Category.comp_id _)).trans
    (Category.assoc _ _ _)

/-- **The caps tell vectors apart.** -/
theorem HasInvariantValue.eq_of_forall_closeFun_wordVec (h : IsModular ℂ θ) (hD : D ≠ 0)
    (hT : HasInvariantValue I D Th) (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (P : StandardSphere S n) (l : S.index → C) (hn : n ≠ 0)
    {u v : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (P.order k))}
    (huv : ∀ φ, Th.closeFun (wordCap M P l φ) (wordVec P l M hθ (allProjective h) hn u) =
      D⁻¹ * I.modTrace ⟨_, allProjective h _⟩ (φ ≫ v)) : u = v := by
  by_contra hne
  obtain ⟨φ, hφ⟩ := I.exists_trace_ne_zero h (sub_ne_zero.2 hne)
  refine hφ ?_
  have := (hT.closeFun_wordCap_wordVec h M hθ P l hn u φ).symm.trans (huv φ)
  rw [Preadditive.comp_sub, map_sub, mul_left_cancel₀ (inv_ne_zero hD) this, sub_self]

end BordismPresentation.ModularFunctor

end
