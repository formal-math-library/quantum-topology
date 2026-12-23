import Canon.AlgebraicGeometry.DModule.DeRham
import Mathlib.Algebra.Category.FGModuleCat.Basic

noncomputable section

open CategoryTheory Opposite

universe u

namespace RT.Witnesses.AlgebraicGeometry.DModule.DeRham

variable (K : Type u) [Field K]

/-- The linear duality `V ↦ V^* = Hom_K(V, K)` on finite-dimensional `K`-vector spaces, a
contravariant functor, with `f ↦ f^*` the transpose. -/
def linearDual : (FGModuleCat K)ᵒᵖ ⥤ FGModuleCat K where
  obj V := FGModuleCat.FGModuleCatDual K V.unop
  map f := ObjectProperty.homMk (ModuleCat.ofHom f.unop.hom.hom.dualMap)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The de Rham / duality datum of `X = pt` over `K`: holonomic `D_pt`-modules and constructible
sheaves on `pt` are both finite-dimensional `K`-vector spaces, `DR = id`, both dualities are the
linear dual, and the comparison `DR ∘ D ⟶ D ∘ DR` is the identity.
See more: Bernstein, *Algebraic theory of D-modules*, §5, unnumbered (the case `X = pt`). -/
def pointOf : _root_.DModule.DeRhamDualityDatum (FGModuleCat K) (FGModuleCat K) where
  deRham := 𝟭 _
  dual := linearDual K
  dual' := linearDual K
  comparison := 𝟙 _

/-- On a point, DR commutes with duality: the comparison is an isomorphism at every `V`. -/
theorem isIso_comparison_app (V : FGModuleCat K) :
    IsIso ((pointOf K).comparison.app (op V)) :=
  inferInstanceAs (IsIso (𝟙 _))

/-- The datum is not a trivial one: the duality sends `K` to `K^*`, which is non-zero. -/
theorem nontrivial_dual_obj_unit :
    Nontrivial ((pointOf K).dual.obj (op (FGModuleCat.of K K))) :=
  show Nontrivial (Module.Dual K K) from inferInstance

/-- The de Rham / duality datum of `X = pt` over `ℚ`, every parameter concrete: holonomic
`D_pt`-modules and constructible sheaves are finite-dimensional `ℚ`-vector spaces, `DR = id`,
`D = D' = (-)^*`, and the comparison is the identity of `V^*`.
See more: Bernstein, *Algebraic theory of D-modules*, §5, unnumbered (the case `X = pt`),
pdf p. 32. -/
def point : _root_.DModule.DeRhamDualityDatum (FGModuleCat ℚ) (FGModuleCat ℚ) := pointOf ℚ

/-- Over `ℚ` the comparison of `point` is an isomorphism at every `V`, so `Err(V) = 0`. -/
theorem isIso_point_comparison_app (V : FGModuleCat ℚ) :
    IsIso (point.comparison.app (op V)) :=
  isIso_comparison_app ℚ V

/-- `point` is not a trivial datum: its duality sends `ℚ` to `ℚ^* ≠ 0`. -/
theorem nontrivial_point_dual_obj_unit :
    Nontrivial (point.dual.obj (op (FGModuleCat.of ℚ ℚ))) :=
  nontrivial_dual_obj_unit ℚ

end RT.Witnesses.AlgebraicGeometry.DModule.DeRham

