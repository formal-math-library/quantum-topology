import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.CategoryTheory.Action.Basic

universe w v u

open CategoryTheory

noncomputable section

namespace FundamentalGroupoid

variable {X : Type u} [TopologicalSpace X] (e : Type w) [Field e] (x : X)

/-- The identification `Vect_e^X ≃ Ω(X, x)-mod(Vect_e)` of local systems of `e`-vector spaces on a
pointed space `(X, x)` with modules over its loop space, read in the hearts (1-truncated). A local
system `F : Π₁X ⥤ ModuleCat e` goes to its fibre `F(x)` at the base point, on which a loop class
`γ ∈ π₁(X, x) = π₀ Ω(X, x)` acts by the monodromy `F(γ)`. A morphism `η` of local systems goes to
its component `η_x`, which is `π₁(X, x)`-equivariant by naturality. It is restriction along the
vertex-group inclusion `Bπ₁(X, x) → Π₁X` (`SingleObj.functor` of the identity of `End x`), followed
by Mathlib's `Action V G ≌ (SingleObj G ⥤ V)`. It is an equivalence of categories exactly when `X`
is path-connected, which is the source's standing hypothesis.
See more: agkrrv-restricted-variation, §10.4.3, unnumbered (p. 120).
Catalogue: rt-con-identification-vect-e-x-modules-loop-space. -/
def monodromy :
    (FundamentalGroupoid X ⥤ ModuleCat.{v} e) ⥤
      Action (ModuleCat.{v} e) (FundamentalGroup X x) :=
  (Functor.whiskeringLeft _ _ _).obj (SingleObj.functor (MonoidHom.id (FundamentalGroup X x))) ⋙
    (Action.functorCategoryEquivalence (ModuleCat.{v} e) (FundamentalGroup X x)).inverse

/-- The underlying vector space of the `Ω(X, x)`-module attached to a local system `F` is the
fibre `F(x)` at the base point.
See more: agkrrv-restricted-variation, §10.4.3, unnumbered (p. 120).
Catalogue: rt-con-identification-vect-e-x-modules-loop-space. -/
@[simp]
lemma monodromy_obj_V (F : FundamentalGroupoid X ⥤ ModuleCat.{v} e) :
    ((monodromy e x).obj F).V = F.obj (mk x) :=
  rfl

/-- The `Ω(X, x)`-equivariant map attached to a morphism `η` of local systems is its component
`η_x` at the base point.
See more: agkrrv-restricted-variation, §10.4.3, unnumbered (p. 120).
Catalogue: rt-con-identification-vect-e-x-modules-loop-space. -/
@[simp]
lemma monodromy_map_hom {F G : FundamentalGroupoid X ⥤ ModuleCat.{v} e} (η : F ⟶ G) :
    ((monodromy e x).map η).hom = η.app (mk x) :=
  rfl

end FundamentalGroupoid
