import Canon.TensorCat.DualCoend
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The multiplication of the coend of `X ⊗ X∨`

Let `C` be a braided monoidal category with duals and `F = ∫^{X ∈ C} X ⊗ X∨` its coend, an
object of a monoidal category `Ĉ` that receives `C` by a monoidal functor, with the morphisms
`i_L : L ⊗ L∨ ⟶ F`. The multiplication `m_F : F ⊗ F ⟶ F` is the morphism whose composite with
`i_L ⊗ i_M` is `i_{L ⊗ M}` after the braid that carries `L∨` across `M ⊗ M∨`, or equally
`i_{M ⊗ L}` after the braid that carries `L ⊗ L∨` across `M`.

## Main definitions

* `TensorCat.IsDualCoendMul ι hF m`: the morphism `m : F ⊗ F ⟶ F` is the multiplication of
  the coend `F`.
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The morphism `L ⊗ c_{L∨, M ⊗ M∨}` from `L ⊗ L∨ ⊗ M ⊗ M∨` to
`L ⊗ M ⊗ M∨ ⊗ L∨ = (L ⊗ M) ⊗ (L ⊗ M)∨`: the braiding carries `L∨` across `M ⊗ M∨`, and
`M∨ ⊗ L∨` is read as `(L ⊗ M)∨`. -/
def dualCoendBraidLM (L M : C) :
    (L ⊗ (ᘁL : C)) ⊗ (M ⊗ (ᘁM : C)) ⟶ (L ⊗ M) ⊗ (ᘁ(L ⊗ M) : C) :=
  (α_ L (ᘁL) (M ⊗ (ᘁM))).hom ≫ L ◁ (β_ (ᘁL) (M ⊗ (ᘁM))).hom ≫
    L ◁ (α_ M (ᘁM) (ᘁL)).hom ≫ (α_ L M ((ᘁM) ⊗ (ᘁL))).inv ≫
    (L ⊗ M) ◁ (leftDualTensorIso L M).inv

/-- The morphism `c_{L ⊗ L∨, M} ⊗ M∨` from `L ⊗ L∨ ⊗ M ⊗ M∨` to
`M ⊗ L ⊗ L∨ ⊗ M∨ = (M ⊗ L) ⊗ (M ⊗ L)∨`: the braiding carries `L ⊗ L∨` across `M`, and
`L∨ ⊗ M∨` is read as `(M ⊗ L)∨`. -/
def dualCoendBraidML (L M : C) :
    (L ⊗ (ᘁL : C)) ⊗ (M ⊗ (ᘁM : C)) ⟶ (M ⊗ L) ⊗ (ᘁ(M ⊗ L) : C) :=
  (α_ (L ⊗ (ᘁL)) M (ᘁM)).inv ≫ (β_ (L ⊗ (ᘁL)) M).hom ▷ (ᘁM) ≫
    (α_ M L (ᘁL)).inv ▷ (ᘁM) ≫ (α_ (M ⊗ L) (ᘁL) (ᘁM)).hom ≫
    (M ⊗ L) ◁ (leftDualTensorIso M L).inv

/-- The morphism `m : F ⊗ F ⟶ F` is the multiplication `m_F` of the coend
`F = ∫^{X ∈ C} X ⊗ X∨` of a braided monoidal category `C` with duals. Here `F`, with the
morphisms `i_L : L ⊗ L∨ ⟶ F`, is the coend in a monoidal category `Ĉ` that receives `C` by a
monoidal functor `ι`. For all objects `L` and `M` of `C`, both

* (1.2.2) `m ∘ (i_L ⊗ i_M) = i_{L ⊗ M} ∘ (L ⊗ c_{L∨, M ⊗ M∨})` and
* (1.2.3) `m ∘ (i_L ⊗ i_M) = i_{M ⊗ L} ∘ (c_{L ⊗ L∨, M} ⊗ M∨)`

hold, as morphisms `L ⊗ L∨ ⊗ M ⊗ M∨ ⟶ F`, with `c` the braiding of `C` and `(X ⊗ Y)∨`
identified with `Y∨ ⊗ X∨`. Either family of equations alone implies the other. When the tensor
product of `Ĉ` carries the coend to a coend, as when tensoring with an object on either side is
a left adjoint, the morphisms `i_L ⊗ i_M` are jointly epimorphic and either family alone
determines `m` uniquely.

Convention: the dual `X∨` with `ev_X : X ⊗ X∨ ⟶ 𝟙` is Mathlib's left dual `ᘁX`, and `(X ⊗ Y)∨ ≅ Y∨ ⊗ X∨` is `leftDualTensorIso`; the objects `L ⊗ L∨ ⊗ M ⊗ M∨` are carried to `Ĉ` by `ι` and its tensorator `μ`; `Ĉ` is any monoidal category with a monoidal functor from `C`, in the source a cocompletion of `C` to which the tensor product and the braiding extend; `C` is any braided monoidal category with left duals, in the source a ribbon category; the existence of `m` is not asserted.

See more: lyubashenko-invariants-mcg p.6
See more: lyubashenko-invariants-mcg p.6 -/
def IsDualCoendMul (ι : C ⥤ D) [ι.Monoidal] {F : D}
    {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} (_hF : IsDualCoend ι F i)
    (m : F ⊗ F ⟶ F) : Prop :=
  ∀ L M : C,
    (i L ⊗ₘ i M) ≫ m = μ ι _ _ ≫ ι.map (dualCoendBraidLM L M) ≫ i (L ⊗ M) ∧
    (i L ⊗ₘ i M) ≫ m = μ ι _ _ ≫ ι.map (dualCoendBraidML L M) ≫ i (M ⊗ L)

end TensorCat
