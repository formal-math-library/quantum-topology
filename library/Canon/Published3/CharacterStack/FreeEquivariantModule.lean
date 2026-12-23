import Canon.Lemmas.Links3.CharacterStack.FreeEquivariantModule
import Canon.Published3.CharacterStack.EquivariantModule
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Free equivariant modules

Let an affine group scheme `G = Spec H` over a field act on an affine scheme `Spec A`. Every
representation `V` of `G` gives an equivariant module `A ⊗ V`: the sections of the trivial bundle
with fibre `V`, on which `G` acts through both factors.

## Main definitions

* `Published3.EquivariantModule.freeObj`: the equivariant module `A ⊗ V`.
* `Published3.EquivariantModule.free`: the functor `V ↦ A ⊗ V`.
* `Published3.EquivariantModule.freeGenerators`: the modules `A ⊗ V` for finite-dimensional `V`.
-/

noncomputable section

open CategoryTheory TensorProduct

universe u

namespace Published3.EquivariantModule

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A}

/-- The **free equivariant module** `A ⊗ V` on a representation `V` of the affine group scheme
`G = Spec H`, for an action of `G` on `Spec A`. The functions act on the first factor and the group
acts on both: `a (b ⊗ v) = a b ⊗ v` and `g (b ⊗ v) = g b ⊗ g v`. These are the sections of the
trivial bundle on `Spec A` with the fibre `V`.

Original citation: Thomason, Equivariant algebraic K-theory.
See more: standard notion (free equivariant modules; Stacks Project, Tag 03LE (after Thomason, 1987))
Convention: the action of `G` is a coaction `A → A ⊗ H` that is a map of algebras; `V` may have any dimension. -/
def freeObj (hP : P.IsAlgebraCoaction) (V : Comod.{u, u, u} k H) : EquivariantModule P where
  comod := P.asComod.tensorObj V
  module := inferInstanceAs (Module A (A ⊗[k] V.carrier))
  tower := inferInstanceAs (IsScalarTower k A (A ⊗[k] V.carrier))
  coact_smul a x := by
    refine TensorProduct.induction_on (motive := fun x : A ⊗[k] V.carrier =>
      Comod.tensorCoact P.asComod V (a • x) = RightComodule.tensorAct H (A ⊗[k] V.carrier)
        (P.coact a) (Comod.tensorCoact P.asComod V x)) x ?_ (fun b v => ?_) fun x y hx hy => ?_
    · rw [smul_zero, map_zero, map_zero]
    · exact (congrArg (fun z => Comod.mulTensor k A V.carrier H (z ⊗ₜ V.coact v))
        (hP.coact_mul a b)).trans (RightComodule.mulTensor_mul _ _ _)
    · rw [smul_add, map_add, hx, hy, map_add, map_add]

/-- The **free equivariant modules as a functor** from the representations of the affine group
scheme `G = Spec H` to the equivariant modules over `A`: it sends `V` to `A ⊗ V` and a map `f` of
representations to the map `a ⊗ v ↦ a ⊗ f v`.

Original citation: Thomason, Equivariant algebraic K-theory.
See more: standard notion (free equivariant modules; Stacks Project, Tag 03LE (after Thomason, 1987))
Convention: the action of `G` is a coaction `A → A ⊗ H` that is a map of algebras. -/
def free (hP : P.IsAlgebraCoaction) : Comod.{u, u, u} k H ⥤ EquivariantModule P where
  obj := freeObj hP
  map f := ⟨(Comod.Hom.toLinearMap f).baseChange A, Comod.tensorCoact_map (𝟙 P.asComod) f⟩
  map_id _ := RightComodule.EquivariantModule.Hom.ext (LinearMap.baseChange_id ..)
  map_comp _ _ := RightComodule.EquivariantModule.Hom.ext (LinearMap.baseChange_comp ..)

/-- The **free equivariant modules of finite rank**: the objects `A ⊗ V` for the finite-dimensional
representations `V` of the affine group scheme `G = Spec H`. They generate the category of
equivariant modules, which is that of the quasi-coherent sheaves on the quotient stack
`[Spec A / G]`.

See more: bezrukavnikov-two-realizations-affine-hecke p.10
Convention: the action of `G` is a coaction `A → A ⊗ H` that is a map of algebras; a set of objects is a property of objects, here not closed under isomorphism. -/
def freeGenerators (hP : P.IsAlgebraCoaction) : ObjectProperty (EquivariantModule P) :=
  .ofObj fun V : FDComod.{u, u} k H => freeObj hP V.toComod

end Published3.EquivariantModule
