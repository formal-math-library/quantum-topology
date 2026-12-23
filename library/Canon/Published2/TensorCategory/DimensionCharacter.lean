import Canon.Lemmas.Links2.TensorCategory.Dimension

/-!
# The dimension character of a quasi-fibre functor

A quasi-fibre functor on a monoidal category is a quasi-tensor functor to the finite-dimensional
vector spaces.  An example is the forgetful functor on the representations of a quasi-bialgebra.

## Main definitions

* `Published2.TensorCategory.dimensionCharacter F`: the character of the Grothendieck ring that
  sends the class of an object `X` to the dimension of the vector space `F(X)`.
-/

noncomputable section

namespace Published2.TensorCategory

open CategoryTheory TensorCat.GrothendieckRing

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The **dimension character** of the Grothendieck ring of a monoidal category `C` that a
quasi-fibre functor `F` gives: the ring homomorphism to the integers that sends the class of an
object `X` to the dimension of the vector space `F(X)`.

See more: egno-tensor-categories p.129 -/
def dimensionCharacter (F : QuasiTensorFunctor k C (FGModuleCat.{w} k)) :
    TensorCat.GrothendieckRing C →+* ℤ :=
  liftRingHom (skeletonDimension F) fun S hS => by
    rw [skeletonDimension_toSkeleton, skeletonDimension_toSkeleton, skeletonDimension_toSkeleton,
      ← Nat.cast_add]
    exact congrArg Nat.cast
      (finrank_of_fgModuleCat_shortExact k (hS.map_of_exact F.toFunctor))

end Published2.TensorCategory
