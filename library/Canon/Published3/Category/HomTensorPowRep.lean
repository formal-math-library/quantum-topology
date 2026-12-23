import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RepresentationTheory.Basic
import Canon.BraidRep.Basic

/-!
# The braid group representation on the morphisms out of a tensor power

In a linear braided monoidal category the braid group `B_n` acts on `X^{⊗n}` by the braiding of
adjacent factors, hence linearly on the morphism space `Hom(X^{⊗n}, Y)`, for every object `Y`.

## Main definitions

* `Published3.homTensorPowRep k X Y n`: the representation of `B_n` on `Hom(X^{⊗n}, Y)`.
-/

namespace Published3

open CategoryTheory BraidRep

universe w v u

/-- The representation of the braid group `B_n` on the morphism space `Hom(X^{⊗n}, Y)` of a
`k`-linear braided monoidal category. A braid `b` acts on `X^{⊗n}` by the automorphism
`BraidRep.rep X n b`, made of braidings of adjacent factors; it sends a morphism
`f : X^{⊗n} ⟶ Y` to `f ∘ (rep X n b)⁻¹`.

See more: rowell-wang-math-tqc p.32
Convention: a braid acts by composition with the inverse of its automorphism of `X^{⊗n}`, so that a product of braids acts with the right factor first; the source leaves the action on `Hom(X^{⊗n}, Y)` unwritten. -/
def homTensorPowRep (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] (X Y : C) (n : ℕ) :
    Representation k (Braid.BraidGroup n) (tensorPow X n ⟶ Y) where
  toFun b := Linear.leftComp k Y (rep X n b).inv
  map_one' := by
    ext f
    simp only [map_one, Module.End.one_apply]
    exact Category.id_comp f
  map_mul' b c := by
    ext f
    simp only [map_mul, Module.End.mul_apply]
    exact Category.assoc _ _ f

end Published3
