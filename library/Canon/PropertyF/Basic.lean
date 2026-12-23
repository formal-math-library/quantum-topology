import Mathlib.CategoryTheory.Simple
import Canon.BraidRep.HomRep
import Canon.TensorCat.Basic

/-!
# Finite braid group images and property F

Two forms of the finiteness property of the braid group representations of a braided category:
on the tensor powers `X^{⊗n}` themselves, and, for braided fusion categories, on the morphism
spaces `Hom(a, X^{⊗m})` from the simple objects.
-/

namespace PropertyF

open CategoryTheory MonoidalCategory

universe w v u

/-- A braided monoidal category has finite braid group images if for every object `X` and every
`n` the image of the braid group `B_n` in the automorphisms of `X^{⊗n}`, under the action
`BraidRep.rep X n` given by the braiding, is finite; that is, this action factors through a
finite group. The braid groups `B_0` and `B_1` are trivial, so only the `n ≥ 2` matter.

See more: egno-tensor-categories p.287
See more: naidu-rowell-finiteness-property p.3
Convention: factoring through a finite group is stated as finiteness of the image, and the cases `n ≤ 1`, in which the braid group is trivial, are included; the category need not be fusion. -/
def HasFiniteBraidGroupImages (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : Prop :=
  ∀ (X : C) (n : ℕ), (Set.range (BraidRep.rep X n)).Finite

/-- A braided category `C`, linear over the field `k`, has property F if it is a fusion category
over `k` and for every object `X`, every `m` and every simple object `a` the representation
`BraidRep.homRep k a X m` of the braid group `B_m` on `Hom(a, X^{⊗m})` has finite image; that is,
it factors over a finite group.  In a fusion category this is the finiteness of the images in the
algebras `End(X^{⊗m})`, since `X^{⊗m}` is a finite direct sum of simple objects.

See more: rowell-stong-wang-classification-mtc p.45
See more: naidu-rowell-finiteness-property p.3
Convention: the labels are the simple objects `a`, and factoring over a finite group is stated as finiteness of the image; a braided fusion category need not be modular, and outside braided fusion categories the property is false. -/
def HasPropertyF (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] : Prop :=
  TensorCat.IsFusion k C ∧
    ∀ (X : C) (m : ℕ) (a : C), Simple a → (Set.range (BraidRep.homRep k a X m)).Finite

end PropertyF
