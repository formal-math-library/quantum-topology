import Mathlib.CategoryTheory.Simple
import Canon.BraidRep.Basic
import Canon.TensorCat.Basic

/-!
# Property F on the morphism spaces out of the tensor powers

A braid acts on a morphism `f : X^{⊗m} ⟶ a` by composition with its action on `X^{⊗m}`.  Property
F into the simple objects asks that, for all `X`, `m` and all simple `a`, only finitely many maps
of `Hom(X^{⊗m}, a)` occur in this way.  It is asked of braided fusion categories, for which it
agrees with property F and with finite braid group images.
-/

namespace PropertyF

open CategoryTheory MonoidalCategory

universe w v u

/-- A braided category `C`, linear over the field `k`, has property F into the simple objects if
it is a fusion category over `k` and for every object `X`, every `m` and every simple object `a`
the braid group `B_m` acts on the morphism space `Hom(X^{⊗m}, a)`, a braid `c` sending `f` to
`BraidRep.rep X m c` followed by `f`, through finitely many maps; that is, the braid group
representation on this space factors over a finite group.

See more: rowell-stong-wang-classification-mtc p.45
See more: naidu-rowell-finiteness-property p.3
Convention: outside braided fusion categories it is false; the category need not be modular. The disk space with label `a` is read as `Hom(X^{⊗m}, a)`, dual to `Hom(a, X^{⊗m})`; a braid acts before the morphism, with the same image as inverse braids; the labels are the simple objects. -/
def HasPropertyFInto (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] : Prop :=
  TensorCat.IsFusion k C ∧ ∀ (X : C) (m : ℕ) (a : C), Simple a →
    (Set.range fun (c : Braid.BraidGroup m) (f : BraidRep.tensorPow X m ⟶ a) =>
      (BraidRep.rep X m c).hom ≫ f).Finite

end PropertyF
