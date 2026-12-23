import Mathlib.Algebra.Free
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.WithOne.Basic

universe u

abbrev NonAssocWord (α : Type u) : Type u := WithOne (FreeMagma α)

namespace NonAssocWord

variable {α : Type u}

def of (a : α) : NonAssocWord α := ((FreeMagma.of a : FreeMagma α) : WithOne (FreeMagma α))

def toFreeMonoid : NonAssocWord α →* FreeMonoid α :=
  WithOne.lift (FreeMagma.lift FreeMonoid.of)

def length (w : NonAssocWord α) : ℕ :=
  WithOne.recOneCoe 0 FreeMagma.length w

def standard (s : FreeMonoid α) : NonAssocWord α :=
  (FreeMonoid.toList s).foldl (fun w a => w * of a) 1

def substAt (u : NonAssocWord α) : FreeMagma α → ℕ → NonAssocWord α
  | .of a, i => if i = 0 then u else of a
  | .mul x y, i =>
    if i < x.length then substAt u x i * (y : NonAssocWord α)
    else (x : NonAssocWord α) * substAt u y (i - x.length)

def Subword (w₁ w : NonAssocWord α) : Prop :=
  ∃ (t : FreeMagma α) (i : ℕ), i < t.length ∧ substAt w₁ t i = w

@[inherit_doc] scoped infix:50 " ≺ " => Subword

end NonAssocWord
