import Canon.TensorCat.JordanHolderSeries
import Canon.TensorCat.Simples

/-!
# Sequences of composition factors

A Jordan–Hölder series `0 = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ = X` of an object `X` of an abelian category has the
simple quotients `X₁ / X₀, …, Xₙ / Xₙ₋₁`. By the Jordan–Hölder theorem the isomorphism classes that
occur, and how often, depend on `X` alone; their order depends on the series.

## Main definitions

* `Published3.HasCompositionFactors X l`: some Jordan–Hölder series of `X` has the list `l` of
  classes of simple quotients, written from the top to the bottom.
-/

namespace Published3

open CategoryTheory CategoryTheory.Limits TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The list `l` of isomorphism classes of simple objects is the sequence of composition factors of
the object `X` along a Jordan–Hölder series `0 = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ = X`, from the top to the bottom:
`l = ([Xₙ / Xₙ₋₁], …, [X₂ / X₁], [X₁ / X₀])`.

Convention: the first entry of the list is the class of the quotient `X / Xₙ₋₁` of `X`, the last one that of the subobject `X₁`; the source numbers the quotients from the bottom.

See more: egno-tensor-categories p.22 -/
def HasCompositionFactors (X : C) (l : List (SimpleClass C)) : Prop :=
  ∃ s : JordanHolderSeries X, l = List.ofFn fun i : Fin s.length =>
    SimpleClass.mk (h := s.simple_cokernel i.rev)
      (cokernel (Subobject.ofLE _ _ (s.le_succ i.rev)))

end Published3
