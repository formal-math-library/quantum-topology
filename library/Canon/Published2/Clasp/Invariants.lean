/-
Invariants of rows of clasped strands.
-/
import Canon.Skein.Spider.WordProduct
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Invariants of rows of clasped strands

A strand of an object `V` of a linear monoidal category may carry a clasp, an idempotent `p` of `V`,
such as a Jones–Wenzl idempotent on parallel strands.  It then stands for the direct summand of `V`
onto which `p` projects.  The invariants of a row of clasped strands are those morphisms from the
tensor product of the objects to the unit that factor through the clasps.

## Main definitions

* `Published2.Clasp.row p s`: the clasps of a row of strands, side by side.
* `Published2.Clasp.invariants k p s`: the invariants of the row of clasped strands.
-/

universe u v w

open CategoryTheory MonoidalCategory

namespace Published2.Clasp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w} {V : α → C}

/-- The clasps of a row of strands, side by side: for colours `c` with an object `V c` and a clasp
`p c`, and a word `s` in the colours, the tensor product `p c₁ ⊗ ⋯ ⊗ p cₙ`, an endomorphism of
`V c₁ ⊗ ⋯ ⊗ V cₙ`.

See more: kuperberg-spiders p.8
Convention: `p c` may be any endomorphism, where the source has idempotents; products are bracketed to the right and end in the unit object. -/
def row (p : ∀ c, V c ⟶ V c) : ∀ s : List α, Skein.tensorWord V s ⟶ Skein.tensorWord V s
  | [] => 𝟙 (𝟙_ C)
  | c :: s => p c ⊗ₘ row p s

variable (k : Type*) [CommRing k] [Preadditive C] [Linear k C]

/-- The invariants of a row of clasped strands: for colours `c` with an object `V c` and a clasp
`p c`, and a word `s` in the colours, the morphisms from `V c₁ ⊗ ⋯ ⊗ V cₙ` to the unit object that
factor through the clasps `p c₁ ⊗ ⋯ ⊗ p cₙ`.  When `p c` is the projection onto a direct summand
`A c` of `V c`, they are the morphisms from `A c₁ ⊗ ⋯ ⊗ A cₙ` to the unit.

See more: kuperberg-spiders p.8 ; kuperberg-spiders p.7
Convention: invariant forms, morphisms to the unit, where the source has invariant vectors, morphisms from the unit, in the dual objects; `p c` may be any endomorphism of an object of any linear monoidal category, where the source has idempotents of representations. -/
def invariants (p : ∀ c, V c ⟶ V c) (s : List α) :
    Submodule k (Skein.tensorWord V s ⟶ 𝟙_ C) :=
  LinearMap.range (Linear.leftComp k (𝟙_ C) (row p s))

end Published2.Clasp
