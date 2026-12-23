/-
Anyon models as braided fusion categories in coordinates.
-/
import Canon.TensorCat.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Realisations of anyon models

An anyon model without multiplicities is given by its labels, fusion rules, F-symbols and R-symbols.
It is realised by a braided fusion category when they are the associator and the braiding of the
category in bases of the splitting spaces.

## Main definition

* `Published2.AnyonModel.Realization N F R C`: a realisation in the category `C`.
-/

universe w v u

namespace Published2.AnyonModel

open CategoryTheory MonoidalCategory TensorCat

/-- A realisation of an anyon model by a complex linear braided fusion category `C`. The model has
the finite set `M` of labels, the fusion rules `N a b c` (`c` occurs in `a × b`, once), the
F-symbols `F a b c u e f` and the R-symbols `R a b c`. The realisation consists of

* a simple object `obj a` for each label `a`, one in each isomorphism class of simple objects;
* a vector `vertex a b c` in each splitting space `V_c^{ab}` of morphisms from `obj c` to
  `obj a ⊗ obj b`, which spans it and is not zero exactly when `c` occurs in `a × b`.

In these bases the associator has the matrices `F`: the tree `(a b) c` with inner label `e` and
total charge `u` goes to the sum of the trees `a (b c)` with inner labels `f` and the coefficients
`F a b c u e f`. The braiding, the counterclockwise exchange of `a` and `b`, multiplies the vector
of `V_c^{ab}` by `R a b c`.

See more: kitaev-anyons p.68
See more: kitaev-anyons p.80
See more: bfn-measurement-only-interferometry p.5
Convention: the splitting spaces have dimension at most one; the vectors are not required to have norm one, so the F-symbols need not be unitary; the symbols are free where the fusion rules forbid a vertex. -/
structure Realization {M : Type w} [Fintype M] (N : M → M → M → Prop)
    (F : M → M → M → M → M → M → ℂ) (R : M → M → M → ℂ) (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] where
  /-- The particle of a label. -/
  obj : M → C
  /-- The basis vector of a splitting space. -/
  vertex : ∀ a b c, obj c ⟶ obj a ⊗ obj b
  isFusion : IsFusion ℂ C
  simple_obj : ∀ a, Simple (obj a)
  eq_of_iso : ∀ a b, Nonempty (obj a ≅ obj b) → a = b
  exists_iso : ∀ X : C, Simple X → ∃ a, Nonempty (X ≅ obj a)
  vertex_ne_zero_iff : ∀ a b c, vertex a b c ≠ 0 ↔ N a b c
  exists_eq_smul : ∀ a b c (f : obj c ⟶ obj a ⊗ obj b), ∃ t : ℂ, f = t • vertex a b c
  associator : ∀ a b c u e, N a b e → N e c u →
    vertex e c u ≫ (vertex a b e ▷ obj c) ≫ (α_ (obj a) (obj b) (obj c)).hom =
      ∑ f, F a b c u e f • (vertex a f u ≫ (obj a ◁ vertex b c f))
  braiding : ∀ a b c, N a b c →
    vertex a b c ≫ (β_ (obj a) (obj b)).hom = R a b c • vertex b a c

end Published2.AnyonModel
