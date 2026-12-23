/-
The canonical maps `c ⊗ Hom(m, n) ⟶ Hom(m, c ⊙ₗ n)` of internal Homs.
-/
import Canon.Lemmas.Ostrik.Lineator

/-!
# The comparison maps of internal Homs

Let a monoidal category `C` act on a category `M`.  For an object `c` of `C` and objects `m`, `n`
of `M`, the object `c ⊗ Hom(m, n)` acts on `m` by evaluation, with values in `c ⊙ₗ n`, and so maps
to the internal Hom from `m` to `c ⊙ₗ n`.  These maps make `Hom(m, -)` a module functor when they
are invertible, as they are when the objects of `C` have duals.

## Main definitions

* `Published3.internalHomComparison ih c n`: the map `c ⊗ Hom(m, n) ⟶ Hom(m, c ⊙ₗ n)`.
-/

namespace Published3

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {m : M}

/-- The **comparison map** `c ⊗ Hom(m, n) ⟶ Hom(m, c ⊙ₗ n)` of the internal Homs `ih` out of the
object `m`, for an object `c` of `C` and an object `n` of `M`: the morphism that corresponds, under
the defining bijection of `Hom(m, c ⊙ₗ n)`, to the associativity constraint
`(c ⊗ Hom(m, n)) ⊙ₗ m ≅ c ⊙ₗ (Hom(m, n) ⊙ₗ m)` followed by the evaluation of `Hom(m, n)` acted on
by `c`.

See more: standard textbooks
See more: egno-tensor-categories p.164; egno-tensor-categories p.165
Convention: `C` is any monoidal category acting on any category in which the internal Homs `ih` out of `m` are given. If `c` has a dual, as in the second source, then the map is the inverse of its canonical isomorphism (7.25) from `Hom(m, c ⊗ n)` to `c ⊗ Hom(m, n)`; without a dual it need not be invertible. -/
def internalHomComparison (ih : ∀ n : M, InternalHom C m n) (c : C) (n : M) :
    c ⊗ (ih n).obj ⟶ (ih (c ⊙ₗ n)).obj :=
  Ostrik.tau ih c n

end Published3
