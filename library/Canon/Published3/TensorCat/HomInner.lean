/-
The inner product of two morphisms out of a simple object.
-/
import Canon.TensorCat.Unitary

/-!
# The inner product of two morphisms

In a unitary category the endomorphisms of a simple object `S` are the multiples of its identity, so
for two morphisms `f` and `g` from `S` to an object `X` the composite `f† ∘ g` is a number.

## Main definition

* `Published3.homInner`: this number, the inner product of `f` and `g`.
-/

open CategoryTheory TensorCat DaggerCategory

namespace Published3

/-- The **inner product** of two morphisms `f` and `g` from a simple object `S` to `X`: the number
`c` with `f† ∘ g = c • 𝟙 S`.

See more: standard textbooks
Convention: it is conjugate-linear in `f`; `S` is simple in the sense that each endomorphism of `S` is `c • 𝟙 S` for exactly one number `c`; any complex linear category with a dagger is allowed, where the form is Hermitian and need not be positive. -/
noncomputable def homInner {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
    {S X : C} (hS : Function.Bijective (algebraMap ℂ (End S))) (f g : S ⟶ X) : ℂ :=
  (Equiv.ofBijective _ hS).symm (g ≫ dagger f)

end Published3
