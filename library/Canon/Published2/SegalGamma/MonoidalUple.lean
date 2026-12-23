import Canon.HigherCat.Gamma

/-!
# Symmetric monoidal n-uple Segal spaces

An n-uple Segal space satisfies the Segal condition in each of its directions, without the
globularity of an n-fold Segal space; for `n = 2` it is a double Segal space, a homotopical form of
a double category. A symmetric monoidal structure on it is, as for n-fold Segal spaces, a functor
out of Segal's category `Γ`.

## Main definition

* `Published2.SegalGamma.IsSymmetricMonoidalUple A`
-/

universe u

open CategoryTheory Opposite Limits

namespace Published2.SegalGamma

open HigherCat

/-- A functor `A` from Segal's category `Γ` to n-uple simplicial spaces is a *symmetric monoidal
n-uple Segal space* when every value `A⟨m⟩` is an n-uple Segal space and, for every `m`, the map
from `A⟨m⟩` to the product of `m` copies of `A⟨1⟩` given by the `m` Segal morphisms is a levelwise
weak homotopy equivalence. The underlying n-uple Segal space is `A⟨1⟩`, and for `n = 2` this is a
symmetric monoidal double Segal space.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
See more: grady-pavlov-extended-field-theories-local p.12
Convention: the first source asks this of complete n-fold Segal spaces; here, as for the multiple model structure of the second, the values need not be globular, and completeness is not asked. -/
def IsSymmetricMonoidalUple {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop :=
  (∀ m : SegalGamma, IsNUpleSegal (A.obj m)) ∧
    ∀ (m : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ),
      IsWeakEquivalence (Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app k)

end Published2.SegalGamma
