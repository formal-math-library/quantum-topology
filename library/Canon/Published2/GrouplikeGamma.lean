import Canon.HigherCat.CoherentNat
import Canon.HigherCat.InvertibleObj
import Canon.Published2.SegalGamma.MonoidalUple

/-!
# Grouplike Γ-objects and group completion equivalences

An `E_∞`-space is grouplike when the commutative monoid of its path components is a group. In
Segal's model these are the very special `Γ`-spaces. The same condition on a symmetric monoidal
higher category says that every object has an inverse for the monoidal product. A map is an
equivalence after group completion when every grouplike object sees it as an equivalence.

## Main definitions

* `Published2.GrouplikeGamma.IsGrouplike A`: a functor from Segal's category `Γ` to n-uple
  simplicial spaces is grouplike.
* `Published2.GrouplikeGamma.IsVerySpecial A`: the same up to levelwise weak equivalence.
* `Published2.GrouplikeGamma.IsGroupEquivalence f`: a map of such functors is a group completion
  equivalence.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.GrouplikeGamma

variable {n : ℕ}

/-- A functor `A` from Segal's category `Γ` to n-uple simplicial spaces is *grouplike* when it is a
symmetric monoidal n-uple Segal space whose levels are Kan complexes and every object of `A⟨1⟩`
has an inverse for the monoidal product. For `n = 0` it is an `E_∞`-space, and the condition says
that the commutative monoid of its path components is a group.

See more: lurie-classification-tft-cobordism-hypothesis p.45
See more: standard textbooks
Convention: the sources' case is `n = 0`; for `n ≥ 1` only objects are asked to be invertible, and the values are not asked to be complete or globular. -/
structure IsGrouplike (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop where
  /-- `A` is a symmetric monoidal n-uple Segal space. -/
  isSymmetricMonoidalUple : SegalGamma.IsSymmetricMonoidalUple A
  /-- The levels of `A` are Kan complexes. -/
  kanComplex (m : HigherCat.SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((A.obj m).obj k)
  /-- Every object has an inverse. -/
  isInvertibleObj (x : (A.obj (1 : ℕ)).Obj) : IsInvertibleObj A x

/-- A functor `A` from `Γ` to n-uple simplicial spaces is *very special* when it is grouplike up to
levelwise weak homotopy equivalence: some natural transformation from `A` to a grouplike functor is
a weak homotopy equivalence at every level of every value. For `n = 0` these are Segal's very
special `Γ`-spaces.

See more: schwede-symmetric-spectra p.155
See more: standard textbooks
Convention: the sources' case is `n = 0`. -/
def IsVerySpecial (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop :=
  ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (f : A ⟶ B),
    (∀ m k, IsWeakEquivalence ((f.app m).app k)) ∧ IsGrouplike B

/-- A natural transformation `f : A ⟶ B` of functors from `Γ` to n-uple simplicial spaces is a
*group completion equivalence* when, for every grouplike `Q`, precomposition with `f` is a weak
homotopy equivalence from the derived mapping space of maps `B ⟶ Q` to that of maps `A ⟶ Q`. These
are the local equivalences for which the grouplike functors are the local objects; for `n = 0` they
are the maps of `Γ`-spaces that become equivalences after group completion.

See more: grady-pavlov-extended-field-theories-local p.9
See more: gepner-groth-nikolaus-universality p.8
See more: gepner-groth-nikolaus-universality p.11
Convention: derived mapping spaces are the spaces of homotopy coherent natural transformations; group completion is the case `n = 0`, and for `n ≥ 1` the values of `Q` are not asked to be complete. -/
def IsGroupEquivalence {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (f : A ⟶ B) : Prop :=
  ∀ Q : SegalGamma ⥤ NUpleSimplicialSpace.{u} n, IsGrouplike Q →
    IsWeakEquivalence (coherentNat.precomp (Functor.uncurry.map f) (Functor.uncurry.obj Q))

end Published2.GrouplikeGamma
