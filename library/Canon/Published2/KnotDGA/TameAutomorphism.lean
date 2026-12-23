import Canon.KnotContact.StableTameIsomorphism

/-!
# Tame automorphisms of a free graded algebra

* `Published2.KnotDGA.IsGeneratorPermutation deg F`: the algebra map `F` permutes the generators and
  keeps their degrees.
* `Published2.KnotDGA.tameMonoid R deg`: the monoid of the tame automorphisms, without a
  differential.

Elementary automorphisms are those of `KnotContact.IsElementaryAutomorphism`.
-/

namespace Published2.KnotDGA

variable {R : Type*} [CommRing R] {X M : Type*} [AddCommMonoid M]

/-- An algebra map from the free algebra on generators of degrees `deg` to itself that only permutes
the generators: it sends each generator `x` to the generator `σ x`, for a bijection `σ` that keeps
the degrees.

See more: ng-knot-braid-invariants p.4 -/
def IsGeneratorPermutation (deg : X → M) (F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X) : Prop :=
  ∃ σ : Equiv.Perm X, (∀ x, deg (σ x) = deg x) ∧ ∀ x, F (FreeAlgebra.ι R x) = FreeAlgebra.ι R (σ x)

/-- The monoid of the **tame automorphisms** of the free algebra on generators of degrees `deg`: the
composites of elementary automorphisms and of permutations of the generators, which keep the
degrees.

Original citation: Cohn, Free rings and their relations.
See more: standard notion (tame automorphisms of a free algebra, Ng, Knot and braid invariants from contact
homology I, arXiv:math/0302099, Definition 2.2 and the remark after it)
See more: ng-knot-braid-invariants p.4
See more: ng-framed-knot-contact p.8
Convention: the differentials of source and target are zero, so that every algebra map is a chain map. -/
def tameMonoid (R : Type*) [CommRing R] (deg : X → M) :
    Submonoid (FreeAlgebra R X →ₐ[R] FreeAlgebra R X) :=
  .closure {F | KnotContact.IsElementaryAutomorphism deg 0 0 F ∨ IsGeneratorPermutation deg F}

end Published2.KnotDGA
