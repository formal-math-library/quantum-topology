import Canon.Lemmas.Links2.ClopenHomology

/-!
# The part of a homology class over a clopen subset

A singular simplex is connected, so it lies in an open and closed subset `U` of `X` or in the
complement of `U`. Hence the homology and the cohomology of `X` are the direct sums of those of `U`
and of `X ∖ U`, and a class has a part over `U`.

## Main definitions

* `Published2.ClopenHomology.homologyPart`: the projection of the homology of `X` onto the summand
  of `U`.
* `Published2.ClopenHomology.cohomologyPart`: the projection of the cohomology of `X` onto the
  summand of `U`.
-/

universe u v w

open AlgebraicTopology SingularHomology

namespace Published2.ClopenHomology

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] {U : Set X}

/-- The **projection of singular homology onto the summand of a clopen subset** `U` of `X`, as an
endomorphism of `H_n(X; R)`: the sum of a class carried by `U` and a class carried by the
complement of `U` goes to the former.

See more: standard textbooks
Convention: the summand is the image of `H_n(U; R)` in `H_n(X; R)`. -/
noncomputable def homologyPart (hU : IsClopen U) (n : ℕ) :
    (singularHomologyB R n).obj (TopCat.of X) →ₗ[R] (singularHomologyB R n).obj (TopCat.of X) :=
  ((singularHomologyB R n).map (subspaceι U)).hom ∘ₗ LinearMap.fst R _ _ ∘ₗ
    (prodEquiv R hU n).symm.toLinearMap

variable (A : Type w) [AddCommGroup A] [Module R A]

/-- The **projection of singular cohomology onto the summand of a clopen subset** `U` of `X`, as an
endomorphism of `H^n(X; A)`: a class goes to the class with the same restriction to `U` and with
restriction zero to the complement of `U`.

See more: standard textbooks
Convention: the summand consists of the classes that vanish on the complement of `U`. -/
noncomputable def cohomologyPart (hU : IsClopen U) (n : ℕ) :
    singularCohomologyB R X A n →ₗ[R] singularCohomologyB R X A n :=
  (cohomologyEquivProd R A hU n).symm.toLinearMap ∘ₗ LinearMap.inl R _ _ ∘ₗ
    singularCohomologyB.map R A n (subspaceι U).hom

end Published2.ClopenHomology
