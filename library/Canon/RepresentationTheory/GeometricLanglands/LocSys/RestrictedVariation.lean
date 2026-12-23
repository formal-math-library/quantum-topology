import Canon.ClassicalLanglands.GraphsComplement
import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.LanglandsStatement.LocalSystem

/-!
# The spectral Hecke stack at a point

For a rational point `x` of a scheme `X` over `k`, the spectral Hecke stack classifies two local
systems on `X` with an identification of their restrictions to `X - x`. It is a fibre product of
derived prestacks: on a curve in characteristic zero what it has beyond `LocSys(X)` are points over
derived algebras, which a fibre product of groupoids over ordinary algebras would lose.

## Main definitions

* `AlgebraicGeometry.spectralHeckeStackAt x Z`: the stack at `x`, for local systems with values in
  `Z`, with its projections `spectralHeckeLeft` and `spectralHeckeRight` to `LocSys(X)`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory DerivedGeometry LanglandsStatement

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (Z : Prestack k)

/-- The restriction of local systems with values in `Z` from `X` to `X - x`, for a rational
point `x` of `X`: precomposition with `(X - x)_dR → X_dR`. Here `X - x` is the complement of the
graph of `x` in `X × Spec k = X`.
See more: gaitsgory-outline-gl2, §4.6.1.
Catalogue: rt-def-spectral-hecke-stack-point-x-x. -/
def ComplementaryLemmas.restrictAwayFrom : localSystems X Z ⟶
    localSystems (ClassicalLanglands.graphsComplement fun _ : Unit => x) Z :=
  ObjectProperty.homMk (InfinityCat.mappingFibration.precomp
    (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap
      ((Scheme.schemePoints (CommRingCat.of k)).map
        (ClassicalLanglands.graphsComplementι (fun _ : Unit => x) ≫ fst _ _)))).hom Z.obj)

/-- The spectral Hecke stack `Hecke(Ǧ,spec)_x` at a rational point `x` of `X`, for `Z = pt/Ǧ`. Its
points over an animated `k`-algebra are the triples `(F₁, F₂, β)` of two local systems on `X` and a
path `β` from the restriction of `F₁` to `X - x` to that of `F₂`: it is the derived fibre product
`LocSys(X) ×_{LocSys(X - x)} LocSys(X)`. (In the source `k` is an algebraically closed field of
characteristic zero and `X` is a smooth complete curve; the definition makes sense for any scheme
`X` over a commutative ring `k` and any prestack `Z` of values.)
See more: gaitsgory-outline-gl2, §4.6.1.
Catalogue: rt-def-spectral-hecke-stack-point-x-x. -/
def spectralHeckeStackAt : Prestack k :=
  Prestack.fibreProduct (ComplementaryLemmas.restrictAwayFrom x Z) (ComplementaryLemmas.restrictAwayFrom x Z)

/-- The projection `h^←_spec : Hecke(Ǧ,spec)_x → LocSys_Ǧ`, `(F₁, F₂, β) ↦ F₁`.
See more: gaitsgory-outline-gl2, §4.6.1.
Catalogue: rt-def-spectral-hecke-stack-point-x-x. -/
def spectralHeckeLeft : spectralHeckeStackAt x Z ⟶ localSystems X Z :=
  Prestack.fibreProduct.fst _ _

/-- The projection `h^→_spec : Hecke(Ǧ,spec)_x → LocSys_Ǧ`, `(F₁, F₂, β) ↦ F₂`.
See more: gaitsgory-outline-gl2, §4.6.1.
Catalogue: rt-def-spectral-hecke-stack-point-x-x. -/
def spectralHeckeRight : spectralHeckeStackAt x Z ⟶ localSystems X Z :=
  Prestack.fibreProduct.snd _ _

end AlgebraicGeometry
