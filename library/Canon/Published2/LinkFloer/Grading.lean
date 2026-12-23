/-
Relative gradings of the generators of a Heegaard diagram of a link, and equivalence of the
filtered complexes of two diagrams.
-/
import Canon.FloerAnalysis.FilteredHomotopy
import Canon.FloerAnalysis.HatComplex
import Canon.Published2.LinkFloer.Diagram

/-!
# Relative gradings and the filtered type of the minus complex of a link

The generators of a Heegaard diagram of a link have a Maslov grading and, for every component of the
link, an Alexander grading.  The diagram fixes them up to constants, by the index and the
multiplicities of the classes of discs.  They make the complex `CFL⁻` a filtered chain complex.

## Main definitions

* `Published2.LinkFloer.LinkDiagram.IsRelativeGrading`: two functions on the generators are a
  relative Maslov grading and a relative Alexander multi-grading.
* `Published2.LinkFloer.HaveSameType`: the filtered complexes `CFL⁻` of two diagrams have the same
  filtered chain homotopy type.
-/

open FloerAnalysis HeegaardFloer
open scoped Manifold Classical

namespace Published2.LinkFloer

variable (D D' : LinkDiagram)

/-- The difference `A_κ(x) - A_κ(y)` of the Alexander gradings for the component `κ` of the link,
when a class of discs from `x` to `y` has the multiplicities `nw i` at the points `w i` and `nz j`
at the points `z j`: the sum of the multiplicities at the points of `z` on `κ` minus the sum of
those at the points of `w` on `κ`. -/
noncomputable def LinkDiagram.alexanderDifference (nw nz : Fin D.k → ℤ) (κ : D.Component) : ℤ :=
  (∑ j with D.componentOfZ j = κ, nz j) - ∑ i with D.componentOfW i = κ, nw i

/-- The functions `M` and `A` on the generators of a diagram of a link are a *relative Maslov
grading* and a *relative Alexander multi-grading*.  For every class `φ` of discs from a generator
`x` to a generator `y`, with Maslov index `μ(φ)` and multiplicities at the basepoints,
`M(x) - M(y) = μ(φ) - 2 ∑ᵢ n_{w_i}(φ)`; and for every component `κ` of the link `A_κ(x) - A_κ(y)` is
the sum of the `n_{z_j}(φ)` over the points of `z` on `κ` minus the sum of the `n_{w_i}(φ)` over the
points of `w` on `κ`.

See more: manolescu-ozsvath-sarkar-combinatorial p.8 ; manolescu-ozsvath-sarkar-combinatorial p.13
Convention: any ambient three-manifold, where such functions need not exist and are fixed only up to a constant on each set of generators joined by classes; `A` has rational values, as the normalised Alexander grading of a link may be half-integral. -/
structure LinkDiagram.IsRelativeGrading (M : D.Generator → ℤ)
    (A : D.Generator → D.Component → ℚ) : Prop where
  /-- The differences of the Maslov grading. -/
  maslov_sub : ∀ x y m, D.HasDegreeDifference x y m → M x - M y = m
  /-- The differences of the Alexander multi-grading. -/
  alexander_sub : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (nw nz : Fin D.k → ℤ),
    (∀ i, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) (D.w i) φ (nw i)) →
    (∀ j, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) (D.z j) φ (nz j)) →
    ∀ κ, A x κ - A y κ = D.alexanderDifference nw nz κ

/-- The complexes `CFL⁻` of two diagrams of links, for the paths `J` and `J'` of almost complex
structures, have *the same filtered chain homotopy type*.  There are a bijection `ρ` of the points
`w` of the two diagrams and a bijection `e` of the components of the two links that match each
other, and relative gradings `M`, `A` and `M'`, `A'` on the two sides, for which the two complexes
are filtered chain homotopy equivalent, the variable `U_i` of the first being identified with
`U_{ρ i}` of the second.  As relative gradings can be shifted, this is equivalence up to an overall
shift of the gradings.

See more: manolescu-ozsvath-sarkar-combinatorial p.13 ; manolescu-ozsvath-sarkar-combinatorial p.8 ; most-combinatorial-link-floer p.5
Convention: the source's case is one basepoint `w` on every component, where `e` gives `ρ`; with more, some matching of the basepoints is allowed; coefficients F₂; a diagram without relative gradings, or with ∂² ≠ 0, has no type. -/
def HaveSameType
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x) : Prop :=
  ∃ (ρ : Fin D.k ≃ Fin D'.k) (e : D.Component ≃ D'.Component)
    (M : D.Generator → ℤ) (A : D.Generator → D.Component → ℚ)
    (M' : D'.Generator → ℤ) (A' : D'.Generator → D'.Component → ℚ),
    (∀ i, e (D.componentOfW i) = D'.componentOfW (ρ i)) ∧
    D.IsRelativeGrading M A ∧ D'.IsRelativeGrading M' A' ∧
    FilteredHomotopyEquivalent (fun i => Pi.single (D.componentOfW i) (1 : ℚ))
      (maslovPiece M) (alexanderLevel D.componentOfW A)
      (minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w J)
      (maslovPiece M') (alexanderLevel D.componentOfW fun y κ => A' y (e κ))
      (minusDifferential (Set.range ∘ D'.lower) (Set.range ∘ D'.upper) (D'.w ∘ ρ) J')

end Published2.LinkFloer
