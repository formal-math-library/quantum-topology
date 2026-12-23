/-
The Reshetikhin–Turaev invariant of an oriented link in `ℝ³` whose components are coloured by
irreducible representations of a simple Lie algebra.
-/
import Canon.QuantumInvariant.Knot

/-!
# The quantum invariant of a coloured link

The invariant of Reshetikhin and Turaev of a framed link, whose components are coloured by
irreducible representations of a simple Lie algebra `g`, depends on the framing: one more full
twist in the band of a component multiplies it by the scalar `θ` by which the ribbon element acts
on the module of that component. Dividing by `θ_i ^ f_i` for every component, where `f_i` is the
framing number of the component, gives an invariant `⟨L⟩` of oriented links with coloured
components and no framing.

As in `Canon.QuantumInvariant.LinkValue`, the Lie algebra is given by a Cartan datum `C`, a
representation by its highest weight, and the quantum group has the parameter `v = s ^ D`, where
`D` is the determinant of the Cartan matrix and `s` a unit of a field; the invariant is given as
a relation between coloured links and elements of the field. The Lie algebra is simple: the
Cartan datum is simple, `C.IsSimple`, and for any other Cartan datum nothing is a value.

## Main definitions

* `QuantumInvariant.IsColouredLinkValue C s L wt x`: `x` is the value `⟨L⟩` of the invariant of
  the oriented link `L` in `ℝ³` whose `c`-th component is coloured by the module of highest
  weight `wt c`.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup

/-- The element `x` of the field `K` is the value `⟨L⟩` of the invariant of Reshetikhin and
Turaev of the oriented link `L` in `ℝ³` with `m` components, the component `c` being coloured by
the irreducible representation of highest weight `wt c` of the simple Lie algebra `g` of the
Cartan datum `C`, deformed to the module `V_{wt c}` of the quantum group of `g` with parameter
`v = s ^ D`. The Cartan datum `C` is simple, `C.IsSimple`: of finite type and indecomposable,
with the form normalised so that the short roots have the square length `2`. The link is given a
framing: `L'` is a framed link in the 3-sphere whose underlying link is isotopic to the image of
`L`, the components keeping their numbers and orientations, and `f c = L'.framing c` is the
framing number of the component `c`; `y` is a value of the invariant `IsLinkValue` of framed
links on `L'` with the colours `wt`; and

`x = (∏ c, θ_c ^ (-f c)) * y`.

Here `θ_c = v ^ (λ, λ + 2ρ)`, for `λ = wt c`, is the scalar by which the ribbon element acts on
`V_λ`, the factor by which one more positive kink on a component of colour `λ` multiplies the
invariant of framed links: `θ_c = s ^ (D (λ, λ + 2ρ))` with the integer
`D (λ, λ + 2ρ) = IsKnotValue.scaledCasimir C λ`.

The value does not depend on the framing: a coloured link has exactly one value when `C` is
simple, `s` is not a root of unity and every `wt c` is dominant, and no value otherwise. The
number `m` of components may be zero, and for a knot and a simple `C` the invariant is
`IsKnotValue`.

Convention: a relation; values in a field K; the unit s stands for q^(1/(2D)), D the determinant of the Cartan matrix, v = s^D, q = v²; the ribbon element acts on V_λ by θ = v^(λ, λ+2ρ) = s^(D(λ, λ+2ρ)), as a positive kink does in IsLinkValue; no value unless C is simple, s no root of unity, each wt c dominant.
See more: khovanov-sl3-link-homology p.1
See more: khovanov-rozansky-matrix-factorizations-i p.102 -/
def IsColouredLinkValue {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (wt : Fin m → I → ℤ) (x : K) : Prop :=
  C.IsSimple ∧
    ∃ (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (y : K), L'.toLink.IsotopicB L.toSphere ∧ IsLinkValue C s L' wt y ∧
        x = ((∏ c, s ^ (-(L'.framing c * IsKnotValue.scaledCasimir C (wt c))) : Kˣ) : K) * y

end QuantumInvariant
