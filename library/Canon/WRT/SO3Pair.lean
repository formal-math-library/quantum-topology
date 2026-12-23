/-
The SO(3) invariant of Reshetikhin and Turaev of a 3-manifold with a framed link, normalised by
the framed unknots.
-/
import Canon.WRT.Pair

/-!
# The `SO(3)` invariant `RT^ζ(M, L)` of a 3-manifold with a framed link

Let `N ≥ 3` be an odd integer and `ζ` a root of unity of order `2N`.  A closed 3-manifold `M`
obtained by surgery on a framed link `L_M` in the 3-sphere, together with a framed link `L` in
`M`, has the invariant

`RT^ζ(M, L) = ⟨(L_M, ω_N) ∪ L⟩ / (⟨(U₊, ω_N)⟩ ^ n₊ ⟨(U₋, ω_N)⟩ ^ n₋)`.

The numerator is the Kauffman bracket at `A = ζ` of the link `L_M ∪ L` in the 3-sphere with the
components of `L_M` coloured by the Kirby colour `ω_N = ∑_{i=0}^{(N-3)/2} (-1)^i [i+1] S_i(z)` and
the components of `L` left as they are; `U₊` and `U₋` are the unknots with framing `1` and `-1`,
and `n₊`, `n₋` are the numbers of positive and of negative eigenvalues of the linking matrix of
`L_M`.

As for the other invariants of this kind the definition is a relation: a number is a value of
`RT^ζ(M, L)` when the formula gives it on some surgery presentation of the pair.  The
presentations are those of `WRT.IsPairDiagram`, on which the invariants `⟨M, L⟩` of
`WRT.IsPairValue` are computed with another normalisation.

## Main definitions

* `WRT.so3PairDiagramValue N ζ D o f c`: the quotient on a framed link diagram whose components
  are divided into surgery components and link components.
* `WRT.IsSO3PairValue N ζ M oM Λ z`: the number `z` is a value of `RT^ζ(M, Λ)`.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace WRT

/-- The number `⟨(L_M, ω_N) ∪ L⟩ / (⟨(U₊, ω_N)⟩ ^ n₊ ⟨(U₋, ω_N)⟩ ^ n₋)` attached to a framed link
diagram `(D, f)` whose components are divided by `c` into surgery components (`c a = true`),
which draw `L_M`, and link components (`c a = false`), which draw `L`.  The numerator is the
Kauffman bracket at `ζ` of the framed link drawn by `(D, f)` with every surgery component
coloured by `ω_N = ∑_{i=0}^{(N-3)/2} ⟨S_i⟩ S_i(z)` and every link component coloured by the core
`z` of the solid torus; `⟨S_i⟩ = (-1)^i [i+1]` is the value of the Chebyshev polynomial `S_i` at
`-ζ² - ζ⁻²`.  A component `a` is drawn by the diagram with its writhe as framing, so its colour is
taken with `f a - D.linking o a a` full twists.  In the denominator `⟨(U₊, ω_N)⟩` and
`⟨(U₋, ω_N)⟩` are the brackets of the unknots with framing `1` and `-1` coloured by `ω_N`, and
`n₊`, `n₋` are the numbers of positive and of negative eigenvalues of the linking matrix of the
surgery components, whose diagonal entries are their framings. -/
def so3PairDiagramValue (N : ℕ) (ζ : ℂˣ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (c : D.Component → Bool) : ℂ :=
  (LinkPoly.multiBracketAt ζ D fun a =>
      if c a = true then twistedColor ζ (Finset.range ((N - 1) / 2)) (f a - D.linking o a a)
      else C (((twistFactor ζ 1 ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) * X) /
    (colouredStabilizer ζ (Finset.range ((N - 1) / 2)) 1 ^
        (((framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
          Subtype.val).map (Int.cast : ℤ → ℝ)).posInertia *
      colouredStabilizer ζ (Finset.range ((N - 1) / 2)) (-1) ^
        (((framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
          Subtype.val).map (Int.cast : ℤ → ℝ)).negInertia)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The number `z` is a value of the `SO(3)` invariant `RT^ζ(M, Λ)` of Reshetikhin and Turaev of
the pair `(M, Λ)`, an oriented 3-manifold `(M, oM)` with a framed link `Λ` in it, where `N ≥ 3` is
odd and `ζ` is a root of unity of order `2N`:

`RT^ζ(M, Λ) = ⟨(L_M, ω_N) ∪ Λ⟩ / (⟨(U₊, ω_N)⟩ ^ n₊ ⟨(U₋, ω_N)⟩ ^ n₋)`

for a framed link `L_M` in the 3-sphere on which surgery gives `M`.  The numerator is the
Kauffman bracket at `A = ζ` of the link `L_M ∪ Λ` in the 3-sphere with every component of `L_M`
coloured by the Kirby colour `ω_N = ∑_{i=0}^{(N-3)/2} (-1)^i [i+1] S_i(z)` and the components of
`Λ` kept; `[i] = (ζ^(2i) - ζ^(-2i)) / (ζ² - ζ⁻²)`, the `S_i` are the Chebyshev polynomials with
`S_0 = 1`, `S_1 = z`, `S_(i+1) = z S_i - S_(i-1)`, a component coloured by `z ^ n` stands for `n`
parallel copies of it along its framing, `U₊` and `U₋` are the unknots with framing `1` and `-1`,
and `(n₊, n₋)` is the signature of the linking matrix of `L_M`.

The values are computed by `WRT.so3PairDiagramValue` on the framed link diagrams that present
the pair (`WRT.IsPairDiagram`).

See more: detcherry-kalfagianni-sikora-small-manifolds p.9
See more: detcherry-kalfagianni-sikora-small-manifolds p.9
Convention: a relation (no surgery presentation, no value; independence of the presentation is a theorem); there is no value unless `N` is odd, `N ≥ 3` and `ζ` has order `2N`; following Blanchet, Habegger, Masbaum and Vogel the parallel copies follow the framing and the unknots `U₊`, `U₋` of the denominator carry `ω_N`; `M` comes with the orientation in which surgery gives it. -/
def IsSO3PairValue (N : ℕ) (ζ : ℂˣ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) (z : ℂ) :
    Prop :=
  Odd N ∧ 3 ≤ N ∧ orderOf ζ = 2 * N ∧
    ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool),
      IsPairDiagram D o f c M oM Λ ∧ z = so3PairDiagramValue N ζ D o f c

end WRT

end
