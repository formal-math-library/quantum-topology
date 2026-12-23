/-
The SO(3) invariant of a closed oriented 3-manifold with a framed link in it, normalised by a
choice of the global dimension.
-/
import Canon.WRT.Pair

/-!
# The `SO(3)` invariant `τ` of a 3-manifold with a framed link

Let `p ≥ 3` be odd and `A` a primitive `2p`-th root of unity.  The `SO(3)` theory has the colours
`0, 2, …, p - 3` with the quantum dimensions `[i + 1]`, and its global dimension `D` is a square
root of the sum of their squares, which is `-p / (A² - A⁻²)²`.  A closed oriented 3-manifold `M`,
obtained by surgery on a framed link `L` with `n` components in the 3-sphere, and a framed link `K`
in `M` have the invariant

`τ(M, K) = D ^ (-1 - n) κ ^ (-σ(L)) ⟨ω * L ∪ K⟩`,

where every component of `L` carries the colour `ω = ∑ ⟨e_i⟩ e_i` and `κ = D⁻¹ ⟨ω⟩_{U₊}`.  The
3-sphere has the invariant `1 / D` and `S² × S¹` has the invariant `1`.

Larsen and Wang take the positive square root `D = √p / |A² - A⁻²|`.  The other choice that occurs
is `1 / η` with the constant `η = (A² - A⁻²) / √(-p)` of Blanchet, Habegger, Masbaum and Vogel,
which gives the invariant `WRT.IsPairValue`; its sign depends on `A`.

## Main definitions

* `ComparisonTheorems.SkeinHermitianForm.IsGlobalDimension p A D`: the number `D` is a global dimension of
  the theory.
* `ComparisonTheorems.SkeinHermitianForm.IsSurgeryValue p A D M oM K z`: the number `z` is the invariant
  `τ(M, K)` for the global dimension `D`.
-/

open scoped Manifold ContDiff
open Polynomial WRT

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

/-- The number `D` is a **global dimension** of the `SO(3)` theory of odd index `p ≥ 3` at the
primitive `2p`-th root of unity `A`: a square root of the sum of the squares of the quantum
dimensions `[i + 1]` of the colours `i = 0, 2, …, p - 3`, which is `-p / (A² - A⁻²)²`. -/
def IsGlobalDimension (p : ℕ) (A : ℂˣ) (D : ℂ) : Prop :=
  Odd p ∧ 3 ≤ p ∧ IsPrimitiveRoot A (2 * p) ∧
    D ^ 2 = -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2

/-- The number `D ^ (-1 - n) κ ^ (-σ(L)) ⟨ω * L ∪ K⟩` of a framed link diagram `(P, f)` whose
components are divided by `c` into surgery components (`c a = true`), which draw `L`, and link
components (`c a = false`), which draw `K`.  Here `n` is the number of surgery components, `σ(L)`
is the signature of their linking matrix, with the framings on the diagonal, and
`κ = D⁻¹ ⟨ω⟩_{U₊}`.  The last factor is the Kauffman bracket at `A`, with the value `1` on the empty
link, of the framed link `L ∪ K`, every component of `L` coloured by `ω = ∑ ⟨e_i⟩ e_i`, the sum over
the even `i` with `0 ≤ i ≤ p - 3`, and every component of `K` by the core of the solid torus.  The
diagram draws a component `a` with its writhe as framing, so the colour of `a` is taken with
`f a - P.linking o a a` full twists. -/
def surgeryNumber (p : ℕ) (A : ℂˣ) (D : ℂ) (P : Diagram.PD) (o : P.Orientation)
    (f : P.Component → ℤ) (c : P.Component → Bool) : ℂ :=
  D ^ (-1 - (Fintype.card {a // c a = true} : ℤ)) *
    (D⁻¹ * colouredStabilizer A (levelColours p) 1) ^
      (-(((framedLinkingMatrix P o f).submatrix (Subtype.val : {a // c a = true} → _)
        Subtype.val).map (Int.cast : ℤ → ℝ)).signature) *
    LinkPoly.multiBracketAt A P fun a =>
      if c a = true then twistedColor A (levelColours p) (f a - P.linking o a a)
      else C (((twistFactor A 1 ^ (f a - P.linking o a a) : ℂˣ) : ℂ)) * X

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The number `z` is the **invariant** `τ(M, K)` of the closed oriented 3-manifold `(M, oM)` with
the framed link `K` in it, in the `SO(3)` theory of odd index `p ≥ 3` at a primitive `2p`-th root of
unity `A` with the global dimension `D`, a square root of `-p / (A² - A⁻²)²`:

`τ(M, K) = D ^ (-1 - n) κ ^ (-σ(L)) ⟨ω * L ∪ K⟩`

for a framed link `L` with `n` components in the 3-sphere, disjoint from `K`, on which surgery gives
`M`.  Here `ω = ∑ ⟨e_i⟩ e_i`, the sum over the even `i` with `0 ≤ i ≤ p - 3`, is put on every
component of `L`, where `e_i` is the `i`-th Jones–Wenzl element of the solid torus, a Chebyshev
polynomial in the core, and `⟨e_i⟩` its Kauffman bracket; `⟨ ⟩` is the Kauffman bracket at `A` with
`⟨∅⟩ = 1`, `σ(L)` is the signature of the linking matrix of `L`, and `κ = D⁻¹ ⟨ω⟩_{U₊}` is the
anomaly constant, `U₊` being the unknot with framing `1`.

For `D = √p / |A² - A⁻²| > 0` and `K` empty this is the invariant of Larsen and Wang, with
`τ(S³) = 1 / D` and `τ(S² × S¹) = 1`; for `D = 1 / η` it is `WRT.IsPairValue`.

The values are computed by `ComparisonTheorems.SkeinHermitianForm.surgeryNumber` on the framed link
diagrams that present the pair (`WRT.IsPairDiagram`).

See more: larsen-wang-density-so-3 p.16
See more: gmw-integral-bases-tqft p.9
See more: detcherry-kalfagianni-yang-tv-volume p.7
Convention: a relation, as independence of `L` is a theorem; no value outside the theory; Larsen and Wang: no `K`, `D > 0`, `p₋ / D` is `κ⁻¹`, and if their `A` has order `p`, their `τ` is ours at `-A`; `K` enters as in the third source, where `η'` is `1 / D`; `M` has no framing, and the weight is `0`. -/
def IsSurgeryValue (p : ℕ) (A : ℂˣ) (D : ℂ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (oM : Manifold.Orientation I M) (K : Skein.FramedLink I M) (z : ℂ) : Prop :=
  IsGlobalDimension p A D ∧
    ∃ (P : Diagram.PD) (o : P.Orientation) (f : P.Component → ℤ) (c : P.Component → Bool),
      IsPairDiagram P o f c M oM K ∧ z = surgeryNumber p A D P o f c

end ComparisonTheorems.SkeinHermitianForm

end
