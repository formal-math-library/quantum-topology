import Canon.Topology.Knot.Braid.Garside
import Mathlib.GroupTheory.Perm.List
import Mathlib.Topology.UnitInterval

open scoped unitInterval

namespace BraidGroup

variable {n : ℕ}

/-- The band generator `a_{ts}` of Birman, Ko and Lee in the braid group on `n` strands, for a
band letter `a = (t, s)` with `s < t`: the conjugate `w * σ_s * w⁻¹` of the Artin generator `σ_s`
by the descending product `w = σ_{t-1} * σ_{t-2} * ⋯ * σ_{s+1}`. For `t = s + 1` the product `w`
is empty and the band generator is `σ_s`.

See more: standard textbooks
Convention: strands and generators are numbered from 0, so the letter `(t, s)` is the source's a_{t+1,s+1} and `sigmaOfNat k` is its σ_{k+1}. -/
def bandGenerator (a : BandLetter n) : BraidGroup n :=
  let w : BraidGroup n :=
    ((List.range (a.1.1.val - 1 - a.1.2.val)).map fun r => sigmaOfNat (a.1.1.val - 1 - r)).prod
  w * sigmaOfNat a.1.2.val * w⁻¹

/-- The band letter `(i + 1, i)` of two neighbouring strands, for `i = 0, …, n - 2`: the case
`t = s + 1` of a band letter `(t, s)`, in which the conjugating product of the band generator is
empty, so that the band generator of this letter is the Artin generator `σ_i`. Strands are
numbered from 0: this is the letter of the source's `a_{(i+2)(i+1)}`. -/
def adjacentLetter (i : Fin (n - 1)) : BandLetter n :=
  ⟨(⟨i.val + 1, by omega⟩, ⟨i.val, by omega⟩), Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)⟩

/-- The generalized band generator `b_{ts} = (σ_{t-1}⁻¹ ⋯ σ_{s+1}⁻¹) σ_s (σ_{s+1} ⋯ σ_{t-1})`
of Birman, Ko and Lee (their Remark 2.8), for `s < t` numbered from 0: the conjugate of `σ_s` by
the product of the inverses of the generators between the two strands. In the source's picture
the two strands pass behind the strands between them, where those of `a_{ts}` pass in front.
`b_{s+1,s} = σ_s = a_{s+1,s}`. -/
def backBandGenerator (a : BandLetter n) : BraidGroup n :=
  let u : BraidGroup n :=
    ((List.range (a.1.1.val - 1 - a.1.2.val)).map fun r => (sigmaOfNat (a.1.1.val - 1 - r))⁻¹).prod
  u * sigmaOfNat a.1.2.val * u⁻¹

/-- The braid of a word in the band generators and their inverses: the product, in the order of
the word, of the band generator of `a` for each letter `(a, true)` and of its inverse for each
letter `(a, false)`. The empty word gives the trivial braid. -/
def ofBandWord (n : ℕ) (w : List (BandLetter n × Bool)) : BraidGroup n :=
  (w.map fun x => if x.2 then bandGenerator x.1 else (bandGenerator x.1)⁻¹).prod

/-- A word in the band generators `a_{ts}` and their inverses is positive if no inverse letter
occurs in it: every letter of the word is a band generator taken with exponent `+1`. This is a
property of the word and not of the braid that it represents, and the empty word is positive.

See more: standard textbooks
Convention: a word is a list of pairs of a band letter `(t, s)`, `s < t`, numbered from 0, and a sign, `(a, true)` for the band generator of `a` and `(a, false)` for its inverse; a power is a repeated letter. -/
def IsPositiveBandWord (w : List (BandLetter n × Bool)) : Prop :=
  ∀ x ∈ w, x.2 = true

/-- The positive words in the band generators of the braid group on `n` strands: the words in
the band letters and their inverses that are written with the band letters alone, every letter
entering with exponent `+1`. The empty word is one of them.

See more: standard textbooks
Convention: a word is a list of pairs of a band letter `(t, s)`, `s < t`, numbered from 0, and a sign, `(a, true)` for the band generator of `a` and `(a, false)` for its inverse; a power is a repeated letter. -/
def positiveBandWords (n : ℕ) : Set (List (BandLetter n × Bool)) :=
  Set.range (List.map fun a : BandLetter n => (a, true))

/-- The dual Garside element `δ` of the braid group on `n` strands, the fundamental word of
Birman, Ko and Lee: the product `a_{n-1,n-2} * a_{n-2,n-3} * ⋯ * a_{1,0}` of the band generators
of neighbouring strands, in decreasing order. Each factor is an Artin generator, so `δ` is
`σ_{n-2} * ⋯ * σ_1 * σ_0`.

See more: standard textbooks
Convention: strands are numbered from 0, so this is the source's a_{n(n−1)} ⋯ a_{21} = σ_{n−1} ⋯ σ_1; for `n ≤ 1`, below the source's range `n ≥ 2`, the product is empty and `δ = 1`. -/
def dualGarside (n : ℕ) : BraidGroup n :=
  ((List.finRange (n - 1)).map fun i => bandGenerator (adjacentLetter i.rev)).prod

end BraidGroup

/-- A permutation `π` of `{0, …, n - 1}` is a descending cycle if it is a cycle
`(t_j, t_{j-1}, …, t_1)` with `j ≥ 2` and `t_j > t_{j-1} > ⋯ > t_1`, i.e.
`t_j ↦ t_{j-1} ↦ ⋯ ↦ t_1 ↦ t_j` (`List.formPerm` of the strictly decreasing list `[t_j, …, t_1]`).
The identity is not one.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§3, unnumbered (after the definition of canonical length).
Catalogue: qt-def-descending-cycle. -/
def Equiv.Perm.IsDescendingCycle {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ l : List (Fin n), 2 ≤ l.length ∧ l.Pairwise (· > ·) ∧ π = l.formPerm

namespace BraidGroup

/-- The product `a_{t_j t_{j-1}} ⋯ a_{t_2 t_1}` of band generators along consecutive entries of
a list `[t_j, …, t_1]` (a non-decreasing step contributes `1`); `1` for lists of length `≤ 1`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§3, unnumbered (immediately after the definition of descending cycle).
Catalogue: qt-not-the-positive-braid-delta-pi-associated-to-a-descending-cycle. -/
def bandChain {n : ℕ} : List (Fin n) → BraidGroup n
  | t :: s :: l => (if h : s < t then bandGenerator ⟨(t, s), h⟩ else 1) * bandChain (s :: l)
  | _ => 1

/-- The positive braid `δ_π = a_{t_j t_{j-1}} ⋯ a_{t_2 t_1}` of a descending cycle
`π = (t_j, …, t_1)`: the list `[t_j, …, t_1]` is the support of `π` (its moved points) in
decreasing order.
For `π = (n-1, …, 0)` it is `δ`; for a transposition `(t s)` it is `a_{ts}`.
The subtype only restricts the domain to the source's: the value is read off the support of
`π` and does not use the proof that `π` is a descending cycle.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§3, unnumbered (immediately after the definition of descending cycle).
Catalogue: qt-not-the-positive-braid-delta-pi-associated-to-a-descending-cycle. -/
def descendingCycleBraid {n : ℕ} (π : {π : Equiv.Perm (Fin n) // π.IsDescendingCycle}) :
    BraidGroup n :=
  bandChain ((List.finRange n).filter fun i => π.1 i ≠ i).reverse

/-- The generators of Sergiescu's planar graph: the edge `(a, true)` (drawn on one side of the
line of `n` vertices) carries `a_{ts}`, the edge `(a, false)` (the other side) carries `b_{ts}`.
The two edges joining adjacent vertices carry the same `σ_s`, so `X` has `(n - 1)²` elements.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
Remark 2.8, unnumbered.
Catalogue: qt-con-sergiescu-planar-presentations-of-the-braid-group. -/
def sergiescuGenerator {n : ℕ} : BandLetter n × Bool → BraidGroup n
  | (a, true) => bandGenerator a
  | (a, false) => backBandGenerator a

/-- The set `X = {a_{ts}, b_{ts} | 0 ≤ s < t < n}` of elements of `B_n`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
Remark 2.8, unnumbered.
Catalogue: qt-con-sergiescu-planar-presentations-of-the-braid-group. -/
def sergiescuGeneratingSet (n : ℕ) : Set (BraidGroup n) :=
  Set.range (sergiescuGenerator (n := n))

/-- A planar-graph presentation of `B_n` in the sense of Birman–Ko–Lee's generalisation of
Sergiescu: a set `Y` of edges of the graph of `X` carrying distinct elements of `X`, and a finite
set of equations `U = V` between positive words in `Y`, such that the group presented by `Y` and
the relators `U V⁻¹` maps isomorphically onto `B_n`, each edge going to its element of `X`.
Artin's presentation is the linear graph, the band-generator presentation the complete graph.
Not claimed: despite the name, no planarity condition is imposed on `Y` (the source considers
all such presentations, Sergiescu's planar graphs among them), the relations need not be
Sergiescu's vertex and face relations, and the drawing of the graph is not modelled: the
side of the line is the `Bool`, and the geometric condition on the drawing is not stated.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
Remark 2.8, unnumbered.
Catalogue: qt-con-sergiescu-planar-presentations-of-the-braid-group. -/
structure PlanarPresentation (n : ℕ) where
  /-- The edge set `Y` of the subgraph. -/
  edges : Set (BandLetter n × Bool)
  /-- Distinct edges of `Y` carry distinct elements of `X`: `Y` is a subset of `X`. -/
  injOn : edges.InjOn sergiescuGenerator
  /-- The defining equations `U = V`, pairs of positive words in `Y`. -/
  relations : Set (FreeMonoid edges × FreeMonoid edges)
  /-- There are finitely many equations. -/
  finite_relations : relations.Finite
  /-- The presented group is `B_n`, each generator going to its element of `X`. -/
  isPresentation : ∃ e : PresentedGroup ((fun r : FreeMonoid edges × FreeMonoid edges =>
      FreeMonoid.lift FreeGroup.of r.1 * (FreeMonoid.lift FreeGroup.of r.2)⁻¹) '' relations) ≃*
      BraidGroup n, ∀ y : edges, e (PresentedGroup.of y) = sergiescuGenerator y.1

/-- The pieces of `F_W` before gluing: discs `i × I × I`, `i < n`, side by side along a line
(`x` across, `y` along the strand) and one band `k × I × I` per letter of `W`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
proof of Lemma 3.3.
Catalogue: qt-con-the-surface-bounded-by-the-closure-of-a-band-generator-word. -/
abbrev BandSurfacePiece {n : ℕ} (W : FreeMonoid (BandLetter n)) : Type :=
  (Fin n × I × I) ⊕ (Fin (FreeMonoid.toList W).length × I × I)

/-- The height `(3k + 1 + y) / 3m` at which the `k`-th of `m` bands (`k < m`) meets a disc:
distinct letters meet the discs in disjoint arcs, in the order of the letters. The quotient
is clamped to `[0, 1]` by `Set.projIcc`; the clamp is inert for `k < m`, the only case
`BandSurfaceGlue` uses.
Not claimed: outside `k < m` the value is not the height of a band; it is `0` for `m = 0`
and `1` for `0 < m ≤ k`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
proof of Lemma 3.3.
Catalogue: qt-con-the-surface-bounded-by-the-closure-of-a-band-generator-word. -/
noncomputable def bandHeight (m k : ℕ) (y : I) : I :=
  Set.projIcc 0 1 zero_le_one ((3 * k + 1 + (y : ℝ)) / (3 * m))

/-- The gluing of `F_W`: the band of the `k`-th letter `a_{ts}` of `W` (of `m`) is attached by its
end `x = 0` to the right edge of disc `s` at height `bandHeight m k y`, and by its end `x = 1` to
the right edge of disc `t` at height `bandHeight m k (1 - y)`. Both ends of every band lie on the
right edges, so at every disc the band ends occur in letter order along the boundary orientation;
the reversal `y ↦ 1 - y` makes every gluing compatible with the standard orientation of the
squares, so `F_W` is orientable. For `W = a_{10}³ ∈ B_2` this gives one boundary component (the
once-punctured torus bounded by the trefoil), not the planar pair of pants of the flat gluing.
Not claimed: the relation records which discs a band joins and where, not the sign of the
half twist (the source's ⸤negative band⸥) nor any position of the band in `ℝ³`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
proof of Lemma 3.3.
Catalogue: qt-con-the-surface-bounded-by-the-closure-of-a-band-generator-word. -/
inductive BandSurfaceGlue {n : ℕ} (W : FreeMonoid (BandLetter n)) :
    BandSurfacePiece W → BandSurfacePiece W → Prop
  /-- The end `x = 0` of band `k` is glued to disc `s`. -/
  | source (k : Fin (FreeMonoid.toList W).length) (y : I) : BandSurfaceGlue W (.inr (k, 0, y))
      (.inl (((FreeMonoid.toList W).get k).1.2, 1, bandHeight (FreeMonoid.toList W).length k y))
  /-- The end `x = 1` of band `k` is glued to the right edge of disc `t`, with `y` reversed. -/
  | target (k : Fin (FreeMonoid.toList W).length) (y : I) : BandSurfaceGlue W (.inr (k, 1, y))
      (.inl (((FreeMonoid.toList W).get k).1.1, 1,
        bandHeight (FreeMonoid.toList W).length k (σ y)))

/-- The surface `F_W` of a positive band word `W` in `B_n`: `n` discs joined by one band per
letter, the band of `a_{ts}` joining the right edges of discs `t` and `s` (see `BandSurfaceGlue`),
with the quotient topology. This is the abstract surface, homeomorphic to BKL's `F_W` (band ends
in letter order at every disc); `F_∅` is `n` discs, `F_δ` is a single disc up to homotopy and
`F_{a_{10}³}` is a once-punctured torus.
Not claimed: no embedding in `ℝ³` is given, so the way the surface sits in space and the sign
of the half twist of each band (the negative band) are not recorded; words with inverse
letters are not covered; compactness is a theorem about this space, and orientability is
asserted in prose only (Mathlib has no orientability of manifolds).
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
proof of Lemma 3.3.
Catalogue: qt-con-the-surface-bounded-by-the-closure-of-a-band-generator-word. -/
def BandSurface {n : ℕ} (W : FreeMonoid (BandLetter n)) : Type :=
  Quot (BandSurfaceGlue W)

/-- The quotient topology on `F_W`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
proof of Lemma 3.3.
Catalogue: qt-con-the-surface-bounded-by-the-closure-of-a-band-generator-word. -/
instance {n : ℕ} (W : FreeMonoid (BandLetter n)) : TopologicalSpace (BandSurface W) :=
  inferInstanceAs (TopologicalSpace (Quot _))

end BraidGroup
