/-
Quantum bracelets of the integer laminations of a marked surface, in the skein algebra of Muller.
-/
import Canon.Skein.MullerAlgebra
import Canon.Skein.VerticalBand
import Canon.MarkedSurface.Lamination
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Quantum bracelets in the skein algebra of a marked surface

Let `(S, P)` be a marked surface and `Sk_q(S, P)` its skein algebra, in the sense of Muller.  A
simple curve of the surface, a loop or an arc between marked points, gives an element of
`Sk_q(S, P)`: the class of a tangle that stands vertically over the curve.  An integer lamination
gives one element, its quantum bracelet in the sense of Thurston: the product of the elements
`Brac_a(C)` over its curves `C` with their weights `a`, normalised by a power of `q`.  Here
`Brac_a(C)` is the Chebyshev polynomial `T_a` of the class of `C` for a loop `C`, and the `a`-th
power of the class of `C` for an arc `C`.

The product depends on the order of the arcs that end at one marked point, and on the order of
the heights of the two ends of an arc that returns to its marked point.  Muller removes this
dependence with a power of `q ^ (1 / 2)`, whose exponent counts the pairs of ends at one marked
point with a sign: the sign of a pair is negative when its higher end lies clockwise of its lower
end.  With a square root `v` of `q`, the product times `v` to this exponent is the class of
Muller of the simple diagram of the lamination, with all ends at a marked point at one height.
Without a square root, the quantum bracelet is normalised by the power of `q` with half of this
exponent, rounded down.  Both elements are defined as the common value of the normalised
products over all the orders of the curves and all the bands over them: nothing is chosen.

## Main definitions

* `Skein.MullerSkein.IsQuantumBracelet.IsBandOver T γ η r`: the tangle `T` is the vertical band
  of half-width `r` over the curve `γ`, at the heights `η`.
* `Skein.MullerSkein.IsQuantumBracelet.IsClockwiseAt o p c c'`: of two curves that leave the
  point `p`, the curve `c` lies clockwise of the curve `c'`.
* `Skein.MullerSkein.IsQuantumBracelet.exponent o P a γ η`: the exponent of Muller of the ordered
  product of the curves `γ i`, with the weights `a i`.
* `Skein.MullerSkein.IsQuantumBracelet.IsProduct o P R q μ n y`: the element `y` is a product of
  the elements `Brac_a(C)` over the curves of the weighted collection `μ`, with the exponent `n`.
* `Skein.MullerSkein.IsQuantumBracelet o P R q μ x`: `μ` is an integer lamination and the
  element `x` is its quantum bracelet, normalised by a power of `q`.
* `Skein.MullerSkein.IsBraceletClass o P R v μ x`: `μ` is an integer lamination and the element
  `x` of the skein algebra at `q = v ^ 2` is the class of Muller of its bracelet.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

namespace MullerSkein

/-- The stated boundary tangle `T` is the *vertical band over the curve* `γ`, at the heights `η`
and of half-width `r`: the half-width is positive, the curve `γ` passes through no point twice
on `[0, 1]`, except that its two end points may coincide, the points of `T` are the points
`(γ t, η t + r s)` with `0 ≤ t ≤ 1` and `-1 ≤ s ≤ 1`, and the vertical band
`(t, s) ↦ (γ t, η t + r s)` parametrises a boundary tangle: as one closed band, when the curve
is a loop, or as one rectangle with its two ends over the end locus `X`, when the curve is an
arc.  So `T` has a single component, which is the curve `γ` with the vertical framing, raised
into the thickened surface by the height function `η`; it covers the curve once.

This is how a simple curve of a marked surface, a simple loop or a simple arc between marked
points, is regarded as a tangle.  The two ends of an arc that returns to its marked point are at
different heights, in either order. -/
def IsQuantumBracelet.IsBandOver {X : Set S} {L : Type*} (T : StatedTangle I X L)
    (γ : ℝ → S) (η : ℝ → ℝ) (r : ℝ) : Prop :=
  0 < r ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1, γ t = γ t' →
      t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0)) ∧
    T.1.1 = verticalBand γ η r '' bandRect ∧
    (IsTangleParam I X (fun _ : Fin 1 => verticalBand γ η r) (fun j : Fin 0 => j.elim0) ∨
      IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r))

/-- The vectors `a` and `b` form, in this order, a *positively oriented basis* of the real vector
space `V` with the orientation `w`: the space has dimension two, and the basis `(a, b)` has the
orientation `w`.  The orientation `w` is indexed by `Fin n`; the pair `(a, b)` is read as a basis
indexed by `Fin n` along the isomorphism of ordered sets between `Fin 2` and `Fin n`, which
exists for `n = 2` only.  In the plane with its standard orientation the pair `(a, b)` is
positively oriented when the turn from `a` to `b` is counterclockwise. -/
def IsQuantumBracelet.IsPositivePair {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (w : Orientation ℝ V (Fin n)) (a b : V) : Prop :=
  ∃ (e : Fin 2 ≃o Fin n) (β : Module.Basis (Fin n) ℝ V),
    β.orientation = w ∧ β (e 0) = a ∧ β (e 1) = b

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] (o : Manifold.Orientation I S) (P : Set S)

/-- Of two curves `c` and `c'` of the oriented surface `S` that leave the point `p` at the
parameter `0`, the curve `c` lies *clockwise* of the curve `c'` at `p`: in the chart at `p`, for
all small positive parameters `s` and `s'` such that the points `c s` and `c' s'` are at the
same distance from `p`, the vectors from `p` to `c s` and from `p` to `c' s'` form, in this
order, a positively oriented basis of the tangent plane at `p`.  So on every small circle around
`p` the turn from the point of `c` to the point of `c'` is counterclockwise.

At a point of the boundary the curves that leave the point run into a half-plane, and of two of
them that meet only at the point, and leave it with a non-zero velocity, exactly one lies
clockwise of the other. -/
def IsQuantumBracelet.IsClockwiseAt (p : S) (c c' : ℝ → S) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Set.Ioo 0 ε, ∀ s' ∈ Set.Ioo 0 ε,
    ‖extChartAt I p (c s) - extChartAt I p p‖ =
        ‖extChartAt I p (c' s') - extChartAt I p p‖ →
      IsQuantumBracelet.IsPositivePair (o.toFun p) (extChartAt I p (c s) - extChartAt I p p)
        (extChartAt I p (c' s') - extChartAt I p p)

/-- The curve `γ` over `[0, 1]` run from one of its two ends: from its start `γ 0` for the value
`false`, so that the parameter `s` gives `γ s`, and backwards from its end `γ 1` for the value
`true`, so that the parameter `s` gives `γ (1 - s)`. -/
def IsQuantumBracelet.endGerm (γ : ℝ → S) (b : Bool) (s : ℝ) : S :=
  γ (if b then 1 - s else s)

open Classical in
/-- The *exponent of a pair of ends* at the point `p` of the oriented surface, where `c` is the
curve that leaves `p` from the higher end and `c'` the curve that leaves `p` from the lower end:
it is `-1` if `c` lies clockwise of `c'` at `p`, and `1` if `c'` lies clockwise of `c`.  In
the remaining case, which does not arise for two curves that meet only at `p` and leave it with a
non-zero velocity, it is `0`.

By the boundary skein relation of Muller, the class of a tangle with two ends at one height over
a marked point is `q ^ (-1 / 2)` times the class of the tangle in which the end clockwise of the
other is the higher, and `q ^ (1 / 2)` times the class of the tangle in which it is the
lower. -/
def IsQuantumBracelet.endPairExponent (p : S) (c c' : ℝ → S) : ℤ :=
  if IsQuantumBracelet.IsClockwiseAt o p c c' then -1
  else if IsQuantumBracelet.IsClockwiseAt o p c' c then 1 else 0

open Classical in
/-- The *exponent of the two ends* of the curve `γ` over `[0, 1]` with the heights `η`: if `γ` is
an arc that returns to its marked point, that is, if its two ends are one point of `P`, this is
the exponent of the pair of its ends, of which the end `γ 0` is the higher when `η 1 < η 0` and
the end `γ 1` is the higher otherwise.  For a loop, and for an arc with two different ends, it
is `0`. -/
def IsQuantumBracelet.selfExponent (γ : ℝ → S) (η : ℝ → ℝ) : ℤ :=
  if γ 0 ∈ P ∧ γ 1 = γ 0 then
    if η 1 < η 0 then
      IsQuantumBracelet.endPairExponent o (γ 0) (IsQuantumBracelet.endGerm γ false)
        (IsQuantumBracelet.endGerm γ true)
    else
      IsQuantumBracelet.endPairExponent o (γ 0) (IsQuantumBracelet.endGerm γ true)
        (IsQuantumBracelet.endGerm γ false)
  else 0

open Classical in
/-- The *exponent of the ends* of the curve `γ` against the ends of the curve `γ'`, both over
`[0, 1]`, when `γ` lies above `γ'`: the sum, over the ends of `γ` and the ends of `γ'` that are
one point of `P`, of the exponents of these pairs of ends, the end of `γ` being the higher.  Two
curves without a common marked end have the exponent `0`.

For two arcs this is `-Λ`, for the number `Λ` of Muller of the pair of arcs, which counts a pair
of ends with the sign `1` when the end of the first arc is clockwise to the end of the second,
and for which `[x][y] = q ^ (Λ / 2) [x ∪ y]` (Muller, Proposition 6.3). -/
def IsQuantumBracelet.crossExponent (γ γ' : ℝ → S) : ℤ :=
  ∑ b : Bool, ∑ b' : Bool,
    if IsQuantumBracelet.endGerm γ b 0 ∈ P ∧
        IsQuantumBracelet.endGerm γ b 0 = IsQuantumBracelet.endGerm γ' b' 0 then
      IsQuantumBracelet.endPairExponent o (IsQuantumBracelet.endGerm γ b 0)
        (IsQuantumBracelet.endGerm γ b) (IsQuantumBracelet.endGerm γ' b')
    else 0

/-- The *exponent of Muller* of the product, in the order of their indices, of `k` curves with
the weights `a i`, where the curve of index `i` is parametrised by `γ i` and lifted at the
heights `η i`: every curve contributes its weight times the exponent of its own two ends, and
every pair of a curve `i` and a later curve `j` contributes `a i * a j` times the exponent of
the ends of the curve `i` against the ends of the curve `j`.

This is the signed number of the pairs of ends at one marked point in the tangle made of `a i`
parallel copies of the lift of every curve `i`, the copies of an earlier curve above the copies
of a later one: the pairs of ends of two copies of one curve cancel. -/
def IsQuantumBracelet.exponent {k : ℕ} (a : Fin k → ℤ) (γ : Fin k → ℝ → S)
    (η : Fin k → ℝ → ℝ) : ℤ :=
  ∑ i, (a i * IsQuantumBracelet.selfExponent o P (γ i) (η i) +
    ∑ j ∈ Finset.Ioi i, a i * a j * IsQuantumBracelet.crossExponent o P (γ i) (γ j))

open Classical in
/-- The element `y` of the skein algebra of the marked surface `(S, P)`, over `R` at `q`, is a
*product of the bracelet factors* of the weighted collection `μ` of curves, *with the exponent*
`n`: the curves of `μ` are listed once each, as `C 0, …, C (k - 1)` in some order, and `y` is
the product in this order of the elements `Brac_a(C i)`, where `a = μ (C i)`, the class
`⟨C i⟩` is the class of a `P`-tangle `T i` that is the vertical band over a parametrisation
`γ i` of `C i`, and

* `Brac_a(C) = T_a(⟨C⟩)` if `C` contains no marked point (a loop),
* `Brac_a(C) = ⟨C⟩ ^ a` if `C` contains a marked point (an arc),

and `n` is the exponent of Muller of this order and of these bands
(`Skein.MullerSkein.IsQuantumBracelet.exponent`).  Here `T_a` is the Chebyshev polynomial with
`T_0 = 2`, `T_1 = z`, `T_(n+1) = z T_n - T_(n-1)`, which is `Polynomial.Chebyshev.C R a`.  The
only such product of the empty collection is `1`, with the exponent `0`.  The collection need
not be an integer lamination. -/
def IsQuantumBracelet.IsProduct (R : Type*) [CommRing R] (q : Rˣ) (μ : Set S →₀ ℕ) (n : ℤ)
    (y : MullerSkein o P R q) : Prop :=
  ∃ (k : ℕ) (C : Fin k → Set S) (γ : Fin k → ℝ → S) (η : Fin k → ℝ → ℝ) (r : Fin k → ℝ)
    (T : Fin k → MarkedTangle I P),
    (List.ofFn C).Perm μ.support.toList ∧
    (∀ i, γ i '' Set.Icc 0 1 = C i ∧
      IsQuantumBracelet.IsBandOver (T i) (γ i) (η i) (r i)) ∧
    n = IsQuantumBracelet.exponent o P (fun i => (μ (C i) : ℤ)) γ η ∧
    y = (List.ofFn fun i =>
      if C i ∩ P = ∅ then
        Polynomial.aeval (mk o P R q (T i)) (Polynomial.Chebyshev.C R (μ (C i)))
      else mk o P R q (T i) ^ μ (C i)).prod

/-- The element `x` of the skein algebra of the marked surface `(S, P)`, over `R` at `q`, is the
*quantum bracelet* of the integer lamination `μ`: `S` is a surface, the marked points are
finitely many and lie on the boundary of `S`, the weighted collection `μ` of curves is an
integer lamination of `(S, P)`, its curves have a product of bracelet factors, and
`x = q ^ m • y` for every product `y`, over the curves `C` of `μ` taken once each in any order,
of the elements `Brac_a(C)`, with `a = μ C` the weight of `C` and

* `Brac_a(C) = T_a(⟨C⟩)` if `C` is a loop: it contains no marked point,
* `Brac_a(C) = ⟨C⟩ ^ a` if `C` is an arc: it contains a marked point,

where the exponent `n` of Muller of the product `y` is `2 m` or `2 m + 1`.  Here `⟨C⟩` is the
class of any `P`-tangle that is the vertical band over a parametrisation of `C`, and `T_a` is
the Chebyshev polynomial with `T_0 = 2`, `T_1 = z`, `T_(n+1) = z T_n - T_(n-1)`.

The exponent `n` counts, with signs, the pairs of ends at one marked point in the tangle of the
product, in which an arc of weight `a` is present in `a` parallel copies.  Exchanging the
heights of two such ends multiplies the class of the tangle by `q` or by `q⁻¹` and changes `n`
by `2` in the opposite sense.  So `q ^ (n / 2) • y` is the class of Muller of the diagram of
`μ` with all ends at a marked point at one height, which needs a square root of `q` when `n` is
odd.  The source takes the skein algebra over `ℤ[q^±]`, where `q` has no square root: the
quantum bracelet `x` is the class of Muller when `n` is even, and when `n` is odd, where that
class is not defined over such a ring, it is `q ^ ((n - 1) / 2) • y`, which is `q ^ (-1 / 2)`
times the class wherever `q` has a square root.

No order of the curves and no band over a curve is chosen: `x` is the common value of
`q ^ m • y` over all the products `y`, so a lamination has at most one quantum bracelet.  The
quantum bracelet of the empty lamination is `1`, and a collection that is no integer lamination
has none.

See more: thurston-positive-basis-skein p.6
See more: muller-skein-cluster-marked-surfaces p.14
See more: muller-skein-cluster-marked-surfaces p.23
Convention: the source's ring `ℤ[q^±]` (p. 6) has no `q ^ (1/2)`, so Muller's class `q ^ (n/2)` times the product of the factors, arcs (the curves through a marked point) as powers, is defined for `n` even only; the bracelet is that class, and for `n` odd the default `q ^ ((n-1)/2)` times the product. -/
def IsQuantumBracelet (R : Type*) [CommRing R] (q : Rˣ) (μ : Set S →₀ ℕ)
    (x : MullerSkein o P R q) : Prop :=
  (Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S) ∧
    MarkedSurface.IsIntegerLamination P μ ∧
    (∃ (n : ℤ) (y : MullerSkein o P R q), IsQuantumBracelet.IsProduct o P R q μ n y) ∧
    ∀ (n m : ℤ) (y : MullerSkein o P R q), IsQuantumBracelet.IsProduct o P R q μ n y →
      n = m + m ∨ n = 1 + m + m → x = ((q ^ m : Rˣ) : R) • y

/-- The element `x` of the skein algebra of the marked surface `(S, P)`, over `R` at the
parameter `q = v ^ 2`, is the *class of Muller of the bracelet* of the integer lamination `μ`:
`S` has dimension two and the marked points are finitely many points of its boundary, as in a
marked surface of Muller, the weighted collection `μ` of curves is an integer lamination of
`(S, P)`, its curves have a product of bracelet factors, and `x = v ^ n • y` for every product
`y`, over the curves `C` of `μ` taken once each in any order, of the elements `Brac_a(C)`, with
`a = μ C` the weight of `C` and

* `Brac_a(C) = T_a(⟨C⟩)` if `C` is a loop: it contains no marked point,
* `Brac_a(C) = ⟨C⟩ ^ a` if `C` is an arc: it contains a marked point,

where `n` is the exponent of Muller of the product `y`.  Here `⟨C⟩` is the class of any
`P`-tangle that is the vertical band over a parametrisation of `C`, and `T_a` is the Chebyshev
polynomial with `T_0 = 2`, `T_1 = z`, `T_(n+1) = z T_n - T_(n-1)`.

The unit `v` is a square root of the parameter of the skein algebra.  The class of Muller of a
diagram with all ends at a marked point at one height is `v` times the class of the tangle in
which one end of a pair is raised above the other, if the raised end is counterclockwise of the
other, and `v⁻¹` times it if the raised end is clockwise of the other.  So `x` is the class of
the simple diagram of `μ`, in which an arc of weight `a` is present in `a` parallel copies and
all ends are simultaneous, with `T_a` of a loop in the place of `a` parallel loops.  For arcs
`x_1, …, x_k` with the weights `α_i` this is the formula
`[Δ^α] = q ^ (-1/2 ∑_{i<j} Λ_ij α_i α_j) [x_1] ^ α_1 ⋯ [x_k] ^ α_k` of Muller
(Proposition 6.4).

As the marked points are finitely many, two ends over distinct marked points stay apart, and
only ends over one marked point enter `n`.  A higher-dimensional manifold, or a surface with a
whole interval of marked points, has no class.

No order of the curves and no band over a curve is chosen: `x` is the common value of
`v ^ n • y` over all the products `y`, so a lamination has at most one class.  The class of the
empty lamination is `1`, and a collection that is no integer lamination has none.

See more: muller-skein-cluster-marked-surfaces p.14
See more: muller-skein-cluster-marked-surfaces p.23
See more: thurston-positive-basis-skein p.6
Convention: `v` is Muller's `q ^ (1/2)`, the algebra is at `q = v ^ 2`; the class is `v ^ n` times the ordered product of `T_a(⟨C⟩)` for a loop and `⟨C⟩ ^ a` for an arc `C` of weight `a`, the same in every order; `n` is Muller's signed count of pairs of ends at one marked point; an arc is a curve through one. -/
def IsBraceletClass (R : Type*) [CommRing R] (v : Rˣ) (μ : Set S →₀ ℕ)
    (x : MullerSkein o P R (v ^ 2)) : Prop :=
  (Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S) ∧
    MarkedSurface.IsIntegerLamination P μ ∧
    (∃ (n : ℤ) (y : MullerSkein o P R (v ^ 2)),
      IsQuantumBracelet.IsProduct o P R (v ^ 2) μ n y) ∧
    ∀ (n : ℤ) (y : MullerSkein o P R (v ^ 2)),
      IsQuantumBracelet.IsProduct o P R (v ^ 2) μ n y → x = ((v ^ n : Rˣ) : R) • y

end MullerSkein

end Skein
