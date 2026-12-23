/-
The filtration of the skein module of a marked surface by an arc, and its degree.
-/
import Canon.Skein.TangleRelations
import Mathlib.Data.Set.Card
import Mathlib.Order.WithBot

/-!
# The filtration of a skein module by an arc

Let `(Σ, P)` be a marked surface and `α` an arc properly embedded in `Σ`, with its end points on
the boundary and away from `P`.  The points of the thickened surface over `α` form a disc
`D_α`, which a relative framed link of `(Σ, P)` meets in a number of points.  Lê filters the
skein module of `(Σ, P)` by this number: the submodule `F_k^α` is spanned by the relative framed
links that meet `D_α` in at most `k` points, and the degree `fil_α(x)` of a non-zero element `x`
is the least `k` such that `x` lies in `F_k^α`.

## Main definitions

* `Skein.arcFiltrationDegree o P R A α x`: the degree `fil_α(x)`, an element of `WithBot ℕ∞`.
* `Skein.arcFiltrationDegree.filtration o P R A α k`: the submodule `F_k^α` of the skein module.
* `Skein.arcFiltrationDegree.IsCore T K`: the curve `K` is a core of the tangle `T`, the union
  of the centre lines `Skein.arcFiltrationDegree.bandCore c a` of its bands.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The centre lines of the bands parametrised by the maps `c i` and `a j`: the closed curves
`t ↦ c i (t, 0)` of the annuli and the arcs `t ↦ a j (t, 0)`, `0 ≤ t ≤ 1`, of the rectangles.
The bands are a framing of these curves. -/
def arcFiltrationDegree.bandCore {M : Type*} {n m : ℕ} (c : Fin n → ℝ × ℝ → M)
    (a : Fin m → ℝ × ℝ → M) : Set M :=
  {p | (∃ i t, c i (t, 0) = p) ∨ ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, a j (t, 0) = p}

section Core

variable {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- The subset `K` of the thickened surface `S × ℝ` is a *core* of the boundary tangle `T`: for
some parametrisation of `T` by bands, `K` is the union of the centre lines of the bands.  A core
is a compact one-dimensional submanifold of which the tangle is a framing: the tangle is the
framed curve `K`.  A tangle has many cores, one for each parametrisation, and each of them can
be taken as its underlying curve. -/
def arcFiltrationDegree.IsCore (T : StatedTangle I X L) (K : Set (S × ℝ)) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
    IsTangleParam I X c a ∧ T.1.1 = bandSystemSet c a ∧ K = arcFiltrationDegree.bandCore c a

end Core

variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

/-- The term `F_k^α` of the filtration by the arc `α` of the skein module of the marked surface
`(S, P)`, over the commutative ring `R` at the unit `A`: the submodule spanned by the classes of
the relative framed links that meet the disc `D_α` over `α` in at most `k` points.  Here a
relative framed link is a tangle of the thickened surface `S × ℝ` with its ends over `P` and
without states, the disc `D_α = α × ℝ` is the set of points of the thickened surface over `α`,
and the tangle meets it in at most `k` points when one of its cores does
(`Skein.arcFiltrationDegree.IsCore`): the points counted are points of the curve in the
thickened surface, not of its projection to `S`.  These submodules grow with `k`. -/
def arcFiltrationDegree.filtration (o : Manifold.Orientation I S) (P : Set S) (R : Type*)
    [CommRing R] (A : Rˣ) (α : Set S) (k : ℕ) : Submodule R (TangleSkein o P Unit R A) :=
  Submodule.span R {x | ∃ (T : StatedTangle I P Unit) (K : Set (S × ℝ)),
    arcFiltrationDegree.IsCore T K ∧ (K ∩ Prod.fst ⁻¹' α).encard ≤ k ∧
      x = TangleSkein.mk o P Unit R A T}

open Classical in
/-- The **filtration degree** `fil_α(x)` of an element `x` of the skein module of the marked
surface `(S, P)` with respect to the arc `α`, after Lê.  The skein module is
`Skein.TangleSkein o P Unit R A`, over the commutative ring `R` at the unit `A`: it is spanned
by the isotopy classes of the relative framed links of `(S, P)`, the framed links and framed
tangles of the thickened surface `S × ℝ` whose end points lie over the marked points `P`,
subject to the skein relation `L = A L₊ + A⁻¹ L₋` of a crossing and its two smoothings and to
the relation `L ⊔ U = -(A² + A⁻²) L` of a trivial loop.  The disc over the arc is
`D_α = α × ℝ`, the set of points of the thickened surface over `α`.  For a natural number `k`,
the submodule `F_k^α` (`Skein.arcFiltrationDegree.filtration`) is spanned by the classes of the
relative framed links that meet `D_α` in at most `k` points; the points counted are those of
the link, a curve in the thickened surface, so two points of the link at different heights over
one point of `α` count twice.

The degree of `0` is `-∞`, the bottom element `⊥`.  The degree of `x ≠ 0` is the least `k` such
that `x` lies in `F_k^α`; so it is `k` exactly when `x` lies in `F_k^α` and not in
`F_{k-1}^α`, with `F_{-1}^α = 0`.  It is `⊤` when `x` lies in no `F_k^α`.

See more: le-roots-of-unity p.7
Convention: the thickened surface is `S × ℝ` and the disc over the arc is `α × ℝ`; `α` is any subset of `S`, `P` any set of points, `S` any oriented manifold; `R` is any commutative ring and `A` a unit, the source's Laurent polynomials over `ℂ` and `t`; the degree is `⊤` for an element in no `F_k^α`. -/
def arcFiltrationDegree (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R]
    (A : Rˣ) (α : Set S) (x : TangleSkein o P Unit R A) : WithBot ℕ∞ :=
  if x = 0 then ⊥
  else ((⨅ k : ℕ, ⨅ _ : x ∈ arcFiltrationDegree.filtration o P R A α k, (k : ℕ∞) : ℕ∞) :
    WithBot ℕ∞)

end Skein
