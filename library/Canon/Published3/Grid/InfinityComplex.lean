/-
The complex CFK^∞ of a grid diagram and the invariant Υ.
-/
import Canon.Grid.Grading
import Canon.Grid.Rect
import Canon.Grid.State
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The complex `CFK^∞` of a grid diagram

Inverting the variables of the grid complex `C⁻(G)` of a grid diagram `G` gives the complex
`CFK^∞(G)`.  Its basis over the field with two elements is made of the monomials
`U₁^{m₁} ⋯ Uₙ^{mₙ} · x`, where `x` is a grid state and the exponents are integers of any sign; the
monomial is recorded as the pair `(x, m)`.  It has the algebraic filtration level
`i = -(m₁ + ⋯ + mₙ)` and the Alexander filtration level `j = A(x) + i`.

The homology of `CFK^∞(G)` has one nonzero class in the Maslov grading zero.  The invariant `Υ` of a
knot is read off from the half-planes `(t / 2) j + (1 - t / 2) i ≤ s` in which this class has a
representative: `Υ(t) = -2 ν(t)` for the least such `s = ν(t)`.

## Main definitions

* `Published3.Grid.infinityDifferential G`: the differential of `CFK^∞(G)`.
* `Published3.Grid.IsRepresentedBelow G t s`: the nonzero class in Maslov grading zero has a
  representative in the half-plane `(t / 2) j + (1 - t / 2) i ≤ s`.
* `Published3.Grid.upsilon G t`: the value `Υ(t)`.
-/

namespace Published3

namespace Grid

variable {n : ℕ}

/-- The differential of the complex **`CFK^∞(G)`** of a grid diagram `G` over the field with two
elements, the grid complex `C⁻(G)` with all its variables inverted.  The basis element `(x, m)` is
the monomial `U₁^{m₁} ⋯ Uₙ^{mₙ} · x` with integral exponents.  It is taken to the sum, over all
empty rectangles `r` that start at `x`, of the monomials `(y, m + O(r))`, where `y` is the grid
state at which `r` ends and `O_i(r)` is the number of times that the `O` of the column `i` appears
in `r`.

See more: oss-concordance-homomorphisms-knot p.16
See more: most-combinatorial-link-floer p.3
Convention: each O of the grid diagram has a variable of its own, and all of them are inverted; the source, whose diagram has one basepoint of this kind, inverts U. -/
noncomputable def infinityDifferential (G : Grid.Diagram n) :
    (Grid.State n × (Fin n → ℤ) →₀ ZMod 2) →ₗ[ZMod 2] (Grid.State n × (Fin n → ℤ) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun g =>
    ∑ r : Grid.EmptyRectB n with r.src = g.1,
      Finsupp.single (r.tgt, g.2 + fun i => r.rect.chain (i, G.O i)) 1

/-- The number `(t / 2) j + (1 - t / 2) i` of the monomial `(x, m)`, where `i = -(m₁ + ⋯ + mₙ)` is
its algebraic and `j = A(x) + i` its Alexander filtration level. -/
noncomputable def halfPlaneLevel (G : Grid.Diagram n) (t : ℝ) (g : Grid.State n × (Fin n → ℤ)) :
    ℝ :=
  t / 2 * (((∑ c, G.alexander g.1 c : ℚ) : ℝ) - (∑ i, g.2 i : ℤ)) +
    (1 - t / 2) * -(∑ i, g.2 i : ℤ)

/-- The homology class in Maslov grading zero of the complex `CFK^∞(G)` of the grid diagram `G` of a
knot has a **representative in the half-plane** `(t / 2) j + (1 - t / 2) i ≤ s`, where `i` is the
algebraic and `j` the Alexander filtration level: some cycle, a sum of monomials of Maslov grading
zero in this half-plane, is not a boundary of `CFK^∞(G)`. -/
def IsRepresentedBelow (G : Grid.Diagram n) (t s : ℝ) : Prop :=
  ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {g : Grid.State n × (Fin n → ℤ) |
      G.maslov g.1 - 2 * ∑ i, g.2 i = 0 ∧ halfPlaneLevel G t g ≤ s},
    infinityDifferential G c = 0 ∧ c ∉ LinearMap.range (infinityDifferential G)

/-- The value **`Υ(t)`** of the invariant of Ozsváth, Stipsicz and Szabó for the knot with the grid
diagram `G`: it is `-2 ν(t)`, where `ν(t)` is the least number `s` such that the nonzero class of
`CFK^∞(G)` in Maslov grading zero has a representative in the half-plane
`(t / 2) j + (1 - t / 2) i ≤ s`.

See more: oss-concordance-homomorphisms-knot p.9
See more: oss-concordance-homomorphisms-knot p.16
Convention: the half-planes are Livingston's form of the source's `t`-modified complex, in which `Υ(t)` is the greatest grading of a class that is not torsion; `t` is any real number; for a link the Alexander filtration level is the sum of those of the components. -/
noncomputable def upsilon (G : Grid.Diagram n) (t : ℝ) : ℝ :=
  -2 * sInf {s | IsRepresentedBelow G t s}

end Grid

end Published3
