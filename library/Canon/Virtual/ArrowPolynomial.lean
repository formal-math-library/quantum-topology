/-
The arrow polynomial of Dye and Kauffman and the bracket of a virtual link diagram.
-/
import Canon.Virtual.CuspReduction
import Canon.Virtual.OrientedDiagram
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Data.PNat.Defs

/-!
# The arrow polynomial

In a state of an oriented virtual link diagram each classical crossing is smoothed, and a
smoothing against the orientation leaves a cusp on each of its two arcs.  The arrow polynomial
records, besides the number of loops, the arrow numbers of the loops.

## Main definitions

* `Virtual.LinkDiagram.bracket`: the Kauffman bracket of a virtual link diagram, by default with
  `⟨○⟩ = 1`.
* `Virtual.OrientedDiagram.normalizedBracket`: the normalised bracket `f`.
* `Virtual.OrientedDiagram.arrowBracket`: the unnormalised arrow polynomial `⟨K⟩_A`.
* `Virtual.OrientedDiagram.arrowPolynomial`: the arrow polynomial `W(K)`.
* `Virtual.kDegree`: the maximal `k`-degree.

The ring `ℤ[A, A⁻¹][K₁, K₂, …]` is `MvPolynomial ℕ+ ℤ[T;T⁻¹]`, with `A = T 1` and `K_i` the variable
`MvPolynomial.X i`, `i ≥ 1`.
-/

open LaurentPolynomial

namespace Virtual

/-- The value of a loop with arrow number `n`: `K_n`, with `K_0 = 1`. -/
noncomputable def loopValue (n : ℕ) : MvPolynomial ℕ+ ℤ[T;T⁻¹] :=
  if h : 0 < n then MvPolynomial.X ⟨n, h⟩ else 1

/-- The value `d = -A² - A⁻²`. -/
noncomputable def delta : ℤ[T;T⁻¹] := -T 2 - T (-2)

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The power of `A` of a state: the number of `A`-smoothings less that of `B`-smoothings. -/
def stateExponent (s : D.State) : ℤ :=
  ((Finset.univ.filter fun c => s c = false).card : ℤ) -
    (Finset.univ.filter fun c => s c = true).card

/-- The Kauffman bracket of a virtual link diagram in its two normalisations.  Unreduced, with
`reduced = false`, it is `∑_S A^(α - β) d^|S|`, the sum over the choices of a smoothing at each
classical crossing, `|S|` counting the closed curves, which pass straight through virtual crossings;
`d = -A² - A⁻²`, the value of a circle.  Reduced, which is the default, it is that sum divided by
`d`, so that `⟨○⟩ = 1`: `⟨D⟩ = ∑_S A^(α - β) d^(|S| - 1)`.  At a classical crossing it is `A` times
the bracket of the `A`-smoothing plus `A⁻¹` times that of the `B`-smoothing, and a disjoint circle
multiplies the bracket of a non-empty diagram by `d`.  On classical diagrams the two are
`LinkPoly.kauffmanBracket` and `LinkPoly.unitCircleBracket`.

See more: dye-kauffman-virtual-crossing-number p.1
See more: dfkls-jones-polynomial-graphs p.9
See more: sawollek-alexander-conway-polynomials p.3
Convention: unreduced, a state with c curves carries d^c; reduced, it is the bracket with ⟨○⟩ = 1 of the passages, so a state with c curves carries d^(c - 1); d times it is the bracket with d^c. On the diagram with no curve, outside the source's domain, the exponent is truncated to 0 and the bracket is 1. -/
noncomputable def bracket (reduced : Bool := true) : ℤ[T;T⁻¹] :=
  ∑ s : D.State, T (D.stateExponent s) *
    delta ^ (D.numCircles s - match reduced with | true => 1 | false => 0)

end LinkDiagram

namespace OrientedDiagram

variable (X : OrientedDiagram)

/-- The normalising factor `(-A³)^(-w)`, a power of the unit `-A³`. -/
noncomputable def writheFactor : ℤ[T;T⁻¹] :=
  (((-(isUnit_T (R := ℤ) 3).unit) ^ (-X.writhe) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])

/-- The normalised bracket `f(K) = (-A³)^(-w(K)) ⟨K⟩` of an oriented virtual link diagram, with
`⟨K⟩` normalised by `⟨○⟩ = 1`.

See more: standard textbooks
Convention: `⟨K⟩` is the reduced bracket, the one with `d^c` divided by `d`, so that `f(○) = 1` -/
noncomputable def normalizedBracket : ℤ[T;T⁻¹] :=
  X.writheFactor * X.bracket

/-- One step along a loop of the state `s`: from a dart along its arc to the dart `e` at the other
end, and from there along the smoothing. -/
def loopStep (s : X.State) : Equiv.Perm X.code.Dart :=
  X.smoothPerm s * X.code.edgePerm

/-- The dart `x` is on the loop through `d`, in either direction of travel. -/
def OnSameLoop (s : X.State) (d x : X.code.Dart) : Prop :=
  (X.loopStep s).SameCycle d x ∨ (X.loopStep s).SameCycle d (X.code.edge x)

instance (s : X.State) (d x : X.code.Dart) : Decidable (X.OnSameLoop s d x) := by
  unfold OnSameLoop; infer_instance

/-- One dart for each loop that meets a crossing: the dart of least position `4 c + i` among the
darts `(c, i)` on it.  The loop is followed from this dart along its arc. -/
def loopBases (s : X.State) : Finset X.code.Dart :=
  Finset.univ.filter fun d =>
    ∀ x, X.OnSameLoop s d x → 4 * d.1.val + d.2.val ≤ 4 * x.1.val + x.2.val

/-- The cusps met along the loop of the state `s` from the dart `d`, by their sides, `true` for
the left.  A loop arriving at the dart `e` leaves at its partner under the smoothing; there is a
cusp where both of these darts point into, or both out of, the crossing, and it points into the
region between the two arcs of the smoothing, on the left exactly if the partner is the next dart
counterclockwise. -/
def cuspSides (s : X.State) (d : X.code.Dart) : List Bool :=
  let steps := (Finset.univ.filter fun x => (X.loopStep s).SameCycle d x).card
  (((List.range steps).map fun k => X.code.edge ((X.loopStep s)^[k] d)).filter fun e =>
      X.orientation.out (X.smooth s e) == X.orientation.out e).map
    fun e => X.smooth s e == X.code.rot e

/-- The value `⟨S⟩` of a state: the product over its loops of `K_n`, `n` the arrow number of the
loop and `K_0 = 1`.  A loop without crossings has no cusp and contributes 1. -/
noncomputable def stateValue (s : X.State) : MvPolynomial ℕ+ ℤ[T;T⁻¹] :=
  ∏ d ∈ X.loopBases s, loopValue (arrowNumber (X.cuspSides s d))

/-- The unnormalised arrow polynomial `⟨K⟩_A = ∑_S A^(α - β) d^(|S| - 1) ⟨S⟩` in
`ℤ[A, A⁻¹][K₁, K₂, …]`.  A state chooses the `A`- or the `B`-smoothing at each classical
crossing and leaves virtual crossings alone; `|S|` is its number of loops and `d = -A² - A⁻²`.
A smoothing against the orientation carries a cusp on each arc, pointing into the region between
them, and `⟨S⟩` is the product of `K_n` over the loops, `n` the arrow number and `K_0 = 1`.

See more: dye-kauffman-virtual-crossing-number p.1
See more: dye-kauffman-virtual-crossing-number p.2
Convention: on the diagram with no curve, outside the source's domain, the exponent of `d` is truncated to 0. -/
noncomputable def arrowBracket : MvPolynomial ℕ+ ℤ[T;T⁻¹] :=
  ∑ s : X.State,
    MvPolynomial.C (T (X.stateExponent s) * delta ^ (X.numCircles s - 1)) * X.stateValue s

/-- The normalised arrow polynomial `W(K) = (-A³)^(-w(K)) ⟨K⟩_A`.

See more: dye-kauffman-virtual-crossing-number p.4 -/
noncomputable def arrowPolynomial : MvPolynomial ℕ+ ℤ[T;T⁻¹] :=
  MvPolynomial.C X.writheFactor * X.arrowBracket

end OrientedDiagram

/-- The maximal `k`-degree of an element of `ℤ[A, A⁻¹][K₁, K₂, …]`: the largest
`1 j₁ + 2 j₂ + ⋯` over the monomials `K₁^j₁ K₂^j₂ ⋯` with non-zero coefficient, and 0 if there
is none.

See more: dye-kauffman-virtual-crossing-number p.4
Convention: the zero polynomial, which has no summand and is outside the source's domain, gets degree 0, as does a polynomial with no variable. -/
noncomputable def kDegree (p : MvPolynomial ℕ+ ℤ[T;T⁻¹]) : ℕ :=
  MvPolynomial.weightedTotalDegree (fun i : ℕ+ => (i : ℕ)) p

end Virtual
