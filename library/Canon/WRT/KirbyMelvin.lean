/-
The normalisation of Kirby and Melvin of the invariant of Witten, Reshetikhin and Turaev.
-/
import Canon.WRT.WittenRoot

/-!
# The invariant of Witten, Reshetikhin and Turaev in the normalisation of Kirby and Melvin

Kirby and Melvin write the `sl₂` invariant of level `r ≥ 3` of a closed connected oriented
3-manifold `M`, given by surgery on a framed link `L` with `n` components whose linking matrix `B`
has signature `σ`, as `τ_r(M) = b ^ n * c ^ σ * ∑_k [k] J_{L,k}`, with `b = √(2/r) sin(π/r)`,
`c = exp(-3πi(r-2)/(4r))` and `q = exp(2πi/r)`.  The sums of the unknots with framing `±1` are
`1 / (b * c ^ (±1))`, so `τ_r(M)` is `b` to the power the nullity `n - rank B` of the linking
matrix times the quotient of the sum of `L` by the sums of these unknots, one for each positive
and each negative eigenvalue of `B`.  That quotient is the number `WRT.diagramInvariant` of a
diagram of `L`.  In this normalisation the 3-sphere has the value `1` and `S¹ × S²` has the value
`1 / b = √(r/2) / sin(π/r)`.

Like the invariant `τ` of `WRT.IsValue` it is defined here as a relation: a number is a value of
`τ_r(M)` when the surgery formula gives it on some surgery diagram of `M`.  Witten's
normalisation `WRT.IsWittenValue` is the quotient of this one by its value on `S¹ × S²`.

## Main definitions

* `WRT.IsKirbyMelvinValue.diagramValue r D o f`: the number that the surgery formula gives on
  the framed diagram `(D, f)` in the normalisation of Kirby and Melvin.
* `WRT.IsKirbyMelvinValue r M o t`: the number `t` is a value of `τ_r(M)` in the normalisation of
  Kirby and Melvin.
-/

open scoped Manifold ContDiff

namespace WRT

/-- The number that the surgery formula gives in the normalisation of Kirby and Melvin on the
framed link diagram `(D, f)`, with the orientation `o` of the code, at the level `r`:

`b ^ (n - rank B) * τ(D, f)`, where `b = √(2/r) sin(π/r)`,

`n` is the number of components of the diagram, `B` is its linking matrix and `τ(D, f)` is the
number `WRT.diagramInvariant` of the diagram at the Kauffman bracket variable `WRT.wittenRoot r`.
The exponent `n - rank B` is the nullity of the linking matrix, the first Betti number of the
manifold obtained by surgery. -/
noncomputable def IsKirbyMelvinValue.diagramValue (r : ℕ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) : ℂ :=
  ((√(2 / r) * Real.sin (Real.pi / r) : ℝ) : ℂ) ^
      (Fintype.card D.Component - ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).rank) *
    diagramInvariant (wittenRoot r) r D o f

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The number `t` is a value of the quantum `SU(2)` invariant `τ_r(M)` of Witten, Reshetikhin
and Turaev of the oriented 3-manifold `(M, o)` at `q = exp(2πi/r)`, for a level `r ≥ 3`, **in
the normalisation of Kirby and Melvin**, in which the 3-sphere has the value `1` and `S¹ × S²`
has the value `√(r/2) / sin(π/r)`.

The values are computed on the surgery diagrams `(D, f)` of `(M, o)`: such a diagram, with `n`
components and linking matrix `B`, gives the value `b ^ (n - rank B) * τ(D, f)`, where
`b = √(2/r) sin(π/r)` and `τ(D, f)` is the number `WRT.diagramInvariant` of the diagram at the
Kauffman bracket variable `WRT.wittenRoot r`, that is, with `q^{1/4} = exp(πi/(2r))`.  For a
diagram of a knot `K` with positive framing this is the quotient of the sum over the colours of
`K` by that of the unknot with framing `1`.

See more: ohtsuki-problems-invariants p.99 ; ohtsuki-problems-invariants p.108
Convention: a relation, as independence of the diagram is a theorem; the source gives the formula for a knot with positive framing, `r ≥ 3`, and refers to Kirby and Melvin, whose `b ^ n * c ^ σ` times the sum over the colours is `b ^ (n - rank B)` times `WRT.diagramInvariant`; no value for `r < 3`. -/
def IsKirbyMelvinValue (r : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (o : Manifold.Orientation I M) (t : ℂ) : Prop :=
  3 ≤ r ∧ ∃ (D : Diagram.PD) (o' : D.Orientation) (f : D.Component → ℤ),
    IsSurgeryDiagram D o' f M o ∧ t = IsKirbyMelvinValue.diagramValue r D o' f

end WRT
