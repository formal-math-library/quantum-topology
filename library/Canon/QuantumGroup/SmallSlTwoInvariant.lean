/-
The SO(3) invariant of Witten, Reshetikhin and Turaev from the small quantum group of sl₂.
-/
import Canon.Hennings.BottomTangle
import Canon.QuantumGroup.SmallSlTwo

/-!
# The SO(3) invariant from the universal invariant of `u_ζ(sl₂)`

For a complex root of unity `ζ` of odd order `ℓ > 1`, a surgery presentation of a closed oriented
3-manifold by a bottom tangle gives the number obtained by evaluating the universal invariant of
`u_ζ(sl₂)` in every component by the quantum trace in `ω = ∑ [2i + 1] V_{2i}`, normalised by the
values on the unknots with framing `±1`.  This is the formula of the Hennings invariant
`Hennings.surgeryValue` with the quantum trace in the place of the integral.

## Main definitions

* `QuantumGroup.SmallSlTwo.wrtSurgeryValue ζ ℓ w f`: the formula on one presentation, over any
  field.
* `QuantumGroup.SmallSlTwo.IsWRTValue ζ ℓ M o τ`: the number `τ` is a value of `τ_ζ` of `(M, o)`.
-/

open scoped Manifold ContDiff

namespace QuantumGroup

namespace SmallSlTwo

/-- The formula of `τ_ζ` on one presentation, over a field with a primitive `ℓ`-th root of unity:
`Hennings.surgeryValue` with `tr_q^ω` in the place of the integral. -/
noncomputable def wrtSurgeryValue {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ) [Fact (Odd ℓ)]
    [Fact (IsPrimitiveRoot (ζ : k) ℓ)] (w : List (List Diagram.Elementary)) {n : ℕ}
    (f : Fin n → ℤ) : k :=
  Hennings.surgeryValue k (rMatrix ζ ℓ) (ribbonElement ζ ℓ) (omegaTrace ζ ℓ) w f

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The number `τ` is a value of the SO(3) invariant `τ_ζ` of Witten, Reshetikhin and Turaev of
the oriented 3-manifold `(M, o)`, for a complex root of unity `ζ` of odd order `ℓ > 1`: the
manifold is obtained from the 3-sphere by surgery along the closure `L` of a framed bottom
tangle `T`, and, with `r` the ribbon element of `u_ζ(sl₂)`,

`τ = (tr_q^ω ⊗ ⋯ ⊗ tr_q^ω)(J_T) / (tr_q^ω(r⁻¹)^σ₊ tr_q^ω(r)^σ₋)`,

`σ₊`, `σ₋` being the numbers of positive and of negative eigenvalues of the linking matrix of `L`.
The 3-sphere has the value `1`.

See more: cks-relation-between-wrt p.4
Convention: a relation, as independence of the presentation is a theorem; a framed tangle is a 0-framed one with its framings `fᵢ`, which multiply the factors of `J_T` by `r^(-fᵢ)`; no value unless both normalising numbers are non-zero and `ℓ > 1`. -/
def IsWRTValue (ζ : ℂˣ) (ℓ : ℕ) [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : ℂ) ℓ)] (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (τ : ℂ) : Prop :=
  1 < ℓ ∧ omegaTrace ζ ℓ (ribbonElement ζ ℓ) ≠ 0 ∧
    omegaTrace ζ ℓ (Ring.inverse (ribbonElement ζ ℓ)) ≠ 0 ∧
    ∃ (n : ℕ) (w : List (List Diagram.Elementary)) (f : Fin n → ℤ),
      Hennings.IsPresentation w f M o ∧ wrtSurgeryValue ζ ℓ w f = τ

end SmallSlTwo

end QuantumGroup
