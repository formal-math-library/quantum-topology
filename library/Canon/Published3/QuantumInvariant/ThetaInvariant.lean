/-
The quantum invariants θ_p of Blanchet, Habegger, Masbaum and Vogel of closed oriented 3-manifolds.
-/
import Canon.WRT.Invariant

/-!
# The invariants `θ_p`

For every `p ≥ 3` the Kauffman bracket at a root of unity of order `2p` gives an invariant `θ_p` of
closed oriented 3-manifolds with the value `1` on the 3-sphere.  For even `p` it is the invariant
of the `SU(2)` theory, `WRT.IsValue`, and for odd `p` that of the `SO(3)` theory,
`WRT.IsSO3PairValue` without a link.

## Main definitions

* `Published3.IsThetaValue p A M oM z`: the number `z` is a value of `θ_p` on `(M, oM)`.
-/

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The number `z` is a value of the invariant `θ_p` of Blanchet, Habegger, Masbaum and Vogel, for
`p ≥ 3` and a primitive `2p`-th root of unity `A`, on the oriented 3-manifold `(M, oM)`:

`θ_p(M) = ⟨Ω_p, …, Ω_p⟩_L / (⟨Ω_p⟩_{U₊} ^ b₊ ⟨Ω_p⟩_{U₋} ^ b₋)`

for a framed link `L` in the 3-sphere on which surgery gives `(M, oM)`.  The brackets are Kauffman
brackets at `A` of framed links all of whose components are coloured by
`Ω_p = ∑_{i=0}^{n-1} ⟨e_i⟩ e_i`, where `n` is the integral part of `(p - 1) / 2`.  The unknots `U₊`
and `U₋` have framing `1` and `-1`, and `b₊` and `b₋` are the numbers of positive and of negative
eigenvalues of the linking matrix of `L`.

This is the formula of `WRT.IsValue` with `n` colours, and its level is `n + 1`, the integral part
of `(p + 1) / 2`.

See more: habiro-unified-wrt p.37
See more: detcherry-kalfagianni-sikora-small-manifolds p.9
Convention: `p = 2r` is the first source's formula, with `A` of order `4r`, and odd `p = N` is the second's, without a link; a relation, as independence of `L` is a theorem; no value unless `p ≥ 3` and `A` has order `2p`. -/
def IsThetaValue (p : ℕ) (A : ℂˣ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (oM : Manifold.Orientation I M) (z : ℂ) : Prop :=
  3 ≤ p ∧ IsPrimitiveRoot A (2 * p) ∧ WRT.IsValue ((p + 1) / 2) A M oM z

end Published3
