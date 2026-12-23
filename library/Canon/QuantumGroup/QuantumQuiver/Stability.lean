/-
Stable points of the framed representation space of a quiver.
-/
import Canon.QuantumGroup.QuantumQuiver.Framed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# `θ`-stable representations

A point of `M_fr(Q, d)°` is a representation of the doubled quiver.  For a character
`θ = ∏ det ^ θ_v` of `GL_d` its stability is King's condition on subrepresentations.

## Main definitions

* `QuantumGroup.FramedCoordinateRing.IsStablePoint θ x`: the point `x` is `θ`-stable.
-/

noncomputable section

universe u v

namespace QuantumGroup

open SourceTargetQuiver

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ}

/-- A point `x` of `M_fr(Q, d)°` is **`θ`-stable**, for the character `∏ det ^ θ_v` of `GL_d`, if
`θ · d = 0`, the representation is not zero-dimensional, and every family of subspaces
`U_v ≤ ℂ^(d v)` that is preserved by all arrows of the doubled quiver, other than the zero and the
whole one, has `∑ θ_v dim U_v < 0`.  The arrow `r → c` with matrix `P` takes the row vector `u` to
`u P`. This is stability in the sense of geometric invariant theory, by
`ShortProofs.QuiverReduction.isStablePoint_comp_momentChart` and
`QuantumGroup.FramedLocusRing.isStablePoint_iff_closed_orbits`.

See more: ganev-jordan-safronov p.45
Convention: stability is given by King's criterion, with the sign for which semi-invariants of weight `θ` separate stable points: for one arrow `1 → 1` and `θ = (1, -1)` the stable points are those with `x ≠ 0`. -/
def FramedCoordinateRing.IsStablePoint (θ : Q.I₀ → ℤ)
    (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) : Prop :=
  ∑ v, θ v * (d v : ℤ) = 0 ∧ (∃ v, d v ≠ 0) ∧
    ∀ U : ∀ v, Submodule ℂ (Fin (d v) → ℂ),
      (∀ a, ∀ u ∈ U (Q.doubledSource a),
        Matrix.vecMul u ((FramedCoordinateRing.gen ℂ Q d a).map x) ∈ U (Q.doubledTarget a)) →
      (∃ v, U v ≠ ⊥) → (∃ v, U v ≠ ⊤) →
      ∑ v, θ v * (Module.finrank ℂ (U v) : ℤ) < 0

end QuantumGroup

end
