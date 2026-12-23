/-
The invariant of Witten, Reshetikhin and Turaev in Witten's normalisation.
-/
import Canon.WRT.KirbyMelvin

/-!
# The quantum `SU(2)` invariant in Witten's normalisation

From the mathematical point of view Witten's invariant `Z_k(M)` of a closed oriented 3-manifold
`M` at the level `k` is the quotient `τ_r(M) / τ_r(S¹ × S²)` of quantum invariants, where
`r = k + 2` for the group `SU(2)`.  So `Z_k(S¹ × S²) = 1`, and this is the normalisation in which
the growth of the invariant as `k → ∞` is compared with the Chern–Simons path integral.

The quantum invariant `τ_r` is the relation `WRT.IsKirbyMelvinValue`: a number is a value of
`τ_r(M)` when the surgery formula gives it on some surgery diagram of `M`.  Accordingly `Z` is a
relation too: a number is a value of `Z_r(M)` when it is a quotient of a value of `τ_r(M)` by a
value of `τ_r(S¹ × S²)` that is not zero.

## Main definitions

* `WRT.IsWittenValue.Of V V₀ z`: the number `z` is a quotient `t / t₀` with `V t`, `V₀ t₀` and
  `t₀ ≠ 0`.
* `WRT.IsWittenValue r M o z`: the number `z` is a value of `Z_r` of the oriented 3-manifold
  `(M, o)`.
-/

open scoped Manifold
open Metric

namespace WRT

/-- The quotient of two relations on the complex numbers: `z` is a quotient `t / t₀` of a number
`t` with `V t` by a number `t₀` with `V₀ t₀` that is not zero. -/
def IsWittenValue.Of (V V₀ : ℂ → Prop) (z : ℂ) : Prop :=
  ∃ t t₀ : ℂ, V t ∧ V₀ t₀ ∧ t₀ ≠ 0 ∧ z = t / t₀

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The number `z` is a value of Witten's invariant `Z_k(M)` of the oriented 3-manifold `(M, o)`
for the group `SU(2)`, regarded from the mathematical point of view as the quotient

`Z_k(M) = τ_r(M) / τ_r(S¹ × S²)`, where `r = k + 2`,

of the quantum `SU(2)` invariant `τ_r` of `M` by that of `S¹ × S²`: there are a value `t` of
`τ_r(M)` and a value `t₀ ≠ 0` of `τ_r(S¹ × S²)`, for some orientation of `S¹ × S²`, with
`z = t / t₀`.  Here `τ_r` is the relation `WRT.IsKirbyMelvinValue`, and the notion is indexed by
`r`, not by the level `k = r - 2`.

See more: ohtsuki-problems-invariants p.104
Convention: the group is `SU(2)`, dual Coxeter number `2`, index `r = k + 2`, values for `r ≥ 3`, the source's levels `k ≥ 1`; a relation, as `τ_r` is one; `S¹ × S²` is `Circle × sphere 0 1`, any orientation; the values of `τ_r(S¹ × S²)` that are zero are left out, so that every quotient is a division. -/
def IsWittenValue (r : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (z : ℂ) : Prop :=
  IsWittenValue.Of (IsKirbyMelvinValue r M o)
    (fun t₀ => ∃ o₀ : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsKirbyMelvinValue r (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o₀ t₀) z

end WRT
