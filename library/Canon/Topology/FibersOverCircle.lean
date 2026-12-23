import Mathlib.Topology.FiberBundle.Trivialization
import Canon.Lemmas.Topology.CircleMonodromy

/-!
# Fibrations over the circle

A space `N` together with a class `φ ∈ H¹(N; ℤ) = Hom(π₁(N), ℤ)` *fibers over the circle* when
`φ` is induced by the projection of a locally trivial fibre bundle `N → S¹`.  To say this, the
fundamental group of the circle has to be identified with the integers; that is the winding
number.

## Main definitions

* `Circle.windingNumber z`: the winding number, a homomorphism from the fundamental group of
  Mathlib's unit circle `Circle` at the base point `z` to `Multiplicative ℤ`.
* `Topology.FibersOverCircle φ`: the pair `(N, φ)` fibers over the circle.
-/

namespace Circle

open Real

/-- The point `arg z` of the fibre over `z` of the covering map `Circle.exp : ℝ → Circle`,
`t ↦ e ^ (t * I)`.  Lifts of loops based at `z` are started there. -/
noncomputable def argLift (z : Circle) : Circle.exp ⁻¹' {z} :=
  ⟨Complex.arg z, Circle.exp_arg z⟩

/-- The **winding number** of a loop class in the circle, as a group homomorphism
`π₁(S¹, z) → ℤ`.  A loop `γ` based at `z` lifts through the covering `Circle.exp : ℝ → Circle`,
`t ↦ e ^ (t * I)`, to a path in the real line that starts at `arg z`.  Its end point lies over
`z` again, so it equals `arg z + 2πn` for an integer `n`, and `n` is the winding number of `γ`;
it depends only on the homotopy class of the loop.  The code takes the end point from Mathlib's
monodromy of the covering and recovers `n` by rounding the quotient of the displacement by `2π`.

See more: standard textbooks
Convention: the loop running once counterclockwise, `t ↦ e ^ (2πit) * z` for `t` from `0` to `1`, has winding number `+1`; the integers are written multiplicatively, as `Multiplicative ℤ`. -/
noncomputable def windingNumber (z : Circle) : FundamentalGroup Circle z →* Multiplicative ℤ where
  toFun γ := Multiplicative.ofAdd (round
    (((Circle.isCoveringMap_exp.monodromy γ (argLift z) : ℝ) - (argLift z : ℝ)) / (2 * π)))
  map_one' := by
    rw [monodromy_exp_one, sub_self, zero_div, round_zero]
    rfl
  map_mul' γ γ' := by
    obtain ⟨n, hn⟩ := exists_monodromy_exp_eq γ (argLift z)
    obtain ⟨m, hm⟩ := exists_monodromy_exp_eq γ' (argLift z)
    rw [← ofAdd_add, monodromy_exp_mul, hn, hm, add_sub_cancel_left, add_sub_cancel_left,
      ← add_mul, ← Int.cast_add, round_int_mul_two_pi_div, round_int_mul_two_pi_div,
      round_int_mul_two_pi_div]

end Circle

namespace Topology

open Bundle

/-- The pair `(N, φ)` **fibers over the circle**: `N` is a topological space with base point
`x₀` and `φ : π₁(N, x₀) → ℤ` is a homomorphism, that is, a class in `H¹(N; ℤ)`.  The condition
is that there is a continuous map `f : N → S¹` which is a locally trivial fibre bundle and
which induces `φ` on fundamental groups, once `π₁(S¹, f x₀)` is identified with `ℤ` by the
winding number.  Local triviality is expressed with Mathlib's local trivialisations: every
point `b` of the circle lies in the base set `U` of a trivialisation of `f`, an open set over
which `f` looks like the projection `U × f⁻¹(b) → U`.

See more: friedl-vidussi-twisted-alexander-fibered p.1
Convention: a fibration is a locally trivial fibre bundle of topological spaces (smoothness of `f` is not asked); `N` is any topological space with base point `x₀` and `φ` any class, trivial or not; `Hom(π₁(N), ℤ)` is written `FundamentalGroup N x₀ →* Multiplicative ℤ`. -/
def FibersOverCircle {N : Type*} [TopologicalSpace N] {x₀ : N}
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) : Prop :=
  ∃ f : C(N, Circle),
    (∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) ∧
      ∀ γ : FundamentalGroup N x₀,
        Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ

end Topology
