/-
The two manifolds left out of the degree formula for fibred classes.
-/
import Canon.TwistedAlexander.Basic.Witnesses.SolidTorus
import Canon.Topology.FibersOverCircle.Sanity

/-!
# The exceptions `S¹ × S²` and `S¹ × D²` of the degree formula

On `S¹ × S²` and on the solid torus `S¹ × D²` every non-trivial class fibres over the circle,
and the twisted Alexander polynomials of degree one are the units, of breadth `0`, while the
divisibility of the restriction of the class to the kernel of a homomorphism to a finite group
is positive.  So on these two manifolds every fibred class violates the degree formula
`deg Δ = |G| ‖φ‖_T + (1 + b₃) div φ_α` of Friedl and Vidussi, whatever the Thurston norm and
the third Betti number are
(`TwistedAlexanderB.fibersOverCircle_and_not_exists_isMonic_breadth_circle_prod_sphere_two`,
`TwistedAlexanderB.fibersOverCircle_and_not_exists_isMonic_breadth_solidTorus`): these are the
two manifolds that the formula leaves out.
-/

namespace TwistedAlexanderB

open scoped LaurentPolynomial

open LaurentPolynomial

/-- **The solid torus is left out of the degree formula.**  Every non-trivial homomorphism `φ`
of the fundamental group of the solid torus `S¹ × D²` to the integers fibres over the circle,
and for every homomorphism `α` to a finite group `G` no twisted Alexander polynomial of
`(S¹ × D², φ, α)` is monic of breadth `|G| n + (1 + b) div φ_α`, whatever `n` and `b` are: the
formula `deg Δ = |G| ‖φ‖_T + (1 + b₃) div φ_α` for fibred classes fails on the solid torus. -/
theorem fibersOverCircle_and_not_exists_isMonic_breadth_solidTorus
    {x₀ : Circle × Metric.closedBall (0 : ℂ) 1}
    (φ : FundamentalGroup (Circle × Metric.closedBall (0 : ℂ) 1) x₀ →* Multiplicative ℤ)
    (hφ : φ ≠ 1) :
    Topology.FibersOverCircle φ ∧
      ∀ (G : Type) [Group G] [Finite G]
        (α : FundamentalGroup (Circle × Metric.closedBall (0 : ℂ) 1) x₀ →* G) (n : ℕ∞) (b : ℕ),
        ¬ ∃ Δ : ℤ[T;T⁻¹],
          IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧
          Δ.IsMonic ∧
          WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
            ((Nat.card G * n + ((1 + b) * (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) :
              WithBot ℕ∞) := by
  have h0 : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have h2 : LocallyPathConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).locallyPathConnectedSpace
  exact ⟨(Topology.fibersOverCircle_circle_prod_iff (Metric.closedBall (0 : ℂ) 1) x₀.1 x₀.2
    φ).2 hφ, fun G _ _ α n b => not_exists_isMonic_breadth_circle_prod φ hφ G α n b⟩

/-- **`S¹ × S²` is left out of the degree formula.**  Every non-trivial homomorphism `φ` of the
fundamental group of `S¹ × S²` to the integers fibres over the circle, and for every
homomorphism `α` to a finite group `G` no twisted Alexander polynomial of `(S¹ × S², φ, α)` is
monic of breadth `|G| n + (1 + b) div φ_α`, whatever `n` and `b` are: the formula
`deg Δ = |G| ‖φ‖_T + (1 + b₃) div φ_α` for fibred classes fails on `S¹ × S²`. -/
theorem fibersOverCircle_and_not_exists_isMonic_breadth_circle_prod_sphere_two
    {x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (φ : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀ →*
      Multiplicative ℤ)
    (hφ : φ ≠ 1) :
    Topology.FibersOverCircle φ ∧
      ∀ (G : Type) [Group G] [Finite G]
        (α : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀ →* G)
        (n : ℕ∞) (b : ℕ),
        ¬ ∃ Δ : ℤ[T;T⁻¹],
          IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧
          Δ.IsMonic ∧
          WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
            ((Nat.card G * n + ((1 + b) * (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) :
              WithBot ℕ∞) := by
  have h1 : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have h2 : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact ⟨(Topology.fibersOverCircle_circle_prod_iff
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀.1 x₀.2 φ).2 hφ,
    fun G _ _ α n b => not_exists_isMonic_breadth_circle_prod φ hφ G α n b⟩

end TwistedAlexanderB
