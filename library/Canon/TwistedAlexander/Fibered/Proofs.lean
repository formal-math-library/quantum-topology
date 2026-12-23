/-
Proof of the theorem of Friedl and Vidussi that fibred classes have monic twisted Alexander
polynomials of the expected degree.
-/
import Canon.TwistedAlexander.Fibered.Statements
import Canon.Lemmas.CircleFibration.PowerBundle
import Canon.Lemmas.CircleFibration.SurfaceFibre
import Canon.Lemmas.TwistedAlexander.FibredSpine

/-!
# Fibred classes have monic twisted Alexander polynomials: proof

If `(N, φ)` fibers over the circle, there is a locally trivial map `N → S¹` which induces `φ` and
whose fibres are compact orientable surfaces, and the theorem is
`TwistedAlexanderB.isMonic_and_breadth_of_surface_bundle` for this map.
-/

open scoped Manifold ContDiff

namespace TwistedAlexanderB

attribute [local instance 10] CommCStarAlgebra.toNormedCommRing

/-- **Fibred classes have monic twisted Alexander polynomials of the expected degree**
(Friedl–Vidussi, Theorem 1.1).  Let `N` be a compact, connected, oriented 3-manifold whose
boundary is the union of `k` tori, homeomorphic neither to `S¹ × S²` nor to `S¹ × D²`, and let
`φ : π₁(N, x₀) → ℤ` be a non-trivial homomorphism such that `(N, φ)` fibers over the circle.
Then for every surjection `α` of `π₁(N, x₀)` onto a finite group `G` the twisted Alexander
polynomial of `(N, φ, α)` has a representative that is monic of breadth
`|G| ‖φ‖_T + (1 + b₃(N)) div φ_α`.

Route: the source proves nothing here: it quotes the theorem from Friedl and Kim (their Theorem
1.3 and the remark on p. 938), so the route is theirs, with the reduction to the covering of `ker
α` that the source itself recalls after Theorem 1.2. All steps are assembled in
`TwistedAlexanderB.isMonic_and_breadth_of_surface_bundle`. The total space is the mapping torus of
the monodromy of the fibre (`Topology.CircleBundle.exists_isUnwrapping`); the fibre has `div φ`
components of one type `(g, n)` (`Topology.CircleBundle.card_connectedComponents_fibre`,
`Topology.CircleBundle.exists_isOfType_component_and_hasChiMinus`) and the fundamental group of a
component is the kernel of `φ` (`Topology.CircleBundle.injective_map_component_and_range_eq_ker`).
Thurston's theorem that a fibre minimises the complexity in its class is
`Topology.CircleBundle.thurstonNormOfHom_le_of_hasChiMinus_fibre` with
`Topology.CircleBundle.mul_chiMinusOfType_le_of_isDualSurface`. Shapiro's lemma, which gives the
equality of the twisted polynomial of `α` with the untwisted polynomial of the covering of `ker α`
quoted in the source from the authors' earlier paper, is
`TwistedAlexanderB.nonempty_groupModule_leftRegular_linearEquiv`; the index count `|α(ker φ)| div
φ_α = |G| div φ` is `TwistedAlexanderB.card_map_ker_mul_divisibility`. The Alexander module of a
fibred class is the first homology of the fibre of the covering, free abelian of the rank given by
the Euler characteristic (`Surface.IsOfType.exists_addEquiv_abelianization_ker`, with the
multiplicativity `BordismB.sum_euler_of_covering` and
`Surface.IsOfType.exists_addEquiv_abelianization`), and the order of a module over `ℤ[t^{±1}]`
that is free of finite rank over `ℤ` is the characteristic polynomial of `t`, monic of that
breadth (`TwistedAlexanderB.exists_isOrderB_isMonic_breadth_of_free`, assembled in
`TwistedAlexanderB.exists_isGroupPolynomial_isMonic_breadth`). The third Betti number is `1` for a
closed fibre and `0` otherwise (`Manifold3.toNat_bettiNumber_three_of_boundary_eq_empty`,
`Manifold3.toNat_bettiNumber_three_of_boundary_nonempty`,
`Manifold3.boundary_eq_empty_iff_of_isOfType`). Departures: the polynomial is an order of the
first twisted homology group of the fundamental group, which is compared with the space by
`TwistedAlexanderB.isModuleOrder_iff_isGroupPolynomial`, so no cell structure and no torsion enter;
the two excluded manifolds are recognised as the bundles with fibre a sphere or a disc
(`Topology.CircleBundle.nonempty_homeomorph_circle_prod_sphere`,
`Topology.CircleBundle.nonempty_homeomorph_circle_prod_closedBall`), for which the degree formula
fails. -/
theorem isMonic_and_breadth_of_fibersOverCircle_proved
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N)
    {k : ℕ} (hbd : Nonempty (Manifold3.BoundaryTori N k))
    (hS2 : ¬ Nonempty (N ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hD2 : ¬ Nonempty (N ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1))
    (x₀ : N) (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (hφ : φ ≠ 1)
    (hfib : Manifold3.FibersOverCircle φ)
    (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G)
    (hα : Function.Surjective α) :
    ∃ Δ : LaurentPolynomial ℤ,
      IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ.IsMonic ∧
      WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
        ((Nat.card G * Manifold3.thurstonNormOfHom φ +
          ((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
            (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨f, hf, hsurf, hfφ⟩ := Manifold3.fibersOverCircle_iff_forall_hasChiMinus.1 hfib
  exact isMonic_and_breadth_of_surface_bundle o hbd hS2 hD2 x₀ φ hφ f hf hfφ (hsurf (f x₀)) G α hα

end TwistedAlexanderB
