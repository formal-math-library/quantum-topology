/-
The two-form of Atiyah, Bott and Goldman on a manifold of classes of representations.
-/
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.Goldman.CupPairing
import Canon.Surface.Basic

/-!
# The form of Atiyah, Bott and Goldman

Where the conjugacy classes of representations of the group of a closed oriented surface in a Lie
group form a manifold, its tangent vectors are classes of cocycles in the Lie algebra, and the cup
product, paired by an invariant form on the Lie algebra and evaluated on the fundamental class, is
a two-form on it.

## Main definition

* `StatementNotions.IsPairingForm I J oS B p w`: the two-form `w` is this form.
-/

open Goldman
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*}
  [TopologicalSpace K] (J : ModelWithCorners ℝ F K) {M : Type*} [TopologicalSpace M]
  [ChartedSpace K M] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {x : S} {U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* G)}

/-- Let `S` be a closed oriented surface and `B` an invariant, symmetric and nondegenerate form on
the Lie algebra of `G`.  The two-form `w` on the manifold `M` of conjugacy classes of the
representations in `U` of the fundamental group of `S` is the **Atiyah–Bott–Goldman form** of `B`.
The velocity of a curve of representations through `φ` is a cocycle of the fundamental group in the
Lie algebra twisted by `Ad ∘ φ`, and the image of the curve in `M` has a tangent vector at the class
of `φ`.  On the tangent vectors of two such curves `w` is the cup product of their cocycles, with
`B` as pairing of the coefficients, evaluated on the fundamental class of `S`.

See more: goldman-symplectic-nature p.8
See more: goldman-symplectic-nature p.6
Convention: `M` is a Hausdorff smooth quotient of the open set `U` of smooth points, so its tangent vectors are first cohomology classes; velocities are translated to the identity from the right; the value is asked on every cycle that represents the fundamental class, which all give the same. -/
structure IsPairingForm [IsManifold J ∞ M] [T2Space M] (oS : Manifold.Orientation (𝓡 2) S)
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (p : U → M)
    (w : (y : M) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  /-- The surface is closed. -/
  isClosedSurface : ∃ g, Surface.IsOfType S g 0 0
  /-- The form on the Lie algebra is invariant, symmetric and nondegenerate. -/
  isOrthogonalStructure : ∃ m : LieGroup.OrthogonalStructure I G, m.form = B
  /-- The manifold is the smooth quotient of `U` by conjugation. -/
  isSmoothQuotient : IsSmoothQuotient I J U p
  /-- The value on the tangent vectors of the images of two curves through `φ` is the cup product
  of their velocities on the fundamental class. -/
  apply_eq : ∀ c, IsFundamentalGroupCycle oS x c → ∀ (φ : U) (a b : ℝ → U), a 0 = φ → b 0 = φ →
    IsSmoothCurve I (fun t => (a t).1) → IsSmoothCurve I (fun t => (b t).1) →
      w (p φ) ![mfderiv 𝓘(ℝ, ℝ) J (p ∘ a) 0 (1 : ℝ), mfderiv 𝓘(ℝ, ℝ) J (p ∘ b) 0 (1 : ℝ)] =
        cupPairing I B φ.1 c (velocity I fun t => (a t).1) (velocity I fun t => (b t).1)

end StatementNotions

end
