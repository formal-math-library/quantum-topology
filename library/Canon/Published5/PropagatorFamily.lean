/-
One-parameter families of propagators of framed three-manifolds with a point at infinity.
-/
import Canon.Manifold.Propagator

/-!
# One-parameter families of propagators

Let `M` be an oriented three-manifold with a point `∞`, and let `τ t`, for real `t`, be a smooth
path of framings of the complement of `∞`, all standard within one neighbourhood of `∞`.  A family
of propagators along this path is a single closed two-form on the product of the line with the
compactified configuration space `C₂` of two points.  On the product of the line with the boundary
of `C₂` it is the pull-back of the invariant two-form on the sphere by the direction from the first
point to the second, read at the time `t` in the framing `τ t`.

At each time the form restricts to a propagator for the framing of that time.  The propagators of
`Manifold.IsPropagator` change sign under the exchange of the two points, which is not asked here.
The components along the line make the whole form closed, so that by Stokes' theorem the change of a
configuration space integral between two times is an integral over boundary faces.

## Main definitions

* `Published5.HasFamilyValue`: a form on the product with the line, pulled back by a polar map of
  the pairs of points, extends smoothly, with the solid angle of a given direction as boundary
  value.
* `Published5.IsPropagatorFamily o e r τ η`: `η` is a family of propagators for the path `τ`.
-/

open Set Manifold
open scoped ContDiff

noncomputable section

namespace Published5

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The pull-back of the two-form `η` on `ℝ × (M × M)` by `(t, q) ↦ (t, Q q)`, at the points of
`ℝ × dom` where the linear forms `depth` are positive, extends smoothly to `ℝ × dom`, and at the
points where one of them vanishes its restriction to the kernel of that form is the pull-back of
the solid angle form by `G`. -/
def HasFamilyValue {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    (η : (p : ℝ × M × M) →
      TangentSpace (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) p [⋀^Fin 2]→L[ℝ] ℝ)
    (Q : P → M × M) (dom : Set P) (depth : Fin k → P →L[ℝ] ℝ)
    (G : ℝ × P → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ F : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ F (univ ×ˢ dom) ∧
    (∀ q : ℝ × P, q.2 ∈ dom → (∀ i, 0 < depth i q.2) →
      F q = (η (q.1, Q q.2)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, ℝ × P) (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (fun q => (q.1, Q q.2)) q)) ∧
    ∀ i, ∀ q : ℝ × P, q.2 ∈ dom → depth i q.2 = 0 → ∀ a b : ℝ × P, depth i a.2 = 0 →
      depth i b.2 = 0 →
        F q ![a, b] = solidAngleForm (G q) ![fderiv ℝ G q a, fderiv ℝ G q b]

/-- The two-form `η`, given at the times `t` and the pairs of distinct points other than `∞ = e 0`
of the oriented three-manifold `(M, o)`, is a **one-parameter family of propagators** for the path
`τ` of framings:

* each `τ t` is a smooth positive framing of the complement of `∞`, standard at infinity within
  `r`, and the framings depend smoothly on `t` and the point together;
* `η` is smooth and closed as a form of `t` and the two points;
* `η` extends smoothly to the product of the line with the compactification `C₂` of the pairs, and
  on all faces of the boundary it restricts to the pull-back, by the direction from the first
  point to the second in the framing `τ t`, of the rotation-invariant two-form of total integral
  one on the sphere: on the diagonal, where one of the points tends to infinity, and where both do.

The exchange of the two points need not change the sign of `η`, as it does for the propagators of
`Manifold.IsPropagator`.

See more: standard notion (C. Lescop, Invariants of links and 3-manifolds from graph configurations)
Convention: the propagating forms of the source which it calls homogeneous, with the rotation-invariant form on the sphere; the parameter runs over the whole line, and a family over an interval becomes one when its parameter is replaced by a smooth function with values in the interval. -/
structure IsPropagatorFamily (o : Manifold.Orientation (𝓡 3) M)
    (e : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ)
    (τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (η : (p : ℝ × M × M) →
      TangentSpace (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) p [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  /-- All framings are standard at infinity, within the same radius. -/
  standard : ∀ t, IsStandardAtInfinity o e r (τ t)
  /-- The framings depend smoothly on the time and the point together. -/
  smooth_framing : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
    (fun q : ℝ × M =>
      (⟨q.2, τ q.1 q.2 (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) M)) {q | q.2 ≠ e 0}
  /-- The form is smooth. -/
  smooth : ∀ p₀ : ℝ × M × M,
    ContDiffOn ℝ ∞ (formInChartB (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) p₀ η)
      ((extChartAt (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) p₀).target ∩
        (extChartAt (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) p₀).symm ⁻¹'
          {p | p.2.1 ≠ p.2.2 ∧ p.2.1 ≠ e 0 ∧ p.2.2 ≠ e 0})
  /-- The form is closed, as a form of the time and the two points. -/
  closed : ∀ t, ∀ x y : M, x ≠ y → x ≠ e 0 → y ≠ e 0 →
    Manifold.extDeriv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) η (t, x, y) = 0
  /-- The boundary value on the diagonal, in the chart at `x₀`: the direction is read in `τ t`. -/
  diagonal : ∀ x₀ : M, HasFamilyValue η
    (fun q => ((extChartAt (𝓡 3) x₀).symm (polarMap q).1,
      (extChartAt (𝓡 3) x₀).symm (polarMap q).2))
    (polarDomain x₀ ∩ {q | (extChartAt (𝓡 3) x₀).symm (polarMap q).1 ≠ e 0 ∧
      (extChartAt (𝓡 3) x₀).symm (polarMap q).2 ≠ e 0})
    (fun _ : Fin 1 => (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (ℝ × EuclideanSpace ℝ (Fin 3))))
    fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2)
  /-- The boundary value where the first point `e (s α)` tends to infinity and the second, read in
  the chart at `x₀`, does not. -/
  first_infinity : ∀ x₀ : M, HasFamilyValue η
    (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (e (q.1 • q.2.1), (extChartAt (𝓡 3) x₀).symm q.2.2))
    {q | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < r ∧ q.2.2 ∈ (extChartAt (𝓡 3) x₀).target ∧
      (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e 0 ∧
      (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e (q.1 • q.2.1)}
    (firstDepth _) fun q => -q.2.2.1
  /-- The boundary value where the second point `e (s α)` tends to infinity and the first, read in
  the chart at `x₀`, does not. -/
  second_infinity : ∀ x₀ : M, HasFamilyValue η
    (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      ((extChartAt (𝓡 3) x₀).symm q.2.2, e (q.1 • q.2.1)))
    {q | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < r ∧ q.2.2 ∈ (extChartAt (𝓡 3) x₀).target ∧
      (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e 0 ∧
      (extChartAt (𝓡 3) x₀).symm q.2.2 ≠ e (q.1 • q.2.1)}
    (firstDepth _) fun q => q.2.2.1
  /-- The boundary value where both points `e (s a)` and `e (s (a + u δ))` tend to infinity at
  comparable rates, or to each other. -/
  infinity : HasFamilyValue η
    (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (e (q.1 • q.2.2.1), e (q.1 • (q.2.2.1 + q.2.1 • q.2.2.2))))
    {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.2.1 + q.2.1 • q.2.2.2 ≠ 0 ∧
      ‖q.1 • q.2.2.1‖ < r ∧ ‖q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)‖ < r}
    (twoDepths _) fun q => infinityDirection q.2.2.1 q.2.2.2.1 q.2.2.2.2
  /-- The boundary value where both points `e (s u α)` and `e (s b)` tend to infinity and the first
  one faster. -/
  first_faster : HasFamilyValue η
    (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (e ((q.1 * q.2.1) • q.2.2.1), e (q.1 • q.2.2.2)))
    {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.1 • q.2.2.1 ≠ q.2.2.2 ∧
      ‖(q.1 * q.2.1) • q.2.2.1‖ < r ∧ ‖q.1 • q.2.2.2‖ < r}
    (twoDepths _) fun q => fasterInfinityDirection q.2.2.1 q.2.2.2.1 q.2.2.2.2
  /-- The boundary value where both points `e (s b)` and `e (s u α)` tend to infinity and the second
  one faster. -/
  second_faster : HasFamilyValue η
    (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (e (q.1 • q.2.2.2), e ((q.1 * q.2.1) • q.2.2.1)))
    {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 ∧ q.2.1 • q.2.2.1 ≠ q.2.2.2 ∧
      ‖(q.1 * q.2.1) • q.2.2.1‖ < r ∧ ‖q.1 • q.2.2.2‖ < r}
    (twoDepths _) fun q => -fasterInfinityDirection q.2.2.1 q.2.2.2.1 q.2.2.2.2

end Published5
