import Canon.Topology.UniversalCoveringSpace
import Canon.Topology.UniversalCover.Sanity

/-!
# Tests for `UniversalCoveringSpace`

The bundled universal covering spaces of a pointed space are the maps with a base point that
`IsUniversalCovering` singles out. Examples: the exponential map onto the punctured plane, the
real line over the circle, the 2-sphere over itself. Properties: the total space is simply
connected and the base point lies over the base point; one exists over a path-connected,
locally path-connected and semi-locally simply connected space; it maps in exactly one way to
every pointed covering space, and two of them are isomorphic by exactly one isomorphism of
pointed covering spaces; its fibre over the base point is in bijection with the fundamental
group. Non-example: the punctured plane, a covering space of itself, is not its own universal
covering space, since every universal covering space of it has several points over the base
point.
-/

namespace UniversalCoveringSpace

universe u v w

variable {X : Type u} [TopologicalSpace X] {x : X}

/-! ### Link with the property of a map -/

/-- A map with a base point that is a universal covering of `(X, x)` underlies a universal
covering space of `(X, x)`, with the same total space, projection and base point. -/
def ofIsUniversalCovering {E : Type v} [TopologicalSpace E] {p : E → X} {e₀ : E}
    (h : IsUniversalCovering p e₀ x) : UniversalCoveringSpace.{u, v} X x where
  Total := E
  proj := p
  isCoveringMap := h.1
  basePoint := e₀
  isUniversalCovering := h

/-- The universal covering spaces of `(X, x)` with total space `E` are the maps from `E` to `X`
with a base point that are universal coverings of `(X, x)`: the projection and the base point
of the space built from such a map are the map and the point, and every universal covering
space arises so from its own projection and base point. -/
theorem ofIsUniversalCovering_isUniversalCovering (U : UniversalCoveringSpace.{u, v} X x) :
    ofIsUniversalCovering U.isUniversalCovering = U :=
  rfl

/-- The projection and the base point of the universal covering space of a universal covering
are the given ones. -/
theorem ofIsUniversalCovering_proj {E : Type v} [TopologicalSpace E] {p : E → X} {e₀ : E}
    (h : IsUniversalCovering p e₀ x) :
    (ofIsUniversalCovering h).proj = p ∧ (ofIsUniversalCovering h).basePoint = e₀ :=
  ⟨rfl, rfl⟩

/-! ### First properties -/

/-- The total space of a universal covering space is simply connected. -/
theorem simplyConnectedSpace_total (U : UniversalCoveringSpace.{u, v} X x) :
    SimplyConnectedSpace U.Total :=
  U.isUniversalCovering.2.1

/-- The base point of a universal covering space lies over the base point of the base. -/
theorem proj_basePoint (U : UniversalCoveringSpace.{u, v} X x) : U.proj U.basePoint = x :=
  U.isUniversalCovering.2.2

/-- The projection of a universal covering space of a path-connected space is onto. -/
theorem surjective_proj [PathConnectedSpace X] (U : UniversalCoveringSpace.{u, v} X x) :
    Function.Surjective U.proj :=
  U.isUniversalCovering.surjective

/-! ### Existence, the universal property and uniqueness -/

/-- A path-connected, locally path-connected space in which every point has a neighbourhood
whose loops based at the point are null-homotopic in the whole space has a universal covering
space at each base point. -/
theorem nonempty_of_semilocallySimplyConnected {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : ∀ x : X, ∃ V ∈ nhds x, ∀ γ : Path x x, (∀ t, γ t ∈ V) → γ.Homotopic (Path.refl x))
    (x : X) : Nonempty (UniversalCoveringSpace.{u, u} X x) := by
  obtain ⟨E, tE, p, e₀, h⟩ := IsUniversalCovering.exists_of_semilocallySimplyConnected hX x
  exact ⟨ofIsUniversalCovering h⟩

/-- The universal property: from a universal covering space of a locally path-connected pointed
space `(X, x)` to any covering space of `X` with a chosen point `e` over `x`, there is exactly
one map of covering spaces that takes the base point to `e`. -/
theorem existsUnique_map [LocallyPathConnectedSpace X] (U : UniversalCoveringSpace.{u, v} X x)
    (E : CoveringSpace.{u, w} X) (e : E) (he : E.proj e = x) :
    ∃! f : C(U.Total, E), f U.basePoint = e ∧ E.proj ∘ f = U.proj :=
  haveI := U.isCoveringMap.locallyPathConnectedSpace
  U.isUniversalCovering.existsUnique_lift E.isCoveringMap e he

/-- Two universal covering spaces of a locally path-connected pointed space are isomorphic by
exactly one isomorphism of pointed covering spaces. -/
theorem existsUnique_homeomorph {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {x : X} (U U' : UniversalCoveringSpace.{0, 0} X x) :
    ∃! φ : U.Total ≃ₜ U'.Total, U'.proj ∘ φ = U.proj ∧ φ U.basePoint = U'.basePoint :=
  U.isUniversalCovering.existsUnique_homeomorph U'.isUniversalCovering

/-- The fibre of a universal covering space of `(X, x)` over `x` is in bijection with the
fundamental group of `X` at `x`. -/
theorem nonempty_fundamentalGroup_equiv_fibre (U : UniversalCoveringSpace.{u, v} X x) :
    Nonempty (FundamentalGroup X x ≃ U.proj ⁻¹' {x}) := by
  obtain ⟨Ψ, -⟩ := U.isUniversalCovering.exists_fundamentalGroup_equiv_fiber
  exact ⟨Ψ⟩

/-! ### Examples -/

/-- The complex plane, with the exponential map and the base point `0`, as the universal
covering space of the punctured plane with base point `1`. -/
noncomputable def complexExp : UniversalCoveringSpace {z : ℂ // z ≠ 0} ⟨1, one_ne_zero⟩ :=
  ofIsUniversalCovering IsUniversalCovering.complex_exp

/-- The fibre of the universal covering space of the punctured plane over `1` is the set of
the integer multiples of `2 π i`. -/
theorem complexExp_proj_eq_one_iff (z : ℂ) :
    complexExp.proj z = ⟨1, one_ne_zero⟩ ↔ ∃ n : ℤ, z = n * (2 * Real.pi * Complex.I) := by
  change (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {w : ℂ // w ≠ 0}) = _ ↔ _
  rw [Subtype.ext_iff]
  exact Complex.exp_eq_one_iff

/-- The real line, with the map `t ↦ e ^ (i t)` and the base point `0`, as the universal
covering space of the unit circle with base point `1`. -/
noncomputable def realCircle : UniversalCoveringSpace Circle 1 :=
  ofIsUniversalCovering (Circle.exp_zero ▸ IsUniversalCovering.circle_exp 0)

/-- The fibre of the universal covering space of the circle over `1` is the set of the integer
multiples of `2 π`. -/
theorem realCircle_proj_eq_one_iff (t : ℝ) :
    realCircle.proj t = 1 ↔ ∃ n : ℤ, t = n * (2 * Real.pi) :=
  Circle.exp_eq_one

/-- The 2-sphere is a universal covering space of itself, at any base point: it has a universal
covering space whose projection is a bijection. -/
theorem exists_bijective_sphere_two (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ U : UniversalCoveringSpace.{0, 0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x,
      Function.Bijective U.proj :=
  ⟨ofIsUniversalCovering (IsUniversalCovering.id_sphere_two x), Function.bijective_id⟩

/-! ### Non-examples -/

/-- Every universal covering space of the punctured plane has more than one point over the
base point, since the exponential covering has: the fibres over the base point of any two
universal covering spaces are in bijection with the fundamental group. -/
theorem not_subsingleton_fibre_puncturedPlane
    (U : UniversalCoveringSpace.{0, v} {z : ℂ // z ≠ 0} ⟨1, one_ne_zero⟩) :
    ¬ Subsingleton (U.proj ⁻¹' {(⟨1, one_ne_zero⟩ : {z : ℂ // z ≠ 0})}) := by
  intro hsub
  obtain ⟨Ψ⟩ := nonempty_fundamentalGroup_equiv_fibre U
  obtain ⟨Ψ'⟩ := nonempty_fundamentalGroup_equiv_fibre complexExp
  have h1 : Subsingleton (complexExp.proj ⁻¹' {(⟨1, one_ne_zero⟩ : {z : ℂ // z ≠ 0})}) :=
    (Ψ'.symm.trans Ψ).subsingleton
  have h2 : (⟨(0 : ℂ), (complexExp_proj_eq_one_iff 0).2 ⟨0, by simp⟩⟩ :
      complexExp.proj ⁻¹' {(⟨1, one_ne_zero⟩ : {z : ℂ // z ≠ 0})}) =
      ⟨(2 * Real.pi * Complex.I : ℂ), (complexExp_proj_eq_one_iff _).2 ⟨1, by simp⟩⟩ :=
    h1.elim _ _
  have h3 : (0 : ℂ) = 2 * Real.pi * Complex.I := congrArg Subtype.val h2
  simp [Real.pi_ne_zero] at h3

/-- The punctured plane is a covering space of itself by the identity, but no universal covering
space of the punctured plane projects injectively: the punctured plane is not its own universal
covering space. -/
theorem not_injective_proj_puncturedPlane
    (U : UniversalCoveringSpace.{0, 0} {z : ℂ // z ≠ 0} ⟨1, one_ne_zero⟩) :
    ¬ Function.Injective U.proj := fun h =>
  not_subsingleton_fibre_puncturedPlane U
    ⟨fun a b => Subtype.ext (h (a.2.trans b.2.symm))⟩

end UniversalCoveringSpace
