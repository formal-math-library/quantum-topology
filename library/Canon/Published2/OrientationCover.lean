/-
The orientation covering of a manifold.
-/
import Canon.Lemmas.Links2.PullbackCharts
import Canon.Lemmas.Manifold.OrientationCover.Covering
import Canon.Manifold.Orientation
import Canon.Published2.OrientationCover.Space
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The orientation covering of a manifold

The orientation covering of a manifold, which may have boundary or corners, is a covering with two
sheets, hence a manifold, and each of its points orients its own tangent space.

## Main definitions

* `Published2.OrientationCover.deck`: the exchange of the two sheets, a diffeomorphism.
* `Published2.OrientationCover.orientation`: the canonical orientation of the covering.
* `Published2.OrientationCover.ofOrientation`: the section given by an orientation of an open set.
-/

open scoped Manifold Topology ContDiff
open Module TopologicalSpace

noncomputable section

namespace Published2.OrientationCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The projection of the orientation covering is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph (proj : OrientationCover I M → M) :=
  Manifold.TwistedIBundle.Cover.isCoveringMap_proj.isLocalHomeomorph

/-- The charts of the orientation covering: the charts of the manifold after the projection, on
the open sets on which the projection is injective. -/
instance : ChartedSpace H (OrientationCover I M) := isLocalHomeomorph_proj.pullbackChartedSpace

/-- The orientation covering of a `C^n` manifold is a `C^n` manifold. -/
instance (n : WithTop ℕ∞) [IsManifold I n M] : IsManifold I n (OrientationCover I M) :=
  isLocalHomeomorph_proj.isManifold_pullbackChartedSpace I n

/-- The projection of the orientation covering of a `C^n` manifold is a `C^n` local
diffeomorphism. -/
theorem isLocalDiffeomorph_proj (n : WithTop ℕ∞) [IsManifold I n M] :
    IsLocalDiffeomorph I I n (proj : OrientationCover I M → M) :=
  isLocalHomeomorph_proj.isLocalDiffeomorph_pullbackChartedSpace I n

/-- The **exchange of the two sheets** of the orientation covering: the diffeomorphism that sends
the pair `(x, o)` to the pair `(x, -o)` of the same point and the opposite orientation.  It is the
covering transformation other than the identity, and it reverses the canonical orientation.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.114.
See more: Sun, An elementary proof of Poincaré duality with local coefficients, arXiv:1709.00569, §2.2
(The Canonical Double Cover), Lemma 1; Friedl, Algebraic topology I-VI; Schleimer, MA4J2 Three
Manifolds, week 3
Convention: as smooth as the manifold; over a manifold with several components all fibres are exchanged. -/
def deck (n : WithTop ℕ∞) [IsManifold I n M] :
    OrientationCover I M ≃ₘ^n⟮I, I⟯ OrientationCover I M where
  toFun ξ := mk ξ.proj (-ξ.localOrientation)
  invFun ξ := mk ξ.proj (-ξ.localOrientation)
  left_inv := Manifold.TwistedIBundle.Cover.deck_deck
  right_inv := Manifold.TwistedIBundle.Cover.deck_deck
  contMDiff_toFun := PullbackCharts.contMDiff_of_comp isLocalHomeomorph_proj
    Manifold.TwistedIBundle.Cover.continuous_deck (isLocalDiffeomorph_proj n).contMDiff
  contMDiff_invFun := PullbackCharts.contMDiff_of_comp isLocalHomeomorph_proj
    Manifold.TwistedIBundle.Cover.continuous_deck (isLocalDiffeomorph_proj n).contMDiff

/-- The differential of the projection is the identity of the model vector space, and so it carries
an orientation of this space to itself. -/
private theorem map_mfderiv_proj_symm (ξ : OrientationCover I M)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    Orientation.map (Fin (finrank ℝ E))
      ((isLocalDiffeomorph_proj 1).mfderivToContinuousLinearEquiv one_ne_zero ξ).toLinearEquiv.symm
      o = o := by
  have h : ((isLocalDiffeomorph_proj 1).mfderivToContinuousLinearEquiv one_ne_zero
      ξ).toLinearEquiv = LinearEquiv.refl ℝ E := LinearEquiv.ext fun v =>
    DFunLike.congr_fun (PullbackCharts.mfderiv_eq_id (I := I) isLocalHomeomorph_proj ξ) v
  rw [h]
  exact DFunLike.congr_fun (Orientation.map_refl (Fin (finrank ℝ E))) o

/-- The **canonical orientation** of the orientation covering: at the point `(x, o)` it is the
orientation of the tangent space that the differential of the projection carries to `o`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.114.
See more: Sun, An elementary proof of Poincare Duality with local coefficients, arXiv:1709.00569, §2.2
(The Canonical Double Cover), Lemma 1 -/
def orientation : Manifold.Orientation I (OrientationCover I M) where
  toFun ξ := Orientation.map (Fin (finrank ℝ E))
    ((isLocalDiffeomorph_proj 1).mfderivToContinuousLinearEquiv one_ne_zero ξ).toLinearEquiv.symm
    ξ.localOrientation
  locally_const ξ₀ := by
    filter_upwards [Manifold.TwistedIBundle.Cover.sheet_mem_nhds ξ₀ Filter.univ_mem] with ξ hξ
    obtain ⟨-, A, hA, hAo⟩ := hξ
    have h : tangentCoordChange I ξ ξ₀ ξ = tangentCoordChange I ξ.proj ξ₀.proj ξ.proj :=
      PullbackCharts.tangentCoordChange_eq isLocalHomeomorph_proj ξ ξ₀ (mem_chart_source H ξ)
    refine ⟨A, fun v => (hA v).trans (DFunLike.congr_fun h.symm v), ?_⟩
    exact (congrArg (Orientation.map (Fin (finrank ℝ E)) A)
      (map_mfderiv_proj_symm (I := I) ξ ξ.localOrientation)).trans
      (hAo.trans (map_mfderiv_proj_symm (I := I) ξ₀ ξ₀.localOrientation).symm)

/-- The section of the orientation covering over an open subset `U` of the manifold that is given
by an orientation `o` of `U`: the point `x` goes to the pair of `x` and the orientation `o` at `x`.

See more: standard textbooks -/
def ofOrientation {U : Opens M} (o : Manifold.Orientation I U) (x : U) : OrientationCover I M :=
  mk x.1 (o.toFun x)

end Published2.OrientationCover
