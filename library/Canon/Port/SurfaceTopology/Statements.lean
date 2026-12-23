/-
Ported results on the topology of surfaces: statements.
-/
import Canon.Geometry.Manifold.Transversality
import Canon.Manifold.CompactIsotopy
import Canon.Manifold.Orientation
import Canon.TopManifold.Closed
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Topology of surfaces: invariance of domain, smoothing, homogeneity and curves

## Main statements

* `SurfaceTopology.isOpen_image_of_planeCharts`: invariance of domain between spaces locally
  homeomorphic to the plane.
* `SurfaceTopology.exists_smooth_disc`: a disc in a smooth surface can be reparametrised to be
  smooth inside.
* `SurfaceTopology.exists_chartedSpace_isManifold`: closed topological surfaces are smoothable.
* `SurfaceTopology.exists_supported_isotopy_apply_eq`: the homogeneity lemma in `ℝⁿ`.
* `SurfaceTopology.exists_annularBand_subset`: annular neighbourhoods of curves in open sets.
* `SurfaceTopology.isConnected_diff_range_of_odd`: a curve crossed oddly does not separate.
-/

open Set Metric Function
open scoped Manifold ContDiff

namespace SurfaceTopology

/-- **Invariance of domain for surfaces.**  Let each point of `X` and of `Y` have an open
neighbourhood homeomorphic to an open subset of the plane, let `U ⊆ X` be open and let
`f : X → Y` be continuous and injective on `U`.  Then `f '' U` is open.

Catalogue: qt-thm-w-port-isopen-image-of-planecharts -/
theorem isOpen_image_of_planeCharts {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ φ.source)
    (hY : ∀ y : Y, ∃ ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 2)), y ∈ ψ.source)
    {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) :=
  sorry

/-- **Smooth reparametrisation of a disc.**  Let `M` be a Hausdorff smooth surface, possibly with
boundary, and `G` be continuous on the closed unit disc, injective on the open disc and sending it
into the interior of `M`.  Some `G'`, continuous on the closed disc, agrees with `G` on the circle,
is injective on the open disc with the same image, and is a local diffeomorphism there; so it
restricts to a diffeomorphism of the open disc onto that image, an open set.

Catalogue: qt-thm-w-port-exists-smooth-disc -/
theorem exists_smooth_disc {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {G : ℂ → M}
    (hG : ContinuousOn G (closedBall 0 1)) (hi : InjOn G (ball 0 1))
    (hint : MapsTo G (ball 0 1) (I.interior M)) :
    ∃ G' : ℂ → M, ContinuousOn G' (closedBall 0 1) ∧ EqOn G' G (sphere 0 1) ∧
      InjOn G' (ball 0 1) ∧ G' '' ball 0 1 = G '' ball 0 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ G' z) ∧
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) I ℂ M ∞,
        Φ.source = ball 0 1 ∧ Φ.target = G '' ball 0 1 ∧ EqOn Φ G' (ball 0 1) :=
  sorry

/-- **Closed topological surfaces admit smooth structures.**  A closed topological manifold of
dimension `2` has an atlas of charts to the plane whose changes of coordinates are smooth.

Catalogue: qt-thm-w-port-exists-chartedspace-ismanifold-of-surface -/
theorem exists_chartedSpace_isManifold {X : Type*} [TopologicalSpace X]
    (h : TopManifold.IsClosedManifold 2 X) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X,
      @IsManifold ℝ _ _ _ _ _ _ (𝓡 2) ∞ X _ cs :=
  sorry

/-- **Homogeneity lemma.**  Of two points of an open connected subset `U` of `ℝⁿ` the first is
carried to the second by a diffeomorphism `ψ 1` of `ℝⁿ` joined to the identity by a smooth family
of diffeomorphisms which all fix the points outside a compact subset of `U`.

Catalogue: qt-thm-w-port-exists-isisotopictoidin-apply-eq -/
theorem exists_supported_isotopy_apply_eq {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hc : IsConnected U) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hy : y ∈ U) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n),
      Manifold.IsCompactlySupportedIsotopy (𝓡 n) ψ ∧
        (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ t, ∀ z ∉ K, ψ t z = z) ∧ ψ 1 x = y :=
  sorry

/-- **Annular neighbourhoods.**  A simple closed curve `γ` in an open subset `U` of an oriented
surface is the central circle of an embedded annulus lying in `U`.

Convention: surface, curve and annulus are smooth, as in the tubular neighbourhood theorem that the text invokes; the surface is Hausdorff without boundary; the interval of the annulus is the whole line.
Catalogue: qt-thm-w-port-exists-annularband-subset -/
theorem exists_annularBand_subset {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) {U : Set F} (hU : IsOpen U) {γ : Circle → F}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ) (hγU : range γ ⊆ U) :
    ∃ e : Circle × ℝ → F,
      Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ e ∧ range e ⊆ U ∧
        ∀ z, e (z, 0) = γ z :=
  sorry

/-- **A curve crossed oddly does not separate.**  If smooth simple closed curves `γ` and `g` in a
connected open subset `U` of an oriented surface meet transversally in an odd number of points,
then `U \ γ` is connected.

Catalogue: qt-thm-w-port-ispreconnected-diff-of-odd -/
theorem isConnected_diff_range_of_odd {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) {U : Set F} (hU : IsOpen U) (hc : IsConnected U)
    {γ g : Circle → F} (hγ : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ)
    (hg : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ g) (hγU : range γ ⊆ U) (hgU : range g ⊆ U)
    (ht : Manifold.IsTransverse (𝓡 1) (𝓡 2) (𝓡 1) γ g)
    (hfin : (range γ ∩ range g).Finite) (hodd : Odd (range γ ∩ range g).ncard) :
    IsConnected (U \ range γ) :=
  sorry

end SurfaceTopology
