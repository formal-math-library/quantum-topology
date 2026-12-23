/-
Proofs of the ported results on the topology of surfaces.
-/
import Canon.Port.SurfaceTopology.Statements
import Canon.Lemmas.Surface.PlaneChartsDomain
import Canon.Lemmas.Surface.EmbeddedCircleBand
import Canon.Lemmas.Manifold.SupportedHomogeneity

/-!
# Topology of surfaces: proofs

## Main results

* invariance of domain, the homogeneity lemma, annular neighbourhoods and the non-separation
  theorem; the two smoothing results are proved in `Proofs.Smoothing`.
-/

open Set Function
open scoped Manifold ContDiff

-- instance resolution as in the statements, whose imports are fewer
attribute [local instance 2000] chartedSpaceSelf

namespace SurfaceTopology

/-- Invariance of domain for surfaces.

Route: `Brouwer.isOpen_image_of_injOn_of_charts`, invariance of domain read in charts; it is
proved from Brouwer's fixed point theorem in place of homology. -/
theorem isOpen_image_of_planeCharts_proved {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ φ.source)
    (hY : ∀ y : Y, ∃ ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 2)), y ∈ ψ.source)
    {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) :=
  Brouwer.isOpen_image_of_injOn_of_charts rfl hX hY hU hf hi

/-- The homogeneity lemma.

Route: `Manifold.exists_supported_isotopy_apply_eq`: nearby points by cut-off translations, as
in Milnor's proof, and connectedness. -/
theorem exists_supported_isotopy_apply_eq_proved {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hc : IsConnected U) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hy : y ∈ U) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n),
      Manifold.IsCompactlySupportedIsotopy (𝓡 n) ψ ∧
        (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ t, ∀ z ∉ K, ψ t z = z) ∧ ψ 1 x = y := by
  obtain ⟨ψ, h1, -, h0, hxy, K, hK, hKU, hid⟩ :=
    Manifold.exists_supported_isotopy_apply_eq hU hc.isPreconnected hx hy
  exact ⟨ψ, ⟨h1, h0, K, hK, hid⟩, ⟨K, hK, hKU, hid⟩, hxy⟩

/-- Annular neighbourhoods.

Route: `Surface.EmbeddedCircle.exists_annulus_subset`, from the band about a loop of an oriented
surface (`Surface.AnnulusExtension.exists_band_of_isLoop`), thinned into the open set. -/
theorem exists_annularBand_subset_proved {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) {U : Set F} (hU : IsOpen U) {γ : Circle → F}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ) (hγU : range γ ⊆ U) :
    ∃ e : Circle × ℝ → F,
      Manifold.IsSmoothEmbedding ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ e ∧ range e ⊆ U ∧
        ∀ z, e (z, 0) = γ z :=
  Surface.EmbeddedCircle.exists_annulus_subset (by simp) o hU hγ hγU

/-- A curve crossed oddly does not separate.

Route: `Surface.EmbeddedCircle.isConnected_diff_range_of_odd`: the two sides of a band and the
parity of the changes of side along the second curve, in place of intersection numbers mod 2. -/
theorem isConnected_diff_range_of_odd_proved {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) {U : Set F} (hU : IsOpen U) (hc : IsConnected U)
    {γ g : Circle → F} (hγ : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ)
    (hg : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ g) (hγU : range γ ⊆ U) (hgU : range g ⊆ U)
    (ht : Manifold.IsTransverse (𝓡 1) (𝓡 2) (𝓡 1) γ g)
    (hfin : (range γ ∩ range g).Finite) (hodd : Odd (range γ ∩ range g).ncard) :
    IsConnected (U \ range γ) :=
  Surface.EmbeddedCircle.isConnected_diff_range_of_odd (by simp) o hU hc hγ hg hγU hgU ht hfin
    hodd

end SurfaceTopology
