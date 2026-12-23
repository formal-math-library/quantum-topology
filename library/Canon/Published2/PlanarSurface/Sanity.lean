/-
Tests for the disc and the annulus with marked points and for the pair of pants.
-/
import Canon.Published2.PlanarSurface
import Canon.Skein.MultiCurve.DehnThurston
import Canon.Surface.ESurface.Sanity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for `Published2.PlanarSurface`

* All three surfaces are oriented as domains of the plane: their inclusions in the plane preserve
  the orientation.
* `markedDisc`: its points are those of the closed unit disc and its boundary is the unit circle.
  For every `m ≥ 1` there is an `m`-gon, a disc with `m` marked points on its boundary; a disc with
  a marked centre is not a marked surface in the narrow sense, where all marked points are on the
  boundary.
* `markedAnnulus`: it has two marked points, one opposite the other, both on the outer boundary
  circle; the inner boundary circle has none, so it is not an extended surface.
* `pairOfPants`: its marked points are the lowest points of its three boundary circles, one on each;
  its interior is connected.  It is the example that the tests of `Surface.ESurface` use, and half
  the size of the model `DehnThurston.pants` of the library.
-/

namespace Published2.PlanarSurface.Sanity

open scoped Manifold ContDiff
open Set Surface TopologicalFour

/-! ### The orientations -/

/-- The inclusion of the disc in the plane preserves the orientation. -/
theorem markedDisc_orientation (M : Finset ClosedDisc) :
    (markedDisc M).orientation.Preserves CircleDomain.planeOrientation ClosedDisc.val :=
  Manifold.Orientation.preserves_comap _ _ (unitCircleDomain.contMDiff_val.of_le (by simp))
    unitCircleDomain.bijective_mfderiv_val

/-- The inclusion of the annulus in the plane preserves the orientation. -/
theorem markedAnnulus_orientation :
    markedAnnulus.orientation.Preserves CircleDomain.planeOrientation Subtype.val :=
  Manifold.Orientation.preserves_comap _ _ (AnnulusModel.annulus.contMDiff_val.of_le (by simp))
    AnnulusModel.annulus.bijective_mfderiv_val

/-- The inclusion of the pair of pants in the plane preserves the orientation. -/
theorem pairOfPants_orientation :
    pairOfPants.orientation.Preserves CircleDomain.planeOrientation Subtype.val :=
  Manifold.Orientation.preserves_comap _ _ (PantsModel.pants.contMDiff_val.of_le (by simp))
    PantsModel.pants.bijective_mfderiv_val

/-! ### The disc -/

/-- The points of the disc are those of the closed unit disc of the plane. -/
theorem range_val : range ClosedDisc.val = Metric.closedBall 0 1 := by
  ext z
  rw [mem_closedBall_zero_iff]
  exact ⟨fun ⟨x, hx⟩ => hx ▸ x.norm_val_le, fun hz => ⟨.mk z hz, rfl⟩⟩

/-- All marked points are on the boundary exactly when they are on the unit circle. -/
theorem isMarkedSurface_markedDisc_iff (M : Finset ClosedDisc) :
    (markedDisc M).IsMarkedSurface ↔ ∀ p ∈ M, ‖p.val‖ = 1 :=
  forall₂_congr fun p _ => ClosedDisc.isBoundaryPoint_iff p

/-- **The polygons.**  For every `m ≥ 1` there is an `m`-gon: a disc with `m` marked points, all of
them on its boundary. -/
theorem exists_polygon (m : ℕ) (hm : m ≠ 0) :
    ∃ M : Finset ClosedDisc, (markedDisc M).marked.card = m ∧ (markedDisc M).IsMarkedSurface := by
  classical
  have hζ := Complex.isPrimitiveRoot_exp m hm
  have h1 : ∀ k : ℕ, ‖Complex.exp (2 * Real.pi * Complex.I / m) ^ k‖ = 1 := fun k => by
    rw [norm_pow, hζ.norm'_eq_one hm, one_pow]
  refine ⟨(Finset.range m).image fun k => .mk (Complex.exp (2 * Real.pi * Complex.I / m) ^ k)
    (h1 k).le, ?_, (isMarkedSurface_markedDisc_iff _).2 fun p hp => ?_⟩
  · refine (Finset.card_image_of_injOn fun k hk l hl h => ?_).trans (Finset.card_range m)
    exact hζ.pow_inj (Finset.mem_range.1 hk) (Finset.mem_range.1 hl) (congrArg ClosedDisc.val h)
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
    exact h1 k

/-- A disc with a marked centre is a punctured one: not all its marked points are on the
boundary. -/
theorem not_isMarkedSurface_centre :
    ¬ (markedDisc {ClosedDisc.mk 0 (by simp)}).IsMarkedSurface := fun h => by
  have h1 := (isMarkedSurface_markedDisc_iff _).1 h _ (Finset.mem_singleton_self _)
  simp at h1

/-! ### The annulus -/

/-- The annulus has two marked points, `2` and `-2`. -/
theorem coe_mem_markedAnnulus (p : AnnulusModel.Annulus) :
    p ∈ markedAnnulus.marked ↔ (p : ℂ) = 2 ∨ (p : ℂ) = -2 := by
  simp [markedAnnulus, Subtype.ext_iff]

/-- Both marked points are on the outer boundary circle. -/
theorem norm_of_mem_markedAnnulus :
    ∀ p ∈ markedAnnulus.marked, ‖(p : ℂ)‖ = 2 := fun p hp => by
  rcases (coe_mem_markedAnnulus p).1 hp with h | h <;> simp [h]

/-- All marked points of the annulus are on its boundary. -/
theorem isMarkedSurface_markedAnnulus : markedAnnulus.IsMarkedSurface := fun p hp =>
  AnnulusModel.mem_boundary.2 (Or.inr (norm_of_mem_markedAnnulus p hp))

/-- The annulus is not an extended surface: its inner boundary circle has no marked point. -/
theorem markedAnnulus_ne_eSurface (X : ESurface (𝓡∂ 2) AnnulusModel.Annulus) :
    X.markedPoints ≠ markedAnnulus.marked := fun h => by
  let q : AnnulusModel.Annulus := ⟨1, AnnulusModel.mem_carrier.2 (by simp)⟩
  have hq : ‖(q : ℂ)‖ = 1 := norm_one
  have h1 : (q : ℂ) ∈ Metric.sphere (AnnulusModel.annulus.centre 1)
      (AnnulusModel.annulus.radius 1) := by
    simp [AnnulusModel.annulus, hq]
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ :=
    X.existsUnique_markedPoint q (AnnulusModel.mem_boundary.2 (Or.inl hq))
  rw [AnnulusModel.annulus.connectedComponentIn_boundary h1] at hp'
  rw [h] at hp
  have h2 : ‖(p : ℂ)‖ = 1 := by simpa [AnnulusModel.annulus] using mem_sphere_iff_norm.1 hp'
  rw [norm_of_mem_markedAnnulus p hp] at h2
  norm_num at h2

/-! ### The pair of pants -/

/-- The pair of pants is the example in the tests of extended surfaces. -/
theorem pairOfPants_eq : pairOfPants = ESurfaceSanity.pantsExample :=
  rfl

/-- The marked points of the pair of pants are the lowest points of the circle of radius `2` about
`0` and of the circles of radius `1/2` about `-1` and `1`. -/
theorem coe_mem_pairOfPants (p : PantsModel.Pants) :
    p ∈ pairOfPants.markedPoints ↔
      (p : ℂ) = -2 * Complex.I ∨ (p : ℂ) = -1 - Complex.I / 2 ∨ (p : ℂ) = 1 - Complex.I / 2 := by
  change (p : ℂ) ∈ Planar.vertices 2 Planar.pantsHoles ↔ _
  rw [PantsModel.vertices_eq]
  rfl

/-- The model pair of pants of the Dehn–Thurston coordinates is this one, twice as large. -/
theorem two_mul_mem_pants (p : ℂ) :
    2 * p ∈ DehnThurston.pants ↔ p ∈ PantsModel.pants.carrier := by
  have h1 : ‖2 * p + 2‖ = 2 * ‖p + 1‖ := by
    rw [show 2 * p + 2 = 2 * (p + 1) by ring, norm_mul]; simp
  have h2 : ‖2 * p - 2‖ = 2 * ‖p - 1‖ := by
    rw [show 2 * p - 2 = 2 * (p - 1) by ring, norm_mul]; simp
  rw [PantsModel.carrier_eq]
  simp [DehnThurston.pants, Planar.holedDisc, Planar.pantsHoles, dist_eq_norm, h1, h2]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_⟩ <;> linarith [h.1, h.2.1, h.2.2]

/-- The interior of the pair of pants is connected. -/
theorem isPreconnected_interior : IsPreconnected ((𝓡∂ 2).interior PantsModel.Pants) := by
  have h : (𝓡∂ 2).interior PantsModel.Pants = Subtype.val ⁻¹' PantsModel.pants.inner := by
    rw [← ModelWithCorners.compl_boundary, PantsModel.boundary_eq]
    ext p
    simp
  rw [h, ← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 PantsModel.pants.inner_subset_carrier]
  exact PantsModel.isPreconnected_inner

end Published2.PlanarSurface.Sanity
