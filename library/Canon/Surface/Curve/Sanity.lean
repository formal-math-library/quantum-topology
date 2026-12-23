/-
Tests for the notions of `Canon.Surface.Curve`.
-/
import Canon.Surface.Curve
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Geometry.Manifold.ChartedSpace
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.PuncturedPlane
import Canon.Lemmas.Surface.PuncturedTorusCurve
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Lemmas.Surface.ProjectivePlaneCurve

/-!
# Tests for simple closed curves, discs and contractible curves

The examples live in the complex plane `ℂ`, its subsets such as the punctured plane
`{z : ℂ // z ≠ 0}`, the torus `Circle × Circle`, the real line and the closed unit disc.  The
proofs are in `Canon.Lemmas.Surface.Curve`; those resting on the Schoenflies theorem are in
`Canon.Lemmas.Surface.CurveSchoenflies` and `Canon.Lemmas.Surface.PuncturedPlane`.
-/

namespace Surface.CurveSanity

open Topology Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Simple closed curves -/

/-- A subset is a simple closed curve exactly when it is homeomorphic to the circle. -/
theorem isSimpleClosedCurve_iff_nonempty_homeomorph (C : Set X) :
    IsSimpleClosedCurve C ↔ Nonempty (Circle ≃ₜ C) :=
  Surface.isSimpleClosedCurve_iff_nonempty_homeomorph C

/-- In a Hausdorff space the image of an injective loop is a simple closed curve. -/
theorem isSimpleClosedCurve_range_of_injective [T2Space X] (γ : C(Circle, X))
    (hγ : Function.Injective γ) : IsSimpleClosedCurve (range γ) :=
  Surface.isSimpleClosedCurve_range_of_injective γ hγ

/-- The unit circle of the complex plane is a simple closed curve. -/
theorem isSimpleClosedCurve_unit_circle : IsSimpleClosedCurve (Metric.sphere (0 : ℂ) 1) :=
  Surface.isSimpleClosedCurve_unit_circle

/-- Every round circle of positive radius in the plane is a simple closed curve. -/
theorem isSimpleClosedCurve_sphere (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsSimpleClosedCurve (Metric.sphere c r) :=
  Surface.isSimpleClosedCurve_sphere c hr

/-- The meridian `{w = 1}` of the torus `Circle × Circle` is a simple closed curve. -/
theorem isSimpleClosedCurve_torus_meridian :
    IsSimpleClosedCurve {p : Circle × Circle | p.2 = 1} :=
  Surface.isSimpleClosedCurve_torus_meridian

/-- The longitude `{z = 1}` of the torus `Circle × Circle` is a simple closed curve. -/
theorem isSimpleClosedCurve_torus_longitude :
    IsSimpleClosedCurve {p : Circle × Circle | p.1 = 1} :=
  Surface.isSimpleClosedCurve_torus_longitude

/-- The diagonal of the torus (the curve of slope `(1, 1)`) is a simple closed curve. -/
theorem isSimpleClosedCurve_torus_diagonal :
    IsSimpleClosedCurve {p : Circle × Circle | p.1 = p.2} :=
  Surface.isSimpleClosedCurve_torus_diagonal

/-- A simple closed curve is compact. -/
theorem isCompact_of_isSimpleClosedCurve {C : Set X} (h : IsSimpleClosedCurve C) : IsCompact C :=
  Surface.IsSimpleClosedCurve.isCompact h

/-- A simple closed curve is connected. -/
theorem isConnected_of_isSimpleClosedCurve {C : Set X} (h : IsSimpleClosedCurve C) :
    IsConnected C :=
  Surface.IsSimpleClosedCurve.isConnected h

/-- A simple closed curve has infinitely many points. -/
theorem infinite_of_isSimpleClosedCurve {C : Set X} (h : IsSimpleClosedCurve C) : C.Infinite :=
  Surface.IsSimpleClosedCurve.infinite h

/-- Removing one point from a simple closed curve leaves a connected set. -/
theorem isConnected_diff_singleton_of_isSimpleClosedCurve {C : Set X} (h : IsSimpleClosedCurve C)
    {x : X} (hx : x ∈ C) : IsConnected (C \ {x}) :=
  Surface.IsSimpleClosedCurve.isConnected_diff_singleton h hx

/-- Removing two distinct points from a simple closed curve disconnects it. -/
theorem not_isPreconnected_diff_pair_of_isSimpleClosedCurve {C : Set X} (h : IsSimpleClosedCurve C)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) : ¬ IsPreconnected (C \ {x, y}) :=
  Surface.IsSimpleClosedCurve.not_isPreconnected_diff_pair h hx hy hxy

/-- The empty set is not a simple closed curve. -/
theorem not_isSimpleClosedCurve_empty : ¬ IsSimpleClosedCurve (∅ : Set X) :=
  Surface.not_isSimpleClosedCurve_empty

/-- A single point is not a simple closed curve. -/
theorem not_isSimpleClosedCurve_singleton (x : X) : ¬ IsSimpleClosedCurve ({x} : Set X) :=
  Surface.not_isSimpleClosedCurve_singleton x

/-- The real line contains no simple closed curve. -/
theorem not_isSimpleClosedCurve_real (C : Set ℝ) : ¬ IsSimpleClosedCurve C :=
  Surface.not_isSimpleClosedCurve_real C

/-- In particular a compact interval (an arc) is not a simple closed curve. -/
theorem not_isSimpleClosedCurve_Icc : ¬ IsSimpleClosedCurve (Icc (0 : ℝ) 1) :=
  Surface.not_isSimpleClosedCurve_Icc

/-- The whole plane is not a simple closed curve. -/
theorem not_isSimpleClosedCurve_univ_complex : ¬ IsSimpleClosedCurve (univ : Set ℂ) :=
  Surface.not_isSimpleClosedCurve_univ_complex

/-- The union of the meridian and the longitude of the torus (a figure eight) is not a simple
closed curve: removing the crossing point disconnects it. -/
theorem not_isSimpleClosedCurve_torus_figure_eight :
    ¬ IsSimpleClosedCurve {p : Circle × Circle | p.1 = 1 ∨ p.2 = 1} :=
  Surface.not_isSimpleClosedCurve_torus_figure_eight

/-- The image of a simple closed curve under an embedding is a simple closed curve. -/
theorem isSimpleClosedCurve_image_of_isEmbedding {C : Set X} (h : IsSimpleClosedCurve C) {e : X → Y}
    (he : IsEmbedding e) : IsSimpleClosedCurve (e '' C) :=
  Surface.IsSimpleClosedCurve.image h he

/-- A homeomorphism preserves and reflects simple closed curves. -/
theorem isSimpleClosedCurve_image_homeomorph (e : X ≃ₜ Y) (C : Set X) :
    IsSimpleClosedCurve (e '' C) ↔ IsSimpleClosedCurve C :=
  Surface.isSimpleClosedCurve_image_homeomorph e C

/-! ### Curves bounding a disc -/

/-- A curve that bounds a disc is a simple closed curve. -/
theorem isSimpleClosedCurve_of_boundsDisk {C : Set X} (h : BoundsDisk C) :
    IsSimpleClosedCurve C :=
  Surface.BoundsDisk.isSimpleClosedCurve h

/-- A curve that bounds a disc is contractible: the disc is a null-homotopy. -/
theorem isContractibleCurve_of_boundsDisk {C : Set X} (h : BoundsDisk C) :
    IsContractibleCurve C :=
  Surface.BoundsDisk.isContractibleCurve h

/-- The unit circle bounds the unit disc of the plane. -/
theorem boundsDisk_unit_circle : BoundsDisk (Metric.sphere (0 : ℂ) 1) :=
  Surface.boundsDisk_unit_circle

/-- Inside the closed unit disc, a surface with boundary, the boundary circle bounds a disc. -/
theorem boundsDisk_boundary_closedBall :
    BoundsDisk {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
  Surface.boundsDisk_boundary_closedBall

/-- The image of a curve bounding a disc under an embedding bounds a disc. -/
theorem boundsDisk_image_of_isEmbedding {C : Set X} (h : BoundsDisk C) {e : X → Y}
    (he : IsEmbedding e) : BoundsDisk (e '' C) :=
  Surface.BoundsDisk.image h he

/-- A homeomorphism preserves and reflects the curves that bound a disc. -/
theorem boundsDisk_image_homeomorph (e : X ≃ₜ Y) (C : Set X) :
    BoundsDisk (e '' C) ↔ BoundsDisk C :=
  Surface.boundsDisk_image_homeomorph e C

/-- Every round circle of positive radius in the plane bounds a disc. -/
theorem boundsDisk_sphere (c : ℂ) {r : ℝ} (hr : 0 < r) : BoundsDisk (Metric.sphere c r) :=
  Surface.boundsDisk_sphere c hr

/-- A small coordinate circle on the torus bounds a disc. -/
theorem boundsDisk_torus_small_circle :
    BoundsDisk ((fun z : ℂ => (Circle.exp z.re, Circle.exp z.im)) '' Metric.sphere (0 : ℂ) 1) :=
  Surface.boundsDisk_torus_small_circle

/-- The Schoenflies theorem: in the plane every simple closed curve bounds a disc. -/
theorem boundsDisk_of_isSimpleClosedCurve_complex {C : Set ℂ} (h : IsSimpleClosedCurve C) :
    BoundsDisk C :=
  h.boundsDisk_complex

/-- A round circle in a subset `U` of the plane bounds a disc of `U` exactly when the round
closed disc lies in `U`. -/
theorem boundsDisk_subtype_sphere_iff {U : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : Metric.sphere c r ⊆ U) :
    BoundsDisk {x : ↥U | (x : ℂ) ∈ Metric.sphere c r} ↔ Metric.closedBall c r ⊆ U :=
  Surface.PuncturedPlane.exists_isEmbedding_closedBall_iff hr hS

/-- In the punctured plane a round circle bounds a disc exactly when it does not go around the
puncture. -/
theorem boundsDisk_punctured_plane_sphere_iff {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : ‖c‖ ≠ r) :
    BoundsDisk {x : {z : ℂ // z ≠ 0} | (x : ℂ) ∈ Metric.sphere c r} ↔ r < ‖c‖ := by
  have hS : Metric.sphere c r ⊆ {z : ℂ | z ≠ 0} := by
    rintro z hz rfl
    exact hc (by simpa [dist_comm] using hz)
  have h := Surface.PuncturedPlane.exists_isEmbedding_closedBall_iff hr hS
  have h' : Metric.closedBall c r ⊆ {z : ℂ | z ≠ 0} ↔ r < ‖c‖ := by
    constructor
    · intro hsub
      by_contra hle
      exact hsub (show (0 : ℂ) ∈ Metric.closedBall c r by simpa [dist_comm] using not_lt.1 hle) rfl
    · rintro hlt z hz rfl
      exact absurd hlt (not_lt.2 (by simpa [dist_comm] using hz))
  exact h.trans h'

/-- In the punctured plane, an open annulus, a simple closed curve that does not bound a disc is
ambient isotopic to the unit circle. -/
theorem ambientIsotopic_punctured_plane_unit_circle {C : Set {z : ℂ // z ≠ 0}}
    (h : IsSimpleClosedCurve C) (hC : ¬ BoundsDisk C) :
    Knot.AmbientIsotopic C {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} :=
  h.ambientIsotopic_punctured_plane_unit_circle hC

/-- On the torus the curves that bound a disc are exactly the contractible curves. -/
theorem boundsDisk_torus_iff_isContractibleCurve (C : Set (Circle × Circle)) :
    BoundsDisk C ↔ IsContractibleCurve C :=
  Surface.boundsDisk_torus_iff

/-- Change of coordinates on the torus: a simple closed curve of the torus that does not bound a
disc is the image of the meridian under a homeomorphism of the torus. -/
theorem exists_homeomorph_image_torus_meridian {C : Set (Circle × Circle)}
    (h : IsSimpleClosedCurve C) (hC : ¬ BoundsDisk C) :
    ∃ e : Circle × Circle ≃ₜ Circle × Circle, e '' {p | p.2 = 1} = C :=
  h.exists_homeomorph_image_torus hC

/-- The empty set does not bound a disc. -/
theorem not_boundsDisk_empty : ¬ BoundsDisk (∅ : Set X) :=
  Surface.not_boundsDisk_empty

/-- A point does not bound a disc. -/
theorem not_boundsDisk_singleton (x : X) : ¬ BoundsDisk ({x} : Set X) :=
  Surface.not_boundsDisk_singleton x

/-! ### Contractible curves -/

/-- A contractible curve is a simple closed curve. -/
theorem isSimpleClosedCurve_of_isContractibleCurve {C : Set X} (h : IsContractibleCurve C) :
    IsSimpleClosedCurve C :=
  Surface.IsContractibleCurve.isSimpleClosedCurve h

/-- Non-example. The union of the meridian and the longitude of the torus is not a contractible
curve: a contractible curve has no crossing. -/
theorem not_isContractibleCurve_torus_figure_eight :
    ¬ IsContractibleCurve {p : Circle × Circle | p.1 = 1 ∨ p.2 = 1} := fun h =>
  not_isSimpleClosedCurve_torus_figure_eight (isSimpleClosedCurve_of_isContractibleCurve h)

/-- Contractibility of a curve does not depend on the parametrisation: every parametrisation
of a contractible curve is null-homotopic. -/
theorem isContractibleCurve_iff_forall_parametrisation (C : Set X) :
    IsContractibleCurve C ↔ IsSimpleClosedCurve C ∧
      ∀ γ : C(Circle, X), IsEmbedding γ → range γ = C → γ.Nullhomotopic :=
  Surface.isContractibleCurve_iff_forall_parametrisation C

/-- In a contractible space every simple closed curve is contractible. -/
theorem isContractibleCurve_of_contractibleSpace [ContractibleSpace X] {C : Set X}
    (h : IsSimpleClosedCurve C) : IsContractibleCurve C :=
  Surface.IsSimpleClosedCurve.isContractibleCurve h

/-- The unit circle is contractible in the plane. -/
theorem isContractibleCurve_unit_circle : IsContractibleCurve (Metric.sphere (0 : ℂ) 1) :=
  Surface.isContractibleCurve_unit_circle

/-- An embedded circle that some map to the circle sends identically onto the circle is not
contractible. -/
theorem not_isContractibleCurve_of_retraction (γ : C(Circle, X)) (hγ : IsEmbedding γ)
    (r : C(X, Circle)) (h : ∀ z, r (γ z) = z) : ¬ IsContractibleCurve (range γ) :=
  Surface.not_isContractibleCurve_of_retraction γ hγ r h

/-- The unit circle is a simple closed curve in the punctured plane. -/
theorem isSimpleClosedCurve_punctured_plane_unit_circle :
    IsSimpleClosedCurve {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} :=
  Surface.isSimpleClosedCurve_punctured_plane_unit_circle

/-- The unit circle is not contractible in the punctured plane. -/
theorem not_isContractibleCurve_punctured_plane_unit_circle :
    ¬ IsContractibleCurve {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} :=
  Surface.not_isContractibleCurve_punctured_plane_unit_circle

/-- The unit circle does not bound a disc in the punctured plane. -/
theorem not_boundsDisk_punctured_plane_unit_circle :
    ¬ BoundsDisk {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} :=
  Surface.not_boundsDisk_punctured_plane_unit_circle

/-- The meridian of the torus is not contractible. -/
theorem not_isContractibleCurve_torus_meridian :
    ¬ IsContractibleCurve {p : Circle × Circle | p.2 = 1} :=
  Surface.not_isContractibleCurve_torus_meridian

/-- The longitude of the torus is not contractible. -/
theorem not_isContractibleCurve_torus_longitude :
    ¬ IsContractibleCurve {p : Circle × Circle | p.1 = 1} :=
  Surface.not_isContractibleCurve_torus_longitude

/-- The diagonal of the torus is not contractible. -/
theorem not_isContractibleCurve_torus_diagonal :
    ¬ IsContractibleCurve {p : Circle × Circle | p.1 = p.2} :=
  Surface.not_isContractibleCurve_torus_diagonal

/-- The meridian of the torus does not bound a disc. -/
theorem not_boundsDisk_torus_meridian : ¬ BoundsDisk {p : Circle × Circle | p.2 = 1} :=
  Surface.not_boundsDisk_torus_meridian

/-- The longitude of the torus does not bound a disc. -/
theorem not_boundsDisk_torus_longitude : ¬ BoundsDisk {p : Circle × Circle | p.1 = 1} :=
  Surface.not_boundsDisk_torus_longitude

/-- **Contractible is more than trivial in homology.** On the torus without a point some simple
closed curve is not contractible and does not bound a disc, though every map from the surface to the
circle is null-homotopic along it: the small circle about the missing point, which bounds the rest of
the torus. -/
theorem exists_not_isContractibleCurve_punctured_torus :
    ∃ γ : C(Circle, {p : Circle × Circle // p ≠ 1}), IsEmbedding γ ∧
      (∀ r : C({p : Circle × Circle // p ≠ 1}, Circle), (r.comp γ).Nullhomotopic) ∧
        ¬ IsContractibleCurve (range γ) ∧ ¬ BoundsDisk (range γ) := by
  have h : ¬ IsContractibleCurve (range PuncturedTorus.loop) := fun h =>
    PuncturedTorus.not_nullhomotopic_loop
      (((isContractibleCurve_iff_forall_parametrisation _).1 h).2 _ PuncturedTorus.isEmbedding_loop
        rfl)
  exact ⟨_, PuncturedTorus.isEmbedding_loop, PuncturedTorus.nullhomotopic_comp_loop, h,
    fun hb => h (isContractibleCurve_of_boundsDisk hb)⟩

/-- A small coordinate circle on the torus is contractible. -/
theorem isContractibleCurve_torus_small_circle :
    IsContractibleCurve
      ((fun z : ℂ => (Circle.exp z.re, Circle.exp z.im)) '' Metric.sphere (0 : ℂ) 1) :=
  Surface.isContractibleCurve_torus_small_circle

/-- The image of a contractible curve under an embedding is contractible. -/
theorem isContractibleCurve_image_of_isEmbedding {C : Set X} (h : IsContractibleCurve C)
    {e : X → Y} (he : IsEmbedding e) : IsContractibleCurve (e '' C) :=
  Surface.IsContractibleCurve.image h he

/-- A homeomorphism preserves and reflects contractible curves. -/
theorem isContractibleCurve_image_homeomorph (e : X ≃ₜ Y) (C : Set X) :
    IsContractibleCurve (e '' C) ↔ IsContractibleCurve C :=
  Surface.isContractibleCurve_image_homeomorph e C

/-! ### Agreement with trivial circles on surfaces -/

/-- In the plane the contractible curves are exactly the curves that bound a disc. -/
theorem isContractibleCurve_complex_iff_boundsDisk (C : Set ℂ) :
    IsContractibleCurve C ↔ BoundsDisk C :=
  ⟨fun h => h.isSimpleClosedCurve.boundsDisk_complex, Surface.BoundsDisk.isContractibleCurve⟩

/-- On the sphere the contractible curves are exactly the curves that bound a disc. -/
theorem isContractibleCurve_sphere_iff_boundsDisk
    (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsContractibleCurve C ↔ BoundsDisk C :=
  ⟨fun h => h.isSimpleClosedCurve.boundsDisk_sphere, Surface.BoundsDisk.isContractibleCurve⟩

/-- In the closed disc, a surface with boundary, the contractible curves are exactly the curves
that bound a disc. -/
theorem isContractibleCurve_closedBall_iff_boundsDisk (C : Set (Metric.closedBall (0 : ℂ) 1)) :
    IsContractibleCurve C ↔ BoundsDisk C :=
  ⟨fun h => h.isSimpleClosedCurve.boundsDisk_closedBall, Surface.BoundsDisk.isContractibleCurve⟩

/-- In the punctured plane the contractible curves are exactly the curves that bound a disc. -/
theorem isContractibleCurve_punctured_plane_iff_boundsDisk (C : Set {z : ℂ // z ≠ 0}) :
    IsContractibleCurve C ↔ BoundsDisk C :=
  ⟨fun h => h.boundsDisk_punctured_plane, Surface.BoundsDisk.isContractibleCurve⟩

/-- On an annulus, with or without its boundary circles, the contractible curves are exactly the
curves that bound a disc. -/
theorem isContractibleCurve_annulus_iff_boundsDisk {J : Set ℝ} (hJ : J.OrdConnected)
    (C : Set (Circle × J)) : IsContractibleCurve C ↔ BoundsDisk C :=
  ⟨fun h => h.boundsDisk_circle_prod hJ, Surface.BoundsDisk.isContractibleCurve⟩

/-- On the projective plane, a quotient of the sphere by the antipodal map and a surface which is
not orientable, the contractible curves are exactly the curves that bound a disc. -/
theorem isContractibleCurve_projectivePlane_iff_boundsDisk {P : Type*} [TopologicalSpace P]
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → P} (hq : IsQuotientMap q)
    (hfib : ∀ v w, q v = q w ↔ v = w ∨ v = -w) (C : Set P) :
    IsContractibleCurve C ↔ BoundsDisk C :=
  ⟨fun h => h.boundsDisk_of_antipodal hq hfib, Surface.BoundsDisk.isContractibleCurve⟩

/-! ### On a surface: the frontier of a closed disc -/

/-- In a surface without boundary (a Hausdorff space locally homeomorphic to the plane) the
frontier of an embedded closed disc is the image of the unit circle, by invariance of domain. -/
theorem frontier_range_closedBall {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace ℂ F]
    {f : Metric.closedBall (0 : ℂ) 1 → F} (hf : IsEmbedding f) :
    frontier (range f) = f '' {z | ‖(z : ℂ)‖ = 1} := by
  have hclosed : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hopen : IsOpen (f '' {x | ‖(x : ℂ)‖ < 1}) :=
    Brouwer.isOpen_image_ball_of_continuous_of_injective rfl continuous_id
      Function.injective_id
      (fun q => ⟨chartAt ℂ q, mem_chart_source ℂ q⟩) hf.continuous hf.injective
  have hle : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 :=
    fun z => mem_closedBall_zero_iff.1 z.2
  have hint : interior (range f) = f '' {x | ‖(x : ℂ)‖ < 1} := by
    refine Subset.antisymm ?_ (interior_maximal (image_subset_range _ _) hopen)
    intro y hy
    obtain ⟨z, rfl⟩ := interior_subset hy
    refine ⟨z, ?_, rfl⟩
    let U : TopologicalSpace.Opens F := ⟨interior (range f), isOpen_interior⟩
    let e := hf.toHomeomorph
    let g : U → ℂ := fun y => (e.symm ⟨y.1, interior_subset y.2⟩ : ℂ)
    have hg : Continuous g := continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_subtype_val.subtype_mk fun y => interior_subset y.2))
    have hgi : Function.Injective g := fun a b h => by
      have h' := e.symm.injective (Subtype.ext h)
      exact Subtype.ext (congrArg (fun x : range f => (x : F)) h')
    have hr : IsOpen (range g) := (Brouwer.isOpenMap_of_continuous_of_injective (F := ℂ)
      rfl continuous_id Function.injective_id
      (fun p => ⟨chartAt ℂ p, mem_chart_source ℂ p⟩)
      (fun q => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ q⟩) hg hgi).isOpen_range
    have hz : (z : ℂ) ∈ interior (Metric.closedBall (0 : ℂ) 1) := by
      refine interior_maximal ?_ hr ⟨⟨f z, hy⟩, congrArg Subtype.val (e.symm_apply_apply z)⟩
      rintro _ ⟨w, rfl⟩
      exact (e.symm _).2
    rw [interior_closedBall (0 : ℂ) one_ne_zero] at hz
    exact mem_ball_zero_iff.1 hz
  rw [hclosed.frontier_eq, hint]
  ext y
  constructor
  · rintro ⟨⟨z, rfl⟩, hz⟩
    exact ⟨z, (hle z).antisymm (not_lt.1 fun h => hz ⟨z, h, rfl⟩), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨mem_range_self z, fun ⟨w, hw, he⟩ => (hf.injective he ▸ hw).ne hz⟩

/-- The source's notion on a surface `F` without boundary: `C` bounds a disc exactly when some
subset `D` of `F` is homeomorphic to the closed disc and has `C` as its frontier. -/
theorem boundsDisk_iff_exists_frontier_eq {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace ℂ F] (C : Set F) :
    BoundsDisk C ↔
      ∃ D : Set F, Nonempty (Metric.closedBall (0 : ℂ) 1 ≃ₜ D) ∧ frontier D = C := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨range f, ⟨hf.toHomeomorph⟩, frontier_range_closedBall hf⟩
  · rintro ⟨D, ⟨e⟩, rfl⟩
    have hf : IsEmbedding (Subtype.val ∘ e) := IsEmbedding.subtypeVal.comp e.isEmbedding
    have hr : range (Subtype.val ∘ e) = D := by
      rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
    exact ⟨_, hf, (frontier_range_closedBall hf).symm.trans (congrArg frontier hr)⟩

/-- A subset of a surface that bounds a disc is a circle on the surface, a simple closed curve, and
it is closed with empty interior. -/
theorem isClosed_and_interior_eq_empty_of_boundsDisk {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace ℂ F] {C : Set F} (h : BoundsDisk C) :
    IsClosed C ∧ interior C = ∅ := by
  obtain ⟨D, ⟨e⟩, rfl⟩ := (boundsDisk_iff_exists_frontier_eq C).1 h
  have hD : IsClosed D := by
    have : CompactSpace D := e.compactSpace
    exact (isCompact_iff_compactSpace.2 this).isClosed
  exact ⟨isClosed_frontier, interior_frontier hD⟩

end Surface.CurveSanity
