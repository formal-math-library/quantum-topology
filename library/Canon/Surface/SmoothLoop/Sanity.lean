/-
Tests for `Canon.Surface.SmoothLoop`.
-/
import Canon.Surface.SmoothLoop
import Canon.Lemmas.Surface.CircleImmersion.Sheared
import Canon.Lemmas.Surface.SmoothLoop

/-!
# Tests for loops on smooth surfaces

* The notion of the source: on a manifold without boundary the loops are the images of the
  smooth embeddings of the circle in the sense of Mathlib; on every manifold they are the images
  of the regular closed curves on the line that are injective on a period.
* The other forms in the library: a loop is a simple closed curve (the topological notion); on a
  surface modelled on the half-plane the loops in the interior are the smooth simple closed
  curves given by curves of period one; a curve that bounds a smooth disc is a loop.
* Examples: round circles in the plane, the circle itself, the meridians of the torus, and on
  the standard closed surface of genus `g`, so in genus two and more, the circle around a hole.
* What fails: the empty set, a point, the plane; a square, which has corners; a teardrop, the
  image of a smooth injective map of the circle that is not an immersion; a sheared circle, the
  image of an injective immersion of the circle that is only of class `C¹`; a figure eight, the
  image of an immersion of the circle that is not injective.
* Properties: loops are compact, connected, infinite, stay connected when a point is removed,
  and diffeomorphisms preserve and reflect them.
-/

namespace Surface.SmoothLoopSanity

open scoped Manifold ContDiff
open Set Function

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [T2Space S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
  [T2Space S'] [IsManifold I' ∞ S']

/-! ### The notion of the source -/

/-- On a finite-dimensional manifold without boundary, the loops are the images of the smooth
embeddings of the circle, in the sense of Mathlib. -/
theorem isSmoothLoop_iff_exists_isSmoothEmbedding {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {N : Type*} [TopologicalSpace N] [ChartedSpace V N]
    [T2Space N] [IsManifold 𝓘(ℝ, V) ∞ N] (C : Set N) :
    IsSmoothLoop 𝓘(ℝ, V) C ↔
      ∃ γ : Circle → N, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, V) ∞ γ ∧ range γ = C := by
  have hC : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  constructor
  · rintro ⟨γ, hsm, hinj, hd, hr⟩
    exact ⟨γ, (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2 ⟨hsm, hinj, hd⟩, hr⟩
  · rintro ⟨γ, hγ, hr⟩
    obtain ⟨hsm, hinj, hd⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hγ
    exact ⟨γ, hsm, hinj, hd, hr⟩

/-- On every Hausdorff manifold, with or without boundary, the parametrisation of a loop is a
topological embedding of the circle: the loops are the images of the smooth immersions of the
circle that are topological embeddings. -/
theorem isSmoothLoop_iff_exists_isEmbedding (C : Set S) :
    IsSmoothLoop I C ↔ ∃ γ : Circle → S, ContMDiff (𝓡 1) I ∞ γ ∧ Topology.IsEmbedding γ ∧
      (∀ z, Injective (mfderiv (𝓡 1) I γ z)) ∧ range γ = C := by
  constructor
  · rintro ⟨γ, hsm, hinj, hd, hr⟩
    exact ⟨γ, hsm, (hsm.continuous.isClosedEmbedding hinj).isEmbedding, hd, hr⟩
  · rintro ⟨γ, hsm, hemb, hd, hr⟩
    exact ⟨γ, hsm, hemb.injective, hd, hr⟩

/-- The loops are the images of the smooth closed curves of period `2π` on the line, with
nowhere vanishing velocity, that take the same value at two parameters only if they differ by a
multiple of `2π`. -/
theorem isSmoothLoop_iff_exists_periodic (C : Set S) :
    IsSmoothLoop I C ↔ ∃ γ : ℝ → S, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ Periodic γ (2 * Real.pi) ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) ∧
      (∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧ range γ = C := by
  refine ⟨fun h => h.exists_periodic, ?_⟩
  rintro ⟨γ, hsm, hper, hd, hinj, rfl⟩
  exact isSmoothLoop_range_of_periodic hsm hper hd hinj

/-! ### The other forms in the library -/

/-- A loop is a simple closed curve: the image of a topological embedding of the circle. -/
theorem isSimpleClosedCurve_of_isSmoothLoop {C : Set S} (h : IsSmoothLoop I C) :
    IsSimpleClosedCurve C :=
  h.isSimpleClosedCurve

/-- On a surface modelled on the half-plane, the smooth simple closed curves of
`Surface.IsSmoothSimpleClosedCurve`, given by curves of period one on the line, are the loops
that lie in the interior of the surface. -/
theorem isSmoothSimpleClosedCurve_iff {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] (C : Set F) :
    IsSmoothSimpleClosedCurve C ↔
      IsSmoothLoop (𝓡∂ 2) C ∧ ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x :=
  isSmoothSimpleClosedCurve_iff_isSmoothLoop

/-- A trivial loop is a loop: a subset that bounds a smooth disc in a surface is a loop. -/
theorem isSmoothLoop_of_boundsSmoothDisk {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {C : Set F}
    (h : BoundsSmoothDisk C) : IsSmoothLoop (𝓡∂ 2) C :=
  h.isSmoothLoop

/-! ### Properties -/

/-- A loop is compact. -/
theorem isCompact_of_isSmoothLoop {C : Set S} (h : IsSmoothLoop I C) : IsCompact C :=
  h.isSimpleClosedCurve.isCompact

/-- A loop is connected. -/
theorem isConnected_of_isSmoothLoop {C : Set S} (h : IsSmoothLoop I C) : IsConnected C :=
  h.isSimpleClosedCurve.isConnected

/-- A loop has infinitely many points. -/
theorem infinite_of_isSmoothLoop {C : Set S} (h : IsSmoothLoop I C) : C.Infinite :=
  h.isSimpleClosedCurve.infinite

/-- A loop stays connected when one of its points is removed. -/
theorem isConnected_diff_singleton_of_isSmoothLoop {C : Set S} (h : IsSmoothLoop I C) {x : S}
    (hx : x ∈ C) : IsConnected (C \ {x}) :=
  h.isSimpleClosedCurve.isConnected_diff_singleton hx

/-- A diffeomorphism preserves and reflects loops. -/
theorem isSmoothLoop_image_diffeomorph (φ : S ≃ₘ^∞⟮I, I'⟯ S') (C : Set S) :
    IsSmoothLoop I' (φ '' C) ↔ IsSmoothLoop I C :=
  isSmoothLoop_image_diffeomorph_iff φ

/-- The empty set is not a loop. -/
theorem not_isSmoothLoop_empty : ¬ IsSmoothLoop I (∅ : Set S) :=
  fun h => not_isSimpleClosedCurve_empty h.isSimpleClosedCurve

/-- A point is not a loop. -/
theorem not_isSmoothLoop_singleton (x : S) : ¬ IsSmoothLoop I ({x} : Set S) :=
  fun h => not_isSimpleClosedCurve_singleton x h.isSimpleClosedCurve

end General

/-! ### Examples -/

/-- The unit circle of the plane is a loop. -/
theorem isSmoothLoop_unit_circle : IsSmoothLoop 𝓘(ℝ, ℂ) (Metric.sphere (0 : ℂ) 1) :=
  isSmoothLoop_sphere 0 one_pos

/-- Every round circle of the plane is a loop. -/
theorem isSmoothLoop_round_circle (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsSmoothLoop 𝓘(ℝ, ℂ) (Metric.sphere c r) :=
  isSmoothLoop_sphere c hr

/-- The circle is a loop in itself. -/
theorem isSmoothLoop_univ_circle : IsSmoothLoop (𝓡 1) (univ : Set Circle) :=
  ⟨id, contMDiff_id, injective_id, fun z => by rw [mfderiv_id]; exact injective_id, range_id⟩

/-- The meridians `Circle × {w}` of the torus are loops. -/
theorem isSmoothLoop_torus_meridian' (w : Circle) :
    IsSmoothLoop ((𝓡 1).prod (𝓡 1)) (range fun z : Circle => (z, w)) :=
  isSmoothLoop_torus_meridian w

/-- On the standard closed surface of genus `g`, in particular in genus two and more, the circle
around the `i`-th hole, `z ↦ (cᵢ + r Re z, r Im z, 0)`, is a loop. -/
theorem isSmoothLoop_standard_hole (g : ℕ) (i : Fin g) :
    IsSmoothLoop (𝓡 2) (range (holeLoop g i)) :=
  isSmoothLoop_range_holeLoop g i

/-- The points of the circle around the `i`-th hole of the standard surface. -/
theorem coe_holeLoop (g : ℕ) (i : Fin g) (z : Circle) :
    ((holeLoop g i z : standard g) : EuclideanSpace ℝ (Fin 3)) =
      !₂[holeCentre g i + holeRadius g * (z : ℂ).re, holeRadius g * (z : ℂ).im, 0] :=
  rfl

/-! ### What fails -/

/-- The plane is not a loop. -/
theorem not_isSmoothLoop_univ_complex : ¬ IsSmoothLoop 𝓘(ℝ, ℂ) (univ : Set ℂ) :=
  fun h => not_isSimpleClosedCurve_univ_complex h.isSimpleClosedCurve

/-- The boundary of the square `[-1, 1]²` is not a loop: it has corners. -/
theorem not_isSmoothLoop_square :
    ¬ IsSmoothLoop 𝓘(ℝ, ℂ) {w : ℂ | max |w.re| |w.im| = 1} := by
  refine not_isSmoothLoop_of_re_im_min (p := ⟨-1, -1⟩) ?_ ?_ ?_
  · show max |(-1 : ℝ)| |(-1 : ℝ)| = 1
    simp
  · intro w hw
    have h1 : |w.re| ≤ 1 := (le_max_left _ _).trans_eq hw
    exact (abs_le.1 h1).1
  · intro w hw
    have h1 : |w.im| ≤ 1 := (le_max_right _ _).trans_eq hw
    exact (abs_le.1 h1).1

/-- The teardrop `{(1 - x, (1 - x) (2 + y)) : x² + y² = 1}`, the unit circle pulled to a cusp
at the origin, is not a loop, although it is a simple closed curve, and even the image of a
smooth injective map of the circle. -/
theorem not_isSmoothLoop_teardrop : ¬ IsSmoothLoop 𝓘(ℝ, ℂ)
    {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = 1 - x ∧ w.im = (1 - x) * (2 + y)} := by
  rintro ⟨γ, hsm, -, hd, hr⟩
  exact CircleImmersion.not_exists_teardrop ⟨γ, hsm, hd, hr⟩

/-- The teardrop is a simple closed curve and the image of a smooth injective map of the
circle. -/
theorem isSimpleClosedCurve_teardrop :
    IsSimpleClosedCurve
        {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = 1 - x ∧ w.im = (1 - x) * (2 + y)} ∧
      ∃ γ : Circle → ℂ, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ ∧ Injective γ ∧ range γ =
        {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = 1 - x ∧ w.im = (1 - x) * (2 + y)} := by
  refine ⟨?_, CircleImmersion.teardrop, CircleImmersion.contMDiff_teardrop,
    CircleImmersion.injective_teardrop, CircleImmersion.range_teardrop⟩
  rw [← CircleImmersion.range_teardrop]
  exact ⟨CircleImmersion.teardrop,
    (CircleImmersion.contMDiff_teardrop.continuous.isClosedEmbedding
      CircleImmersion.injective_teardrop).isEmbedding, rfl⟩

/-- The sheared circle `{(x + |y|^(3/2), y) : x² + y² = 1}` is not a loop, although it is the image
of an injective immersion of the circle of class `C¹`: the embedding must be smooth. -/
theorem not_isSmoothLoop_sheared : ¬ IsSmoothLoop 𝓘(ℝ, ℂ)
    {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = x + |y| ^ (3 / 2 : ℝ) ∧ w.im = y} := by
  rintro ⟨γ, hsm, -, hd, hr⟩
  exact CircleImmersion.not_exists_sheared ⟨γ, hsm, hd, hr⟩

/-- The sheared circle is the image of an injective immersion of the circle of class `C¹`. -/
theorem exists_sheared : ∃ γ : Circle → ℂ, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 γ ∧ Injective γ ∧
    (∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) γ z)) ∧ range γ =
      {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = x + |y| ^ (3 / 2 : ℝ) ∧ w.im = y} :=
  ⟨CircleImmersion.sheared, CircleImmersion.contMDiff_sheared,
    CircleImmersion.injective_sheared, CircleImmersion.injective_mfderiv_sheared,
    CircleImmersion.range_sheared⟩

/-- The figure eight `{(y, x y) : x² + y² = 1}` is not a loop, although it is the image of a
smooth immersion of the circle. -/
theorem not_isSmoothLoop_figureEight : ¬ IsSmoothLoop 𝓘(ℝ, ℂ)
    {w : ℂ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ w.re = y ∧ w.im = x * y} :=
  fun h => CircleImmersion.not_isSimpleClosedCurve_figureEight h.isSimpleClosedCurve

end Surface.SmoothLoopSanity
