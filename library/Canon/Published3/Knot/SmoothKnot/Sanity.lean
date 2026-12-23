/-
Tests for smooth knots of a manifold, as subsets.
-/
import Canon.Published3.Knot.SmoothKnot
import Canon.Knot.LinkSubset.Sanity
import Canon.Knot.SphereUnknot
import Canon.Knot.Tame.Sanity
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.BentCircle
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Manifold.SphereCurve

/-!
# Tests for smooth knots, as subsets

* Other forms: in a finite-dimensional Hausdorff manifold a smooth knot is exactly the image of a
  smooth embedding of the circle, in the sense of Mathlib; in the 3-sphere it is exactly the
  image of a smooth closed curve of `ℝ⁴` on the unit sphere with nowhere vanishing velocity that
  is injective modulo its period, whatever positive number the period is; the smooth knots of a
  Hausdorff manifold are exactly the connected links that are not empty.
* Properties: a smooth knot is compact and connected; diffeomorphisms carry smooth knots to smooth
  knots; a smooth knot of the 3-sphere is tame and homeomorphic to the circle.
* Examples: the great circle `x₂ = x₃ = 0`, the trefoil given by its equations and the figure-eight
  knot of the 3-sphere.
* Non-examples: the empty set, a point, the Hopf link, and a circle of the 3-sphere with a corner,
  which is a tame simple closed curve.
-/

namespace Published3

open scoped Manifold ContDiff Real
open Set Metric

/-! ### General manifolds -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Property. A set is a smooth knot exactly when it is the set of the positions of some
parametrized knot. -/
theorem isSmoothKnot_iff_exists_range_eq {K : Set M} :
    IsSmoothKnot I K ↔ ∃ k : Knot.Link I M 1, range (k 0) = K := by
  refine exists_congr fun k => ?_
  have h : k.carrier = range (k 0) := iSup_unique _
  rw [h]

/-- Property. A smooth knot is compact. -/
theorem IsSmoothKnot.isCompact {K : Set M} (h : IsSmoothKnot I K) : IsCompact K := by
  obtain ⟨k, rfl⟩ := isSmoothKnot_iff_exists_range_eq.1 h
  exact k.isCompact_range 0

/-- Property. A smooth knot is connected, in particular it is not empty. -/
theorem IsSmoothKnot.isConnected {K : Set M} (h : IsSmoothKnot I K) : IsConnected K := by
  obtain ⟨k, rfl⟩ := isSmoothKnot_iff_exists_range_eq.1 h
  exact k.isConnected_range 0

/-- Property (knots among links). In a Hausdorff manifold the smooth knots are the links, as
subsets, that are connected and not empty. -/
theorem isSmoothKnot_iff_isLinkSubset_and_isConnected [T2Space M] {K : Set M} :
    IsSmoothKnot I K ↔ Knot.IsLinkSubset I K ∧ IsConnected K :=
  ⟨fun h => ⟨⟨1, h⟩, h.isConnected⟩, fun h =>
    isSmoothKnot_iff_exists_range_eq.2 (h.1.exists_knot_of_isConnected h.2)⟩

/-- Property. A diffeomorphism carries smooth knots to smooth knots. -/
theorem IsSmoothKnot.image_diffeomorph {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M'] {K : Set M}
    (h : IsSmoothKnot I K) (Φ : M ≃ₘ^∞⟮I, I'⟯ M') : IsSmoothKnot I' (Φ '' K) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k.mapDiffeo Φ, k.carrier_mapDiffeo Φ⟩

/-- Non-example. The empty set is not a smooth knot. -/
theorem not_isSmoothKnot_empty : ¬ IsSmoothKnot I (∅ : Set M) := fun h =>
  h.isConnected.nonempty.ne_empty rfl

/-- Non-example. A point is not a smooth knot. -/
theorem not_isSmoothKnot_singleton (x : M) : ¬ IsSmoothKnot I ({x} : Set M) := fun h =>
  Knot.not_isLinkSubset_singleton x ⟨1, h⟩

end General

/-- Property (the form of the source). In a finite-dimensional Hausdorff manifold the smooth knots
are the images of the smooth embeddings of the circle, in the sense of Mathlib: the smooth
submanifolds diffeomorphic to the circle. -/
theorem isSmoothKnot_iff_exists_isSmoothEmbedding {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {K : Set M} :
    IsSmoothKnot 𝓘(ℝ, E) K ↔
      ∃ e : Circle → M, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ e ∧ range e = K := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k.toCircle 0, k.isSmoothEmbedding_toCircle 0, ?_⟩
    rw [k.carrier_eq_iUnion_range_toCircle]
    exact (iSup_unique fun i => range (k.toCircle i)).symm
  · rintro ⟨e, he, rfl⟩
    have hd : Pairwise fun i j : Fin 1 => Disjoint (range e) (range e) := fun i j hij =>
      (hij (Subsingleton.elim i j)).elim
    exact ⟨Knot.Link.ofCircle (fun _ => e) (fun _ => he) hd,
      (Knot.Link.carrier_ofCircle (fun _ => e) (fun _ => he) hd).trans (iUnion_const _)⟩

/-! ### The 3-sphere -/

/-- Property (closed curves in `ℝ⁴`). Let `P` be a positive number.  A subset of the 3-sphere is a
smooth knot exactly when it is the image of a smooth curve of `ℝ⁴` that lies on the unit sphere,
has period `P`, has nowhere vanishing velocity and is injective modulo its period. -/
theorem isSmoothKnot_sphere_iff {P : ℝ} (hP : 0 < P)
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsSmoothKnot (𝓡 3) K ↔ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ γ ∧
      Function.Periodic γ P ∧ (∀ t, deriv γ t ≠ 0) ∧
      (∀ s t, γ s = γ t → ∃ m : ℤ, s - t = m * P) ∧ range γ = Subtype.val '' K := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hπ : 0 < 2 * π := by positivity
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := isSmoothKnot_iff_exists_range_eq.1 h
    set c : ℝ := 2 * π / P with hc
    have hc0 : c ≠ 0 := (div_pos hπ hP).ne'
    have hcP : c * P = 2 * π := div_mul_cancel₀ _ hP.ne'
    set g : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => (k 0 t : EuclideanSpace ℝ (Fin 4)) with hg
    have hgs : ContDiff ℝ ∞ g :=
      contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (n := 3)).comp (k.contMDiff 0))
    refine ⟨fun t => g (c * t), hgs.comp (contDiff_const.mul contDiff_id), fun t => ?_,
      fun t h0 => ?_, fun s t hst => ?_, ?_⟩
    · show g (c * (t + P)) = g (c * t)
      rw [mul_add, hcP]
      exact congrArg Subtype.val (k.periodic 0 _)
    · rw [deriv_comp_mul_left, smul_eq_zero_iff_right hc0] at h0
      exact Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
        ((k.contMDiff 0).mdifferentiableAt (by simp)) (k.mfderiv_ne_zero 0 _) h0
    · obtain ⟨-, m, hm⟩ := k.injective (Subtype.ext hst : k 0 (c * s) = k 0 (c * t))
      refine ⟨m, mul_left_cancel₀ hc0 ?_⟩
      rw [mul_sub, hm, ← hcP]
      ring
    · ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨_, ⟨c * t, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨c⁻¹ * t, by simp [hg, mul_inv_cancel_left₀ hc0]⟩
  · rintro ⟨γ, hγ, hper, hd, hinj, hK⟩
    set c : ℝ := P / (2 * π) with hc
    have hc0 : c ≠ 0 := (div_pos hP hπ).ne'
    have hcP : c * (2 * π) = P := div_mul_cancel₀ _ hπ.ne'
    have hmem : ∀ t, γ t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun t => by
      obtain ⟨x, -, hx⟩ := hK ▸ mem_range_self t
      exact hx ▸ x.2
    refine ⟨Knot.Link.ofSphereCurve (fun _ t => γ (c * t))
      (fun _ => hγ.comp (contDiff_const.mul contDiff_id)) (fun _ t => hmem _) (fun _ t => ?_)
      (fun _ t h0 => ?_) (fun i j s t hst => ⟨Subsingleton.elim i j, ?_⟩), ?_⟩
    · show γ (c * (t + 2 * π)) = γ (c * t)
      rw [mul_add, hcP]
      exact hper _
    · rw [deriv_comp_mul_left, smul_eq_zero_iff_right hc0] at h0
      exact hd _ h0
    · obtain ⟨m, hm⟩ := hinj _ _ hst
      refine ⟨m, mul_left_cancel₀ hc0 ?_⟩
      rw [mul_sub, hm, ← hcP]
      ring
    · apply Subtype.val_injective.image_injective
      rw [← hK]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
        exact ⟨c * t, rfl⟩
      · rintro ⟨t, rfl⟩
        refine ⟨⟨γ t, hmem t⟩, mem_iUnion.2 ⟨0, c⁻¹ * t, Subtype.ext ?_⟩, rfl⟩
        show γ (c * (c⁻¹ * t)) = γ t
        rw [mul_inv_cancel_left₀ hc0]

/-- Property. A smooth knot of the 3-sphere is tame; in particular it is homeomorphic to the
circle. -/
theorem IsSmoothKnot.isTame {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsSmoothKnot (𝓡 3) K) : Knot.IsTame K ∧ Nonempty (K ≃ₜ Circle) := by
  obtain ⟨k, rfl⟩ := isSmoothKnot_iff_exists_range_eq.1 h
  obtain ⟨T, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere k isOpen_univ
    (subset_univ _)
  exact ⟨Knot.isTame_range_of_tube T 0, (Knot.isTame_range_of_tube T 0).nonempty_homeomorph_circle⟩

/-- Example. The great circle `x₂ = x₃ = 0` of the 3-sphere is a smooth knot. -/
theorem isSmoothKnot_sphereUnknot : IsSmoothKnot (𝓡 3) Knot.sphereUnknot :=
  ⟨Knot.unknot.toSphere, Knot.OpenBook.carrier_unknot_toSphere_eq_sphereUnknot⟩

/-- Example (the trefoil). The set of the points `(z₁, z₂)` of the unit sphere of `ℂ²` with
`|z₁|² = |z₂|² = 1/2` and `(√2 z₁)² = (√2 z₂)³` is a smooth knot. -/
theorem isSmoothKnot_trefoil :
    IsSmoothKnot (𝓡 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 ∧ x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2 ∧
          (⟨√2 * x.1 0, √2 * x.1 1⟩ : ℂ) ^ (2 : ℤ) = (⟨√2 * x.1 2, √2 * x.1 3⟩ : ℂ) ^ (3 : ℤ)} :=
  ⟨Knot.torusKnot 2 3 (by decide),
    Set.ext fun x => Knot.mem_carrier_torusKnot_iff 2 3 (by decide) x⟩

/-- Example. The image of the figure-eight knot in the 3-sphere is a smooth knot. -/
theorem isSmoothKnot_figureEight : IsSmoothKnot (𝓡 3) Knot.figureEight.toSphere.carrier :=
  ⟨_, rfl⟩

/-- Non-example (two components). The Hopf link, the union of the great circles `x₂ = x₃ = 0` and
`x₀ = x₁ = 0` of the 3-sphere, is not a smooth knot: it is not connected. -/
theorem not_isSmoothKnot_hopfLink :
    ¬ IsSmoothKnot (𝓡 3) (Knot.sphereUnknot ∪
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0}) := by
  intro h
  have hf : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 0 ^ 2 + x.1 1 ^ 2 := by
    fun_prop
  have hs : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := fun x => by
    rw [← Knot.norm_sq_eq_sum_four, norm_eq_of_mem_sphere x, one_pow]
  have h0 : (0 : ℝ) ∈ (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 0 ^ 2 + x.1 1 ^ 2) '' (Knot.sphereUnknot ∪ {x | x.1 0 = 0 ∧ x.1 1 = 0}) :=
    ⟨⟨!₂[0, 0, 1, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩, Or.inr ⟨rfl, rfl⟩,
      by simp⟩
  have h1 : (1 : ℝ) ∈ (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      x.1 0 ^ 2 + x.1 1 ^ 2) '' (Knot.sphereUnknot ∪ {x | x.1 0 = 0 ∧ x.1 1 = 0}) :=
    ⟨⟨!₂[1, 0, 0, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩, Or.inl ⟨rfl, rfl⟩,
      by simp⟩
  obtain ⟨x, hx, hx'⟩ := (h.isConnected.isPreconnected.image _ hf.continuousOn).Icc_subset h0 h1
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
  have hx1 : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 := hx'
  have h1 := hs x
  rcases hx with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · have h2' : x.1 2 = 0 := h2
    have h3' : x.1 3 = 0 := h3
    rw [h2', h3'] at h1
    norm_num at h1
    linarith
  · have h2' : x.1 0 = 0 := h2
    have h3' : x.1 1 = 0 := h3
    rw [h2', h3'] at hx1
    norm_num at hx1

/-- Non-example (a corner). Some tame knot of the 3-sphere, the image of a great circle under a
homeomorphism of the sphere isotopic to the identity, is not a smooth knot: it has a corner. -/
theorem exists_isTame_not_isSmoothKnot :
    ∃ K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.IsTame K ∧
      Knot.AmbientIsotopic Knot.sphereUnknot K ∧ ¬ IsSmoothKnot (𝓡 3) K := by
  have h : Knot.AmbientIsotopic Knot.sphereUnknot Knot.bentCircle := by
    have h1 := Knot.ambientIsotopic_greatCircle_bentCircle
    rwa [Knot.SphereTube.greatCircle_eq_unknot_toSphere,
      Knot.OpenBook.carrier_unknot_toSphere_eq_sphereUnknot] at h1
  have hu : Knot.IsTame Knot.sphereUnknot := by
    rw [← Knot.OpenBook.carrier_unknot_toSphere_eq_sphereUnknot]
    exact Knot.isTame_carrier_toSphere_unknot
  exact ⟨Knot.bentCircle, hu.of_ambientIsotopic h, h, Knot.not_exists_carrier_eq_bentCircle⟩

end Published3
