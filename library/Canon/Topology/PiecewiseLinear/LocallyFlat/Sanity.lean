/-
Tests of local flatness.
-/
import Canon.Topology.PiecewiseLinear.LocallyFlat
import Canon.Lemmas.Topology.PiecewiseLinear.FlatModels
import Canon.Lemmas.Topology.PiecewiseLinear.OctahedronShadow

/-!
# Sanity tests for `IsLocallyFlatInHyperplane`

The octahedral sphere, a closed simple polyhedron, is locally flat in a box; so is any set in
a hyperplane in the interior, and locally flat sets lie in the interior, meet charts onto the open
cube in hyperplanes and have no interior.
A point and a flat square inside a cube of `ℝ⁴` are locally flat; so is the empty set, and so is a
slab folded along a plane, which lies in no affine hyperplane at the fold.  So is a slab in a flat
cube of `ℝ⁵`, which has no room around it.  The cube and half of it are not (they are no subsets of
a hyperplane), nor are two crossing slabs, although they are 3-dimensional, nor a set with a point
on the boundary of the cube, outside it, or at a place where the ambient set is thicker or thinner
than a 4-manifold.  The moment curve, which smooth charts straighten, is not: the charts are
piecewise linear.
-/

namespace LocallyFlatSanity

open Set Topology Filter Module Geometry.SimplicialComplex

/-- The cube `[-3, 3]⁴`. -/
def bigCube : Set (Fin 4 → ℝ) :=
  Icc (-3) 3

/-- The square `[-1, 1]² × 0`. -/
def square : Set (Fin 4 → ℝ) :=
  Icc ![-1, -1, 0, 0] ![1, 1, 0, 0]

theorem isLocallyFlat_empty : IsLocallyFlatInHyperplane (∅ : Set (Fin 4 → ℝ)) bigCube :=
  fun _ h => h.elim

theorem isLocallyFlat_point : IsLocallyFlatInHyperplane {(0 : Fin 4 → ℝ)} bigCube := by
  rintro x rfl
  refine ⟨fun p => 0 + p, isPLEmbeddingOn_translate 0, by simp, ?_,
    mem_nhdsWithin_of_mem_nhds (image_translate_mem_nhds 0), fun p _ h => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨fun i => by have := hp.1 i; simp at this ⊢; linarith,
      fun i => by have := hp.2 i; simp at this ⊢; linarith⟩
  · simpa using congrFun (mem_singleton_iff.1 h) 3

theorem isLocallyFlat_square : IsLocallyFlatInHyperplane square bigCube := by
  intro x hx
  have hx3 : x 3 = 0 := by
    have h1 := hx.1 3
    have h2 := hx.2 3
    simp at h1 h2
    linarith
  refine ⟨fun p => x + p, isPLEmbeddingOn_translate x, by simp, ?_,
    mem_nhdsWithin_of_mem_nhds (image_translate_mem_nhds x), fun p _ h => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := hp.1 i
      have := hx.1 i
      fin_cases i <;> simp_all <;> linarith
    · have := hp.2 i
      have := hx.2 i
      fin_cases i <;> simp_all <;> linarith
  · have h1 := h.1 3
    have h2 := h.2 3
    simp [hx3] at h1 h2
    linarith

/-- The slab `[-1, 1]³ × 0`. -/
def slab : Set (Fin 4 → ℝ) :=
  Icc ![-1, -1, -1, 0] ![1, 1, 1, 0]

theorem isLocallyFlat_slab : IsLocallyFlatInHyperplane slab bigCube := by
  intro x hx
  have hx3 : x 3 = 0 := by
    have h1 := hx.1 3
    have h2 := hx.2 3
    simp at h1 h2
    linarith
  refine ⟨fun p => x + p, isPLEmbeddingOn_translate x, by simp, ?_,
    mem_nhdsWithin_of_mem_nhds (image_translate_mem_nhds x), fun p _ h => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := hp.1 i
      have := hx.1 i
      fin_cases i <;> simp_all <;> linarith
    · have := hp.2 i
      have := hx.2 i
      fin_cases i <;> simp_all <;> linarith
  · have h1 := h.1 3
    have h2 := h.2 3
    simp [hx3] at h1 h2
    linarith

/-- A set filling a neighbourhood above the point is not locally flat there. -/
theorem not_isLocallyFlat_halfCube :
    ¬IsLocallyFlatInHyperplane (Icc (-1) 1 ∩ {p | 0 ≤ p 3}) bigCube := by
  intro h
  obtain ⟨g, hg, hg0, -, -, hflat⟩ := h 0 ⟨⟨fun i => by simp, fun i => by simp⟩, by simp⟩
  have hsmall : Icc (-1) 1 ∈ 𝓝 (0 : Fin 4 → ℝ) :=
    mem_interior_iff_mem_nhds.1 (zero_mem_interior_cube 4)
  have hnhds : g '' Icc (-1) 1 ∩ Icc (-1) 1 ∈ 𝓝 (0 : Fin 4 → ℝ) :=
    inter_mem (hg0 ▸ mem_interior_iff_mem_nhds.1 (mem_interior_image_cube (by simp) hg)) hsmall
  -- a small open set above `0` comes from the hyperplane
  let U : Set (Fin 4 → ℝ) := interior (g '' Icc (-1) 1 ∩ Icc (-1) 1) ∩ {q | 0 < q 3}
  have hU : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const (continuous_apply 3))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • (1 : Fin 4 → ℝ) ∈ U := by
    have hc : ContinuousAt (fun t : ℝ => t • (1 : Fin 4 → ℝ)) 0 := by fun_prop
    have h' := hc.preimage_mem_nhds (t := interior (g '' Icc (-1) 1 ∩ Icc (-1) 1))
      (isOpen_interior.mem_nhds (by simpa using mem_interior_iff_mem_nhds.2 hnhds))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h', self_mem_nhdsWithin] with t ht ht'
    exact ⟨ht, by simpa using ht'⟩
  obtain ⟨t, ht⟩ := hev.exists
  obtain ⟨⟨p, hp, hpt⟩, -⟩ := interior_subset ht.1
  -- the open preimage of `U` in the open cube would lie in the hyperplane
  let O : Set (Fin 4 → ℝ) := interior (Icc (-1) 1) ∩ g ⁻¹' U
  have hO : IsOpen O := (hg.continuousOn.mono interior_subset).isOpen_inter_preimage
    isOpen_interior hU
  obtain ⟨q, hqO⟩ : O.Nonempty := by
    have hpc : p ∈ closure (interior (Icc (-1 : Fin 4 → ℝ) 1)) := by
      rw [(convex_Icc (𝕜 := ℝ) (-1 : Fin 4 → ℝ) 1).closure_interior_eq_closure_of_nonempty_interior
        ⟨0, zero_mem_interior_cube 4⟩]
      exact subset_closure hp
    have hN : g ⁻¹' U ∈ 𝓝[Icc (-1) 1] p :=
      (hg.continuousOn p hp).preimage_mem_nhdsWithin (hU.mem_nhds (hpt ▸ ht))
    obtain ⟨V, hV, hVo, hpV⟩ := mem_nhdsWithin.1 hN |> fun ⟨V, a, b, c⟩ => (⟨V, c, a, b⟩ :
      ∃ V, V ∩ Icc (-1 : Fin 4 → ℝ) 1 ⊆ g ⁻¹' U ∧ IsOpen V ∧ p ∈ V)
    obtain ⟨q, hqV, hqI⟩ := mem_closure_iff.1 hpc V hVo hpV
    exact ⟨q, hqI, hV ⟨hqV, interior_subset hqI⟩⟩
  have hsub : ∀ q ∈ O, q 3 = 0 := fun q hq => hflat q (interior_subset hq.1)
    ⟨(interior_subset hq.2.1).2, le_of_lt (α := ℝ) hq.2.2⟩
  have hc : ContinuousAt (fun s : ℝ => q + s • (Pi.single (3 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) 0 := by fun_prop
  have hO' : ∀ᶠ s in 𝓝[>] (0 : ℝ), q + s • (Pi.single (3 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) ∈ O ∧ 0 < s :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds
      (hc.preimage_mem_nhds (hO.mem_nhds (by simpa using hqO)))) self_mem_nhdsWithin
  obtain ⟨s, hs, hs0⟩ := hO'.exists
  have := hsub _ hs
  simp [hsub q hqO] at this
  linarith

theorem not_isLocallyFlat_cube : ¬IsLocallyFlatInHyperplane (Icc (-1) 1) bigCube := fun h =>
  not_isLocallyFlat_halfCube fun x hx => by
    obtain ⟨g, h1, h2, h3, h4, h5⟩ := h x hx.1
    exact ⟨g, h1, h2, h3, h4, fun p hp hpX => h5 p hp hpX.1⟩

/-- A set with a point on the boundary of the cube is not locally flat. -/
theorem not_isLocallyFlat_boundary :
    ¬IsLocallyFlatInHyperplane {(0 : Fin 4 → ℝ), ![3, 0, 0, 0]} bigCube := by
  intro h
  obtain ⟨g, hg, hg0, hsub, -, -⟩ := h ![3, 0, 0, 0] (Or.inr rfl)
  have hin : (![3, 0, 0, 0] : Fin 4 → ℝ) ∈ interior bigCube :=
    hg0 ▸ interior_mono hsub (mem_interior_image_cube (by simp) hg)
  have hc : ContinuousAt (fun s : ℝ => (![3, 0, 0, 0] : Fin 4 → ℝ) + s • (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)) 0 := by fun_prop
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (![3, 0, 0, 0] : Fin 4 → ℝ) + s • (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) ∈ bigCube ∧ 0 < s :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds
      (hc.preimage_mem_nhds (by simpa using mem_interior_iff_mem_nhds.1 hin))) self_mem_nhdsWithin
  obtain ⟨s, hs, hs0⟩ := hev.exists
  have := hs.2 0
  simp at this
  linarith

/-- A point is not locally flat in itself. -/
theorem not_isLocallyFlat_thin :
    ¬IsLocallyFlatInHyperplane {(0 : Fin 4 → ℝ)} {(0 : Fin 4 → ℝ)} := by
  intro h
  obtain ⟨g, hg, -, hsub, -, -⟩ := h 0 rfl
  have h0 : (0 : Fin 4 → ℝ) ∈ Icc (-1) 1 := ⟨fun i => by simp, fun i => by simp⟩
  have h1 : (1 : Fin 4 → ℝ) ∈ Icc (-1) 1 := ⟨fun i => by simp, le_rfl⟩
  have := hg.1 h0 h1 ((hsub ⟨0, h0, rfl⟩).trans (hsub ⟨1, h1, rfl⟩).symm)
  simpa using congrFun this 0

/-- A point is not locally flat in a manifold of dimension five. -/
theorem not_isLocallyFlat_dimFive :
    ¬IsLocallyFlatInHyperplane {(0 : Fin 5 → ℝ)} (Icc (-1) 1) := by
  intro h
  obtain ⟨g, hg, hg0, -, hn, -⟩ := h 0 rfl
  have hU : g '' Icc (-1) 1 ∈ 𝓝 (0 : Fin 5 → ℝ) := by
    obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hn
    exact mem_of_superset (inter_mem hV (mem_interior_iff_mem_nhds.1 (zero_mem_interior_cube 5))) hVU
  have hinvc := hg.continuousOn_invFunOn isCompact_Icc
  have := Brouwer.finrank_le_of_continuousOn_injOn isOpen_interior
    ⟨0, mem_interior_iff_mem_nhds.2 hU⟩ (hinvc.mono interior_subset)
    ((Function.invFunOn_injOn_image g (Icc (-1) 1)).mono interior_subset)
  simp at this

/-- The cube `[-1, 1]⁴` in a hyperplane of `ℝ⁵`, a 4-manifold without room around it. -/
def thinCube : Set (Fin 5 → ℝ) :=
  {p | p ∈ Icc (-1) 1 ∧ p 4 = 0}

/-- A 3-dimensional slab inside the cube in `ℝ⁵` is locally flat: the charts are neighbourhoods in
the 4-manifold, not in the surrounding space. -/
theorem isLocallyFlat_thinCube :
    IsLocallyFlatInHyperplane {p | p ∈ thinCube ∧ (∀ i, |p i| ≤ 1 / 2) ∧ p 3 = 0} thinCube := by
  rintro x ⟨⟨-, hx4⟩, hx, hx3⟩
  let L : Fin 5 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := Fin.snoc (fun i => (1 / 2 : ℝ) • LinearMap.proj i) 0
  let A : (Fin 4 → ℝ) →ᵃ[ℝ] Fin 5 → ℝ := AffineMap.const ℝ _ x + (LinearMap.pi L).toAffineMap
  have hA : ∀ p (i : Fin 4), A p i.castSucc = x i.castSucc + 1 / 2 * p i := fun p i => by
    simp [A, L]
  have hL : L (Fin.last 4) = 0 := Fin.snoc_last _ _
  have hA4 : ∀ p, A p 4 = 0 := fun p => by
    change x 4 + L (Fin.last 4) p = 0
    rw [hL, hx4, LinearMap.zero_apply, add_zero]
  have h0 : A 0 = x := by simp [A]
  refine ⟨A, isPLEmbeddingOn_affine (isCompactPolyhedron_Icc _ _) A fun p _ q _ h => ?_, h0, ?_, ?_,
    fun p _ hpX => ?_⟩
  · ext i
    have := congrFun h i.castSucc
    rw [hA, hA] at this
    linarith
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, hA4 p⟩
    · induction i using Fin.lastCases with
      | last => exact (hA4 p).symm ▸ by simp
      | cast i => rw [hA]; have := (abs_le.1 (hx i.castSucc)).1; have := hp.1 i; simp at *; linarith
    · induction i using Fin.lastCases with
      | last => exact (hA4 p).symm ▸ by simp
      | cast i => rw [hA]; have := (abs_le.1 (hx i.castSucc)).2; have := hp.2 i; simp at *; linarith
  · refine mem_nhdsWithin.2 ⟨Metric.ball x (1 / 2), Metric.isOpen_ball, by simp, ?_⟩
    rintro y ⟨hy, -, hy4⟩
    have hd : ∀ i, |y i - x i| ≤ 1 / 2 := fun i =>
      (dist_le_pi_dist y x i).trans (le_of_lt hy)
    refine ⟨fun i => 2 * (y i.castSucc - x i.castSucc), ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · have := (abs_le.1 (hd i.castSucc)).1
      simp
      linarith
    · have := (abs_le.1 (hd i.castSucc)).2
      simp
      linarith
    · ext i
      induction i using Fin.lastCases with
      | last => exact (hA4 _).trans hy4.symm
      | cast i => rw [hA]; ring
  · have := hA p 3
    have h3 : A p 3 = 0 := hpX.2.2
    change A p 3 = x 3 + _ at this
    linarith

/-- A part of a locally flat set is locally flat. -/
theorem isLocallyFlat_mono {X Y W : Set (Fin 4 → ℝ)} (h : IsLocallyFlatInHyperplane Y W)
    (hXY : X ⊆ Y) : IsLocallyFlatInHyperplane X W := fun x hx =>
  let ⟨g, h1, h2, h3, h4, h5⟩ := h x (hXY hx)
  ⟨g, h1, h2, h3, h4, fun p hp hpX => h5 p hp (hXY hpX)⟩

/-- The folded slab `p 3 = |p 0|` is locally flat: a PL chart straightens the fold. -/
theorem isLocallyFlat_bentSlab : IsLocallyFlatInHyperplane bentSlab bigCube :=
  fun _ hx => exists_bent_chart hx

/-- The folded slab has four independent directions at the fold, so no affine hyperplane holds a
neighbourhood of the origin in it. -/
theorem bentSlab_not_in_affine_hyperplane {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (A : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ) (hA : ∀ p ∈ bentSlab, ‖p‖ ≤ t → A p = 0) :
    ∀ p, A p = 0 := by
  have ha : |t| = t := abs_of_pos ht
  have hn : ∀ p : Fin 4 → ℝ, (∀ i, |p i| ≤ t) → ‖p‖ ≤ t := fun p h =>
    (pi_norm_le_iff_of_nonneg ht.le).2 h
  have h0 := hA 0 ⟨by simp, by simp, by simp, by simp⟩ (by simp [ht.le])
  have h1 := hA ![t, 0, 0, t] ⟨by simp [ha, ht1], by simp, by simp, by simp [ha]⟩
    (hn _ fun i => by fin_cases i <;> simp [ha, ht.le])
  have h2 := hA ![-t, 0, 0, t] ⟨by simp [ha, ht1], by simp, by simp, by simp [ha]⟩
    (hn _ fun i => by fin_cases i <;> simp [ha, ht.le])
  have h3 := hA ![0, t, 0, 0] ⟨by simp, by simp [ha, ht1], by simp, by simp⟩
    (hn _ fun i => by fin_cases i <;> simp [ha, ht.le])
  have h4 := hA ![0, 0, t, 0] ⟨by simp, by simp, by simp [ha, ht1], by simp⟩
    (hn _ fun i => by fin_cases i <;> simp [ha, ht.le])
  have hlin : ∀ p, A p = A.linear p := fun p => by
    have := congrFun (AffineMap.decomp A) p
    simpa [h0] using this
  intro p
  rw [hlin] at h1 h2 h3 h4 ⊢
  have e : p = (((p 3 + p 0) / (2 * t)) • ![t, 0, 0, t]) + ((p 3 - p 0) / (2 * t)) • ![-t, 0, 0, t] +
      (p 1 / t) • ![0, t, 0, 0] + (p 2 / t) • ![0, 0, t, 0] := by
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring
  rw [e]
  simp only [map_add, map_smul, h1, h2, h3, h4, smul_zero, add_zero]

/-- Two slabs that cross in a square are not locally flat, although they are 3-dimensional. -/
theorem not_isLocallyFlat_crossedSlabs : ¬IsLocallyFlatInHyperplane crossedSlabs bigCube := by
  intro h
  obtain ⟨g, hg, hg0, -, -, hflat⟩ := h 0 ⟨⟨fun i => by simp, fun i => by simp⟩, Or.inl (by simp)⟩
  exact not_flat_crossedSlabs hg hg0 hflat

/-- The moment curve. -/
def momentCurve : Set (Fin 4 → ℝ) :=
  range fun t : ℝ => ![t, t ^ 2, t ^ 3, t ^ 4]

/-- An affine hyperplane meets the moment curve in finitely many points. -/
theorem finite_hyperplane_momentCurve {φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) (c : ℝ) :
    {t : ℝ | φ ![t, t ^ 2, t ^ 3, t ^ 4] = c}.Finite := by
  let P : Polynomial ℝ := ∑ i : Fin 4, Polynomial.monomial (i + 1 : ℕ) (φ (Pi.single i 1)) -
    Polynomial.C c
  have hP : P ≠ 0 := fun h => hφ <| LinearMap.pi_ext' fun i => LinearMap.ext_ring <| by
    have h' := congrArg (Polynomial.coeff · (i + 1 : ℕ)) h
    fin_cases i <;>
      simpa [P, Fin.sum_univ_four, Polynomial.coeff_monomial, Polynomial.coeff_C] using h'
  refine (Polynomial.finite_setOfPred_isRoot hP).subset fun t ht => ?_
  have e : (![t, t ^ 2, t ^ 3, t ^ 4] : Fin 4 → ℝ) =
      ∑ i : Fin 4, t ^ (i + 1 : ℕ) • (Pi.single i 1 : Fin 4 → ℝ) := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_four]
  have ht' : φ ![t, t ^ 2, t ^ 3, t ^ 4] = c := ht
  rw [e, map_sum] at ht'
  simp only [map_smul, smul_eq_mul] at ht'
  simp [P, Polynomial.eval_finsetSum, ← ht', mul_comm]

/-- The moment curve is not locally flat, although smooth charts straighten it: piecewise linear
charts carry a hyperplane into finitely many hyperplanes. -/
theorem not_isLocallyFlat_momentCurve : ¬IsLocallyFlatInHyperplane momentCurve univ := by
  intro h
  obtain ⟨g, hg, hg0, -, -, hflat⟩ := h 0 ⟨0, by ext i; fin_cases i <;> simp⟩
  have hn : g '' Icc (-1) 1 ∈ 𝓝 (0 : Fin 4 → ℝ) :=
    hg0 ▸ mem_interior_iff_mem_nhds.1 (mem_interior_image_cube (by simp) hg)
  obtain ⟨K, hK, -, T, hT, hTK, haff⟩ := hg.2
  have hface : ∀ s ∈ T.faces, {t : ℝ | ∃ p ∈ convexHull ℝ (s : Set (Fin 4 → ℝ)), p 3 = 0 ∧
      g p = ![t, t ^ 2, t ^ 3, t ^ 4]}.Finite := by
    intro s hs
    obtain ⟨A, hA⟩ := haff s hs
    let H : Submodule ℝ (Fin 4 → ℝ) := LinearMap.ker (LinearMap.proj 3)
    have hH : finrank ℝ H < finrank ℝ (Fin 4 → ℝ) := Submodule.finrank_lt fun h => by
      have : (Pi.single 3 1 : Fin 4 → ℝ) ∈ H := h ▸ Submodule.mem_top
      simp [H] at this
    have hAH : H.map A.linear < ⊤ := lt_top_iff_ne_top.2 fun h => by
      have := (Submodule.finrank_map_le A.linear H).trans_lt hH
      rw [h, finrank_top] at this
      exact this.false
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hAH
    refine (finite_hyperplane_momentCurve hφ (φ (A 0))).subset ?_
    rintro t ⟨p, hp, hp3, hpt⟩
    have hgp : g p = A p := hA ⟨p, hTK ▸ T.convexHull_subset_space hs hp⟩ hp
    have hAp : A p = A.linear p + A 0 := congrFun A.decomp p
    show φ _ = _
    rw [← hpt, hgp, hAp, map_add, LinearMap.mem_ker.1 (hle ⟨p, hp3, rfl⟩), zero_add]
  refine infinite_of_mem_nhds (0 : ℝ) (s := {t | ![t, t ^ 2, t ^ 3, t ^ 4] ∈ g '' Icc (-1) 1})
    ?_ ((hT.biUnion hface).subset ?_)
  · have hc : Continuous fun t : ℝ => (![t, t ^ 2, t ^ 3, t ^ 4] : Fin 4 → ℝ) := by fun_prop
    refine hc.continuousAt.preimage_mem_nhds ?_
    convert hn
    ext i
    fin_cases i <;> simp
  · rintro t ⟨p, hp, hpt⟩
    obtain ⟨s, hs, hps⟩ := T.mem_space_iff.1 (show p ∈ T.space by rw [hTK, hK]; exact hp)
    exact mem_biUnion hs ⟨p, hps, hflat p hp ⟨t, hpt.symm⟩, hpt⟩

/-- A closed simple polyhedron, the octahedral sphere, is locally flat in the box around it. -/
theorem isLocallyFlat_sphere :
    IsClosedPLSimplePolyhedron OctahedronShadow.sphere ∧
      IsLocallyFlatInHyperplane OctahedronShadow.sphere OctahedronShadow.box := by
  have hid : Function.Injective (AffineMap.id ℝ (Fin 4 → ℝ)) := fun _ _ h => h
  have hA : (AffineMap.id ℝ (Fin 4 → ℝ)) '' OctahedronShadow.sphere = OctahedronShadow.sphere := by
    simp
  have hB : (AffineMap.id ℝ (Fin 4 → ℝ)) '' OctahedronShadow.box = OctahedronShadow.box := by simp
  refine ⟨hA ▸ OctahedronShadow.isClosedPLSimplePolyhedron_image hid
    (hA.symm ▸ OctahedronShadow.isCompactPolyhedron_sphere), fun x hx => ?_⟩
  obtain ⟨g, hg, h0, hsub, hn, hiff⟩ := OctahedronShadow.exists_chart_image hid hx
  rw [hB] at hsub hn
  rw [hA] at hiff
  exact ⟨g, hg, h0, hsub, hn, fun p hp hpX => ((hiff p hp).1 hpX).2⟩

/-- A locally flat subset of four-space lies in the interior of the ambient set. -/
theorem subset_interior {X W : Set (Fin 4 → ℝ)} (h : IsLocallyFlatInHyperplane X W) :
    X ⊆ interior W := fun x hx => by
  obtain ⟨g, hg, h0, hsub, -, -⟩ := h x hx
  exact interior_mono hsub (h0 ▸ mem_interior_image_cube (by simp) hg)

/-- A subset of the hyperplane in the interior of the ambient set is locally flat, however small
the room around it. -/
theorem isLocallyFlat_of_subset_hyperplane {X W : Set (Fin 4 → ℝ)} (h3 : ∀ p ∈ X, p 3 = 0)
    (hX : X ⊆ interior W) : IsLocallyFlatInHyperplane X W := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x (hX hx)
  set t := r / 2 with ht
  have ht0 : 0 < t := by linarith
  let A : (Fin 4 → ℝ) →ᵃ[ℝ] Fin 4 → ℝ :=
    AffineMap.const ℝ _ x + t • AffineMap.id ℝ (Fin 4 → ℝ)
  have hA : ∀ p, A p = x + t • p := fun p => by simp [A]
  have hg : IsPLEmbeddingOn (Icc (-1) 1) A :=
    isPLEmbeddingOn_affine (isCompactPolyhedron_Icc _ _) A fun p _ q _ h => by
      rw [hA, hA, add_right_inj] at h
      exact smul_right_injective _ ht0.ne' h
  have h0 : A 0 = x := by simp [hA]
  refine ⟨A, hg, h0, ?_, mem_nhdsWithin_of_mem_nhds
    (h0 ▸ mem_interior_iff_mem_nhds.1 (mem_interior_image_cube (by simp) hg)), fun p _ hpX => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine interior_subset (hball ?_)
    rw [hA, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht0.le]
    have hn : ‖p‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_le.2 ⟨hp.1 i, hp.2 i⟩
    nlinarith
  · have h := h3 _ hpX
    rw [hA] at h
    simpa [h3 x hx, ht0.ne'] using h

/-- Near each of its points a locally flat set is carried into the hyperplane by a homeomorphism
of an open neighbourhood in the ambient set onto the open cube. -/
theorem exists_openChart {X W : Set (Fin 4 → ℝ)} (h : IsLocallyFlatInHyperplane X W)
    {x : Fin 4 → ℝ} (hx : x ∈ X) :
    ∃ (U : Set (Fin 4 → ℝ)) (φ : (Fin 4 → ℝ) → Fin 4 → ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧
      ContinuousOn φ U ∧ BijOn φ U (interior (Icc (-1) 1)) ∧ φ x = 0 ∧
        ∀ y ∈ U ∩ X, φ y 3 = 0 := by
  obtain ⟨g, hg, h0, hsub, -, hflat⟩ := h x hx
  have hne : Nonempty (Fin 4 → ℝ) := ⟨0⟩
  have hI : interior (Icc (-1 : Fin 4 → ℝ) 1) ⊆ Icc (-1) 1 := interior_subset
  refine ⟨g '' interior (Icc (-1) 1), Function.invFunOn g (Icc (-1) 1), ?_,
    ⟨0, zero_mem_interior_cube 4, h0⟩, (image_mono hI).trans hsub,
    (hg.continuousOn_invFunOn isCompact_Icc).mono (image_mono hI), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    exact mem_interior_iff_mem_nhds.1 (Brouwer.mem_interior_image_of_injOn (by simp)
      (hg.continuousOn.mono hI) (hg.1.mono hI) (by rwa [interior_interior]))
  · rintro _ ⟨p, hp, rfl⟩
    rwa [hg.1.leftInvOn_invFunOn (hI hp)]
  · exact (Function.invFunOn_injOn_image g _).mono (image_mono hI)
  · exact fun p hp => ⟨g p, mem_image_of_mem g hp, hg.1.leftInvOn_invFunOn (hI hp)⟩
  · rw [← h0, hg.1.leftInvOn_invFunOn (hI (zero_mem_interior_cube 4))]
  · rintro _ ⟨⟨p, hp, rfl⟩, hpX⟩
    rw [hg.1.leftInvOn_invFunOn (hI hp)]
    exact hflat p (hI hp) hpX

/-- A locally flat set has no interior. -/
theorem interior_eq_empty {X W : Set (Fin 4 → ℝ)} (h : IsLocallyFlatInHyperplane X W) :
    interior X = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨g, hg, h0, -, -, hflat⟩ := h x (interior_subset hx)
  have hc : ContinuousAt g 0 :=
    hg.continuousOn.continuousAt (mem_interior_iff_mem_nhds.1 (zero_mem_interior_cube 4))
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), g (s • (Pi.single 3 1 : Fin 4 → ℝ)) ∈ X ∧
      s • (Pi.single 3 1 : Fin 4 → ℝ) ∈ Icc (-1) 1 ∧ 0 < s := by
    have hs : Filter.Tendsto (fun s : ℝ => s • (Pi.single 3 1 : Fin 4 → ℝ)) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun s : ℝ => s • (Pi.single 3 1 : Fin 4 → ℝ)).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds
    exact ((hc.tendsto.comp hs).eventually (h0.symm ▸ mem_interior_iff_mem_nhds.1 hx)).and
      ((hs.eventually (mem_interior_iff_mem_nhds.1 (zero_mem_interior_cube 4))).and
        self_mem_nhdsWithin)
  obtain ⟨s, hs, hsc, hs0⟩ := hev.exists
  have := hflat _ hsc hs
  simp at this
  linarith

end LocallyFlatSanity
