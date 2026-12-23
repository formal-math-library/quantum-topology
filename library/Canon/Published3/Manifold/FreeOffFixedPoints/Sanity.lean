/-
Tests of the actions that are free outside finitely many fixed points and linear near these.
-/
import Canon.Published3.Manifold.FreeOffFixedPoints
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Actions with isolated linear fixed points, tested

* Orthogonal representations without fixed vectors, such as the signs, are examples; without fixed
  points the notion is that of a free action.
* The fixed points are determined by the action, and the group acts freely on the unit sphere of the
  tangent space at each of them.
* A trivial action and the homotheties of a Euclidean space are no examples.
-/

namespace Published3.FreeOffFixedPointsSanity

open Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {k : WithTop ℕ∞} {G M : Type*} [Group G] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MulAction G M] {P : Set M}

/-! ### Properties -/

/-- The group fixes the points of `P`, and if it is not trivial there are no other fixed points. -/
theorem eq_fixedPoints [Nontrivial G] (h : IsFreeOffFixedPoints n k G P) :
    P = MulAction.fixedPoints G M := by
  ext x
  constructor
  · intro hx g
    obtain ⟨φ, -, hxφ, h0, ρ, hρ⟩ := h.exists_chart x hx
    obtain ⟨h1, h2⟩ := hρ g x hxφ
    exact φ.injOn h1 hxφ (by rw [h2, h0, map_zero])
  · intro hx
    by_contra hxP
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact hg (h.eq_one_of_smul_eq g x hxP (hx g))

/-- Without fixed points the notion is that of a free action by maps of class `C^k`. -/
theorem isFreeOffFixedPoints_empty_iff : IsFreeOffFixedPoints n k G (∅ : Set M) ↔
    (∀ g : G, ContMDiff (𝓡 n) (𝓡 n) k fun x : M => g • x) ∧ ∀ (g : G) (x : M), g • x = x → g = 1 :=
  ⟨fun h => ⟨h.contMDiff_smul, fun g x => h.eq_one_of_smul_eq g x (notMem_empty x)⟩,
    fun h => ⟨h.1, finite_empty, fun x hx => absurd hx (notMem_empty x), fun g x _ => h.2 g x⟩⟩

/-- The group acts freely on the unit vectors at a fixed point: the representation there has no
fixed vectors but zero. -/
theorem exists_free_representation [T1Space M] (h : IsFreeOffFixedPoints n k G P) {x : M}
    (hx : x ∈ P) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 n) k M, x ∈ φ.source ∧
      ∃ ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
        (∀ g, ∀ y ∈ φ.source, φ (g • y) = ρ g (φ y)) ∧ ∀ g v, ρ g v = v → v = 0 ∨ g = 1 := by
  obtain ⟨φ, hφ, hxφ, h0, ρ, hρ⟩ := h.exists_chart x hx
  refine ⟨φ, hφ, hxφ, ρ, fun g y hy => (hρ g y hy).2, fun g v hv => ?_⟩
  by_contra! hc
  have hx0 : φ.symm 0 = x := by rw [← h0, φ.left_inv hxφ]
  have ht0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ φ.target := h0 ▸ φ.map_source hxφ
  have hv0 : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun t : ℝ => t • v).tendsto' 0 0 (zero_smul ℝ v)
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ φ.target := hv0 (φ.open_target.mem_nhds ht0)
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, φ.symm (t • v) ∈ (P \ {x})ᶜ := by
    have h3 := ((φ.continuousAt_symm ht0).tendsto.comp hv0)
    rw [hx0] at h3
    exact h3 ((h.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun hx' => hx'.2 rfl)
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), _).exists
  have hy : φ (φ.symm (t • v)) = t • v := φ.right_inv ht1
  have hyP : φ.symm (t • v) ∉ P := by
    intro hP
    have : φ.symm (t • v) = x := by
      by_contra hne
      exact ht2 ⟨hP, hne⟩
    rw [this, h0] at hy
    exact (smul_ne_zero ht hc.1) hy.symm
  refine hc.2 (h.eq_one_of_smul_eq g _ hyP ?_)
  obtain ⟨h4, h5⟩ := hρ g _ (φ.map_target ht1)
  exact φ.injOn h4 (φ.map_target ht1) (by rw [h5, hy, map_smul, hv])

/-- The trivial action of a group with more than one element on an infinite manifold is no example.
-/
theorem not_isFreeOffFixedPoints_of_trivial [Nontrivial G] [Infinite M]
    (h : ∀ (g : G) (x : M), g • x = x) : ¬ IsFreeOffFixedPoints n k G P := by
  intro hP
  have h1 : P = univ := (eq_fixedPoints hP).trans (eq_univ_of_forall fun x g => h g x)
  exact infinite_univ (h1 ▸ hP.finite)

/-! ### Examples -/

/-- Example.  An action on `ℝ^n` by an orthogonal representation without fixed vectors. -/
theorem isFreeOffFixedPoints_of_linear {G : Type*} [Group G]
    [MulAction G (EuclideanSpace ℝ (Fin n))]
    (ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hρ : ∀ (g : G) (v : EuclideanSpace ℝ (Fin n)), g • v = ρ g v)
    (h : ∀ g v, ρ g v = v → v = 0 ∨ g = 1) :
    IsFreeOffFixedPoints n k G ({0} : Set (EuclideanSpace ℝ (Fin n))) where
  contMDiff_smul g := by
    simpa only [hρ] using (ρ g).contDiff.contMDiff
  finite := finite_singleton 0
  exists_chart x hx := by
    obtain rfl : x = 0 := hx
    exact ⟨_, IsManifold.chart_mem_maximalAtlas 0, mem_chart_source _ _, rfl, ρ,
      fun g y _ => ⟨mem_univ _, hρ g y⟩⟩
  eq_one_of_smul_eq g v hv hg := (h g v (by rw [← hρ, hg])).resolve_left hv

/-- Example.  The signs act on `ℝ^n` with `0` as their fixed point; for `n = 4` the quotient is the
cone on the projective 3-space. -/
theorem isFreeOffFixedPoints_signs :
    IsFreeOffFixedPoints n k ℤˣ ({0} : Set (EuclideanSpace ℝ (Fin n))) := by
  let ρ : ℤˣ →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toFun g := ⟨DistribMulAction.toLinearEquiv ℝ _ g, fun v => by
        obtain rfl | rfl := Int.units_eq_one_or g <;> simp⟩
      map_one' := LinearIsometryEquiv.ext fun v => one_smul ℤˣ v
      map_mul' g h := LinearIsometryEquiv.ext fun v => mul_smul g h v }
  refine isFreeOffFixedPoints_of_linear ρ (fun _ _ => rfl) fun g v hv => ?_
  obtain rfl | rfl := Int.units_eq_one_or g
  · exact .inr rfl
  · have h1 : (-1 : ℤˣ) • v = v := hv
    rw [Units.neg_smul, one_smul] at h1
    have h2 : (2 : ℝ) • v = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg, h1]
    exact .inl ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- The homotheties of `ℝ^n`, for `n > 0`, fix only `0`, but they are not orthogonal in any chart.
-/
theorem not_isFreeOffFixedPoints_homotheties [NeZero n] (P : Set (EuclideanSpace ℝ (Fin n))) :
    ¬ IsFreeOffFixedPoints n k ℝˣ P := by
  intro h
  have hG : Nontrivial ℝˣ := ⟨1, -1, fun h => by
    have h1 := congrArg Units.val h
    rw [Units.val_neg, Units.val_one] at h1
    linarith⟩
  have h0P : (0 : EuclideanSpace ℝ (Fin n)) ∈ P := eq_fixedPoints h ▸ fun g => smul_zero g
  obtain ⟨φ, -, h0φ, h0, ρ, hρ⟩ := h.exists_chart 0 h0P
  have hs : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), y ∈ φ.source := φ.open_source.mem_nhds h0φ
  obtain ⟨y, hyφ, hy⟩ := ((hs.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin n)), y ≠ 0)).exists
  have h1 : Tendsto (fun t : ℝ => ‖φ (t • y)‖) (𝓝[≠] 0) (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => t • y) (𝓝[≠] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun t : ℝ => t • y).tendsto' 0 0 (zero_smul ℝ y)).mono_left
        nhdsWithin_le_nhds
    simpa [h0] using ((φ.continuousAt h0φ).tendsto.comp h2).norm
  have h3 : Tendsto (fun t : ℝ => ‖φ (t • y)‖) (𝓝[≠] 0) (𝓝 ‖φ y‖) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [show t • y = Units.mk0 t ht • y from rfl, (hρ _ y hyφ).2, LinearIsometryEquiv.norm_map]
  have h4 : φ y = φ 0 := by rw [h0, ← norm_eq_zero, tendsto_nhds_unique h3 h1]
  exact hy (φ.injOn hyφ h0φ h4)

end Published3.FreeOffFixedPointsSanity
