import Canon.Topology.InfiniteGrassmannian
import Canon.Topology.GrassmannianOfFrames.Sanity
import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.DirectLimit

/-!
# Tests for the infinite Grassmannian `G_n(ℝ^∞)`

* The topology of the union: a set of planes is open exactly when the orthonormal frames of
  each `ℝ^q` spanning its members form an open set, and exactly when its intersection with
  each Grassmannian `G_n(ℝ^{n+k})` is open there, where `G_n(ℝ^{n+k})` is the space
  `TopCat.grassmannian n k`; the universal property for the maps out of `G_n(ℝ^∞)`.
* The points: the Grassmannians `G_n(ℝ^{n+k})` are included in `G_n(ℝ^∞)` by continuous
  injective maps, the planes of `ℝ^{n+k}` are the planes of `ℝ^∞` whose vectors vanish from the
  coordinate `n + k` on, they increase with `k` and their union is everything. Every point is
  spanned by an orthonormal frame of some `ℝ^q`, and it is a subspace of dimension `n`, which
  is not zero unless `n = 0`; `G_0(ℝ^∞)` is a point.
* Lines: the lines through `(cos t, sin t, 0, …)` form a continuous path in `G_1(ℝ^∞)` that is
  not constant, and the point of the first coordinate axis is not open.
* The link with `BO n`, the subspaces of rank `n` of `ℝ^∞` with the topology coinduced from
  the frames of `ℝ^∞`: the two spaces are homeomorphic by the map that keeps each subspace.
* The points of `G_n(ℝ^∞)` are closed.
* For `n ≠ 0` the space `G_n(ℝ^∞)` is not compact: the coordinate planes of
  `e_j, …, e_{j+n-1}`, `j = 0, 1, 2, …`, form an infinite closed discrete subspace.
-/

namespace TopCat.infiniteGrassmannian.Sanity

open TopCat Module Set

/-! ### The topology of the union -/

/-- **The source's wording, on frames.** A set of planes of `ℝ^∞` is open exactly when, for
every `q`, the orthonormal `n`-frames of `ℝ^q` whose span lies in it form an open set. -/
theorem isOpen_iff (n : ℕ) (U : Set (infiniteGrassmannian n)) :
    IsOpen U ↔ ∀ q, IsOpen (infiniteGrassmannianSpan (n := n) (q := q) ⁻¹' U) :=
  isOpen_iSup_iff (t := fun q => TopologicalSpace.coinduced
    (infiniteGrassmannianSpan (n := n) (q := q)) instTopologicalSpaceSubtype)

/-- The plane of `ℝ^∞` spanned by an orthonormal `n`-frame of `ℝ^q`, as a point of the space
`G_n(ℝ^∞)`. -/
noncomputable def plane (n q : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) : infiniteGrassmannian n :=
  infiniteGrassmannianSpan v

/-- The map from the Stiefel manifold `V_n(ℝ^q)` to `G_n(ℝ^∞)` is continuous. -/
theorem continuous_plane (n q : ℕ) : Continuous (plane n q) :=
  continuous_def.2 fun U hU => (isOpen_iff n U).1 hU q

/-- **The universal property of the union.** A map out of `G_n(ℝ^∞)` is continuous exactly when
its composites with the maps from all the Stiefel manifolds `V_n(ℝ^q)` are continuous. -/
theorem continuous_iff (n : ℕ) {X : Type*} [TopologicalSpace X] (f : infiniteGrassmannian n → X) :
    Continuous f ↔ ∀ q, Continuous fun v => f (plane n q v) := by
  constructor
  · exact fun hf q => hf.comp (continuous_plane n q)
  · exact fun h => continuous_def.2 fun U hU =>
      (isOpen_iff n _).2 fun q => (h q).isOpen_preimage U hU

/-- The span of an orthonormal `n`-frame of `ℝ^{n+k}`, a point of `Gr(n, n + k)`. -/
noncomputable def orthonormalSpan (n k : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v}) : grassmannian n k :=
  grassmannian.Sanity.q n k ⟨v.1, v.2.linearIndependent⟩

/-- The Grassmannian `Gr(n, n + k)` is a Hausdorff space. -/
theorem t2Space_grassmannian (n k : ℕ) : T2Space (grassmannian n k) := by
  obtain ⟨h, -⟩ := grassmannian.Sanity.exists_homeomorph_realGrassmannian n k
  exact h.symm.t2Space

/-- The Grassmannian `Gr(n, n + k)` is the quotient of the Stiefel manifold of the orthonormal
frames: the span of an orthonormal frame is a quotient map onto it. -/
theorem isQuotientMap_orthonormalSpan (n k : ℕ) :
    Topology.IsQuotientMap (orthonormalSpan n k) := by
  have hc : Continuous (orthonormalSpan n k) :=
    (grassmannian.Sanity.isQuotientMap_q n k).continuous.comp
      (continuous_subtype_val.subtype_mk _)
  have : CompactSpace {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v} :=
    isCompact_iff_compactSpace.1 (grassmannian.Sanity.isCompact_setOf_orthonormal n k)
  have := t2Space_grassmannian n k
  refine hc.isClosedMap.isQuotientMap hc fun X => ?_
  obtain ⟨v, hv, e⟩ := grassmannian.Sanity.exists_orthonormal_q_eq n k X
  exact ⟨⟨v, hv⟩, e⟩

/-- The inclusion of the Grassmannian `G_n(ℝ^{n+k})` in `G_n(ℝ^∞)`: a plane of `ℝ^{n+k}`, as a
plane of `ℝ^∞`. -/
noncomputable def stage (n k : ℕ) (X : grassmannian n k) : infiniteGrassmannian n :=
  ⟨X.1.map (finiteCoordinates (n + k)), by
    rw [rank_map_eq (finiteCoordinates_injective _), ← Module.finrank_eq_rank, X.2]⟩

/-- The plane of `ℝ^∞` spanned by an orthonormal frame of `ℝ^{n+k}` is the image of its span in
`ℝ^{n+k}`. -/
theorem infiniteGrassmannianSpan_eq_stage (n k : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v}) :
    infiniteGrassmannianSpan v = stage n k (orthonormalSpan n k v) := by
  refine Subtype.ext ?_
  show Submodule.span ℝ (range fun i => finiteCoordinates (n + k) (v.1 i)) =
    (Submodule.span ℝ (range v.1)).map (finiteCoordinates (n + k))
  rw [Submodule.map_span, ← range_comp]
  rfl

/-- There is no orthonormal frame of `n` vectors in `ℝ^q` when `q < n`. -/
theorem isEmpty_orthonormal {n q : ℕ} (h : q < n) :
    IsEmpty {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} := by
  refine ⟨fun v => ?_⟩
  have := v.2.linearIndependent.fintype_card_le_finrank
  simp only [Fintype.card_fin, finrank_euclideanSpace] at this
  omega

/-- **The source's wording, on the Grassmannians.** A set of planes of `ℝ^∞` is open in
`G_n(ℝ^∞)` exactly when its intersection with every Grassmannian `G_n(ℝ^{n+k})` is open
there. -/
theorem isOpen_iff_forall_stage (n : ℕ) (U : Set (infiniteGrassmannian n)) :
    IsOpen U ↔ ∀ k, IsOpen (stage n k ⁻¹' U) := by
  rw [isOpen_iff]
  have key : ∀ k, infiniteGrassmannianSpan (n := n) (q := n + k) ⁻¹' U =
      orthonormalSpan n k ⁻¹' (stage n k ⁻¹' U) := fun k => by
    ext v
    exact iff_of_eq (congrArg (fun W => W ∈ U) (infiniteGrassmannianSpan_eq_stage n k v))
  constructor
  · intro h k
    rw [← (isQuotientMap_orthonormalSpan n k).isOpen_preimage, ← key]
    exact h (n + k)
  · intro h q
    rcases lt_or_ge q n with hq | hq
    · have := isEmpty_orthonormal hq
      rw [eq_empty_of_isEmpty (infiniteGrassmannianSpan (n := n) (q := q) ⁻¹' U)]
      exact isOpen_empty
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
      rw [key]
      exact (isQuotientMap_orthonormalSpan n k).continuous.isOpen_preimage _ (h k)

/-- The same for the closed sets. -/
theorem isClosed_iff_forall_stage (n : ℕ) (C : Set (infiniteGrassmannian n)) :
    IsClosed C ↔ ∀ k, IsClosed (stage n k ⁻¹' C) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_stage]
  simp only [preimage_compl, isOpen_compl_iff]

/-- The inclusion of each Grassmannian `G_n(ℝ^{n+k})` in `G_n(ℝ^∞)` is continuous. -/
theorem continuous_stage (n k : ℕ) : Continuous (stage n k) :=
  continuous_def.2 fun U hU => (isOpen_iff_forall_stage n U).1 hU k

/-- Two planes of `ℝ^{n+k}` that are the same plane of `ℝ^∞` are equal. -/
theorem stage_injective (n k : ℕ) : Function.Injective (stage n k) := fun _ _ h =>
  Subtype.ext (Submodule.map_injective_of_injective (finiteCoordinates_injective (n + k))
    (congrArg Subtype.val h))

/-! ### The points -/

/-- The planes of `ℝ^{n+k}` are the planes of `ℝ^∞` all of whose vectors vanish from the
coordinate `n + k` on. -/
theorem mem_range_stage_iff (n k : ℕ) (W : infiniteGrassmannian n) :
    W ∈ range (stage n k) ↔ ∀ x ∈ W.1, ∀ i, n + k ≤ i → x i = 0 := by
  constructor
  · rintro ⟨X, rfl⟩ x hx i hi
    obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hx
    rw [finiteCoordinates_apply, dif_neg (not_lt.2 hi)]
  · intro h
    have hle : W.1 ≤ LinearMap.range (finiteCoordinates (n + k)) := fun x hx =>
      (congrArg (x ∈ ·) (RealInfinity.range_ofEuclidean (n + k))).mpr (h x hx)
    have hmap : (W.1.comap (finiteCoordinates (n + k))).map (finiteCoordinates (n + k)) = W.1 :=
      Submodule.map_comap_eq_self hle
    refine ⟨⟨W.1.comap (finiteCoordinates (n + k)), Module.finrank_eq_of_rank_eq ?_⟩,
      Subtype.ext hmap⟩
    rw [← rank_map_eq (finiteCoordinates_injective _), hmap]
    exact W.2

/-- The inclusions `G_n(ℝ^{n+k}) ⊂ G_n(ℝ^{n+k+1})`. -/
theorem range_stage_subset (n k : ℕ) : range (stage n k) ⊆ range (stage n (k + 1)) :=
  fun W hW => (mem_range_stage_iff n (k + 1) W).2 fun x hx i hi =>
    (mem_range_stage_iff n k W).1 hW x hx i (by omega)

/-- **The union.** Every plane of dimension `n` of `ℝ^∞` lies in some `ℝ^{n+k}`: the space
`G_n(ℝ^∞)` is the union of the Grassmannians `G_n(ℝ^{n+k})`. -/
theorem iUnion_range_stage (n : ℕ) : ⋃ k, range (stage n k) = univ := by
  refine eq_univ_of_forall fun W => mem_iUnion.2 ?_
  obtain ⟨k, hk⟩ := Grassmannian.exists_le_range_ofEuclidean (n := n) W
  refine ⟨k, (mem_range_stage_iff n k W).2 fun x hx i hi => ?_⟩
  obtain ⟨y, rfl⟩ := hk hx
  exact (RealInfinity.ofEuclidean_apply k y i).trans (dif_neg (by omega))

/-- Every point of `G_n(ℝ^∞)` is the plane spanned by an orthonormal frame of some `ℝ^q`. -/
theorem exists_infiniteGrassmannianSpan_eq (n : ℕ) (W : infiniteGrassmannian n) :
    ∃ (q : ℕ) (v : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}),
      infiniteGrassmannianSpan v = W := by
  obtain ⟨k, X, rfl⟩ := mem_iUnion.1 ((iUnion_range_stage n).symm ▸ mem_univ W)
  obtain ⟨v, hv, rfl⟩ := grassmannian.Sanity.exists_orthonormal_q_eq n k X
  exact ⟨n + k, ⟨v, hv⟩, infiniteGrassmannianSpan_eq_stage n k ⟨v, hv⟩⟩

/-- The points of `G_n(ℝ^∞)` are subspaces of finite dimension. -/
theorem finiteDimensional (n : ℕ) (W : infiniteGrassmannian n) : FiniteDimensional ℝ W.1 := by
  have : Module.Free ℝ W.1 := Module.Free.of_divisionRing ℝ W.1
  exact Module.finite_of_rank_eq_nat W.2

/-- The points of `G_n(ℝ^∞)` are subspaces of dimension `n`. -/
theorem finrank_eq (n : ℕ) (W : infiniteGrassmannian n) : Module.finrank ℝ W.1 = n :=
  Module.finrank_eq_of_rank_eq W.2

/-- For `n ≠ 0` the zero subspace is not a point of `G_n(ℝ^∞)`. -/
theorem ne_bot (n : ℕ) (hn : n ≠ 0) (W : infiniteGrassmannian n) : W.1 ≠ ⊥ := by
  intro h
  have h2 := finrank_eq n W
  rw [h, finrank_bot] at h2
  exact hn h2.symm

/-- The space `G_0(ℝ^∞)` has the zero subspace as its only point. -/
theorem eq_bot_of_zero (W : infiniteGrassmannian 0) : W.1 = ⊥ :=
  Submodule.rank_eq_zero.1 (W.2.trans Nat.cast_zero)

/-- The space `G_n(ℝ^∞)` is not empty: it contains the plane `ℝ^n`. -/
theorem nonempty (n : ℕ) : Nonempty (infiniteGrassmannian n) :=
  ⟨plane n n ⟨fun i => EuclideanSpace.basisFun (Fin n) ℝ i,
    (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal⟩⟩

/-! ### Lines -/

/-- The unit vector `(cos t, sin t)` of `ℝ²`, an orthonormal frame of one vector. -/
noncomputable def circleFrame (t : ℝ) :
    {v : Fin 1 → EuclideanSpace ℝ (Fin 2) // Orthonormal ℝ v} :=
  ⟨fun _ => !₂[Real.cos t, Real.sin t], by
    refine ⟨fun _ => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp⟩

theorem continuous_circleFrame : Continuous circleFrame := by
  refine Continuous.subtype_mk (continuous_pi fun _ => ?_) _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

/-- The line of `ℝ^∞` through the vector `(cos t, sin t, 0, 0, …)`, a point of `G_1(ℝ^∞)`. -/
noncomputable def line (t : ℝ) : infiniteGrassmannian 1 :=
  plane 1 2 (circleFrame t)

theorem continuous_line : Continuous line :=
  (continuous_plane 1 2).comp continuous_circleFrame

theorem single_mem_line_iff (t : ℝ) :
    (Finsupp.single 0 1 : ℕ →₀ ℝ) ∈ (line t).1 ↔ Real.sin t = 0 := by
  have hspan : (line t).1 =
      Submodule.span ℝ {finiteCoordinates 2 !₂[Real.cos t, Real.sin t]} := by
    show Submodule.span ℝ (range fun _ : Fin 1 =>
      finiteCoordinates 2 !₂[Real.cos t, Real.sin t]) = _
    rw [range_const]
  rw [hspan, Submodule.mem_span_singleton]
  have h0 : finiteCoordinates 2 !₂[Real.cos t, Real.sin t] 0 = Real.cos t := by
    rw [finiteCoordinates_apply, dif_pos (by norm_num)]; rfl
  have h1 : finiteCoordinates 2 !₂[Real.cos t, Real.sin t] 1 = Real.sin t := by
    rw [finiteCoordinates_apply, dif_pos (by norm_num)]; rfl
  constructor
  · rintro ⟨a, ha⟩
    have e0 := congrArg (fun x : ℕ →₀ ℝ => x 0) ha
    have e1 := congrArg (fun x : ℕ →₀ ℝ => x 1) ha
    simp only [Finsupp.smul_apply, h0, h1, smul_eq_mul, Finsupp.single_eq_same] at e0 e1
    rw [Finsupp.single_eq_of_ne (by norm_num)] at e1
    rcases mul_eq_zero.1 e1 with h | h
    · rw [h, zero_mul] at e0
      exact absurd e0 zero_ne_one
    · exact h
  · intro h
    have hc : Real.cos t * Real.cos t = 1 := by
      have := Real.cos_sq_add_sin_sq t
      rw [h] at this
      nlinarith
    refine ⟨Real.cos t, Finsupp.ext fun i => ?_⟩
    rw [Finsupp.smul_apply, finiteCoordinates_apply, smul_eq_mul]
    rcases i with _ | _ | i
    · rw [dif_pos (by norm_num), Finsupp.single_eq_same]
      exact hc
    · rw [dif_pos (by norm_num), Finsupp.single_eq_of_ne (by norm_num)]
      show Real.cos t * Real.sin t = 0
      rw [h, mul_zero]
    · rw [dif_neg (by omega), mul_zero, Finsupp.single_eq_of_ne (by omega)]

/-- **Something that fails.** The lines `ℝ·(1, 0, 0, …)` and `ℝ·(0, 1, 0, …)` are two points of
`G_1(ℝ^∞)`. -/
theorem line_zero_ne_line_pi_div_two : line 0 ≠ line (Real.pi / 2) := by
  intro h
  have h1 := (single_mem_line_iff 0).2 Real.sin_zero
  rw [h, single_mem_line_iff, Real.sin_pi_div_two] at h1
  exact one_ne_zero h1

/-- The space `G_1(ℝ^∞)` contains a path that is not constant. -/
theorem exists_continuous_ne :
    ∃ c : ℝ → infiniteGrassmannian 1, Continuous c ∧ ∃ s t, c s ≠ c t :=
  ⟨line, continuous_line, 0, Real.pi / 2, line_zero_ne_line_pi_div_two⟩

/-- **Something that fails.** The point `ℝ·(1, 0, 0, …)` of `G_1(ℝ^∞)` is not an open set: every
neighbourhood of it contains other lines. -/
theorem not_isOpen_singleton_line_zero : ¬ IsOpen ({line 0} : Set (infiniteGrassmannian 1)) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (h.preimage continuous_line) 0 rfl
  have ht0 : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have ht : min (ε / 2) 1 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have h1 : line (min (ε / 2) 1) = line 0 := hball ht
  have h2 := (single_mem_line_iff 0).2 Real.sin_zero
  rw [← h1, single_mem_line_iff] at h2
  have h3 : 0 < Real.sin (min (ε / 2) 1) :=
    Real.sin_pos_of_pos_of_lt_pi ht0
      (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi]))
  exact h3.ne' h2

/-! ### The classifying space `BO(n)` -/

/-- **The link with `BO n`.** The space `G_n(ℝ^∞)` is the space `BO n` of the subspaces of rank
`n` of `ℝ^∞` with the topology coinduced from the frames of `ℝ^∞`, by the homeomorphism that
keeps each subspace. -/
theorem exists_homeomorph_BO (n : ℕ) :
    ∃ h : infiniteGrassmannian n ≃ₜ BO n, ∀ W : infiniteGrassmannian n, (h W).1 = W.1 := by
  choose e he using grassmannian.Sanity.exists_homeomorph_grassmannian n
  have key : ∀ k X, (Grassmannian.toBO (e k X) : BO n) = stage n k X := fun k X =>
    Subtype.ext (congrArg (Submodule.map (finiteCoordinates (n + k))) (he k X))
  refine ⟨{ toFun := fun W => W
            invFun := fun W => W
            left_inv := fun W => rfl
            right_inv := fun W => rfl
            continuous_toFun := continuous_def.2 fun U hU =>
              (isOpen_iff_forall_stage n _).2 fun k => ?_
            continuous_invFun := continuous_def.2 fun U hU => (BO.isOpen_iff _).2 fun k => ?_ },
    fun W => rfl⟩
  · have h1 := (e k).continuous.isOpen_preimage _ ((BO.isOpen_iff U).1 hU k)
    convert h1 using 1
    ext X
    exact iff_of_eq (congrArg (· ∈ U) (key k X).symm)
  · have h1 := (e k).symm.continuous.isOpen_preimage _ ((isOpen_iff_forall_stage n U).1 hU k)
    convert h1 using 1
    ext Y
    have h2 := key k ((e k).symm Y)
    rw [(e k).apply_symm_apply] at h2
    exact iff_of_eq (congrArg (· ∈ U) h2)

/-! ### Separation -/

/-- The points of `G_n(ℝ^∞)` are closed. -/
theorem t1Space (n : ℕ) : T1Space (infiniteGrassmannian n) := by
  refine ⟨fun W => (isClosed_iff_forall_stage n _).2 fun k => ?_⟩
  have := t2Space_grassmannian n k
  exact (subsingleton_singleton.preimage (stage_injective n k)).isClosed

/-! ### Non-compactness -/

/-- The orthonormal frame `(e_j, …, e_{j+n-1})` of `ℝ^{j+n}`. -/
noncomputable def coordinateFrame (n j : ℕ) :
    {v : Fin n → EuclideanSpace ℝ (Fin (j + n)) // Orthonormal ℝ v} :=
  ⟨fun i => EuclideanSpace.basisFun (Fin (j + n)) ℝ (Fin.natAdd j i),
    (EuclideanSpace.basisFun (Fin (j + n)) ℝ).orthonormal.comp _ (Fin.natAdd_injective n j)⟩

/-- The coordinate plane of `ℝ^∞` spanned by the basis vectors `e_j, …, e_{j+n-1}`, a point of
`G_n(ℝ^∞)`. -/
noncomputable def coordinatePlane (n j : ℕ) : infiniteGrassmannian n :=
  plane n (j + n) (coordinateFrame n j)

/-- The basis vectors `e_j, …, e_{j+n-1}` lie in the coordinate plane that they span. -/
theorem single_mem_coordinatePlane (n j : ℕ) (i : Fin n) :
    Finsupp.single (j + (i : ℕ)) (1 : ℝ) ∈ (coordinatePlane n j).1 := by
  have h : finiteCoordinates (j + n) ((coordinateFrame n j).1 i) =
      Finsupp.single (j + (i : ℕ)) (1 : ℝ) := by
    ext m
    rw [finiteCoordinates_apply, Finsupp.single_apply]
    show (if h : m < j + n then
      EuclideanSpace.basisFun (Fin (j + n)) ℝ (Fin.natAdd j i) ⟨m, h⟩ else 0) = _
    by_cases hm : m < j + n
    · rw [dif_pos hm, EuclideanSpace.basisFun_apply, PiLp.single_apply]
      by_cases hmi : j + (i : ℕ) = m
      · rw [if_pos hmi, if_pos (Fin.ext hmi.symm)]
      · rw [if_neg hmi, if_neg fun h => hmi (congrArg Fin.val h).symm]
    · rw [dif_neg hm, if_neg]
      intro hmi
      exact hm (hmi ▸ Nat.add_lt_add_left i.2 j)
  exact h ▸ Submodule.subset_span (mem_range_self i)

/-- The vectors of the coordinate plane of `e_j, …, e_{j+n-1}` vanish from the coordinate
`j + n` on. -/
theorem apply_eq_zero_of_mem_coordinatePlane (n j : ℕ) {x : ℕ →₀ ℝ}
    (hx : x ∈ (coordinatePlane n j).1) {i : ℕ} (hi : j + n ≤ i) : x i = 0 := by
  have hle : (coordinatePlane n j).1 ≤ LinearMap.range (finiteCoordinates (j + n)) :=
    Submodule.span_le.2 fun y hy => by
      obtain ⟨l, rfl⟩ := hy
      exact LinearMap.mem_range_self _ _
  obtain ⟨y, rfl⟩ := hle hx
  rw [finiteCoordinates_apply, dif_neg (not_lt.2 hi)]

/-- For `n ≠ 0` the coordinate planes of `e_j, …, e_{j+n-1}` are different for different `j`. -/
theorem coordinatePlane_injective (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (coordinatePlane n) := by
  have key : ∀ j j', j < j' → coordinatePlane n j ≠ coordinatePlane n j' := by
    intro j j' hjj h
    have h1 := single_mem_coordinatePlane n j' ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) one_pos⟩
    rw [← h] at h1
    have h2 := apply_eq_zero_of_mem_coordinatePlane n j h1 (i := j' + (n - 1)) (by omega)
    rw [Finsupp.single_eq_same] at h2
    exact one_ne_zero h2
  intro j j' h
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact (key j j' hlt h).elim
  · exact heq
  · exact (key j' j hgt h.symm).elim

/-- For `n ≠ 0` every set of coordinate planes of `e_j, …, e_{j+n-1}` is closed in
`G_n(ℝ^∞)`: it meets every Grassmannian `G_n(ℝ^{n+k})` in a finite set. -/
theorem isClosed_image_coordinatePlane (n : ℕ) (hn : n ≠ 0) (A : Set ℕ) :
    IsClosed (coordinatePlane n '' A) := by
  refine (isClosed_iff_forall_stage n _).2 fun k => ?_
  have := t2Space_grassmannian n k
  refine Set.Finite.isClosed (((finite_le_nat k).image (coordinatePlane n)).preimage
    (stage_injective n k).injOn |>.subset ?_)
  rintro X ⟨j, -, hj⟩
  refine ⟨j, ?_, hj⟩
  have h1 := single_mem_coordinatePlane n j ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) one_pos⟩
  rw [hj] at h1
  by_contra hjk
  have h2 := (mem_range_stage_iff n k (stage n k X)).1 (mem_range_self X) _ h1 (j + (n - 1))
    (by have hjk' : ¬ j ≤ k := hjk; omega)
  rw [Finsupp.single_eq_same] at h2
  exact one_ne_zero h2

/-- **An infinite closed discrete set of planes.** For `n ≠ 0` the coordinate planes of
`e_j, …, e_{j+n-1}`, `j = 0, 1, 2, …`, form a closed discrete subspace of `G_n(ℝ^∞)`. -/
theorem isClosedEmbedding_coordinatePlane (n : ℕ) (hn : n ≠ 0) :
    Topology.IsClosedEmbedding (coordinatePlane n) :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology
    (coordinatePlane_injective n hn) fun A _ => isClosed_image_coordinatePlane n hn A

/-- **The infinite Grassmannian is not compact.** For `n ≠ 0` the space `G_n(ℝ^∞)` is not
compact, unlike the Grassmannians `G_n(ℝ^q)`. -/
theorem not_compactSpace (n : ℕ) (hn : n ≠ 0) : ¬ CompactSpace (infiniteGrassmannian n) :=
  fun _ => not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℕ)
    (isClosedEmbedding_coordinatePlane n hn).compactSpace

/-- The topology of `G_1(ℝ^∞)` is finer than the one by angles.  The lines through
`(1, 0, …, 0, 1 / (k + 1), 0, …)`, with the second entry at the place `k + 1`, form a closed set,
although their angle with the line through `(1, 0, 0, …)` tends to `0`. -/
theorem isClosed_obliqueLines :
    IsClosed {W : infiniteGrassmannian 1 | ∃ k : ℕ, W.1 = Submodule.span ℝ
      {Finsupp.single 0 1 + Finsupp.single (k + 1) (1 / (k + 1) : ℝ)}} := by
  refine (isClosed_iff_forall_stage 1 _).2 fun m => ?_
  have := t2Space_grassmannian 1 m
  refine Set.Finite.isClosed (((finite_le_nat m).image fun k : ℕ => Submodule.span ℝ
    {Finsupp.single 0 1 + Finsupp.single (k + 1) (1 / (k + 1) : ℝ)}).preimage
      (f := fun X => (stage 1 m X).1) (fun _ _ _ _ h => stage_injective 1 m (Subtype.ext h))
        |>.subset ?_)
  rintro X ⟨k, hk⟩
  refine ⟨k, ?_, hk.symm⟩
  by_contra hkm
  have h := (mem_range_stage_iff 1 m (stage 1 m X)).1 (mem_range_self X) _
    (hk ▸ Submodule.mem_span_singleton_self _) (k + 1) (by have hkm' : ¬ k ≤ m := hkm; omega)
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_same, zero_add] at h
  exact (by positivity : (1 / (k + 1) : ℝ) ≠ 0) h

/-- The space `G_0(ℝ^∞)` is a point. -/
theorem subsingleton_zero : Subsingleton (infiniteGrassmannian 0) :=
  ⟨fun W W' => Subtype.ext ((eq_bot_of_zero W).trans (eq_bot_of_zero W').symm)⟩

end TopCat.infiniteGrassmannian.Sanity
