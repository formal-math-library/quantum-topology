import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Triangulation.SpherePositiveOrdering
import Canon.Triangulation.PositiveOrdering
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests for positive orderings

* On the standard simplex in `ℝᵈ` the order `0, …, d` is positive and is not positive for the
  opposite orientation; an ordering with a repeated vertex is not positive.
* On the segment the order `1, 0` is not positive; with the coordinate of the segment written
  out, the order `0, 1` is positive and `1, 0` is not.
* On the triangulated sphere the positive orderings are the facets of positive determinant; on
  the circle the order `1, 2` is positive and `2, 1` is not, and a single vertex is not.
* An ordering is positive for at most one of two opposite orientations; on the sphere an odd
  permutation turns a positive ordering into one that is not, and two neighbouring facets give
  opposite orientations to the face that they share.
* The triangulated circle is compatible with its smooth structure in dimension `1` and not in
  dimension `0`; the two points of the sphere of dimension `0` have no common sign.
-/

namespace TriangulationB.PositiveOrderingSanity

open scoped Manifold

/-- The full simplex on the vertices `0, …, d`. -/
abbrev simplexComplex (d : ℕ) : AbstractSimplicialComplex (Fin (d + 1)) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ ht => ht⟩
  singleton_mem v := Finset.singleton_nonempty v

/-- The triangulation of the standard simplex by itself. -/
noncomputable abbrev standard (d : ℕ) : TriangulationB (simplexComplex d).stdRealization where
  numVertices := d + 1
  faces := (simplexComplex d).faces
  nonempty_of_mem _ hs := hs
  down_closed _ _ _ _ ht := ht
  singleton_mem v := Finset.singleton_nonempty v
  toHomeomorph := Homeomorph.refl _

/-- Every point of the standard simplex is in the realisation. -/
theorem mem_realization {d : ℕ} (x : stdSimplex ℝ (Fin (d + 1))) :
    (x : Fin (d + 1) → ℝ) ∈ (simplexComplex d).stdRealization :=
  Set.mem_iUnion₂.2 ⟨Finset.univ, Finset.univ_nonempty, x.2, fun i hi =>
    absurd (Finset.mem_univ i) hi⟩

open Classical in
/-- The affine coordinates of `ℝᵈ` on the open simplex, and the vertex `0` elsewhere. -/
noncomputable def toSimplex (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    (simplexComplex d).stdRealization :=
  if h : t ∈ openSimplex d then ⟨_, mem_realization (barycentric ⟨t, h⟩)⟩
  else ⟨_, mem_realization (stdSimplex.vertex 0)⟩

/-- A point over an interior point with the coordinates `u` has the coordinates `u`. -/
theorem eq_of_toSimplex {d : ℕ} {t : EuclideanSpace ℝ (Fin d)} (u : openSimplex d)
    (h : (toSimplex d t : Fin (d + 1) → ℝ) = barycentric u) : t = u.1 := by
  ext i
  have hi := congrFun h i.succ
  unfold toSimplex at hi
  split_ifs at hi with ht
  · have hi' : (Fin.cons (1 - ∑ x, t x) (fun x => t x) : Fin (d + 1) → ℝ) i.succ =
        (Fin.cons (1 - ∑ x, u.1 x) (fun x => u.1 x) : Fin (d + 1) → ℝ) i.succ := hi
    simpa using hi'
  · have hu := u.2.1 i
    have hi' : (Pi.single (0 : Fin (d + 1)) (1 : ℝ) : Fin (d + 1) → ℝ) i.succ =
        (Fin.cons (1 - ∑ x, u.1 x) (fun x => u.1 x) : Fin (d + 1) → ℝ) i.succ := hi
    simp [Fin.succ_ne_zero] at hi'
    exact absurd hi' hu.ne

/-- The standard orientation. -/
noncomputable abbrev standardOrientation (d : ℕ) :=
  Manifold.Orientation.euclidean d

/-- The order `0, …, d` of the standard simplex is positive. -/
theorem isPositiveOrdering_id (d : ℕ) :
    (standard d).IsPositiveOrderingOver (standardOrientation d) (toSimplex d)
      (id : Fin (d + 1) → Fin (d + 1)) := by
  refine ⟨Function.injective_id, Finset.univ_nonempty.image _, Subtype.val, fun t => ?_,
    Manifold.Orientation.restrictOpens_preserves _ _⟩
  refine Subtype.ext ?_
  show (toSimplex d t.1 : Fin (d + 1) → ℝ) = stdSimplex.map id (barycentric t)
  rw [stdSimplex.map_id_apply, toSimplex, dif_pos t.2]

/-- An ordering with a repeated vertex is not positive. -/
theorem not_isPositiveOrdering_const {d : ℕ} (x : Fin (d + 2)) :
    ¬ (standard (d + 1)).IsPositiveOrderingOver (standardOrientation (d + 1)) (toSimplex (d + 1))
      (fun _ : Fin (d + 2) => x) :=
  fun h => zero_ne_one (h.1 rfl : (0 : Fin (d + 2)) = 1)

/-- The order `0, …, d` is not positive for the opposite orientation. -/
theorem not_isPositiveOrdering_neg (d : ℕ) :
    ¬ (standard d).IsPositiveOrderingOver (-standardOrientation d) (toSimplex d)
      (id : Fin (d + 1) → Fin (d + 1)) := by
  rintro ⟨-, hs, F, hF, hpres⟩
  have hFval : F = Subtype.val := funext fun t => by
    refine eq_of_toSimplex t ?_
    refine (congrArg Subtype.val (hF t)).trans ?_
    exact congrArg Subtype.val (stdSimplex.map_id_apply (barycentric t))
  subst hFval
  obtain ⟨t⟩ : Nonempty (openSimplex d) := by
    refine ⟨WithLp.toLp 2 fun _ => 1 / (d + 1 : ℝ), fun i => ?_, ?_⟩
    · show (0 : ℝ) < 1 / (d + 1)
      positivity
    · show ∑ _i : Fin d, (1 / (d + 1 : ℝ)) < 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
        div_lt_one (by positivity)]
      linarith
  exact (Manifold.Orientation.restrictOpens_preserves _ _ t).not_neg (hpres t)

/-- The affine map exchanging the ends of the segment. -/
noncomputable def reflect (t : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => (1 : ℝ)) - t

/-- The order `1, 0` of the segment is not positive. -/
theorem not_isPositiveOrdering_swap :
    ¬ (standard 1).IsPositiveOrderingOver (standardOrientation 1) (toSimplex 1)
      (![1, 0] : Fin 2 → Fin 2) := by
  rintro ⟨-, hs, F, hF, hpres⟩
  let t : openSimplex 1 := ⟨WithLp.toLp 2 fun _ => (1 / 2 : ℝ),
    fun i => (by norm_num : (0 : ℝ) < 1 / 2), by norm_num⟩
  have hFval : F = reflect ∘ Subtype.val := funext fun u => by
    have hu0 : 0 < u.1 0 := u.2.1 0
    have hu1 : u.1 0 < 1 := by simpa using u.2.2
    have hmem : reflect u.1 ∈ openSimplex 1 := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        show 0 < 1 - u.1 0
        linarith
      · show ∑ i : Fin 1, (1 - u.1 i) < 1
        simp [hu0]
    refine eq_of_toSimplex ⟨_, hmem⟩ ?_
    refine (congrArg Subtype.val (hF u)).trans ?_
    show (stdSimplex.map (![1, 0] : Fin 2 → Fin 2) (barycentric u) : Fin 2 → ℝ) = _
    funext i
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    fin_cases i
    · rw [show Finset.univ.filter (fun x => (![1, 0] : Fin 2 → Fin 2) x = ((⟨0, by omega⟩ : Fin 2)))
          = {1} by decide, Finset.sum_singleton]
      show u.1 0 = 1 - ∑ i : Fin 1, (1 - u.1 i)
      simp
    · rw [show Finset.univ.filter (fun x => (![1, 0] : Fin 2 → Fin 2) x = ((⟨1, by omega⟩ : Fin 2)))
          = {0} by decide, Finset.sum_singleton]
      show 1 - ∑ i, u.1 i = 1 - u.1 0
      simp
  subst hFval
  obtain ⟨A, hA, ho⟩ := hpres t
  have hd : HasFDerivAt reflect (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) t.1 :=
    (hasFDerivAt_id t.1).const_sub _
  have hm : mfderiv (𝓡 1) (𝓡 1) (reflect ∘ (Subtype.val : openSimplex 1 → _)) t =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [mfderiv_comp t hd.differentiableAt.mdifferentiableAt
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv, hd.fderiv]
    rfl
  have hA' : ∀ v, (A : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) v = -v :=
    fun v => (hA v).trans (congrArg (· v) hm)
  have he : (A : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
      LinearEquiv.neg ℝ := LinearEquiv.ext hA'
  let o₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))) := (standardOrientation 1).toFun 0
  have ho' : _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))))
      (LinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 1))) o₀ = o₀ := by
    refine Eq.trans ?_ ho
    refine (congrArg (fun L => _root_.Orientation.map
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))) L o₀) he.symm).trans ?_
    exact (congrFun (congrArg DFunLike.coe (_root_.Orientation.reindex_refl (R := ℝ)
      (M := EuclideanSpace ℝ (Fin 1))
      (ι := Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))))) _).symm
  have hdet := (_root_.Orientation.map_eq_iff_det_pos _
    (LinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 1))) (Fintype.card_fin _)).1 ho'
  rw [show ((LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) = (-1 : ℝ) • LinearMap.id from
    LinearMap.ext fun v => by simp, LinearMap.det_smul, LinearMap.det_id] at hdet
  norm_num at hdet

/-- The segment through its own coordinate, written out: `t` goes to the point with coordinate
`1 - t` at the vertex `0` and `t` at the vertex `1`, and points outside `(0, 1)` to the vertex
`0`. -/
noncomputable def segmentMap (t : EuclideanSpace ℝ (Fin 1)) :
    (simplexComplex 1).stdRealization :=
  if h : 0 < t 0 ∧ t 0 < 1 then
    ⟨_, mem_realization
      ⟨![1 - t 0, t 0], fun i => by fin_cases i <;> simp [h.1.le, h.2.le], by simp⟩⟩
  else ⟨_, mem_realization (stdSimplex.vertex 0)⟩

/-- The barycentric coordinates of a point of the open segment are `1 - t` and `t`. -/
theorem segmentMap_eq_toSimplex : segmentMap = toSimplex 1 := by
  funext t
  have hmem : t ∈ openSimplex 1 ↔ 0 < t 0 ∧ t 0 < 1 :=
    ⟨fun h => ⟨h.1 0, by simpa using h.2⟩,
      fun h => ⟨fun i => by fin_cases i; exact h.1, by simpa using h.2⟩⟩
  unfold segmentMap toSimplex
  by_cases h : t ∈ openSimplex 1
  · rw [dif_pos (hmem.1 h), dif_pos h]
    refine Subtype.ext (funext fun i => ?_)
    show (![1 - t 0, t 0] : Fin 2 → ℝ) i =
      (Fin.cons (1 - ∑ x, t x) (fun x => t x) : Fin 2 → ℝ) i
    fin_cases i <;> simp
  · rw [dif_neg (mt hmem.2 h), dif_neg h]

/-- On the segment with its coordinate `t` read at the vertex `1`, the order `0, 1` is positive
and the order `1, 0` is not: the frame of an ordering points from `s 0` to `s 1`. -/
theorem segment_isPositiveOrdering :
    (standard 1).IsPositiveOrderingOver (standardOrientation 1) segmentMap
        (id : Fin 2 → Fin 2) ∧
      ¬ (standard 1).IsPositiveOrderingOver (standardOrientation 1) segmentMap
        (![1, 0] : Fin 2 → Fin 2) := by
  rw [segmentMap_eq_toSimplex]
  exact ⟨isPositiveOrdering_id 1, not_isPositiveOrdering_swap⟩

/-- A point of the realisation of the simplex on one vertex is the vertex. -/
theorem eq_vertex (x : (simplexComplex 0).stdRealization) :
    x = ⟨_, mem_realization (stdSimplex.vertex 0)⟩ := by
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨s, _, hx, -⟩ := Set.mem_iUnion₂.1 x.2
  have h1 : (x : Fin 1 → ℝ) 0 = 1 := by simpa using hx.2
  fin_cases i
  simpa [stdSimplex.vertex] using h1

/-- The point `ℝ⁰` triangulated by one vertex. -/
noncomputable abbrev point : TriangulationB (EuclideanSpace ℝ (Fin 0)) where
  numVertices := 1
  faces := (simplexComplex 0).faces
  nonempty_of_mem _ hs := hs
  down_closed _ _ _ _ ht := ht
  singleton_mem v := Finset.singleton_nonempty v
  toHomeomorph :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨_, mem_realization (stdSimplex.vertex 0)⟩
      left_inv := fun x => (eq_vertex x).symm
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

/-- The vertex of the point is positive for the positive orientation. -/
theorem isPositiveOrdering_point :
    point.IsPositiveOrdering (standardOrientation 0) (id : Fin 1 → Fin 1) :=
  ⟨Function.injective_id, Finset.univ_nonempty.image _, Subtype.val,
    fun _ => Subsingleton.elim _ _, Manifold.Orientation.restrictOpens_preserves _ _⟩

/-- The vertex of the point is not positive for the negative orientation. -/
theorem not_isPositiveOrdering_point_neg :
    ¬ point.IsPositiveOrdering (-standardOrientation 0) (id : Fin 1 → Fin 1) := by
  rintro ⟨-, hs, F, -, hpres⟩
  obtain rfl : F = Subtype.val := funext fun t => Subsingleton.elim _ _
  let t : openSimplex 0 := ⟨0, fun i => i.elim0, by simp⟩
  exact (Manifold.Orientation.restrictOpens_preserves _ _ t).not_neg (hpres t)

/-- On the sphere the positive orderings of the radial triangulation are the orderings of the
facets with positive determinant. -/
theorem setOf_isPositiveOrdering_sphere (n : ℕ) :
    {s | (Manifold.sphereTriangulation n).IsPositiveOrdering (Manifold.sphereOrientation n) s} =
      Manifold.positiveFacets n :=
  Manifold.setOf_isPositiveOrdering_sphereTriangulation (Manifold.sphereOrientation n)
    (π := id) Function.injective_id (Φ := id) (fun _ _ => Iff.rfl) (Homeomorph.refl _)
    fun _ => rfl

/-- On the circle the order `1, 2` is positive. -/
theorem isPositiveOrdering_circle :
    (Manifold.sphereTriangulation 1).IsPositiveOrdering (Manifold.sphereOrientation 1)
      (![1, 2] : Fin 2 → Fin 3) :=
  (Set.ext_iff.1 (setOf_isPositiveOrdering_sphere 1) _).2 ⟨by decide, by decide +kernel⟩

/-- On the circle the order `2, 1` is not positive. -/
theorem not_isPositiveOrdering_circle :
    ¬ (Manifold.sphereTriangulation 1).IsPositiveOrdering (Manifold.sphereOrientation 1)
      (![2, 1] : Fin 2 → Fin 3) := fun h =>
  absurd ((Set.ext_iff.1 (setOf_isPositiveOrdering_sphere 1) _).1 h).2 (by decide +kernel)

/-- A repeated vertex on the circle gives no positive ordering. -/
theorem not_isPositiveOrdering_circle_const (x : Fin 3) :
    ¬ (Manifold.sphereTriangulation 1).IsPositiveOrdering (Manifold.sphereOrientation 1)
      (fun _ : Fin 2 => x) :=
  fun h => zero_ne_one (h.1 rfl : (0 : Fin 2) = 1)

/-- An ordering is not positive both for an orientation and for the opposite one. -/
theorem not_isPositiveOrdering_neg_of_isPositiveOrdering {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (T : TriangulationB M) {d : ℕ} (s : Fin (d + 1) → Fin T.numVertices)
    (h : T.IsPositiveOrdering o s) : ¬ T.IsPositiveOrdering (-o) s := by
  rintro ⟨-, hs', G, hG, hGp⟩
  obtain ⟨-, hs, F, hF, hFp⟩ := h
  obtain rfl : G = F := funext fun t => (hG t).trans (hF t).symm
  obtain ⟨t⟩ : Nonempty (openSimplex d) := by
    refine ⟨WithLp.toLp 2 fun _ => 1 / (d + 1 : ℝ), fun i => ?_, ?_⟩
    · show (0 : ℝ) < 1 / (d + 1)
      positivity
    · show ∑ _i : Fin d, (1 / (d + 1 : ℝ)) < 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
        div_lt_one (by positivity)]
      linarith
  exact (hFp t).not_neg (hGp t)

/-- On the sphere a permutation of a positive ordering is positive exactly when it is even. -/
theorem isPositiveOrdering_sphere_comp_perm {n : ℕ} {s : Fin (n + 1) → Fin (n + 2)}
    (h : (Manifold.sphereTriangulation n).IsPositiveOrdering (Manifold.sphereOrientation n) s)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (Manifold.sphereTriangulation n).IsPositiveOrdering (Manifold.sphereOrientation n) (s ∘ σ) ↔
      Equiv.Perm.sign σ = 1 := by
  obtain ⟨hs, hpos⟩ := (Set.ext_iff.1 (setOf_isPositiveOrdering_sphere n) s).1 h
  refine (Set.ext_iff.1 (setOf_isPositiveOrdering_sphere n) _).trans ?_
  have hd : Manifold.facetDet (s ∘ σ) = Equiv.Perm.sign σ * Manifold.facetDet s :=
    Matrix.det_permute' σ (Matrix.of fun i j : Fin (n + 1) =>
      if s j = 0 then (-1 : ℤ) else if s j = i.succ then 1 else 0)
  change Function.Injective (s ∘ σ) ∧ 0 < Manifold.facetDet (s ∘ σ) ↔ _
  rw [hd]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · simpa using And.intro (hs.comp σ.injective) hpos
  · simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, neg_pos]
    exact iff_of_false (fun h' => h'.2.not_gt hpos) (by decide)

/-- Two facets of the sphere with a common face orient it oppositely: when the first vertex of a
positive ordering is replaced by the vertex outside its facet, the ordering is not positive. -/
theorem not_isPositiveOrdering_sphere_neighbour {n : ℕ} {s : Fin (n + 1) → Fin (n + 2)}
    (h : (Manifold.sphereTriangulation n).IsPositiveOrdering (Manifold.sphereOrientation n) s)
    (a : Fin (n + 2)) (ha : ∀ i, s i ≠ a) :
    ¬ (Manifold.sphereTriangulation n).IsPositiveOrdering (Manifold.sphereOrientation n)
      (Function.update s 0 a) := by
  intro h'
  obtain ⟨hs, hpos⟩ := (Set.ext_iff.1 (setOf_isPositiveOrdering_sphere n) s).1 h
  obtain ⟨-, hpos'⟩ := (Set.ext_iff.1 (setOf_isPositiveOrdering_sphere n) _).1 h'
  set e := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have h1 : (0 : ℝ) < e.det (Manifold.simplexVertex n ∘ s) := by
    rw [Manifold.det_simplexVertex_comp]; exact_mod_cast hpos
  have h2 : (0 : ℝ) < e.det (Manifold.simplexVertex n ∘ Function.update s 0 a) := by
    rw [Manifold.det_simplexVertex_comp]; exact_mod_cast hpos'
  have hsum : Manifold.simplexVertex n a + ∑ i, Manifold.simplexVertex n (s i) = 0 := by
    classical
    have hu : insert a (Finset.univ.image s) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem (by simpa using ha), Finset.card_image_of_injective _ hs]
      simp
    have h0 : ∑ i, Manifold.simplexVertex n i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Manifold.simplexVertex, Fin.cons_zero, Fin.cons_succ]
      exact neg_add_cancel _
    rw [← hu, Finset.sum_insert (by simpa using ha), Finset.sum_image fun x _ y _ e => hs e] at h0
    exact h0
  have h3 : e.det (Manifold.simplexVertex n ∘ Function.update s 0 a) =
      -e.det (Manifold.simplexVertex n ∘ s) := by
    rw [Function.comp_update, eq_neg_of_add_eq_zero_left hsum, ← neg_one_smul ℝ (∑ i, _),
      AlternatingMap.map_update_smul, AlternatingMap.map_update_sum,
      Finset.sum_eq_single 0]
    · rw [neg_one_smul]
      exact congrArg (fun f => -e.det f)
        (Function.update_eq_self (0 : Fin (n + 1)) (Manifold.simplexVertex n ∘ s))
    · intro i _ hi
      exact AlternatingMap.map_eq_zero_of_eq e.det _ (i := 0) (j := i)
        (by simp [Function.update_of_ne hi]) (Ne.symm hi)
    · simp
  linarith

/-- The triangulated circle is compatible with its smooth structure in dimension `1`, and not in
dimension `0`, as an edge has two vertices. -/
theorem isSmoothlyOrientable_circle_iff (d : ℕ) :
    (Manifold.sphereTriangulation 1).IsSmoothlyOrientable (Manifold.sphereOrientation 1) id d ↔
      1 ≤ d := by
  constructor
  · intro h
    have h2 : ({0, 1} : Finset (Fin 3)).card ≤ d + 1 :=
      (h ({0, 1} : Finset (Fin 3)) ⟨by decide, by decide⟩).1
    have h3 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    omega
  · intro hd s hs
    have hs' : (s : Finset (Fin 3)).card < 3 :=
      (Finset.card_lt_card (Finset.ssubset_univ_iff.2 hs.2)).trans_eq (Finset.card_fin 3)
    refine ⟨by omega, fun hc => ?_⟩
    obtain rfl : d = 1 := by omega
    have key : ∀ s : Finset (Fin 3), s.card = 2 → ∃ v : Fin 2 → Fin 3,
        Finset.univ.image v = s ∧ v ∈ Manifold.positiveFacets 1 := by decide +kernel
    obtain ⟨v, hv, hp⟩ := key s hc
    exact ⟨v, hv, (Set.ext_iff.1 (setOf_isPositiveOrdering_sphere 1) v).2 hp⟩

/-- The two points of the sphere of dimension `0` have opposite signs, so one of them has no
positive ordering. -/
theorem not_isSmoothlyOrientable_sphere_zero :
    ¬ (Manifold.sphereTriangulation 0).IsSmoothlyOrientable (Manifold.sphereOrientation 0) id 0 := by
  intro h
  obtain ⟨v, hv, hp⟩ := (h ({0} : Finset (Fin 2)) ⟨by decide, by decide⟩).2 (by decide)
  have hv0 : v = (fun _ => 0 : Fin 1 → Fin 2) := funext fun i =>
    Finset.mem_singleton.1 (hv ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))
  have hpos := ((Set.ext_iff.1 (setOf_isPositiveOrdering_sphere 0) v).1 hp).2
  rw [hv0] at hpos
  exact absurd hpos (by decide +kernel)

end TriangulationB.PositiveOrderingSanity
