import Canon.Lemmas.Tangle.Higher.WallSlice

/-!
# Normal planes of slices

A plane `P` that does not contain the unit vector `u`, read as the normal plane of a tangle on
which the time along `u` has no critical point, gives the normal plane of the slice at a level of
that time, a plane of the hyperplane orthogonal to `u`: this is `slideProj P u 0`.  When the time
is shrunk by a factor `c` the normal plane moves to `slideProj P u (shrinkTime ‖u - P u‖² c)`, so
straightening moves it along the slide to the normal plane of the product with the slice.

## Main definitions

* `TangleGeneral.Slices.RegularPlane d u`: the planes that do not contain `u`.
* `TangleGeneral.Slices.slidePlane`: the slides of such planes, continuous in plane and time.
* `TangleGeneral.Slices.includePlane ι`, `TangleGeneral.Slices.levelPlane`: planes of a hyperplane
  as planes of the space, and the normal plane of the slice in the hyperplane.
* `TangleGeneral.Slices.straightTrack`: the plane of a tangle shrunk by each factor.
* `TangleGeneral.Slices.shrinkTime`: the time of the slide at a factor of shrinking.

## Main results

* `TangleGeneral.Slices.slidePlane_apply_eq_zero_iff`: the tangents of the shrunk tangle.
* `TangleGeneral.Slices.orthogonal_levelPlane`: the tangents of the slice.
* `TangleGeneral.Slices.levelPlane_includePlane`: planes of the hyperplane are their own levels.
-/

open Module ContinuousLinearMap HigherTangle

noncomputable section

namespace TangleGeneral.Slices

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {d : ℕ}

/-- The planes that do not contain a vector: the normal planes at regular points of the time
along it. -/
abbrev RegularPlane (d : ℕ) (u : E) : Type _ := {P : RealGrassmannian d E // P.1 u ≠ u}

/-- The slide of a plane that does not contain `u`, at a time: at time one it is the plane, at
time zero it is orthogonal to `u`. -/
def slidePlane (u : E) : C(RegularPlane d u × ℝ, RealGrassmannian d E) where
  toFun p := ⟨slideProj p.1.1.1 u p.2, isStarProjection_slideProj p.1.1.2.1 p.1.2 p.2,
    (finrank_range_slideProj p.1.1.2.1 p.1.2 p.2).trans p.1.1.2.2⟩
  continuous_toFun :=
    (continuous_slideProj
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
      (fun p => p.1.1.2.1) (fun p => p.1.2) continuous_snd).subtype_mk _

/-- At time one the slide is the plane. -/
@[simp]
theorem slidePlane_one (u : E) (P : RegularPlane d u) : slidePlane u (P, 1) = P.1 :=
  Subtype.ext (slideProj_one _ _)

/-- The vectors killed by a slide. -/
theorem slideProj_apply_eq_zero_iff {P : E →L[ℝ] E} (hP : IsStarProjection P) {u : E}
    (hu : P u ≠ u) (t : ℝ) (x : E) :
    slideProj P u t x = 0 ↔
      P x = ((‖u - P u‖ ^ 2)⁻¹ * inner ℝ (u - P u) x * (1 - t)) • P u := by
  have hv : ‖u - P u‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 fun hv => hu (sub_eq_zero.1 hv).symm)
  have hw : ‖u - t • P u‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_smul_apply_ne_zero hP hu t))
  set c := (‖u - P u‖ ^ 2)⁻¹ * inner ℝ (u - P u) x with hc
  set e := (‖u - t • P u‖ ^ 2)⁻¹ * inner ℝ (u - t • P u) x with he
  have hval : slideProj P u t x = P x + c • (u - P u) - e • (u - t • P u) := by
    simp [slideProj, spanProj_apply, smul_smul, hc, he]
  have hsum : u - t • P u = (u - P u) + (1 - t) • P u := by
    rw [sub_smul, one_smul]; abel
  have hpv : P (u - P u) = 0 := starProjection_apply_sub hP u
  have hpw : P (u - t • P u) = (1 - t) • P u := by
    rw [map_sub, map_smul, starProjection_apply_apply hP, sub_smul, one_smul]
  constructor
  · intro h
    rw [hval] at h
    have h1 : P x = (e * (1 - t)) • P u := by
      have := congrArg P h
      rw [map_sub, map_add, map_smul, map_smul, hpv, hpw, starProjection_apply_apply hP,
        smul_zero, add_zero, map_zero, smul_smul, sub_eq_zero] at this
      exact this
    have h2 : (c - e) • (u - P u) = 0 := by
      rw [h1, hsum, smul_add, smul_smul] at h
      rw [sub_smul, ← h]
      abel
    have h3 : c = e := by
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact sub_eq_zero.1 h3
      · exact absurd (sub_eq_zero.1 h3).symm hu
    rw [h1, h3]
  · intro h
    have h1 : inner ℝ (P u) x = c * (1 - t) * ‖P u‖ ^ 2 := by
      rw [← starProjection_apply_apply hP u, starProjection_inner_left hP, h, inner_smul_right,
        real_inner_self_eq_norm_sq, starProjection_apply_apply hP]
    have h2 : inner ℝ (u - P u) x = c * ‖u - P u‖ ^ 2 := by
      rw [hc, mul_comm, ← mul_assoc, mul_inv_cancel₀ hv, one_mul]
    have h3 : inner ℝ (u - t • P u) x = c * ‖u - t • P u‖ ^ 2 := by
      have h4 : inner ℝ (u - P u) ((1 - t) • P u) = 0 := by
        rw [inner_smul_right, inner_sub_apply_apply hP, mul_zero]
      rw [hsum, inner_add_left, inner_smul_left, h1, h2, RCLike.conj_to_real, norm_add_sq_real,
        h4, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have h5 : e = c := by
      rw [he, h3, mul_comm, mul_assoc, mul_inv_cancel₀ hw, mul_one]
    rw [hval, h, h5, hsum, smul_add, smul_smul]
    abel

/-- The time of the slide at which a tangle shrunk by the factor `c` along `u` has its normal
plane, when the squared length of the tangential part of `u` is `a`. -/
def shrinkTime (a c : ℝ) : ℝ := c / (a + c * (1 - a))

/-- The factor zero gives the time zero. -/
@[simp]
theorem shrinkTime_zero (a : ℝ) : shrinkTime a 0 = 0 := zero_div _

/-- The factor one gives the time one. -/
@[simp]
theorem shrinkTime_one (a : ℝ) : shrinkTime a 1 = 1 := by simp [shrinkTime]

/-- The denominator of the time is positive for factors in the unit interval. -/
theorem shrinkTime_den_pos {a c : ℝ} (ha : 0 < a) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    0 < a + c * (1 - a) := by
  rcases eq_or_lt_of_le hc.1 with h | h
  · simp [← h, ha]
  · nlinarith [mul_nonneg ha.le (sub_nonneg.2 hc.2)]

/-- The squared length of the tangential part of `u` is positive at a plane that does not contain
it. -/
theorem normSq_sub_pos {u : E} (P : RegularPlane d u) : 0 < ‖u - P.1.1 u‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.2 fun h => P.2 (sub_eq_zero.1 h).symm)

/-- **The tangents of a shrunk tangle.** At the time of a factor `c` the slide kills exactly the
vectors that the shrinking by `c` along the unit vector `u` sends to vectors killed by the
plane. -/
theorem slidePlane_apply_eq_zero_iff {u : E} (hn : ‖u‖ = 1) (P : RegularPlane d u) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (x : E) :
    (slidePlane u (P, shrinkTime (‖u - P.1.1 u‖ ^ 2) c)).1 x = 0 ↔
      P.1.1 (x - ((1 - c) * inner ℝ u x) • u) = 0 := by
  obtain ⟨P, hu⟩ := P
  have ha := normSq_sub_pos (⟨P, hu⟩ : RegularPlane d u)
  have hden := shrinkTime_den_pos ha hc
  set a := ‖u - P.1 u‖ ^ 2 with hadef
  have hPu : inner ℝ u (P.1 u) = 1 - a := by
    have h := inner_sub_apply_sub_smul P.2.1 u 0
    rw [zero_smul, sub_zero, inner_sub_left, real_inner_self_eq_norm_sq, hn, ← hadef,
      real_inner_comm] at h
    linarith
  have hinner : ∀ r : ℝ, P.1 x = r • P.1 u →
      inner ℝ (u - P.1 u) x = inner ℝ u x - r * (1 - a) := fun r hr => by
    rw [inner_sub_left, starProjection_inner_left P.2.1, hr, inner_smul_right, hPu]
  have ht : 1 - shrinkTime a c = a * (1 - c) / (a + c * (1 - a)) := by
    rw [shrinkTime, eq_div_iff hden.ne', sub_mul, div_mul_cancel₀ _ hden.ne']
    ring
  change slideProj P.1 u (shrinkTime a c) x = 0 ↔ _
  rw [slideProj_apply_eq_zero_iff P.2.1 hu, map_sub, map_smul, sub_eq_zero, ← hadef, ht]
  constructor
  · intro h
    rw [h]
    have h2 := hinner _ h
    congr 1
    field_simp [ha.ne', hden.ne'] at h2 ⊢
    linear_combination (1 - c) * h2
  · intro h
    rw [h]
    have h2 := hinner _ h
    congr 1
    rw [h2]
    field_simp [ha.ne', hden.ne']
    ring

/-- A plane orthogonal to `u` is regular for it. -/
theorem apply_ne_self_of_apply_eq_zero {u : E} (hn : ‖u‖ = 1) {P : RealGrassmannian d E}
    (h : P.1 u = 0) : P.1 u ≠ u := fun h1 => by
  rw [← h1, h, norm_zero] at hn
  exact zero_ne_one hn

/-- Slides of planes orthogonal to `u` are constant. -/
theorem slidePlane_of_apply_eq_zero {u : E} (P : RegularPlane d u) (h : P.1.1 u = 0) (t : ℝ) :
    slidePlane u (P, t) = P.1 :=
  Subtype.ext (by change slideProj P.1.1 u t = P.1.1; simp [slideProj, h])

/-- The track of straightening: the plane of the tangle shrunk by each factor. -/
def straightTrack (u : E) : C(RegularPlane d u × unitInterval, RealGrassmannian d E) where
  toFun p := slidePlane u (p.1, shrinkTime (‖u - p.1.1.1 u‖ ^ 2) p.2)
  continuous_toFun := by
    have h1 : Continuous fun p : RegularPlane d u × unitInterval ↦ ‖u - p.1.1.1 u‖ ^ 2 :=
      ((continuous_const.sub (((continuous_subtype_val.comp continuous_subtype_val).comp
        continuous_fst).clm_apply continuous_const)).norm.pow 2)
    have h2 : Continuous fun p : RegularPlane d u × unitInterval ↦ (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact (slidePlane u).continuous.comp (continuous_fst.prodMk
      (h2.div (h1.add (h2.mul (continuous_const.sub h1))) fun p ↦
        (shrinkTime_den_pos (normSq_sub_pos p.1) p.2.2).ne'))

/-- The track ends at the plane. -/
@[simp]
theorem straightTrack_one (u : E) (P : RegularPlane d u) : straightTrack u (P, 1) = P.1 := by
  change slidePlane u (P, shrinkTime _ ((1 : unitInterval) : ℝ)) = P.1
  rw [Set.Icc.coe_one, shrinkTime_one, slidePlane_one]

/-- The track starts at the straightened plane. -/
theorem straightTrack_zero (u : E) (P : RegularPlane d u) :
    straightTrack u (P, 0) = slidePlane u (P, 0) := by
  change slidePlane u (P, shrinkTime _ ((0 : unitInterval) : ℝ)) = slidePlane u (P, 0)
  rw [Set.Icc.coe_zero, shrinkTime_zero]

section Include

variable (ι : F →ₗᵢ[ℝ] E)

/-- An isometry after its adjoint projects onto its range. -/
theorem apply_adjoint_of_mem {x : E} (hx : x ∈ Set.range ι) :
    ι (adjoint ι.toContinuousLinearMap x) = x := by
  obtain ⟨y, rfl⟩ := hx
  rw [StarProjection.adjoint_linearIsometry_apply]

/-- Planes of a subspace, as planes of the space. -/
def includePlane : C(RealGrassmannian d F, RealGrassmannian d E) where
  toFun P := ⟨ι.toContinuousLinearMap ∘L P.1 ∘L adjoint ι.toContinuousLinearMap,
    StarProjection.isStarProjection_map ι P.2.1,
    (StarProjection.finrank_range_map ι P.1).trans P.2.2⟩
  continuous_toFun := ((StarProjection.continuous_map ι).comp continuous_subtype_val).subtype_mk _

/-- The values of an included plane. -/
theorem includePlane_apply (P : RealGrassmannian d F) (x : E) :
    (includePlane ι P).1 x = ι (P.1 (adjoint ι.toContinuousLinearMap x)) :=
  rfl

variable {ι} {u : E} (hι : Set.range ι = {x | inner ℝ u x = 0})
include hι

/-- The adjoint of the hyperplane kills its normal vector. -/
theorem adjoint_normal : adjoint ι.toContinuousLinearMap u = 0 :=
  ext_inner_right ℝ fun z => by
    rw [adjoint_inner_left, inner_zero_left]
    exact (Set.ext_iff.1 hι (ι z)).1 ⟨z, rfl⟩

/-- Included planes are orthogonal to the normal vector. -/
theorem includePlane_apply_normal (P : RealGrassmannian d F) : (includePlane ι P).1 u = 0 := by
  rw [includePlane_apply, adjoint_normal hι, map_zero, map_zero]

omit [FiniteDimensional ℝ F] in
/-- The values of a slide at time zero lie in the hyperplane. -/
theorem slidePlane_zero_mem (P : RegularPlane d u) (hn : ‖u‖ = 1) (x : E) :
    (slidePlane u (P, 0)).1 x ∈ Set.range ι := by
  rw [hι]
  change inner ℝ u ((slidePlane u (P, 0)).1 x) = 0
  rw [← starProjection_inner_left (slidePlane u (P, 0)).2.1]
  have h : (slidePlane u (P, 0)).1 u = 0 := by
    have := (slidePlane_apply_eq_zero_iff hn P ⟨le_rfl, zero_le_one⟩ u).2 (by simp [hn])
    rwa [shrinkTime_zero] at this
  rw [h, inner_zero_left]

variable (hn : ‖u‖ = 1)
include hn

/-- The operator of the normal plane of a slice. -/
theorem isStarProjection_level (P : RegularPlane d u) :
    IsStarProjection (adjoint ι.toContinuousLinearMap ∘L (slidePlane u (P, 0)).1 ∘L
      ι.toContinuousLinearMap) := by
  have hQ := (slidePlane u (P, 0)).2.1
  refine ⟨?_, isSelfAdjoint_iff_isSymmetric.2 fun x y => ?_⟩
  · ext x
    change adjoint ι.toContinuousLinearMap ((slidePlane u (P, 0)).1
      (ι (adjoint ι.toContinuousLinearMap ((slidePlane u (P, 0)).1 (ι x))))) =
        adjoint ι.toContinuousLinearMap ((slidePlane u (P, 0)).1 (ι x))
    rw [apply_adjoint_of_mem ι (slidePlane_zero_mem hι P hn _), starProjection_apply_apply hQ]
  · simp only [coe_coe, comp_apply]
    rw [adjoint_inner_left, adjoint_inner_right]
    exact starProjection_inner_left hQ _ _

/-- The normal plane of a slice has the dimension of the plane. -/
theorem finrank_range_level (P : RegularPlane d u) :
    finrank ℝ (adjoint ι.toContinuousLinearMap ∘L (slidePlane u (P, 0)).1 ∘L
      ι.toContinuousLinearMap).range = d := by
  have h : (slidePlane u (P, 0)).toSubmodule = ((adjoint ι.toContinuousLinearMap ∘L
      (slidePlane u (P, 0)).1 ∘L ι.toContinuousLinearMap).range).map ι.toLinearMap := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := slidePlane_zero_mem hι P hn y
      refine ⟨adjoint ι.toContinuousLinearMap ((slidePlane u (P, 0)).1 y), ⟨z, ?_⟩,
        apply_adjoint_of_mem ι ⟨z, hz⟩⟩
      change adjoint ι.toContinuousLinearMap ((slidePlane u (P, 0)).1 (ι z)) = _
      rw [hz]
      exact congrArg _ (starProjection_apply_apply (slidePlane u (P, 0)).2.1 y)
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨ι y, (apply_adjoint_of_mem ι (slidePlane_zero_mem hι P hn _)).symm⟩
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ ι.injective _), ← h]
  exact (slidePlane u (P, 0)).2.2

/-- The normal plane of the slice: the slide at time zero, as a plane of the hyperplane. -/
def levelPlane : C(RegularPlane d u, RealGrassmannian d F) where
  toFun P := ⟨adjoint ι.toContinuousLinearMap ∘L (slidePlane u (P, 0)).1 ∘L
    ι.toContinuousLinearMap, isStarProjection_level hι hn P, finrank_range_level hι hn P⟩
  continuous_toFun :=
    (continuous_const.clm_comp
      ((continuous_subtype_val.comp ((slidePlane u).continuous.comp
        (continuous_id.prodMk continuous_const))).clm_comp continuous_const)).subtype_mk _

/-- The included plane of a slice is the slide at time zero. -/
theorem includePlane_levelPlane (P : RegularPlane d u) :
    includePlane ι (levelPlane hι hn P) = slidePlane u (P, 0) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  have hQ := (slidePlane u (P, 0)).2.1
  change ι (adjoint ι.toContinuousLinearMap ((slidePlane u (P, 0)).1
    (ι (adjoint ι.toContinuousLinearMap x)))) = _
  rw [apply_adjoint_of_mem ι (slidePlane_zero_mem hι P hn _)]
  refine ext_inner_right ℝ fun y => ?_
  rw [starProjection_inner_left hQ, starProjection_inner_left hQ]
  obtain ⟨z, hz⟩ := slidePlane_zero_mem hι P hn y
  rw [← hz, ι.inner_map_map, adjoint_inner_left]
  rfl

/-- **The tangents of the slice** are the vectors of the hyperplane tangent to the tangle. -/
theorem orthogonal_levelPlane (P : RegularPlane d u) :
    (levelPlane hι hn P).toSubmoduleᗮ = P.1.toSubmoduleᗮ.comap ι.toLinearMap := by
  ext y
  rw [Submodule.mem_comap]
  change y ∈ (levelPlane hι hn P).1.rangeᗮ ↔ ι y ∈ P.1.1.rangeᗮ
  rw [mem_orthogonal_range_iff (levelPlane hι hn P).2.1, mem_orthogonal_range_iff P.1.2.1]
  have hy : inner ℝ u (ι y) = 0 := (Set.ext_iff.1 hι (ι y)).1 ⟨y, rfl⟩
  have h0 := slidePlane_apply_eq_zero_iff hn P ⟨le_rfl, zero_le_one⟩ (ι y)
  rw [shrinkTime_zero, hy, mul_zero, zero_smul, sub_zero] at h0
  rw [← h0]
  have h1 := congrArg (fun Q : RealGrassmannian d E => Q.1 (ι y))
    (includePlane_levelPlane hι hn P)
  simp only [includePlane_apply, StarProjection.adjoint_linearIsometry_apply] at h1
  rw [← h1, map_eq_zero_iff ι ι.injective]

/-- A plane of the hyperplane is the plane of its own slice. -/
theorem levelPlane_includePlane (P : RealGrassmannian d F) :
    levelPlane hι hn ⟨includePlane ι P,
      apply_ne_self_of_apply_eq_zero hn (includePlane_apply_normal hι P)⟩ = P := by
  refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  change adjoint ι.toContinuousLinearMap ((slidePlane u (_, 0)).1 (ι x)) = _
  rw [slidePlane_of_apply_eq_zero _ (includePlane_apply_normal hι P), includePlane_apply,
    StarProjection.adjoint_linearIsometry_apply, StarProjection.adjoint_linearIsometry_apply]

end Include

end TangleGeneral.Slices
