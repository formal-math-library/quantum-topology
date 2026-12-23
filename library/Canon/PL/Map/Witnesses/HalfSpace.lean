import Canon.PL.Map
import Canon.PL.Groupoid.Witnesses.NotPL
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Piecewise-linear maps into the closed half-space: examples

Support for the tests of `PL.IsPLMap`, in the model space `EuclideanHalfSpace 3` charted by the
identity.

* General facts: piecewise linearity can be checked in one chart around each point
  (`PL.isPLMap_of_exists_chart`); in the model space it is continuity together with local affine
  selection (`PL.isPLMap_model_iff`); precomposition with affine maps preserves it.
* `PL.pyramid`: the pyramid over the square `[-1, 1]²`, a properly embedded piecewise-linear
  disc in the half-space, which is not affine.
* `PL.cubeSphere`: the boundary of the cube `[-1, 1]³` translated into the open half-space, a
  piecewise-linear embedded two-sphere.
* `PL.parabolaMap`: the parabolic trough `(x, y) ↦ (x², x, y)` is not piecewise linear.
* `PL.stepMap`: a torn square is a local affine selection but not continuous, hence not
  piecewise linear.
-/

namespace PL

open Set Filter Topology
open scoped Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {I : ModelWithCorners ℝ E H}

/-- A piecewise-linear map is continuous. -/
theorem continuous_of_isPLMap [HasGroupoid M (plGroupoid I)] {P : Set V} {g : P → M}
    (hg : IsPLMap I g) : Continuous g :=
  hg.1

/-- Independence of the chart: on a piecewise-linear manifold, a continuous map that near every
point is an affine selection in SOME chart of the maximal piecewise-linear atlas is piecewise
linear, that is, it is an affine selection in EVERY such chart. -/
theorem isPLMap_of_exists_chart [HasGroupoid M (plGroupoid I)] {P : Set V} {g : P → M}
    (hg : Continuous g)
    (h : ∀ p : P, ∃ e ∈ (plGroupoid I).maximalAtlas M, g p ∈ e.source ∧
      IsAffineSelectionAt (Subtype.val : P → V) (fun q => I (e (g q))) p) :
    IsPLMap I g := by
  refine ⟨hg, fun e' he' p hp' => ?_⟩
  obtain ⟨e, he, hp, hsel⟩ := h p
  have hmem : e.symm ≫ₕ e' ∈ plGroupoid I :=
    (plGroupoid I).compatible_of_mem_maximalAtlas he he'
  have hsrc : e (g p) ∈ (e.symm ≫ₕ e').source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨e.map_source hp, ?_⟩
    rw [mem_preimage, e.left_inv hp]
    exact hp'
  have h1 := (hmem.1 _ hsrc).comp (f' := fun q => e (g q)) hsel
    ((e.continuousAt hp).comp hg.continuousAt)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt (e.open_source.mem_nhds hp)] with q hq
  simp [e.left_inv hq]

/-- In the model space itself, charted by the identity, a map is piecewise linear exactly when it
is continuous and near every point a selection among finitely many affine maps, read in the
coordinates of the model with corners. -/
theorem isPLMap_model_iff {P : Set V} {g : P → H} :
    IsPLMap I g ↔ Continuous g ∧
      ∀ p : P, IsAffineSelectionAt (Subtype.val : P → V) (fun q => I (g q)) p := by
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun p => h _ (plGroupoid I).id_mem_maximalAtlas p (mem_univ _)⟩
  · rintro ⟨hc, h⟩
    exact isPLMap_of_exists_chart hc fun p =>
      ⟨_, (plGroupoid I).id_mem_maximalAtlas, mem_univ _, h p⟩

/-- Precomposition with an affine map of the ambient vector spaces preserves piecewise
linearity. -/
theorem isPLMap_comp_affine [HasGroupoid M (plGroupoid I)] {V' : Type*} [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {P : Set V} {P' : Set V'} {g : P → M} (hg : IsPLMap I g) (a : V' →ᵃ[ℝ] V)
    (ha : Continuous a) (hmaps : MapsTo a P' P) : IsPLMap I (g ∘ hmaps.restrict a P' P) := by
  have hac : Continuous (hmaps.restrict a P' P) := (ha.comp continuous_subtype_val).subtype_mk _
  refine ⟨hg.1.comp hac, fun e he p hp => ?_⟩
  have h1 := hg.2 e he (hmaps.restrict a P' P p) hp
  have h2 : IsAffineSelectionAt (Subtype.val : P' → V')
      ((Subtype.val : P → V) ∘ hmaps.restrict a P' P) p :=
    isAffineSelectionAt_of_eventually_eq_affine a (Eventually.of_forall fun q => rfl)
  exact h1.comp h2 hac.continuousAt

end General


section Coordinates

/-- The point `(a, b, c)` of Euclidean three-space. -/
noncomputable def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]

/-- The first coordinate of the point `(a, b, c)` is `a`. -/
theorem vec3_zero (a b c : ℝ) : vec3 a b c 0 = a := rfl

/-- The second coordinate of the point `(a, b, c)` is `b`. -/
theorem vec3_one (a b c : ℝ) : vec3 a b c 1 = b := rfl

/-- The third coordinate of the point `(a, b, c)` is `c`. -/
theorem vec3_two (a b c : ℝ) : vec3 a b c 2 = c := rfl

/-- Two points `(a, b, c)` and `(a', b', c')` that are equal have the same coordinates. -/
theorem vec3_injective {a b c a' b' c' : ℝ} (h : vec3 a b c = vec3 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' :=
  ⟨by simpa [vec3_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h,
    by simpa [vec3_one] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h,
    by simpa [vec3_two] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h⟩

/-- The point `(a x, b x, c x)` depends continuously on `x` when its three coordinates do. -/
theorem continuous_vec3 {X : Type*} [TopologicalSpace X] {a b c : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun x => vec3 (a x) (b x) (c x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- The affine map into Euclidean three-space with given affine coordinate functions. -/
noncomputable def affine3 {V : Type*} [AddCommGroup V] [Module ℝ V] (a b c : V →ᵃ[ℝ] ℝ) :
    V →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toAffineEquiv.toAffineMap.comp
    (AffineMap.pi ![a, b, c])

/-- The value of `affine3 a b c` at `v` is the point `(a v, b v, c v)`. -/
theorem affine3_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (a b c : V →ᵃ[ℝ] ℝ) (v : V) :
    affine3 a b c v = vec3 (a v) (b v) (c v) := by
  ext i
  fin_cases i <;> rfl

/-- The `i`-th coordinate as an affine function on `Fin n → ℝ`. -/
noncomputable def coordAffine {n : ℕ} (i : Fin n) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).toAffineMap

/-- The value of `coordAffine i` at `q` is the coordinate `q i`. -/
theorem coordAffine_apply {n : ℕ} (i : Fin n) (q : Fin n → ℝ) : coordAffine i q = q i := rfl

/-- A point of the closed half-space of dimension three is a boundary point exactly when its
first coordinate vanishes. -/
theorem mem_boundary_halfSpace_iff (x : EuclideanHalfSpace 3) :
    x ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ↔ x.1 0 = 0 := by
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq]
  have h1 : extChartAt (𝓡∂ 3) x x = x.1 := by
    rw [extChartAt, chartAt_self_eq]
    rfl
  rw [h1]
  exact eq_comm

/-- The frontier of the cube `[-1, 1]^n`: the points of the cube with a coordinate of absolute
value one. -/
theorem mem_frontier_cube_iff {n : ℕ} {q : Fin n → ℝ} :
    q ∈ frontier (Icc (-1 : Fin n → ℝ) 1) ↔ q ∈ Icc (-1 : Fin n → ℝ) 1 ∧ ∃ i, |q i| = 1 := by
  rw [frontier, isClosed_Icc.closure_eq, ← pi_univ_Icc, interior_pi_set finite_univ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra hne
    push Not at hne
    refine h2 fun i _ => ?_
    have h3 := h1 i (mem_univ i)
    simp only [Pi.neg_apply, Pi.one_apply, mem_Icc] at h3
    change q i ∈ interior (Icc ((-1 : Fin n → ℝ) i) ((1 : Fin n → ℝ) i))
    rw [interior_Icc]
    simp only [Pi.neg_apply, Pi.one_apply, mem_Ioo]
    have h4 := hne i
    constructor
    · refine lt_of_le_of_ne h3.1 fun h5 => h4 ?_
      rw [← h5, abs_neg, abs_one]
    · refine lt_of_le_of_ne h3.2 fun h5 => h4 ?_
      rw [h5, abs_one]
  · rintro ⟨h1, i, hi⟩
    refine ⟨h1, fun h2 => ?_⟩
    have h3 : q i ∈ interior (Icc ((-1 : Fin n → ℝ) i) ((1 : Fin n → ℝ) i)) := h2 i (mem_univ i)
    rw [interior_Icc] at h3
    simp only [Pi.neg_apply, Pi.one_apply, mem_Ioo] at h3
    have : |q i| < 1 := abs_lt.mpr h3
    linarith

end Coordinates


section Examples

/-- The coordinates of a point of the cube `[-1, 1]^n` have absolute value at most `1`. -/
theorem abs_le_one_of_mem_cube {n : ℕ} {q : Fin n → ℝ} (hq : q ∈ Icc (-1 : Fin n → ℝ) 1)
    (i : Fin n) : |q i| ≤ 1 :=
  abs_le.mpr ⟨hq.1 i, hq.2 i⟩

/-- The height `1 - max |x| |y|` of the pyramid over a point `(x, y)` of the square is not
negative. -/
theorem pyramid_nonneg (q : Icc (-1 : Fin 2 → ℝ) 1) :
    0 ≤ vec3 (1 - max |q.1 0| |q.1 1|) (q.1 0) (q.1 1) 0 := by
  rw [vec3_zero]
  exact sub_nonneg.mpr (max_le (abs_le_one_of_mem_cube q.2 0) (abs_le_one_of_mem_cube q.2 1))

/-- A coordinate is a continuous function on a subset of `Fin n → ℝ`. -/
theorem continuous_coord_subtype {n : ℕ} {P : Set (Fin n → ℝ)} (i : Fin n) :
    Continuous fun q : P => q.1 i :=
  (continuous_apply i).comp continuous_subtype_val

/-- The pyramid over the square: the point `(x, y)` of the square `[-1, 1]²` goes to the point
`(1 - max |x| |y|, x, y)` of the closed half-space `x₀ ≥ 0`.  Its base circle, the frontier of the
square, lies in the boundary plane and the rest of it in the open half-space. -/
noncomputable def pyramid : C(Icc (-1 : Fin 2 → ℝ) 1, EuclideanHalfSpace 3) where
  toFun q := ⟨vec3 (1 - max |q.1 0| |q.1 1|) (q.1 0) (q.1 1), pyramid_nonneg q⟩
  continuous_toFun :=
    (continuous_vec3
      (continuous_const.sub ((continuous_coord_subtype 0).abs.max (continuous_coord_subtype 1).abs))
      (continuous_coord_subtype 0) (continuous_coord_subtype 1)).subtype_mk pyramid_nonneg

/-- The pyramid sends the point `(x, y)` of the square to `(1 - max |x| |y|, x, y)`. -/
theorem pyramid_val (q : Icc (-1 : Fin 2 → ℝ) 1) :
    (pyramid q).1 = vec3 (1 - max |q.1 0| |q.1 1|) (q.1 0) (q.1 1) := rfl

/-- One of the four affine maps of the plane whose graphs are the faces of the pyramid:
`(x, y) ↦ (1 - s * (x or y), x, y)`. -/
noncomputable def pyramidFace (s : ℝ) (i : Fin 2) : (Fin 2 → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  affine3 (AffineMap.const ℝ (Fin 2 → ℝ) 1 - s • coordAffine i) (coordAffine 0) (coordAffine 1)

/-- The value of `pyramidFace s i` at `q` is the point `(1 - s * q i, q 0, q 1)`. -/
theorem pyramidFace_apply (s : ℝ) (i : Fin 2) (q : Fin 2 → ℝ) :
    pyramidFace s i q = vec3 (1 - s * q i) (q 0) (q 1) := by
  rw [pyramidFace, affine3_apply]
  rfl

/-- Over every point of the square the pyramid agrees with one of its four affine faces. -/
theorem pyramid_selection (q : Icc (-1 : Fin 2 → ℝ) 1) :
    ∃ s : ℝ, ∃ i : Fin 2, (s = 1 ∨ s = -1) ∧
      vec3 (1 - max |q.1 0| |q.1 1|) (q.1 0) (q.1 1) = pyramidFace s i q.1 := by
  rcases max_choice |q.1 0| |q.1 1| with hm | hm <;> rw [hm]
  · rcases abs_choice (q.1 0) with ha | ha <;> rw [ha]
    · exact ⟨1, 0, Or.inl rfl, by rw [pyramidFace_apply, one_mul]⟩
    · exact ⟨-1, 0, Or.inr rfl, by rw [pyramidFace_apply, neg_one_mul]⟩
  · rcases abs_choice (q.1 1) with ha | ha <;> rw [ha]
    · exact ⟨1, 1, Or.inl rfl, by rw [pyramidFace_apply, one_mul]⟩
    · exact ⟨-1, 1, Or.inr rfl, by rw [pyramidFace_apply, neg_one_mul]⟩

/-- The pyramid is a piecewise-linear map of the square into the closed half-space. -/
theorem isPLMap_pyramid : IsPLMap (𝓡∂ 3) pyramid := by
  classical
  refine isPLMap_model_iff.mpr ⟨pyramid.continuous, fun p => ?_⟩
  refine ⟨univ, univ_mem, Finset.image (fun si : ℝ × Fin 2 => pyramidFace si.1 si.2)
    (({1, -1} : Finset ℝ) ×ˢ Finset.univ), fun q _ => ?_⟩
  obtain ⟨s, i, hs, h⟩ := pyramid_selection q
  refine ⟨pyramidFace s i, Finset.mem_image.mpr ⟨(s, i), ?_, rfl⟩, h⟩
  rw [Finset.mem_product]
  exact ⟨by simpa using hs, Finset.mem_univ i⟩

/-- The pyramid is injective. -/
theorem injective_pyramid : Function.Injective pyramid := by
  intro q q' h
  have h1 := congrArg Subtype.val h
  rw [pyramid_val, pyramid_val] at h1
  obtain ⟨-, h2, h3⟩ := vec3_injective h1
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact h2
  · exact h3

/-- The pyramid meets the boundary plane exactly along the image of the frontier of the square:
it is a properly embedded disc. -/
theorem pyramid_mem_boundary_iff (q : Icc (-1 : Fin 2 → ℝ) 1) :
    pyramid q ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ↔
      (q : Fin 2 → ℝ) ∈ frontier (Icc (-1 : Fin 2 → ℝ) 1) := by
  rw [mem_boundary_halfSpace_iff, pyramid_val, vec3_zero, mem_frontier_cube_iff]
  have h0 := abs_le_one_of_mem_cube q.2 0
  have h1 := abs_le_one_of_mem_cube q.2 1
  constructor
  · intro h
    refine ⟨q.2, ?_⟩
    have hm : max |q.1 0| |q.1 1| = 1 := by linarith
    rcases max_choice |q.1 0| |q.1 1| with h2 | h2
    · exact ⟨0, by rw [← h2, hm]⟩
    · exact ⟨1, by rw [← h2, hm]⟩
  · rintro ⟨-, i, hi⟩
    have hm : max |q.1 0| |q.1 1| = 1 := by
      apply le_antisymm (max_le h0 h1)
      fin_cases i
      · exact hi ▸ le_max_left _ _
      · exact hi ▸ le_max_right _ _
    rw [hm, sub_self]

/-- The pyramid is not the restriction of an affine map: it has an apex. -/
theorem pyramid_not_affine :
    ¬ ∃ a : (Fin 2 → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ q : Icc (-1 : Fin 2 → ℝ) 1, (pyramid q).1 = a q.1 := by
  rintro ⟨a, ha⟩
  have hmem : ∀ t : ℝ, |t| ≤ 1 → (![t, 0] : Fin 2 → ℝ) ∈ Icc (-1 : Fin 2 → ℝ) 1 := by
    intro t ht
    rw [abs_le] at ht
    constructor <;> intro i <;> fin_cases i <;> simp [ht.1, ht.2]
  have e1 := ha ⟨![-1, 0], hmem (-1) (by simp)⟩
  have e2 := ha ⟨![0, 0], hmem 0 (by simp)⟩
  have e3 := ha ⟨![1, 0], hmem 1 (by simp)⟩
  have hmid : (![0, 0] : Fin 2 → ℝ) = AffineMap.lineMap ![-1, 0] ![1, 0] (1 / 2 : ℝ) := by
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply]
      norm_num
    · simp [AffineMap.lineMap_apply]
  have h4 := a.apply_lineMap (![-1, 0] : Fin 2 → ℝ) ![1, 0] (1 / 2 : ℝ)
  rw [← hmid, ← e1, ← e2, ← e3, pyramid_val, pyramid_val, pyramid_val] at h4
  have h5 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h4
  simp [AffineMap.lineMap_apply, vec3_zero] at h5

end Examples

section Sphere

/-- The first coordinate `x + 2` of the translate of a point `(x, y, z)` of the boundary of the cube
is not negative. -/
theorem cubeSphere_nonneg (q : frontier (Icc (-1 : Fin 3 → ℝ) 1)) :
    0 ≤ vec3 (q.1 0 + 2) (q.1 1) (q.1 2) 0 := by
  rw [vec3_zero]
  have h := (mem_frontier_cube_iff.mp q.2).1.1 0
  simp only [Pi.neg_apply, Pi.one_apply] at h
  linarith

/-- The boundary of the cube `[-1, 1]³`, translated by two units into the open half-space
`x₀ > 0`: a piecewise-linear two-sphere. -/
noncomputable def cubeSphere : C(frontier (Icc (-1 : Fin 3 → ℝ) 1), EuclideanHalfSpace 3) where
  toFun q := ⟨vec3 (q.1 0 + 2) (q.1 1) (q.1 2), cubeSphere_nonneg q⟩
  continuous_toFun :=
    (continuous_vec3 ((continuous_coord_subtype 0).add continuous_const)
      (continuous_coord_subtype 1) (continuous_coord_subtype 2)).subtype_mk cubeSphere_nonneg

/-- The map `cubeSphere` sends the point `(x, y, z)` of the boundary of the cube to
`(x + 2, y, z)`. -/
theorem cubeSphere_val (q : frontier (Icc (-1 : Fin 3 → ℝ) 1)) :
    (cubeSphere q).1 = vec3 (q.1 0 + 2) (q.1 1) (q.1 2) := rfl

/-- The translated boundary of the cube is a piecewise-linear map into the closed half-space:
it is the restriction of one affine map. -/
theorem isPLMap_cubeSphere : IsPLMap (𝓡∂ 3) cubeSphere := by
  refine isPLMap_model_iff.mpr ⟨cubeSphere.continuous, fun p => ?_⟩
  refine isAffineSelectionAt_of_eventually_eq_affine
    (affine3 (coordAffine 0 + AffineMap.const ℝ (Fin 3 → ℝ) 2) (coordAffine 1) (coordAffine 2))
    (Eventually.of_forall fun q => ?_)
  rw [affine3_apply]
  rfl

/-- The translated boundary of the cube is embedded. -/
theorem injective_cubeSphere : Function.Injective cubeSphere := by
  intro q q' h
  have h1 := congrArg Subtype.val h
  rw [cubeSphere_val, cubeSphere_val] at h1
  obtain ⟨h2, h3, h4⟩ := vec3_injective h1
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact add_right_cancel h2
  · exact h3
  · exact h4

/-- The translated boundary of the cube misses the boundary plane of the half-space. -/
theorem cubeSphere_notMem_boundary (q : frontier (Icc (-1 : Fin 3 → ℝ) 1)) :
    cubeSphere q ∉ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
  rw [mem_boundary_halfSpace_iff, cubeSphere_val, vec3_zero]
  have h := (mem_frontier_cube_iff.mp q.2).1.1 0
  simp only [Pi.neg_apply, Pi.one_apply] at h
  intro h0
  linarith

end Sphere

section NonExamples

/-- The height `x²` of the parabolic trough is not negative. -/
theorem parabola_nonneg (q : Icc (-1 : Fin 2 → ℝ) 1) :
    0 ≤ vec3 (q.1 0 ^ 2) (q.1 0) (q.1 1) 0 := by
  rw [vec3_zero]
  exact sq_nonneg _

/-- The parabolic trough over the square: `(x, y) ↦ (x², x, y)`, a smooth embedding of the square
in the closed half-space. -/
noncomputable def parabolaMap : C(Icc (-1 : Fin 2 → ℝ) 1, EuclideanHalfSpace 3) where
  toFun q := ⟨vec3 (q.1 0 ^ 2) (q.1 0) (q.1 1), parabola_nonneg q⟩
  continuous_toFun :=
    (continuous_vec3 ((continuous_coord_subtype 0).pow 2)
      (continuous_coord_subtype 0) (continuous_coord_subtype 1)).subtype_mk parabola_nonneg

/-- The parabolic trough sends the point `(x, y)` of the square to `(x², x, y)`. -/
theorem parabolaMap_val (q : Icc (-1 : Fin 2 → ℝ) 1) :
    (parabolaMap q).1 = vec3 (q.1 0 ^ 2) (q.1 0) (q.1 1) := rfl

/-- Squaring agrees with an affine function at finitely many points only. -/
theorem finite_sq_eq_affine (c d : ℝ) : {y : ℝ | y ^ 2 = c * y + d}.Finite := by
  classical
  have hp :
      (Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X - Polynomial.C d : Polynomial ℝ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : Polynomial ℝ => p.coeff 2) h0
    simp at h1
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun y hy => ?_
  rw [mem_ofPred_eq] at hy
  simp [Polynomial.IsRoot, hy]

/-- The point `(t', 0)`, with `t'` the number `t` cut down to the interval `[-1, 1]`, lies in the
square. -/
theorem clamp_mem_square (t : ℝ) :
    (![max (-1) (min t 1), 0] : Fin 2 → ℝ) ∈ Icc (-1 : Fin 2 → ℝ) 1 := by
  constructor <;> intro i <;> fin_cases i <;> simp

/-- The parabolic trough is not piecewise linear: along the segment `y = 0` its height is `x²`,
which is no selection among finitely many affine functions. -/
theorem not_isPLMap_parabolaMap : ¬ IsPLMap (𝓡∂ 3) parabolaMap := by
  intro h
  obtain ⟨-, hsel⟩ := isPLMap_model_iff.mp h
  -- the segment `t ↦ (t, 0)`, cut off outside `[-1, 1]`
  set f' : ℝ → Icc (-1 : Fin 2 → ℝ) 1 := fun t => ⟨![max (-1) (min t 1), 0], clamp_mem_square t⟩
    with hf'
  have hf'c : Continuous f' := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_const.max (continuous_id.min continuous_const)
    · exact continuous_const
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, max (-1) (min t 1) = t := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with t ht
    rw [min_eq_left ht.2.le, max_eq_right ht.1.le]
  have h1 : IsAffineSelectionAt (id : ℝ → ℝ)
      ((Subtype.val : Icc (-1 : Fin 2 → ℝ) 1 → _) ∘ f') 0 := by
    refine isAffineSelectionAt_of_eventually_eq_affine
      (LinearMap.toSpanSingleton ℝ (Fin 2 → ℝ) ![1, 0]).toAffineMap ?_
    filter_upwards [hnear] with t ht
    ext i
    fin_cases i <;> simp [hf', ht]
  have h2 := (hsel (f' 0)).comp h1 hf'c.continuousAt
  have h3 : IsAffineSelectionAt (id : EuclideanSpace ℝ (Fin 3) → _)
      (((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ).toAffineMap : EuclideanSpace ℝ (Fin 3) → ℝ)
      (((fun q => (𝓡∂ 3) (parabolaMap q)) ∘ f') 0) :=
    isAffineSelectionAt_of_eventually_eq_affine _ (Eventually.of_forall fun _ => rfl)
  have hc : ContinuousAt ((fun q => (𝓡∂ 3) (parabolaMap q)) ∘ f') 0 :=
    (((𝓡∂ 3).continuous.comp parabolaMap.continuous).comp hf'c).continuousAt
  have h4 := h3.comp (f' := (fun q => (𝓡∂ 3) (parabolaMap q)) ∘ f') h2 hc
  refine not_isAffineSelectionAt_of_finite_agree finite_sq_eq_affine 0
    (h4.congr_of_eventuallyEq ?_)
  filter_upwards [hnear] with t ht
  change t ^ 2 = (parabolaMap (f' t)).1 0
  rw [parabolaMap_val, vec3_zero]
  simp [hf', ht]

/-- The height of the torn square, which is `0` or `1`, is not negative. -/
theorem stepMap_nonneg (q : Icc (-1 : Fin 2 → ℝ) 1) :
    0 ≤ vec3 (if q.1 0 < 0 then 0 else 1) (q.1 0) (q.1 1) 0 := by
  rw [vec3_zero]
  split_ifs <;> norm_num

/-- A torn square: `(x, y) ↦ (0, x, y)` for `x < 0` and `(x, y) ↦ (1, x, y)` for `x ≥ 0`. -/
noncomputable def stepMap : Icc (-1 : Fin 2 → ℝ) 1 → EuclideanHalfSpace 3 := fun q =>
  ⟨vec3 (if q.1 0 < 0 then 0 else 1) (q.1 0) (q.1 1), stepMap_nonneg q⟩

/-- The torn square sends `(x, y)` to `(0, x, y)` when `x < 0` and to `(1, x, y)` otherwise. -/
theorem stepMap_val (q : Icc (-1 : Fin 2 → ℝ) 1) :
    (stepMap q).1 = vec3 (if q.1 0 < 0 then 0 else 1) (q.1 0) (q.1 1) := rfl

/-- The torn square is everywhere a selection among two affine maps. -/
theorem isAffineSelectionAt_stepMap (p : Icc (-1 : Fin 2 → ℝ) 1) :
    IsAffineSelectionAt (Subtype.val : Icc (-1 : Fin 2 → ℝ) 1 → Fin 2 → ℝ)
      (fun q => (𝓡∂ 3) (stepMap q)) p := by
  classical
  refine ⟨univ, univ_mem,
    {affine3 (AffineMap.const ℝ (Fin 2 → ℝ) 0) (coordAffine 0) (coordAffine 1),
      affine3 (AffineMap.const ℝ (Fin 2 → ℝ) 1) (coordAffine 0) (coordAffine 1)}, fun q _ => ?_⟩
  by_cases hq : q.1 0 < 0
  · refine ⟨_, Finset.mem_insert_self _ _, ?_⟩
    change (stepMap q).1 = _
    rw [stepMap_val, affine3_apply, if_pos hq]
    rfl
  · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
    change (stepMap q).1 = _
    rw [stepMap_val, affine3_apply, if_neg hq]
    rfl

/-- The torn square is not continuous, hence not piecewise linear. -/
theorem not_isPLMap_stepMap : ¬ IsPLMap (𝓡∂ 3) stepMap := by
  rintro ⟨hc, -⟩
  have hmem : ∀ t : ℝ, |t| ≤ 1 → (![t, 0] : Fin 2 → ℝ) ∈ Icc (-1 : Fin 2 → ℝ) 1 := by
    intro t ht
    rw [abs_le] at ht
    constructor <;> intro i <;> fin_cases i <;> simp [ht.1, ht.2]
  have hf : Continuous fun q : Icc (-1 : Fin 2 → ℝ) 1 => (stepMap q).1 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp (continuous_subtype_val.comp hc)
  have hconn : IsPreconnected (univ : Set (Icc (-1 : Fin 2 → ℝ) 1)) := by
    rw [← preconnectedSpace_iff_univ]
    exact Subtype.preconnectedSpace (convex_Icc _ _).isPreconnected
  have h0 : (stepMap ⟨![-1, 0], hmem (-1) (by simp)⟩).1 0 = 0 := by
    rw [stepMap_val, vec3_zero]; simp
  have h1 : (stepMap ⟨![1, 0], hmem 1 (by simp)⟩).1 0 = 1 := by
    rw [stepMap_val, vec3_zero]; norm_num
  obtain ⟨q, -, hq⟩ := hconn.intermediate_value (mem_univ _) (mem_univ _) hf.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc ((stepMap ⟨![-1, 0], hmem (-1) (by simp)⟩).1 0)
      ((stepMap ⟨![1, 0], hmem 1 (by simp)⟩).1 0) by rw [h0, h1]; constructor <;> norm_num)
  change (stepMap q).1 0 = 1 / 2 at hq
  rw [stepMap_val, vec3_zero] at hq
  split_ifs at hq <;> norm_num at hq

end NonExamples

end PL
