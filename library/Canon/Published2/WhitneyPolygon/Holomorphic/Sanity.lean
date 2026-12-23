/-
Tests of holomorphic polygons.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.ComplementaryLemmas.HolomorphicPolygon.BranchPoint
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive
import Canon.Lemmas.Links2.WhitneyPolygon.HolomorphicPolygon
import Canon.Lemmas.Links2.WhitneyPolygon.SmallPolygons
import Canon.Published2.WhitneyPolygon.Holomorphic
import Mathlib.Analysis.Complex.Conformal

/-!
# Tests of holomorphic polygons

* In the plane, with multiplication by `i`, the holomorphic polygons are those given by holomorphic
  functions: the inclusion of the disk is one, its complex conjugate is not.
* A holomorphic function with a branch point on the circle is a holomorphic polygon when the point
  is a vertex, and it is none when the point lies inside a side.
* Constant polygons are holomorphic for every family of almost complex structures, and for no other
  family: so `J = 0` has no polygons.
* With three sides the holomorphic polygons are the holomorphic triangles of the library, with two
  sides its holomorphic disks.
-/

namespace Published2.HolomorphicPolygonSanity

noncomputable section

open Complex Metric Set

open FloerAnalysis HeegaardFloer

open WhitneyPolygon (diskVertices triangleVertices isWhitneyPolygon_disk_iff
  isWhitneyPolygon_triangle_iff)

open scoped ComplexConjugate Manifold ContDiff Real

variable {m : ℕ} {P : PolygonVertices m}

/-! ### The plane -/

/-- Multiplication by `i` as a complex structure on the plane, the same at all the points of the
disk. -/
def planeStructure : ℂ → ∀ p : ℂ, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p :=
  fun _ _ => (I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)

/-- Multiplication by `i` has square `-1`. -/
theorem planeStructure_apply_apply (z p : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) p) :
    planeStructure z p (planeStructure z p v) = -v := by
  change I * (I * (show ℂ from v)) = -(show ℂ from v)
  rw [← mul_assoc, I_mul_I, neg_one_mul]

/-- In the plane a smooth Whitney polygon is a holomorphic polygon when it is a holomorphic
function. -/
theorem isHolomorphicPolygon_plane_iff {T : Fin (m + 1) → Set ℂ} {x : Fin m → ℂ} {y : ℂ}
    {u : C(closedBall (0 : ℂ) 1, ℂ)} {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hu : ∀ z : closedBall (0 : ℂ) 1, f z = u z) :
    IsHolomorphicPolygon 𝓘(ℝ, ℂ) planeStructure P T x y u ↔
      IsWhitneyPolygon P T x y u ∧ DifferentiableOn ℂ f (ball 0 1) := by
  rw [isHolomorphicPolygon_iff_extension hu]
  refine and_congr_right fun _ =>
    ⟨fun h z hz => ?_, fun h => ⟨fun z _ => planeStructure_apply_apply z,
      hf.contMDiff.contMDiffOn, fun z hz => ?_⟩⟩
  · have := h.2.2 z hz
    rw [mfderiv_eq_fderiv] at this
    exact (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hf.differentiable (by simp) z, this⟩).differentiableWithinAt
  · rw [mfderiv_eq_fderiv]
    exact (differentiableAt_complex_iff_differentiableAt_real.1
      (h.differentiableAt (isOpen_ball.mem_nhds hz))).2

/-- The inclusion of the disk in the plane is a holomorphic polygon with two sides. -/
theorem isHolomorphicPolygon_inclusion : IsHolomorphicPolygon 𝓘(ℝ, ℂ) planeStructure diskVertices
    ![{z | 0 ≤ z.re}, {z | z.re ≤ 0}] ![-I] I ⟨Subtype.val, continuous_subtype_val⟩ := by
  refine (isHolomorphicPolygon_plane_iff contDiff_id fun _ => rfl).2
    ⟨isWhitneyPolygon_disk_iff.2 ⟨fun _ h => h, fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩,
      differentiableOn_id⟩

/-- The complex conjugate of the inclusion is a Whitney polygon, and it is not holomorphic. -/
theorem not_isHolomorphicPolygon_conj :
    IsWhitneyPolygon diskVertices ![{z : ℂ | 0 ≤ z.re}, {z | z.re ≤ 0}] ![I] (-I)
        ⟨fun z => conj z.1, by fun_prop⟩ ∧
      ¬ IsHolomorphicPolygon 𝓘(ℝ, ℂ) planeStructure diskVertices
        ![{z | 0 ≤ z.re}, {z | z.re ≤ 0}] ![I] (-I) ⟨fun z => conj z.1, by fun_prop⟩ := by
  refine ⟨isWhitneyPolygon_disk_iff.2 ⟨fun z h => ?_, fun z h => ?_, fun z _ h => ?_, fun z _ h =>
    ?_⟩,
    fun h => ?_⟩
  · simp [h]
  · simp [h]
  · simpa using h
  · simpa using h
  · have := ((isHolomorphicPolygon_plane_iff (f := conj) conjCLE.contDiff fun _ => rfl).1 h).2
    have h0 := (differentiableAt_complex_iff_differentiableAt_real.1
      (this.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)))).2
    have hc : fderiv ℝ (conj : ℂ → ℂ) 0 = (conjCLE : ℂ →L[ℝ] ℂ) := conjCLE.fderiv
    rw [hc] at h0
    simp [Complex.ext_iff] at h0
    norm_num at h0

/-! ### Smoothness on the sides and at the vertices -/

/-- The points of the circle with the angles of the vertices. -/
theorem exp_angles : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I ∧
    Complex.exp ((-(π / 2) : ℝ) * Complex.I) = -Complex.I ∧
    Complex.exp ((-π : ℝ) * Complex.I) = -1 ∧
    Complex.exp ((-(3 * π / 2) : ℝ) * Complex.I) = Complex.I := by
  have e (t : ℝ) : Complex.exp (t * Complex.I) = Real.cos t + Real.sin t * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h : 3 * π / 2 = π / 2 + π := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e]
  · simp
  · simp
  · simp
  · rw [Real.cos_neg, Real.sin_neg, h, Real.cos_add_pi, Real.sin_add_pi]
    simp

/-- The vertices of the polygon with two sides are `i` and `-i`. -/
theorem range_exp_diskVertices :
    Set.range (fun j => Complex.exp (diskVertices.angle j * Complex.I)) = {I, -I} := by
  obtain ⟨h0, h1, -, h3⟩ := exp_angles
  ext z
  rw [mem_range, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ]
  change Complex.exp ((π / 2 : ℝ) * Complex.I) = z ∨ Complex.exp ((-(π / 2) : ℝ) * Complex.I) = z ∨
    Complex.exp ((-(3 * π / 2) : ℝ) * Complex.I) = z ∨ _ ↔ _
  rw [h0, h1, h3]
  simp [eq_comm]
  tauto

/-- Smoothness is asked for on the sides: a function that is continuous on the closed disk and
holomorphic inside may have a branch point inside a side, and then it is no holomorphic polygon,
even when both subsets are the whole plane. -/
theorem exists_not_isHolomorphicPolygon_branchPoint :
    ∃ (f : ℂ → ℂ) (u : C(closedBall (0 : ℂ) 1, ℂ)) (x : Fin 1 → ℂ) (y : ℂ),
      (∀ z : closedBall (0 : ℂ) 1, f z = u z) ∧ DifferentiableOn ℂ f (ball 0 1) ∧
        IsWhitneyPolygon diskVertices (fun _ => univ) x y u ∧
        ¬ IsHolomorphicPolygon 𝓘(ℝ, ℂ) planeStructure diskVertices (fun _ => univ) x y u := by
  obtain ⟨f, hc, hd, -, h⟩ := ComplementaryLemmas.HolomorphicPolygon.exists_branchPoint norm_one
  refine ⟨f, ⟨fun z => f z, hc.domRestrict⟩,
    fun i => f (exp (diskVertices.angle i.succ.castSucc * I)), f (exp (diskVertices.angle 0 * I)),
    fun _ => rfl, hd, ⟨fun _ hz => congrArg f hz, fun _ _ hz => congrArg f hz,
      fun _ _ _ _ _ => trivial⟩, fun hu => ?_⟩
  have hs := ((isHolomorphicPolygon_iff_extension fun _ => rfl).1 hu).2.2.1
  rw [range_exp_diskVertices] at hs
  have h1 : (1 : ℂ) ∉ ({I, -I} : Set ℂ) := by simp [Complex.ext_iff]
  refine h f (fun _ _ => rfl) (((hs.contDiffOn 1 ⟨by simp, h1⟩).differentiableWithinAt
    (by simp)).mono_of_mem_nhdsWithin ?_)
  exact Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    ((Set.toFinite _).isClosed.isOpen_compl.mem_nhds h1))

/-- Smoothness is not asked for at the vertices: there a holomorphic polygon may have a branch
point. -/
theorem exists_isHolomorphicPolygon_branchPoint :
    ∃ (u : C(closedBall (0 : ℂ) 1, ℂ)) (x : Fin 1 → ℂ) (y : ℂ),
      IsHolomorphicPolygon 𝓘(ℝ, ℂ) planeStructure diskVertices (fun _ => univ) x y u ∧
        ∀ f : ℂ → ℂ, (∀ z : closedBall (0 : ℂ) 1, f z = u z) →
          ¬ DifferentiableWithinAt ℝ f (closedBall 0 1) I := by
  obtain ⟨f, hc, hd, hs, h⟩ := ComplementaryLemmas.HolomorphicPolygon.exists_branchPoint norm_I
  refine ⟨⟨fun z => f z, hc.domRestrict⟩,
    fun i => f (exp (diskVertices.angle i.succ.castSucc * I)), f (exp (diskVertices.angle 0 * I)),
    (isHolomorphicPolygon_iff_extension fun _ => rfl).2
      ⟨⟨fun _ hz => congrArg f hz, fun _ _ hz => congrArg f hz, fun _ _ _ _ _ => trivial⟩,
        fun z _ => planeStructure_apply_apply z, (hs.mono ?_).contMDiffOn, fun z hz => ?_⟩, fun g hg => h g fun z hz => hg ⟨z, hz⟩⟩
  · rw [range_exp_diskVertices]
    exact sdiff_subset_sdiff_right (by simp)
  · rw [mfderiv_eq_fderiv]
    exact (differentiableAt_complex_iff_differentiableAt_real.1
      (hd.differentiableAt (isOpen_ball.mem_nhds hz))).2

/-! ### Manifolds -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

/-- A constant map to a common point of the subsets is a holomorphic polygon exactly for the
families of almost complex structures. -/
theorem isHolomorphicPolygon_const_iff {J : ℂ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
    {T : Fin (m + 1) → Set X} {p : X} (hp : ∀ j, p ∈ T j) :
    IsHolomorphicPolygon I J P T (fun _ => p) p (ContinuousMap.const _ p) ↔
      ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : X) (v : TangentSpace I q), J z q (J z q v) = -v := by
  refine ⟨fun h => h.2.1, fun hJ =>
    (isHolomorphicPolygon_iff_extension (f := fun _ => p) fun _ => rfl).2
      ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl, fun j _ _ _ _ => hp j⟩, hJ, contMDiffOn_const,
        fun z _ => ?_⟩⟩
  rw [mfderiv_const]
  exact (map_zero _).symm

/-- The family `J = 0` has no holomorphic polygons in the plane, not even constant ones. -/
theorem not_isHolomorphicPolygon_zero {T : Fin (m + 1) → Set ℂ} {x : Fin m → ℂ} {y : ℂ}
    {u : C(closedBall (0 : ℂ) 1, ℂ)} : ¬ IsHolomorphicPolygon 𝓘(ℝ, ℂ) (fun _ _ => 0) P T x y u :=
  fun h => one_ne_zero (α := ℂ) (neg_eq_zero.1 (h.2.1 0 (mem_ball_self one_pos) 0 (1 : ℂ)).symm)

variable {Tα Tβ Tγ : Set X} {x y v : X} {u : C(closedBall (0 : ℂ) 1, X)}

/-- With three sides these are the holomorphic triangles of the moduli spaces that are smooth up to
the boundary, away from the vertices, for a family of almost complex structures. -/
theorem isHolomorphicPolygon_triangle_iff
    {J : ℂ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : X) (w : TangentSpace I p), J z p (J z p w) = -w) :
    IsHolomorphicPolygon I J triangleVertices ![Tα, Tβ, Tγ] ![x, y] v u ↔
      (∃ ψ : TriangleClass Tα Tβ Tγ x y v, u ∈ triangleModuli I J ψ) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (diskExtension u) puncturedTriangle := by
  have hv : Set.range (fun j => Complex.exp (triangleVertices.angle j * Complex.I)) =
      {-Complex.I, -1, Complex.I} := by
    obtain ⟨h0, h1, h2, h3⟩ := exp_angles
    ext z
    rw [mem_range, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ,
      Fin.exists_fin_succ]
    change Complex.exp ((π / 2 : ℝ) * Complex.I) = z ∨ Complex.exp ((-(π / 2) : ℝ) * Complex.I) =
      z ∨
      Complex.exp ((-π : ℝ) * Complex.I) = z ∨ Complex.exp ((-(3 * π / 2) : ℝ) * Complex.I) = z ∨
        _ ↔ _
    rw [h0, h1, h2, h3]
    simp [eq_comm]
    tauto
  rw [isHolomorphicPolygon_iff_diskExtension, isWhitneyPolygon_triangle_iff, hv]
  constructor
  · rintro ⟨hu, -, hs, h⟩
    refine ⟨⟨Quot.mk _ ⟨u, hu⟩, hu, rfl, hs.mono fun z hz =>
      ⟨ball_subset_closedBall hz, fun h => ?_⟩, h⟩, hs⟩
    rw [mem_ball_zero_iff] at hz
    rcases h with rfl | rfl | rfl <;> simp at hz
  · rintro ⟨⟨ψ, hu, -, -, h⟩, hs⟩
    exact ⟨hu, hJ, hs, h⟩

/-- With two sides these are the holomorphic disks of the moduli spaces that are smooth up to the
boundary, away from the two ends, when the structure depends on the first coordinate of the
strip. -/
theorem isHolomorphicPolygon_disk_iff
    {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p} (hJ : IsAlmostComplexPath I J) :
    IsHolomorphicPolygon I (fun z => J (stripCoordinate z)) diskVertices ![Tα, Tβ] ![x] y u ↔
      (∃ φ : WhitneyClass Tα Tβ x y, u ∈ moduliSpace I J Tα Tβ x y φ) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (diskExtension u) (closedBall 0 1 \ {Complex.I, -Complex.I}) := by
  rw [isHolomorphicPolygon_iff_diskExtension, isWhitneyPolygon_disk_iff, range_exp_diskVertices]
  constructor
  · rintro ⟨hu, -, hs, h⟩
    refine ⟨⟨Quot.mk _ ⟨u, hu⟩, hJ, hu, rfl, hs.mono fun z hz =>
      ⟨ball_subset_closedBall hz, fun h => ?_⟩, h⟩, hs⟩
    rw [mem_ball_zero_iff] at hz
    rcases h with rfl | rfl <;> simp at hz
  · rintro ⟨⟨φ, -, hu, -, -, h⟩, hs⟩
    exact ⟨hu, fun z hz => hJ.1 _ (MultiplicityPositive.stripCoordinate_mem_Icc hz), hs, h⟩

end

end Published2.HolomorphicPolygonSanity
