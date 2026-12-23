import Canon.Topology.PiecewiseLinear.Smoothing
import Canon.Topology.PiecewiseLinear.LocallyFinite.Sanity
import Canon.Lemmas.PiecewiseLinear.InfiniteComplexes
import Canon.Lemmas.PiecewiseLinear.LineTriangulation
import Canon.Lemmas.SimplicialComplex.LinearImage
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Tests for smooth triangulations and compatible smooth structures

Triangulations of the real line by the integer line and by the half-integer line, composed with
homeomorphisms of the line: the identity and a kink at a vertex give smooth triangulations; a kink
inside an edge gives a triangulation that is not smooth but with which the smooth structure is
compatible; the cube gives neither. For combinatorial manifolds, smooth triangulations are the
piecewise differentiable homeomorphisms.
-/

noncomputable section

namespace SpaceTriangulation.SmoothingSanity

open Set Filter Topology Geometry.SimplicialComplex
open scoped Manifold ContDiff

/-! ### Lines -/

/-- Halving. -/
def half : ℝ →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • LinearMap.id

/-- Halving, evaluated. -/
theorem half_apply (x : ℝ) : half x = x / 2 := by
  simp [half]
  ring

/-- Halving is injective. -/
theorem injOn_half (S : Set ℝ) : InjOn half S := fun x _ y _ h => by
  simpa [half] using h

/-- The real line with the half-integers as vertices. -/
def halfLine : Geometry.SimplicialComplex ℝ ℝ := intLine.imageOfInjOn half (injOn_half _)

/-- The half-integer line is the whole line. -/
theorem space_halfLine : halfLine.space = univ := by
  rw [halfLine, space_imageOfInjOn, space_intLine, image_univ]
  exact Function.Surjective.range_eq fun y => ⟨2 * y, by rw [half_apply]; ring⟩

/-- The half-integer line is locally finite. -/
theorem isStarFinite_halfLine : halfLine.IsStarFinite := by
  intro v _
  have hv : ({2 * v} : Finset ℝ).image half = {v} := by
    simp [half_apply]
  by_cases h : 2 * v ∈ intLine.vertices
  · refine ((IntLineTriangulation.isStarFinite _ h).image (fun s => s.image half)).subset ?_
    rintro _ ⟨⟨s, hs, rfl⟩, hvs⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hvs
    exact ⟨s, ⟨hs, by rw [half_apply]; convert hw using 1; ring⟩, rfl⟩
  · refine finite_empty.subset ?_
    rintro _ ⟨⟨s, hs, rfl⟩, hvs⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hvs
    refine h ?_
    rw [half_apply, show 2 * (w / 2) = w by ring]
    exact intLine.down_closed hs (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty _)

/-- A simplex of the half-integer line lies between two consecutive half-integers. -/
theorem exists_subset_halfLine {s : Finset ℝ} (hs : s ∈ halfLine.faces) :
    ∃ k : ℤ, convexHull ℝ (s : Set ℝ) ⊆ Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2) := by
  obtain ⟨u, ⟨-, k, hk⟩, rfl⟩ := hs
  refine ⟨k, ?_⟩
  rw [Finset.coe_image, ← half.image_convexHull]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨h1, h2⟩ := convexHull_subset_Icc_of_subset_pair (by simp) hk hx
  rw [half_apply]
  constructor <;> linarith

/-- The interval between two consecutive half-integers is a simplex of the half-integer line. -/
theorem exists_superset_halfLine (k : ℤ) :
    ∃ s ∈ halfLine.faces, Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2) ⊆ convexHull ℝ (s : Set ℝ) := by
  refine ⟨_, ⟨_, pair_mem_faces_intLine k, rfl⟩, fun y hy => ?_⟩
  rw [Finset.coe_image, ← half.image_convexHull, convexHull_pair_intLine]
  exact ⟨2 * y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by rw [half_apply]; ring⟩

/-- The half-integer line subdivides the integer line. -/
theorem isSubdivisionOf_halfLine : halfLine.IsSubdivisionOf intLine := by
  refine ⟨space_halfLine.trans space_intLine.symm, fun s hs => ?_, fun t ht => ?_⟩
  · obtain ⟨k, hk⟩ := exists_subset_halfLine hs
    refine ⟨_, pair_mem_faces_intLine (k / 2), hk.trans ?_⟩
    rw [convexHull_pair_intLine]
    have h1 : k / 2 * 2 ≤ k := by omega
    have h2 : k + 1 ≤ k / 2 * 2 + 2 := by omega
    have h1' : ((k / 2 : ℤ) : ℝ) * 2 ≤ k := by exact_mod_cast h1
    have h2' : (k : ℝ) + 1 ≤ ((k / 2 : ℤ) : ℝ) * 2 + 2 := by exact_mod_cast h2
    exact Icc_subset_Icc (by linarith) (by linarith)
  · obtain ⟨-, j, hj⟩ := ht
    have hfin : {s : Finset ℝ | s ⊆ {(j : ℝ), (j : ℝ) + 1 / 2, (j : ℝ) + 1}}.Finite :=
      (Finset.finite_toSet ({(j : ℝ), (j : ℝ) + 1 / 2, (j : ℝ) + 1} : Finset ℝ).powerset).subset
        fun _ hs => Finset.mem_coe.2 (Finset.mem_powerset.2 hs)
    refine hfin.subset fun s hs => fun v hv => ?_
    obtain ⟨⟨u, ⟨-, k, hk⟩, rfl⟩, hst⟩ := hs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨h1, h2⟩ := convexHull_subset_Icc_of_subset_pair (by simp) hj
      (hst (subset_convexHull ℝ _ (Finset.mem_coe.2 hv)))
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, w = m := by
      have := hk hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      exacts [⟨k, rfl⟩, ⟨k + 1, by push_cast; rfl⟩]
    rw [half_apply] at h1 h2 ⊢
    have h1' : 2 * j ≤ m := by exact_mod_cast (by linarith : 2 * (j : ℝ) ≤ m)
    have h2' : m ≤ 2 * j + 2 := by exact_mod_cast (by linarith : (m : ℝ) ≤ 2 * j + 2)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    obtain rfl | rfl | rfl : m = 2 * j ∨ m = 2 * j + 1 ∨ m = 2 * j + 2 := by omega
    all_goals push_cast
    · left; ring
    · right; left; ring
    · right; right; ring

/-- The point `z` of the line as a point of the half-integer line. -/
def halfPoint (z : ℝ) : halfLine.Polyhedron :=
  LocallyFiniteSanity.point halfLine z (space_halfLine.ge (mem_univ z))

/-- The identity from the line to the half-integer line is continuous. -/
theorem continuous_halfPoint : Continuous halfPoint := by
  refine LocallyFinite.continuous (f := fun k : ℤ => Icc ((k : ℝ) / 2) (((k : ℝ) + 1) / 2)) ?_ ?_
    (fun _ => isClosed_Icc) fun k => ?_
  · intro z
    refine ⟨Ioo (z - 1) (z + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (finite_Icc (2 * ⌊z⌋ - 6) (2 * ⌊z⌋ + 6)).subset ?_⟩
    rintro k ⟨w, hwk, hw⟩
    have h1 : (k : ℝ) ≤ ((2 * ⌊z⌋ + 6 : ℤ) : ℝ) := by
      push_cast; linarith [hwk.1, hw.2, Int.lt_floor_add_one z]
    have h2 : ((2 * ⌊z⌋ - 6 : ℤ) : ℝ) ≤ k := by
      push_cast; linarith [hwk.2, hw.1, Int.floor_le z]
    exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩
  · refine eq_univ_of_forall fun z => mem_iUnion.2 ⟨⌊2 * z⌋, ?_, ?_⟩
    · linarith [Int.floor_le (2 * z)]
    · linarith [Int.lt_floor_add_one (2 * z)]
  · obtain ⟨s, hs, hsub⟩ := exists_superset_halfLine k
    rw [continuousOn_iff_continuous_domRestrict]
    exact (LocallyFiniteSanity.continuous_simplex halfLine hs).comp (continuous_inclusion hsub)

/-- The triangulation of the line by the half-integer line, followed by a homeomorphism. -/
def halfTriangulation (φ : ℝ ≃ₜ ℝ) : SpaceTriangulation ℝ ℝ :=
  ⟨halfLine,
    ({  toFun := fun x => x.1
        invFun := halfPoint
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := LocallyFiniteSanity.continuous_val halfLine
        continuous_invFun := continuous_halfPoint } : halfLine.Polyhedron ≃ₜ ℝ).trans φ⟩

/-! ### Homeomorphisms of the line -/

/-- The kink `x ↦ x + max (x - c) 0`. -/
def kink (c : ℝ) : ℝ ≃ₜ ℝ where
  toFun x := x + max (x - c) 0
  invFun y := y - max ((y - c) / 2) 0
  left_inv x := by
    simp only
    rcases le_total x c with h | h
    · rw [max_eq_right (by linarith : x - c ≤ 0), add_zero, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ x - c), max_eq_left (by linarith)]
      ring
  right_inv y := by
    simp only
    rcases le_total y c with h | h
    · rw [max_eq_right (by linarith : (y - c) / 2 ≤ 0), sub_zero, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ (y - c) / 2), max_eq_left (by linarith)]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The kink, evaluated. -/
theorem kink_apply (c x : ℝ) : kink c x = x + max (x - c) 0 :=
  rfl

/-! ### Smooth triangulations -/

/-- A map to the line that is affine on each simplex, and constant on none of positive dimension,
is a piecewise smooth immersion. -/
theorem isPiecewiseSmoothImmersion_of_affine (K : Geometry.SimplicialComplex ℝ ℝ)
    (f : K.space → ℝ) (h : ∀ s ∈ K.faces, ∃ a b : ℝ, a ≠ 0 ∧ ∀ x : K.space,
      (x : ℝ) ∈ convexHull ℝ (s : Set ℝ) → f x = a * x + b) :
    K.IsPiecewiseSmoothImmersion 𝓘(ℝ, ℝ) f := by
  intro s hs x hx
  obtain ⟨a, b, ha, hab⟩ := h s hs
  refine ⟨fun y => a * y + b, univ, univ_mem, (by fun_prop),
    fun y hy => ⟨by simp [chartAt_self_eq], ?_⟩, fun v _ hv => ?_⟩
  · simp [hab y hy.2, chartAt_self_eq]
  · rw [fderiv_add_const, fderiv_const_mul (by fun_prop)] at hv
    simpa [ha] using hv

/-- The integer line triangulates the line smoothly by the identity. -/
theorem isSmooth_id : (IntLineTriangulation.triangulation (Homeomorph.refl ℝ)).IsSmooth 𝓘(ℝ, ℝ) :=
  isPiecewiseSmoothImmersion_of_affine _ _ fun _ _ =>
    ⟨1, 0, one_ne_zero, fun x _ => by
      show x.1 = _
      ring⟩

/-- A kink at a vertex is allowed: smoothness is asked on each closed simplex only. -/
theorem isSmooth_kink_zero : (IntLineTriangulation.triangulation (kink 0)).IsSmooth 𝓘(ℝ, ℝ) := by
  refine isPiecewiseSmoothImmersion_of_affine _ _ fun s hs => ?_
  obtain ⟨-, k, hk⟩ := hs
  rcases le_or_gt 0 k with h | h
  · refine ⟨2, 0, two_ne_zero, fun x hx => ?_⟩
    have h0 : (0 : ℝ) ≤ k := by exact_mod_cast h
    have h1 := (convexHull_subset_Icc_of_subset_pair (by simp) hk hx).1
    show x.1 + max (x.1 - 0) 0 = _
    rw [max_eq_left (by linarith)]
    ring
  · refine ⟨1, 0, one_ne_zero, fun x hx => ?_⟩
    have h0 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : k + 1 ≤ 0)
    have h1 := (convexHull_subset_Icc_of_subset_pair (by simp) hk hx).2
    show x.1 + max (x.1 - 0) 0 = _
    rw [max_eq_right (by linarith)]
    ring

/-- A kink at `1/2` is smooth on the half-integer line. -/
theorem isSmooth_kink_half : (halfTriangulation (kink (1 / 2))).IsSmooth 𝓘(ℝ, ℝ) := by
  refine isPiecewiseSmoothImmersion_of_affine _ _ fun s hs => ?_
  obtain ⟨k, hk⟩ := exists_subset_halfLine hs
  rcases le_or_gt 1 k with h | h
  · refine ⟨2, -1 / 2, two_ne_zero, fun x hx => ?_⟩
    have h0 : (1 : ℝ) ≤ k := by exact_mod_cast h
    have h1 := (hk hx).1
    show x.1 + max (x.1 - 1 / 2) 0 = _
    rw [max_eq_left (by linarith)]
    ring
  · refine ⟨1, 0, one_ne_zero, fun x hx => ?_⟩
    have h0 : (k : ℝ) + 1 ≤ 1 := by exact_mod_cast (by omega : k + 1 ≤ 1)
    have h1 := (hk hx).2
    show x.1 + max (x.1 - 1 / 2) 0 = _
    rw [max_eq_right (by linarith)]
    ring

/-- A kink inside an edge is not smooth: no differentiable function agrees with it on the edge
`[0, 1]`. -/
theorem not_isSmooth_kink_half :
    ¬ (IntLineTriangulation.triangulation (kink (1 / 2))).IsSmooth 𝓘(ℝ, ℝ) := by
  intro h
  have hm : (1 / 2 : ℝ) ∈ intLine.space := space_intLine.ge (mem_univ _)
  have hedge : convexHull ℝ ((({((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ) + 1} : Finset ℝ)) : Set ℝ) =
      Icc (0 : ℝ) 1 := by
    rw [convexHull_pair_intLine]
    norm_num
  obtain ⟨g, U, hU, hg, heq, -⟩ := h _ (pair_mem_faces_intLine 0) ⟨1 / 2, hm⟩
    (by rw [hedge]; norm_num)
  have hd : DifferentiableAt ℝ g (1 / 2) :=
    (hg.contDiffAt hU).differentiableAt (by simp)
  have hev : g =ᶠ[𝓝 (1 / 2 : ℝ)] fun y => y + max (y - 1 / 2) 0 := by
    filter_upwards [hU, Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)] with y hy hy'
    have h1 := (heq ⟨y, space_intLine.ge (mem_univ y)⟩
      ⟨hy, hedge.ge ⟨hy'.1.le, hy'.2.le⟩⟩).2
    exact h1.trans (by rfl)
  have hd2 : DifferentiableAt ℝ (fun y : ℝ => 2 * ((y + max (y - 1 / 2) 0 - y) - (y - 1 / 2) / 2))
      (1 / 2) := by
    have := hd.congr_of_eventuallyEq hev.symm
    fun_prop
  have habs : (fun y : ℝ => 2 * ((y + max (y - 1 / 2) 0 - y) - (y - 1 / 2) / 2)) =
      fun y => |y - 1 / 2| := by
    funext y
    rcases le_total y (1 / 2) with hy | hy
    · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]
      ring
    · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]
      ring
  rw [habs] at hd2
  have hd3 : DifferentiableAt ℝ (fun y : ℝ => |y|) 0 := by
    have := DifferentiableAt.comp (x := (0 : ℝ)) (g := fun y : ℝ => |y - 1 / 2|)
      (f := fun y : ℝ => y + 1 / 2) (by simpa using hd2) (by fun_prop)
    simpa [Function.comp_def] using this
  exact not_differentiableAt_abs_zero hd3

/-- The cube is not smooth on the integer line: its differential vanishes at a point. -/
theorem not_isSmooth_cube :
    ¬ (IntLineTriangulation.triangulation IntLineTriangulation.cube).IsSmooth 𝓘(ℝ, ℝ) := by
  intro h
  have hm : (0 : ℝ) ∈ intLine.space := space_intLine.ge (mem_univ _)
  obtain ⟨g, U, hU, hg, heq, hinj⟩ := h _ (pair_mem_faces_intLine 0) ⟨0, hm⟩
    (by rw [convexHull_pair_intLine]; norm_num)
  have hd : HasFDerivAt g (fderiv ℝ g 0) 0 :=
    ((hg.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivWithinAt g ((fderiv ℝ g 0) 1) (Icc 0 1) 0 := hd.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt g 0 (Icc (0 : ℝ) 1) 0 := by
    refine ((hasDerivAt_pow 3 (0 : ℝ)).hasDerivWithinAt.congr_deriv (by simp)).congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with y hy hyU
      exact (heq ⟨y, space_intLine.ge (mem_univ y)⟩
        ⟨hyU, (convexHull_pair_intLine 0).ge (by simpa using hy)⟩).2.trans (by rfl)
    · exact (heq ⟨0, hm⟩
        ⟨mem_of_mem_nhds hU, (convexHull_pair_intLine 0).ge (by simp)⟩).2.trans (by rfl)
  have h3 := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ h1 h2
  refine one_ne_zero (α := ℝ) (hinj 1 ?_ h3)
  have := vsub_mem_vectorSpan ℝ (s := (({((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ) + 1} : Finset ℝ) : Set ℝ))
    (p₁ := (1 : ℝ)) (p₂ := 0) (by simp) (by simp)
  simpa using this

/-- Once continuously differentiable does not suffice: the bend has a continuous positive
derivative, but it is not twice differentiable inside the edge `[0, 1]`. -/
theorem not_isSmooth_bend :
    ¬ (IntLineTriangulation.triangulation IntLineTriangulation.bend).IsSmooth 𝓘(ℝ, ℝ) := by
  intro h
  have hedge : convexHull ℝ ((({((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ) + 1} : Finset ℝ)) : Set ℝ) =
      Icc (0 : ℝ) 1 := by
    rw [convexHull_pair_intLine]
    norm_num
  obtain ⟨g, U, hU, hg, heq, -⟩ := h _ (pair_mem_faces_intLine 0)
    ⟨1 / 2, space_intLine.ge (mem_univ _)⟩ (by rw [hedge]; norm_num)
  have hev : IntLineTriangulation.bend =ᶠ[𝓝 (1 / 2 : ℝ)] g := by
    filter_upwards [hU, Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)] with y hy hy'
    exact (heq ⟨y, space_intLine.ge (mem_univ y)⟩ ⟨hy, hedge.ge hy'⟩).2.symm
  have h2 : ContDiffAt ℝ 2 IntLineTriangulation.bend (1 / 2) :=
    ((hg.contDiffAt hU).of_le (WithTop.coe_le_coe.2 le_top)).congr_of_eventuallyEq hev
  have h1 := ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
    (differentiableAt_const (1 : ℝ))
  rw [show (fun y => fderiv ℝ IntLineTriangulation.bend y 1) = fun y => 1 + 2 * |y - 1 / 2| from
    funext fun y => (IntLineTriangulation.hasDerivAt_bend y).deriv] at h1
  have h3 : DifferentiableAt ℝ (fun y : ℝ => 1 + 2 * |y - 1 / 2|) (0 + 1 / 2) := by
    rwa [zero_add]
  have h4 := ((h3.comp (f := fun y : ℝ => y + 1 / 2) 0 (by fun_prop)).sub_const 1).const_mul
    (1 / 2)
  refine not_differentiableAt_abs_zero (h4.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
  simp

/-- For combinatorial manifolds and smooth manifolds, smooth triangulations are the piecewise
differentiable homeomorphisms. -/
theorem isPiecewiseDifferentiableHomeomorphism_iff {G H M E : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (I : ModelWithCorners ℝ G H) [IsManifold I ∞ M]
    (K : Geometry.SimplicialComplex ℝ E) (n : ℕ) (φ : K.space ≃ₜ M) :
    K.IsPiecewiseDifferentiableHomeomorphism n I φ ↔
      (open scoped Classical in K.IsCombinatorialManifold n) ∧
        ∃ e : K.Polyhedron ≃ₜ M, (∀ x, e x = φ x) ∧
          (⟨K, e⟩ : SpaceTriangulation M E).IsSmooth I := by
  constructor
  · rintro ⟨hK, h⟩
    obtain ⟨e, he⟩ := LocallyFiniteSanity.nonempty_homeomorph_space K hK.1
    have hφ : (fun x : K.space => φ (e x)) = φ := funext fun x => congrArg φ (he x)
    rw [← hφ] at h
    exact ⟨hK, e.trans φ, congrFun hφ, h⟩
  · rintro ⟨hK, e, he, h⟩
    exact ⟨hK, (funext he : (fun x : K.space => e x) = φ) ▸ h⟩

/-! ### Compatible smooth structures -/

/-- The smooth structure is compatible with each of its smooth triangulations. -/
theorem isCompatibleSmoothing_of_isSmooth {G H M E : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ G H}
    {T : SpaceTriangulation M E} (h : T.IsSmooth I) : T.IsCompatibleSmoothing I := by
  refine ⟨E, inferInstance, inferInstance, T, h, ?_⟩
  have heq : (T.homeo.toEquiv.trans T.homeo.symm.toEquiv :
      T.complex.space ≃ T.complex.space) = Equiv.refl _ :=
    Equiv.ext fun x => T.homeo.symm_apply_apply x
  exact (congrArg (IsPLHomeomorphism (K := T.complex) (L := T.complex)) heq).mpr
    (LocallyFiniteSanity.isPLHomeomorphism_refl T.complex)

/-- The kink inside an edge is compatible, though not smooth: it becomes smooth on the
subdivision by the half-integers. -/
theorem isCompatibleSmoothing_kink_half :
    (IntLineTriangulation.triangulation (kink (1 / 2))).IsCompatibleSmoothing 𝓘(ℝ, ℝ) := by
  refine ⟨ℝ, inferInstance, inferInstance, halfTriangulation (kink (1 / 2)), isSmooth_kink_half, ?_⟩
  have heq : ((IntLineTriangulation.triangulation (kink (1 / 2))).homeo.toEquiv.trans
      (halfTriangulation (kink (1 / 2))).homeo.symm.toEquiv : intLine.space ≃ halfLine.space) =
      (Equiv.setCongr isSubdivisionOf_halfLine.1).symm := by
    refine Equiv.ext fun x => ?_
    show (halfTriangulation (kink (1 / 2))).homeo.symm
      ((IntLineTriangulation.triangulation (kink (1 / 2))).homeo x) = _
    exact (halfTriangulation (kink (1 / 2))).homeo.injective
      ((Homeomorph.apply_symm_apply _ _).trans rfl)
  exact (congrArg (IsPLHomeomorphism (K := intLine) (L := halfLine)) heq).mpr
    (LocallyFiniteSanity.isPLHomeomorphism_symm
      (LocallyFiniteSanity.isPLHomeomorphism_of_isSubdivisionOf isSubdivisionOf_halfLine))

/-- The cube is not compatible with the smooth structure of the line: near `0` a piecewise linear
reparametrisation followed by an immersion has nonzero derivative, and the cube has none. -/
theorem not_isCompatibleSmoothing_cube :
    ¬ (IntLineTriangulation.triangulation IntLineTriangulation.cube).IsCompatibleSmoothing
      𝓘(ℝ, ℝ) := by
  rintro ⟨F, _, _, S, hS, ⟨R, hR, hR1, hR2, hR3⟩, -⟩
  set e := (IntLineTriangulation.triangulation IntLineTriangulation.cube).homeo.toEquiv.trans
    S.homeo.symm.toEquiv with he
  -- The edge `[0, 1]` holds finitely many simplices of `R`; one is an edge ending at `0`.
  have hR1' := (PiecewiseLinearMapSanity.isSimplexwiseLinear_setCongr_iff hR).1 hR1
  have hfin := hR2 _ (pair_mem_faces_intLine 0)
  set I : Set ℝ := convexHull ℝ (({((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ) + 1} : Finset ℝ) : Set ℝ) with hI
  have hI' : I = Icc 0 1 := by rw [hI, convexHull_pair_intLine]; norm_num
  have hclosed : IsClosed (⋃ r ∈ {r ∈ R.faces | convexHull ℝ (r : Set ℝ) ⊆ I ∧
      (0 : ℝ) ∉ convexHull ℝ (r : Set ℝ)}, convexHull ℝ (r : Set ℝ)) :=
    Set.Finite.isClosed_biUnion (hfin.subset fun r hr => ⟨hr.1, hr.2.1⟩)
      fun r _ => (r.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl 0 (by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun r hr h0 => hr.2.2 h0)
  obtain ⟨r, hr, hur, hrI⟩ := PiecewiseLinearMapSanity.exists_face_subset_of_mem hR hR1'
    (pair_mem_faces_intLine 0) (x := min (δ / 2) 1)
    (hI'.ge ⟨by positivity, min_le_right _ _⟩)
  have hu : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
  have h0r : (0 : ℝ) ∈ convexHull ℝ (r : Set ℝ) := by
    by_contra h0
    refine hball (show min (δ / 2) 1 ∈ Metric.ball (0 : ℝ) δ from ?_) ?_
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hu]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · exact mem_biUnion (x := r) ⟨hr, hrI, h0⟩ hur
  obtain ⟨t, ht, a, ha⟩ := hR3 r hr
  set u := min (δ / 2) 1 with hudef
  have hseg : ∀ x ∈ Icc (0 : ℝ) u, x ∈ convexHull ℝ (r : Set ℝ) := fun x hx =>
    (convex_convexHull ℝ _).segment_subset h0r hur (by rw [segment_eq_Icc hu.le]; exact hx)
  have hval : ∀ x (hx : x ∈ Icc (0 : ℝ) u), ∃ y : S.complex.space,
      (y : F) = a x ∧ (y : F) ∈ convexHull ℝ (t : Set F) ∧ S.homeo y = x ^ 3 := by
    intro x hx
    obtain ⟨h1, h2⟩ := ha ⟨x, R.convexHull_subset_space hr (hseg x hx)⟩ (hseg x hx)
    refine ⟨_, h1, h1 ▸ h2, ?_⟩
    exact (S.homeo.apply_symm_apply _).trans (by rfl)
  obtain ⟨y₀, hy₀, hy₀t, hy₀v⟩ := hval 0 ⟨le_rfl, hu.le⟩
  obtain ⟨y₁, hy₁, hy₁t, hy₁v⟩ := hval u ⟨hu.le, le_rfl⟩
  obtain ⟨g, U, hU, hg, heq, hinj⟩ := hS t ht y₀ hy₀t
  -- Along the segment, the curve `x ↦ g (a x)` is the cube.
  set v : F := a.linear 1 with hv
  have hlin : ∀ x : ℝ, a x = (y₀ : F) + x • v := fun x => by
    rw [hy₀, hv, ← map_smul, smul_eq_mul, mul_one]
    simpa [add_comm] using (congrFun a.decomp x)
  have hd : HasFDerivAt g (fderiv ℝ g y₀) y₀ :=
    ((hg.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun x : ℝ => (y₀ : F) + x • v) v 0 := by
    simpa using (HasDerivAt.smul_const (hasDerivAt_id' (0 : ℝ)) v).const_add (y₀ : F)
  have h1 : HasDerivWithinAt (fun x : ℝ => g ((y₀ : F) + x • v)) ((fderiv ℝ g y₀) v) (Icc 0 u) 0 :=
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hd) hline).hasDerivWithinAt
  have hagree : ∀ x ∈ Icc (0 : ℝ) u, (y₀ : F) + x • v ∈ U → g ((y₀ : F) + x • v) = x ^ 3 := by
    intro x hx hxU
    obtain ⟨y, hy, hyt, hyv⟩ := hval x hx
    have := (heq y ⟨by rw [hy, hlin]; exact hxU, hyt⟩).2
    rw [hy, hlin] at this
    simpa [hyv, chartAt_self_eq] using this
  have h2 : HasDerivWithinAt (fun x : ℝ => g ((y₀ : F) + x • v)) 0 (Icc 0 u) 0 := by
    refine ((hasDerivAt_pow 3 (0 : ℝ)).hasDerivWithinAt.congr_deriv (by simp)).congr_of_eventuallyEq
      ?_ (hagree 0 ⟨le_rfl, hu.le⟩ (by simpa using mem_of_mem_nhds hU))
    have hpre : (fun x : ℝ => (y₀ : F) + x • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hline.continuousAt.preimage_mem_nhds (by simpa using hU)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hpre] with x hx hxU
    exact hagree x hx hxU
  have h3 := (uniqueDiffOn_Icc hu 0 ⟨le_rfl, hu.le⟩).eq_deriv _ h1 h2
  have hvs : v ∈ vectorSpan ℝ (t : Set F) := by
    have h4 : (y₁ : F) - y₀ ∈ vectorSpan ℝ (t : Set F) := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ hy₁t)
        (convexHull_subset_affineSpan _ hy₀t)
    rw [hy₁, hlin, add_sub_cancel_left] at h4
    exact (Submodule.smul_mem_iff _ hu.ne').1 h4
  have hv0 : v = 0 := hinj v hvs h3
  have hyeq : y₀ = y₁ := Subtype.ext (by rw [hy₁, hlin, hv0, smul_zero, add_zero])
  rw [hyeq, hy₁v] at hy₀v
  simp [hu.ne'] at hy₀v

/-! ### A compact closed example -/

/-- The two-sphere has dimension two inside three-space. -/
local instance fact_finrank_three : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Radial projection of the octahedron triangulates the unit sphere smoothly, so the smooth
structure of the sphere is compatible with it: a closed surface with a Whitehead triangulation. -/
theorem exists_isSmooth_octahedron :
    ∃ T : SpaceTriangulation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (EuclideanSpace ℝ (Fin 3)),
      T.complex = LocallyFiniteSanity.octahedron ∧ T.IsSmooth (𝓡 2) ∧
        T.IsCompatibleSmoothing (𝓡 2) := by
  obtain ⟨T, hT, hval⟩ := LocallyFiniteSanity.exists_triangulation_sphere
  suffices h : T.IsSmooth (𝓡 2) from ⟨T, hT, h, isCompatibleSmoothing_of_isSmooth h⟩
  intro s hs x hx
  rw [hT] at hs
  obtain ⟨-, ε, hε⟩ := hs
  let P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => ‖y‖⁻¹ • y
  set p := T.homeo x with hp
  have hx0 : (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h => by
    have := LocallyFiniteSanity.mem_space_octahedron.1
      (show (x : EuclideanSpace ℝ (Fin 3)) ∈ LocallyFiniteSanity.octahedron.space from hT ▸ x.2)
    simp [h] at this
  have hPx : P x = p := (hval x).symm
  have hp1 : ‖((-p : Metric.sphere _ _) : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    norm_eq_of_mem_sphere _
  let U₃ := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-p))).repr
  let a : EuclideanSpace ℝ (Fin 3) := ((-p : Metric.sphere _ _) : EuclideanSpace ℝ (Fin 3))
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun y =>
    U₃ (stereoToFun a (P y))
  let W : Set (EuclideanSpace ℝ (Fin 3)) := {y | y ≠ 0 ∧ innerSL ℝ a (P y) ≠ 1}
  have hP : ContDiffOn ℝ ∞ P {y | y ≠ 0} := fun y hy =>
    (((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id).contDiffWithinAt
  have hW : IsOpen W :=
    hP.continuousOn.isOpen_inter_preimage isOpen_ne (t := {z | innerSL ℝ a z ≠ 1})
      (isOpen_ne.preimage (innerSL ℝ a).continuous)
  have hxW : (x : EuclideanSpace ℝ (Fin 3)) ∈ W := by
    refine ⟨hx0, ?_⟩
    rw [hPx]
    simp only [a, innerSL_apply_apply, coe_neg_sphere, inner_neg_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere p]
    norm_num
  have hg : ContDiffOn ℝ ∞ g W :=
    U₃.contDiff.comp_contDiffOn
      (contDiffOn_stereoToFun.comp (hP.mono fun _ hy => hy.1) fun _ hy => hy.2)
  refine ⟨g, W, hW.mem_nhds hxW, hg, fun y hy => ?_, fun v hv hgv => ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [extChartAt_source]
      show T.homeo y ∈ (stereographic' 2 (-p)).source
      rw [stereographic'_source]
      intro h
      apply hy.1.2
      rw [show P y = (T.homeo y : EuclideanSpace ℝ (Fin 3)) from (hval y).symm,
        show T.homeo y = -p from h]
      simp only [a, innerSL_apply_apply, real_inner_self_eq_norm_sq, hp1, one_pow]
    · show U₃ (stereoToFun a (P y)) = _
      rw [show P y = (T.homeo y : EuclideanSpace ℝ (Fin 3)) from (hval y).symm]
      rfl
  · -- the chart is inverted by a smooth map, so the radial projection kills `v` as well
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun w =>
      stereoInvFunAux a (U₃.symm w : EuclideanSpace ℝ (Fin 3))
    have hh : ContDiff ℝ ∞ h :=
      contDiff_stereoInvFunAux.comp
        ((ℝ ∙ a)ᗮ.subtypeL.contDiff.comp U₃.symm.contDiff)
    have hev : (fun y => h (g y)) =ᶠ[𝓝 (x : EuclideanSpace ℝ (Fin 3))] P := by
      filter_upwards [hW.mem_nhds hxW] with y hy
      have hmem : P y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        simp [P, norm_smul, hy.1]
      have hne : P y ≠ a := fun e => hy.2 (by
        rw [e]
        simp only [a, innerSL_apply_apply, real_inner_self_eq_norm_sq, hp1, one_pow])
      have := congrArg Subtype.val (stereo_left_inv hp1 (x := ⟨P y, hmem⟩) hne)
      show stereoInvFunAux a (U₃.symm (U₃ (stereoToFun a (P y))) :
        EuclideanSpace ℝ (Fin 3)) = P y
      rw [LinearIsometryEquiv.symm_apply_apply]
      exact this
    have hgd : DifferentiableAt ℝ g x :=
      (hg.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp)
    have hPv : fderiv ℝ P (x : EuclideanSpace ℝ (Fin 3)) v = 0 := by
      rw [← hev.fderiv_eq, fderiv_fun_comp _ (hh.differentiable (by simp) _) hgd]
      simp [hgv]
    have hnd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖⁻¹) x :=
      ((contDiffAt_norm ℝ hx0).inv (norm_ne_zero_iff.2 hx0) (n := 1)).differentiableAt (by simp)
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖⁻¹ • y) _ v = 0 at hPv
    rw [fderiv_fun_smul hnd differentiableAt_fun_id, fderiv_fun_id] at hPv
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at hPv
    -- so `v` is a multiple of `x`, and the plane of the face does not contain `0`
    set r := fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖⁻¹) (x : EuclideanSpace ℝ (Fin 3)) v
    have hn : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ≠ 0 := norm_ne_zero_iff.2 hx0
    have hvx : v = (-(‖(x : EuclideanSpace ℝ (Fin 3))‖ * r)) • (x : EuclideanSpace ℝ (Fin 3)) := by
      have h2 := congrArg (fun z => ‖(x : EuclideanSpace ℝ (Fin 3))‖ • z) hPv
      simp only [smul_add, smul_smul, mul_inv_cancel₀ hn, one_smul, smul_zero] at h2
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h2
    let ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
      ∑ i, LocallyFiniteSanity.octSign (ε i) • (EuclideanSpace.proj i).toLinearMap
    have hℓs : (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ {z | ℓ z = 1} := fun z hz => by
      obtain ⟨j, rfl⟩ := hε hz
      show ℓ _ = 1
      simp only [ℓ, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        PiLp.proj_apply, LocallyFiniteSanity.octVertex_apply, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      cases ε j <;> simp [LocallyFiniteSanity.octSign]
    have hℓx : ℓ x = 1 :=
      convexHull_min hℓs (convex_hyperplane ℓ.isLinear 1) hx
    have hℓv : ℓ v = 0 := by
      have : vectorSpan ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ≤ LinearMap.ker ℓ := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨z, hz, w, hw, rfl⟩
        simp [show ℓ z = 1 from hℓs hz, show ℓ w = 1 from hℓs hw]
      exact this hv
    rw [hvx, map_smul, hℓx, smul_eq_mul, mul_one] at hℓv
    rw [hvx, hℓv, zero_smul]

end SpaceTriangulation.SmoothingSanity

end
