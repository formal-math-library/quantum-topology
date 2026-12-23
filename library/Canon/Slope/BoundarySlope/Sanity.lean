import Canon.Slope.BoundarySlope
import Canon.Algebra.Slope
import Canon.Knot.Cable
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Manifold3.SlopeCurve
import Canon.Lemmas.Slope.BoundarySlope
import Canon.Lemmas.Slope.CablingAnnulus
import Canon.Lemmas.Slope.TrefoilAnnulus
import Canon.Lemmas.Slope.TrefoilFibreRatio
import Canon.Lemmas.Slope.TubeIndependence
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Lemmas.Slope.UnknotSlope
import Canon.Lemmas.Slope.UnknotSlopes
import Canon.Manifold3.SlopeCurve

/-!
# Tests for boundary slopes

Slope curves on the boundary torus of a tube: the meridian, the parallel and the straight lines
of the torus with their slopes, the sign ambiguity and the uniqueness of the slope, and sets that
are not slope curves.  Sets that meet the boundary torus in curves of a given slope, in the
coordinates of any tube: the annuli swept out by the straight lines, a surface with two boundary
circles, the cabling annulus of a torus knot `T(p, q)`, of slope `p q`, and sets that meet the
torus otherwise.  Boundary slopes of surfaces, read in a canonical tube: the spanning disc of the
unknot, of slope `0`, a meridional annulus, of slope `1/0`, the cabling annulus of the trefoil,
of slope `6`, tubes and sets for which there is no boundary slope, the slope `0` of a surface
whose boundary is null-homologous, that of the fibre surface of the trefoil, the slope as a linking
number, and the independence of the boundary slope of the tube.  Essential surfaces of a given
boundary slope and boundary slopes of knots: the spanning disc of the unknot, the cabling annulus of
the trefoil, an incompressible annulus of meridional slope in the exterior of the unknot that is not
essential, the boundary slopes of the unknot, of which `0` is the only one, the dependence of a
boundary slope on the ratio only, and its independence of the tube.  Links with the other notions of
slope of the library: the curves of cables, the loops of the peripheral classes, the curves of a
given slope on a torus, and the slopes in `ℚ ∪ {∞}`.
-/

namespace Knot.BoundarySlope.Sanity

open scoped Manifold ContDiff
open Set

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n} {K : Link (𝓡 3) M 1}

/-! ### Slope curves -/

/-- Value: the meridian of a tube has slope `1/0`. -/
theorem meridian_isSlopeCurve (T : Tube L) (i : Fin n) :
    T.IsSlopeCurve i (range (T.meridian i 0)) 1 0 :=
  T.isSlopeCurve_meridian i

/-- Value: the parallel of a tube has slope `0/1`. -/
theorem parallel_isSlopeCurve (T : Tube L) (i : Fin n) :
    T.IsSlopeCurve i (range (T.parallel i 0)) 0 1 :=
  T.isSlopeCurve_parallel i

/-- The meridian has the slopes `1/0` and `(-1)/0` only; in particular it has not the slope
`0/1` of the parallel. -/
theorem meridian_isSlopeCurve_iff (T : Tube L) (i : Fin n) (p q : ℤ) :
    T.IsSlopeCurve i (range (T.meridian i 0)) p q ↔ (p = 1 ∨ p = -1) ∧ q = 0 :=
  T.isSlopeCurve_meridian_iff i

/-- The parallel has the slopes `0/1` and `0/(-1)` only; in particular it has not the slope
`1/0` of the meridian. -/
theorem parallel_isSlopeCurve_iff (T : Tube L) (i : Fin n) (p q : ℤ) :
    T.IsSlopeCurve i (range (T.parallel i 0)) p q ↔ p = 0 ∧ (q = 1 ∨ q = -1) :=
  T.isSlopeCurve_parallel_iff i

/-- Non-example: the meridian is not a curve of slope `0/1`. -/
theorem meridian_not_isSlopeCurve_zero_one (T : Tube L) (i : Fin n) :
    ¬ T.IsSlopeCurve i (range (T.meridian i 0)) 0 1 := fun h => by
  have := (T.isSlopeCurve_meridian_iff i).1 h
  omega

/-- Example: for coprime `p` and `q` the straight line `t ↦ T i (q t + α, e^{i (p t + β)})`,
which goes `q` times along the component and `p` times around it, has slope `p/q`. -/
theorem line_isSlopeCurve (T : Tube L) (i : Fin n) {p q : ℤ} (h : IsCoprime p q) (α β : ℝ) :
    T.IsSlopeCurve i (range fun t : ℝ =>
      T i ((q : ℝ) * t + α, Complex.exp (((p : ℝ) * t + β : ℝ) * Complex.I))) p q :=
  T.isSlopeCurve_line i h α β

/-- Value: the slopes of the straight line with coprime direction `(q, p)` are `p/q` and
`(-p)/(-q)` and no others. -/
theorem line_isSlopeCurve_iff (T : Tube L) (i : Fin n) {p q : ℤ} (h : IsCoprime p q) (α β : ℝ)
    (p' q' : ℤ) :
    T.IsSlopeCurve i (range fun t : ℝ =>
      T i ((q : ℝ) * t + α, Complex.exp (((p : ℝ) * t + β : ℝ) * Complex.I))) p' q' ↔
      (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) :=
  T.isSlopeCurve_line_iff i h α β

/-- The pair `(p, q)` of a slope curve is defined up to a common sign. -/
theorem isSlopeCurve_neg_iff (T : Tube L) (i : Fin n) (C : Set M) (p q : ℤ) :
    T.IsSlopeCurve i C (-p) (-q) ↔ T.IsSlopeCurve i C p q :=
  Tube.isSlopeCurve_neg_iff

/-- The slope of a curve is unique: in a Hausdorff manifold two pairs for the same curve are
equal or opposite. -/
theorem isSlopeCurve_unique [T2Space M] (T : Tube L) (i : Fin n) (C : Set M) (p q p' q' : ℤ)
    (h : T.IsSlopeCurve i C p q) (h' : T.IsSlopeCurve i C p' q') :
    (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) :=
  h.eq_or_eq_neg h'

/-- The two integers of a slope are coprime. -/
theorem isCoprime_of_isSlopeCurve (T : Tube L) (i : Fin n) (C : Set M) (p q : ℤ)
    (h : T.IsSlopeCurve i C p q) : IsCoprime p q :=
  h.isCoprime

/-- Non-example: no curve has slope `0/0`. -/
theorem not_isSlopeCurve_zero_zero (T : Tube L) (i : Fin n) (C : Set M) :
    ¬ T.IsSlopeCurve i C 0 0 := fun h =>
  not_isCoprime_zero_zero h.isCoprime

/-- A slope curve is a compact connected subset of the boundary torus. -/
theorem isSlopeCurve_subset (T : Tube L) (i : Fin n) (C : Set M) (p q : ℤ)
    (h : T.IsSlopeCurve i C p q) : C ⊆ T.boundaryTorus i ∧ IsCompact C ∧ IsConnected C :=
  ⟨h.subset_boundaryTorus, h.isCompact, h.isConnected⟩

/-- Non-example: a point is not a slope curve. -/
theorem not_isSlopeCurve_singleton (T : Tube L) (i : Fin n) (x : M) (p q : ℤ) :
    ¬ T.IsSlopeCurve i {x} p q :=
  T.not_isSlopeCurve_singleton i x p q

/-- Non-example: the union of the meridian and the parallel, two circles crossing in one point,
is not a slope curve: a slope curve is a simple closed curve. -/
theorem not_isSlopeCurve_meridian_union_parallel (T : Tube L) (i : Fin n) (p q : ℤ) :
    ¬ T.IsSlopeCurve i (range (T.meridian i 0) ∪ range (T.parallel i 0)) p q :=
  T.not_isSlopeCurve_meridian_union_parallel i p q

/-- Non-example: the circles of the boundary of a surface with a boundary slope are simple, so
none of them is the union of the meridian and the parallel, although that union is the image of
a loop that turns once in each direction. -/
theorem hasBoundarySlope_component_ne_meridian_union_parallel [IsManifold (𝓡 3) ∞ M] (T : Tube K)
    (p q : ℤ) :
    ¬ T.IsSlopeCurve 0 (range (T.meridian 0 0) ∪ range (T.parallel 0 0)) p q ∧
      ∀ (o : Manifold.Orientation (𝓡 3) M) (S : Set ↥T.exterior), T.HasBoundarySlope o S p q →
        ∀ x ∈ Subtype.val '' S ∩ T.boundaryTorus 0,
          connectedComponentIn (Subtype.val '' S ∩ T.boundaryTorus 0) x ≠
            range (T.meridian 0 0) ∪ range (T.parallel 0 0) :=
  ⟨T.not_isSlopeCurve_meridian_union_parallel 0 p q, fun _ _ h x hx e =>
    T.not_isSlopeCurve_meridian_union_parallel 0 p q (e ▸ h.2.2.2.2 x hx)⟩

/-! ### Sets that meet the boundary torus in curves of a given slope -/

/-- The annulus swept out in the exterior by the straight line of direction `(q, p)` on the
boundary torus: the points `T 0 (q t, r e^{i p t})` with `r ≥ 1`.  For `(p, q) = (1, 0)` it is
the part outside the tube of the plane of a meridian disc, for `(p, q) = (0, 1)` the band
`T 0 (t, r)`, `r ≥ 1`, along the knot. -/
def lineAnnulus (T : Tube K) (p q : ℤ) : Set M :=
  (fun x : ℝ × ℝ => T 0 ((q : ℝ) * x.1 + 0,
    (x.2 : ℂ) * Complex.exp (((p : ℝ) * x.1 + 0 : ℝ) * Complex.I))) '' {x | 1 ≤ x.2}

/-- The annulus of the line of direction `(q, p)` meets the boundary torus in that line. -/
theorem lineAnnulus_inter (T : Tube K) (p q : ℤ) :
    lineAnnulus T p q ∩ T.boundaryTorus 0 = range fun t : ℝ =>
      T 0 ((q : ℝ) * t + 0, Complex.exp (((p : ℝ) * t + 0 : ℝ) * Complex.I)) := by
  ext x
  constructor
  · rintro ⟨⟨⟨t, r⟩, hr, rfl⟩, hx⟩
    have hr' : (1 : ℝ) ≤ r := hr
    have h1 := (T.apply_mem_boundaryTorus_iff.1 hx).2
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)] at h1
    have h1' : r = 1 := h1
    refine ⟨t, ?_⟩
    simp only [h1', Complex.ofReal_one, one_mul]
  · rintro ⟨t, rfl⟩
    refine ⟨⟨(t, 1), le_refl (1 : ℝ), ?_⟩, T.torus_apply_mem_boundaryTorus 0 _ _⟩
    simp only [Complex.ofReal_one, one_mul]

/-- Example: for coprime `p` and `q` the annulus of the line of direction `(q, p)` meets the
boundary torus in a curve of slope `p/q`; the part outside the tube of the plane of a meridian
disc meets it in a curve of slope `1/0`, and the band along the knot in a curve of slope
`0/1`. -/
theorem lineAnnulus_hasSlopeCurves (T : Tube K) {p q : ℤ} (h : IsCoprime p q) :
    T.HasSlopeCurves (lineAnnulus T p q) p q :=
  Tube.hasSlopeCurves_of_inter_eq (lineAnnulus_inter T p q) (T.isSlopeCurve_line 0 h 0 0)

/-- Value: the slope of the boundary curve of the annulus of the line of direction `(q, p)` is
`p/q` and no other. -/
theorem lineAnnulus_hasSlopeCurves_iff (T : Tube K) {p q : ℤ} (h : IsCoprime p q)
    (p' q' : ℤ) :
    T.HasSlopeCurves (lineAnnulus T p q) p' q' ↔ (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) := by
  constructor
  · rintro ⟨⟨x, hx⟩, h2⟩
    have h3 := h2 x hx
    rw [lineAnnulus_inter] at h3 hx
    rw [(T.isSlopeCurve_line 0 h 0 0).isConnected.isPreconnected.connectedComponentIn hx] at h3
    exact (T.isSlopeCurve_line_iff 0 h 0 0).1 h3
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact lineAnnulus_hasSlopeCurves T h
    · exact (lineAnnulus_hasSlopeCurves T h).neg

/-- Example with two boundary circles: the two bands `T 0 (t, r)` with `r ≥ 1` and with
`r ≤ -1` form a surface that meets the boundary torus in two curves of slope `0/1`, the
parallels `t ↦ T 0 (t, 1)` and `t ↦ T 0 (t, -1)`. -/
theorem twoBands_hasSlopeCurves [T2Space M] (T : Tube K) :
    T.HasSlopeCurves (T 0 '' (univ ×ˢ {w : ℂ | w.im = 0 ∧ 1 ≤ |w.re|})) 0 1 := by
  have hC := T.isSlopeCurve_line 0 (isCoprime_one_right : IsCoprime (0 : ℤ) 1) 0 0
  have hC' := T.isSlopeCurve_line 0 (isCoprime_one_right : IsCoprime (0 : ℤ) 1) 0 Real.pi
  refine Tube.hasSlopeCurves_of_inter_eq_union ?_ hC hC' hC.isClosed hC'.isClosed ?_
  · ext x
    constructor
    · rintro ⟨⟨⟨t, w⟩, ⟨-, hw1, hw2⟩, rfl⟩, hx⟩
      have h1 := (T.apply_mem_boundaryTorus_iff.1 hx).2
      have hw : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hw1)
      have h2 : |w.re| = 1 := by
        rw [hw, Complex.norm_real, Real.norm_eq_abs] at h1
        exact h1
      rcases abs_eq (zero_le_one' ℝ) |>.1 h2 with h3 | h3
      · left
        refine ⟨t, ?_⟩
        rw [hw, h3]
        simp
      · right
        refine ⟨t, ?_⟩
        rw [hw, h3]
        simp
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · refine ⟨⟨(t, 1), ⟨mem_univ _, by simp⟩, by simp⟩, ?_⟩
        exact T.torus_apply_mem_boundaryTorus 0 _ _
      · refine ⟨⟨(t, -1), ⟨mem_univ _, by simp⟩, by simp⟩, ?_⟩
        exact T.torus_apply_mem_boundaryTorus 0 _ _
  · rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    obtain ⟨-, m, hm⟩ := (T.torus_apply_eq_iff 0).1 ht
    simp only [Int.cast_zero, zero_mul, zero_add, sub_zero] at hm
    have h3 : Real.pi * 1 = Real.pi * ((2 * m : ℤ) : ℝ) := by
      push_cast
      linear_combination hm
    have h4 : (1 : ℝ) = ((2 * m : ℤ) : ℝ) := mul_left_cancel₀ Real.pi_pos.ne' h3
    have h5 : (1 : ℤ) = 2 * m := by exact_mod_cast h4
    omega

/-- Value: the slope of a curve depends on the framing of the tube.  The half `x₃ = 0`,
`x₂ > 0` of a great sphere, a disc spanned by the great circle of the 3-sphere, meets the
boundary torus of the `k` times twisted tube of the circle in a curve of slope `-k` in the
coordinates of that tube, and of no other slope; in those of the standard tube, which is
zero-framed, the slope is `0`. -/
theorem halfSphere_hasSlopeCurves_iff (k p q : ℤ) :
    (SphereTube.tube k).HasSlopeCurves SphereTube.halfSphere p q ↔
      (p = -k ∧ q = 1) ∨ (p = k ∧ q = -1) :=
  SphereTube.hasSlopeCurves_halfSphere_tube_iff k p q

/-- Value: the Clifford torus, on which the torus knot `T(p, q)` lies, meets the boundary torus
of the tube of the knot twisted `k` times relative to the torus in curves of slope `-k` in the
coordinates of that tube, and of no other slope. -/
theorem cliffordTorus_hasSlopeCurves_iff (p q : ℤ) (h : Int.gcd p q = 1) (k a b : ℤ) :
    (TorusKnotTube.tube p q h k).HasSlopeCurves cliffordTorus a b ↔
      (a = -k ∧ b = 1) ∨ (a = k ∧ b = -1) :=
  TorusKnotTube.hasSlopeCurves_cliffordTorus_iff p q h k a b

/-- Value: the boundary curves of the cabling annulus of the torus knot `T(p, q)`, the part of
the Clifford torus in the exterior of the zero-framed tube of the knot, have slope `p q` and no
other slope. -/
theorem cablingAnnulus_hasSlopeCurves_iff (p q : ℤ) (h : Int.gcd p q = 1) (a b : ℤ) :
    (TorusKnotTube.tube p q h (-(p * q))).HasSlopeCurves
        (Subtype.val '' (Subtype.val ⁻¹' cliffordTorus :
          Set ↥(TorusKnotTube.tube p q h (-(p * q))).exterior)) a b ↔
      (a = p * q ∧ b = 1) ∨ (a = -(p * q) ∧ b = -1) :=
  TorusKnotTube.hasSlopeCurves_cablingAnnulus_iff p q h a b

/-- Value: the sign of a slope.  The boundary curves of the cabling annulus of the trefoil
`T(2, 3)` have slope `6` and not `-6`; those of its mirror image `T(2, -3)` have slope `-6` and
not `6`. -/
theorem cablingAnnulus_trefoil_hasSlopeCurves :
    ((TorusKnotTube.tube 2 3 (by decide) (-(2 * 3))).HasSlopeCurves
        (Subtype.val '' (Subtype.val ⁻¹' cliffordTorus :
          Set ↥(TorusKnotTube.tube 2 3 (by decide) (-(2 * 3))).exterior)) 6 1 ∧
      ¬ (TorusKnotTube.tube 2 3 (by decide) (-(2 * 3))).HasSlopeCurves
        (Subtype.val '' (Subtype.val ⁻¹' cliffordTorus :
          Set ↥(TorusKnotTube.tube 2 3 (by decide) (-(2 * 3))).exterior)) (-6) 1) ∧
    (TorusKnotTube.tube 2 (-3) (by decide) (-(2 * -3))).HasSlopeCurves
        (Subtype.val '' (Subtype.val ⁻¹' cliffordTorus :
          Set ↥(TorusKnotTube.tube 2 (-3) (by decide) (-(2 * -3))).exterior)) (-6) 1 ∧
      ¬ (TorusKnotTube.tube 2 (-3) (by decide) (-(2 * -3))).HasSlopeCurves
        (Subtype.val '' (Subtype.val ⁻¹' cliffordTorus :
          Set ↥(TorusKnotTube.tube 2 (-3) (by decide) (-(2 * -3))).exterior)) 6 1 := by
  simp only [TorusKnotTube.hasSlopeCurves_cablingAnnulus_iff]
  norm_num

/-- Whether a set meets the boundary torus in curves of a given slope depends only on its
intersection with the boundary torus. -/
theorem hasSlopeCurves_inter_iff (T : Tube K) (S : Set M) (p q : ℤ) :
    T.HasSlopeCurves (S ∩ T.boundaryTorus 0) p q ↔ T.HasSlopeCurves S p q :=
  T.hasSlopeCurves_inter_iff S p q

/-- The pair `(p, q)` of the slope of the curves is defined up to a common sign. -/
theorem hasSlopeCurves_neg_iff (T : Tube K) (S : Set M) (p q : ℤ) :
    T.HasSlopeCurves S (-p) (-q) ↔ T.HasSlopeCurves S p q :=
  Tube.hasSlopeCurves_neg_iff

/-- The curves in which a set meets the boundary torus have at most one slope: in a Hausdorff
manifold two pairs for the same set are equal or opposite. -/
theorem hasSlopeCurves_unique [T2Space M] (T : Tube K) (S : Set M) (p q p' q' : ℤ)
    (h : T.HasSlopeCurves S p q) (h' : T.HasSlopeCurves S p' q') :
    (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) :=
  h.eq_or_eq_neg h'

/-- The two integers of the slope of the curves are coprime; in particular `0/0` is not a
slope. -/
theorem isCoprime_of_hasSlopeCurves (T : Tube K) (S : Set M) (p q : ℤ)
    (h : T.HasSlopeCurves S p q) : IsCoprime p q :=
  h.isCoprime

/-- Non-example: the empty set does not meet the boundary torus in curves of a slope. -/
theorem not_hasSlopeCurves_empty (T : Tube K) (p q : ℤ) : ¬ T.HasSlopeCurves ∅ p q := by
  rintro ⟨⟨x, hx⟩, -⟩
  exact hx.1

/-- Non-example: a set that does not meet the boundary torus, such as a closed surface in the
interior of the exterior, does not meet it in curves of a slope. -/
theorem not_hasSlopeCurves_of_inter_eq_empty (T : Tube K) (S : Set M) (p q : ℤ)
    (hS : S ∩ T.boundaryTorus 0 = ∅) : ¬ T.HasSlopeCurves S p q := by
  rintro ⟨h, -⟩
  rw [hS] at h
  exact Set.not_nonempty_empty h

/-- Non-example: a set whose boundary circles cross, the union of the meridian and the
parallel, does not meet the boundary torus in curves of a slope. -/
theorem not_hasSlopeCurves_meridian_union_parallel (T : Tube K) (p q : ℤ) :
    ¬ T.HasSlopeCurves (range (T.meridian 0 0) ∪ range (T.parallel 0 0)) p q := by
  have hsub : range (T.meridian 0 0) ∪ range (T.parallel 0 0) ⊆ T.boundaryTorus 0 :=
    union_subset (T.isSlopeCurve_meridian 0).subset_boundaryTorus
      (T.isSlopeCurve_parallel 0).subset_boundaryTorus
  have hconn : IsPreconnected (range (T.meridian 0 0) ∪ range (T.parallel 0 0)) := by
    refine IsPreconnected.union (T 0 (0, 1)) ⟨0, ?_⟩ ⟨0, rfl⟩
      (T.isSlopeCurve_meridian 0).isConnected.isPreconnected
      (T.isSlopeCurve_parallel 0).isConnected.isPreconnected
    show T 0 (0, Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) = T 0 (0, 1)
    simp
  rintro ⟨⟨x, hx⟩, h2⟩
  have h3 := h2 x hx
  rw [inter_eq_left.2 hsub] at h3 hx
  rw [hconn.connectedComponentIn hx] at h3
  exact T.not_isSlopeCurve_meridian_union_parallel 0 p q h3

/-- Non-example: the boundary must consist of circles of the given slope only.  The parallel
together with a further point of the boundary torus does not meet the boundary torus in curves
of a slope, although one of the two components is a curve of slope `0/1`. -/
theorem not_hasSlopeCurves_parallel_union_point [T2Space M] (T : Tube K) (p q : ℤ) :
    ¬ T.HasSlopeCurves (range (T.parallel 0 0) ∪ {T 0 (0, -1)}) p q := by
  have hpar := T.isSlopeCurve_parallel 0
  have hmem : T 0 (0, -1) ∈ T.boundaryTorus 0 :=
    T.apply_mem_boundaryTorus_iff.2 ⟨rfl, by simp⟩
  have hsub : range (T.parallel 0 0) ∪ {T 0 (0, -1)} ⊆ T.boundaryTorus 0 :=
    union_subset hpar.subset_boundaryTorus (singleton_subset_iff.2 hmem)
  have hdisj : Disjoint ({T 0 (0, -1)} : Set M) (range (T.parallel 0 0)) := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨t, ht⟩
    have h1 : (1 : ℂ) = -1 := (T.injective ht).2.1
    norm_num at h1
  rintro ⟨-, h2⟩
  have h3 := h2 (T 0 (0, -1)) ⟨Or.inr rfl, hmem⟩
  rw [inter_eq_left.2 hsub, union_comm,
    SlopeCurve.connectedComponentIn_union_of_disjoint isClosed_singleton hpar.isClosed hdisj
      isPreconnected_singleton rfl] at h3
  exact T.not_isSlopeCurve_singleton 0 _ p q h3

/-! ### Boundary slopes of surfaces -/

section BoundarySlope

variable [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)

/-- Example: the spanning disc of the unknot has boundary slope `0/1` in the exterior of the
standard tube of the great circle of the 3-sphere: its boundary is a longitude. -/
theorem spanningDisc_hasBoundarySlope :
    (SphereTube.tube 0).HasBoundarySlope (Manifold.sphereOrientation 3)
      SphereTube.spanningDisc 0 1 :=
  SphereTube.hasBoundarySlope_spanningDisc

/-- Value: the spanning disc of the unknot has the boundary slopes `0/1` and `0/(-1)` and no
others; in particular it has not the slope `1/0` of the meridian. -/
theorem spanningDisc_hasBoundarySlope_iff (p q : ℤ) :
    (SphereTube.tube 0).HasBoundarySlope (Manifold.sphereOrientation 3)
      SphereTube.spanningDisc p q ↔ p = 0 ∧ (q = 1 ∨ q = -1) :=
  SphereTube.hasBoundarySlope_spanningDisc_iff p q

/-- Value: the annulus cut out of the exterior of the unknot by a great 2-sphere that crosses
the great circle has boundary slope `1/0`, the slope of the meridian, and no other slope.  Its
boundary consists of two meridians. -/
theorem meridionalAnnulus_hasBoundarySlope_iff (p q : ℤ) :
    (SphereTube.tube 0).HasBoundarySlope (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' SphereTube.crossSphere) p q ↔ (p = 1 ∨ p = -1) ∧ q = 0 :=
  SphereTube.hasBoundarySlope_crossSphere_iff p q

/-- Value: the cabling annulus of the trefoil `T(2, 3)`, the part of the Clifford torus in the
exterior of the zero-framed tube of the knot, has boundary slope `6/1`, and no other slope; in
particular it has not the slope `-6`. -/
theorem trefoil_cablingAnnulus_hasBoundarySlope_iff (h : Int.gcd 2 3 = 1) (a b : ℤ) :
    (TorusKnotTube.tube 2 3 h (-(2 * 3))).HasBoundarySlope (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' cliffordTorus) a b ↔ (a = 6 ∧ b = 1) ∨ (a = -6 ∧ b = -1) := by
  have h1 : TopManifold.IsProperSubmanifold 3 2 (Subtype.val ⁻¹' cliffordTorus :
      Set ↥(TorusKnotTube.tube 2 3 h (-(2 * 3))).exterior) :=
    (TorusKnotTube.isEssentialSurface_cliffordAnnulus_two_three h).1
  rw [TorusKnotTube.hasBoundarySlope_cablingAnnulus_iff 2 3 h a b]
  simp only [h1, true_and]
  norm_num

/-- The slope is read in the coordinates of a canonical tube: in the exterior of a tube that is
zero-framed and preserves orientation, a properly embedded surface has boundary slope `p/q`
exactly when it meets the boundary torus in curves of slope `p/q` in the coordinates of the
tube. -/
theorem hasBoundarySlope_iff_hasSlopeCurves (T : Tube K) (hT : T.IsZeroFramed)
    (hT' : T.PreservesOrientation o) (S : Set ↥T.exterior)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (p q : ℤ) :
    T.HasBoundarySlope o S p q ↔ T.HasSlopeCurves (Subtype.val '' S) p q :=
  ⟨fun h => h.hasSlopeCurves, fun h => ⟨hT, hT', hS, h⟩⟩

/-- Non-example: slopes are read in zero-framed tubes.  In the exterior of a tube of the great
circle with a non-zero number `k` of twists no surface has a boundary slope, although the
spanning disc meets the boundary torus of that tube in a curve of slope `-k` in its coordinates
(`halfSphere_hasSlopeCurves_iff`). -/
theorem not_hasBoundarySlope_twisted_tube (k : ℤ) (hk : k ≠ 0)
    (S : Set ↥(SphereTube.tube k).exterior) (p q : ℤ) :
    ¬ (SphereTube.tube k).HasBoundarySlope (Manifold.sphereOrientation 3) S p q :=
  SphereTube.not_hasBoundarySlope_tube hk S p q

/-- Non-example: slopes are read in tubes that preserve orientation.  In the exterior of the
conjugate `(t, w) ↦ T 0 (t, conj w)` of a standard tube of the great circle, which reverses
orientation, no surface has a boundary slope. -/
theorem not_hasBoundarySlope_conj_tube (k : ℤ) (S : Set ↥(SphereTube.tube k).conj.exterior)
    (p q : ℤ) :
    ¬ (SphereTube.tube k).conj.HasBoundarySlope (Manifold.sphereOrientation 3) S p q :=
  SphereTube.not_hasBoundarySlope_conj_tube k S p q

/-- Non-example: a surface that is not properly embedded.  The spanning disc of the unknot with
an interior point removed, the point `tube 0 0 (0, 2)`, has no boundary slope, although it
meets the boundary torus as the disc does. -/
theorem not_hasBoundarySlope_punctured_disc (p q : ℤ) :
    ¬ (SphereTube.tube 0).HasBoundarySlope (Manifold.sphereOrientation 3)
      (Subtype.val ⁻¹' (SphereTube.halfSphere \ {SphereTube.tube 0 0 (0, 2)})) p q :=
  SphereTube.not_hasBoundarySlope_punctured p q

/-- Non-example: a surface without boundary, one that does not meet the boundary torus, such as
a closed surface in the interior of the exterior, has no boundary slope. -/
theorem not_hasBoundarySlope_of_inter_eq_empty (T : Tube K) (S : Set ↥T.exterior) (p q : ℤ)
    (hS : S ∩ Subtype.val ⁻¹' T.boundaryTorus 0 = ∅) : ¬ T.HasBoundarySlope o S p q := by
  intro h
  rw [← Set.not_nonempty_iff_eq_empty] at hS
  exact hS h.nonempty_inter

/-- Non-example: the empty set has no boundary slope. -/
theorem not_hasBoundarySlope_empty (T : Tube K) (p q : ℤ) :
    ¬ T.HasBoundarySlope o (∅ : Set ↥T.exterior) p q :=
  not_hasBoundarySlope_of_inter_eq_empty o T ∅ p q (Set.empty_inter _)

/-- The pair `(p, q)` of a boundary slope is defined up to a common sign. -/
theorem hasBoundarySlope_neg_iff (T : Tube K) (S : Set ↥T.exterior) (p q : ℤ) :
    T.HasBoundarySlope o S (-p) (-q) ↔ T.HasBoundarySlope o S p q :=
  Tube.hasBoundarySlope_neg_iff

/-- A surface has at most one boundary slope: in a Hausdorff manifold two pairs for the same
surface are equal or opposite. -/
theorem hasBoundarySlope_unique [T2Space M] (T : Tube K) (S : Set ↥T.exterior) (p q p' q' : ℤ)
    (h : T.HasBoundarySlope o S p q) (h' : T.HasBoundarySlope o S p' q') :
    (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) :=
  h.eq_or_eq_neg h'

/-- The two integers of a boundary slope are coprime; in particular `0/0` is not a boundary
slope. -/
theorem isCoprime_of_hasBoundarySlope (T : Tube K) (S : Set ↥T.exterior) (p q : ℤ)
    (h : T.HasBoundarySlope o S p q) : IsCoprime p q :=
  h.isCoprime

/-- A surface of a given boundary slope is a closed subset of the exterior, and it meets the
boundary torus. -/
theorem isClosed_of_hasBoundarySlope (T : Tube K) (S : Set ↥T.exterior) (p q : ℤ)
    (h : T.HasBoundarySlope o S p q) :
    IsClosed S ∧ (S ∩ Subtype.val ⁻¹' T.boundaryTorus 0).Nonempty :=
  ⟨h.isClosed, h.nonempty_inter⟩

/-- In a compact manifold, such as the 3-sphere of the source, a surface of a given boundary
slope is compact. -/
theorem isCompact_of_hasBoundarySlope [CompactSpace M] (T : Tube K) (S : Set ↥T.exterior)
    (p q : ℤ) (h : T.HasBoundarySlope o S p q) : IsCompact S :=
  h.isCompact

/-- Property: the slope `0` of the source's Seifert surfaces.  A surface of boundary slope `p/q`
in the exterior of a knot of the 3-sphere whose boundary curves are null-homologous in the
complement of the knot, as the boundary of a Seifert surface is, has `p = 0` and `q = ±1`: its
boundary slope is `0`, the slope of the longitude.  A closed curve is null-homologous when the
elements of the fundamental groups of the complement that represent it have trivial class in the
abelianised group; the curves that are null-homotopic in the complement, as the boundary of a
disc is, are of this kind (`FundamentalGroup.RepresentsLoop.eq_one_iff_nullhomotopic`). -/
theorem hasBoundarySlope_zero_of_nullhomologous
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    (S : Set ↥T.exterior) (p q : ℤ)
    (h : T.HasBoundarySlope (Manifold.sphereOrientation 3) S p q)
    (hnull : ∀ c : C(Circle, ↥(Set.range (K 0))ᶜ),
      (∀ z, (c z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        Subtype.val '' S ∩ T.boundaryTorus 0) →
        ∀ (x : ↥(Set.range (K 0))ᶜ) (g : FundamentalGroup ↥(Set.range (K 0))ᶜ x),
          FundamentalGroup.RepresentsLoop g c → Abelianization.of g = 1) :
    p = 0 ∧ (q = 1 ∨ q = -1) := by
  have hp : p = 0 := h.hasSlopeCurves.eq_zero_of_nullhomologous h.isZeroFramed hnull
  have hco := h.isCoprime
  rw [hp] at hco
  exact ⟨hp, Int.isUnit_iff.1 (isCoprime_zero_left.1 hco)⟩

/-- Example: a Seifert surface of a nontrivial knot.  In the exterior of the zero-framed tube of
the trefoil `T(2, 3)` the fibre surface, a torus with one hole, is two-sided and has one boundary
circle and Euler characteristic `-1`.  It has boundary slope `0/1`, and no slope but `0/1` and
`0/(-1)`, which are the same. -/
theorem trefoil_seifertSurface_hasBoundarySlope (h : Int.gcd 2 3 = 1) :
    Manifold3.IsTwoSided (TrefoilAngle.fibre h) ∧
      Surface.numBoundaryComponents ↥(TrefoilAngle.fibre h) = 1 ∧
      AlgebraicTopology.eulerCharacteristic ↥(TrefoilAngle.fibre h) = -1 ∧
      ∀ p q : ℤ, (TrefoilAngle.trefoilTube h).HasBoundarySlope (Manifold.sphereOrientation 3)
        (TrefoilAngle.fibre h) p q ↔ p = 0 ∧ (q = 1 ∨ q = -1) := by
  have h0 : (TrefoilAngle.trefoilTube h).HasBoundarySlope (Manifold.sphereOrientation 3)
      (TrefoilAngle.fibre h) 0 1 :=
    ⟨TorusKnotTube.isZeroFramed_tube 2 3 h, TorusKnotTube.preservesOrientation_tube 2 3 h _,
      TrefoilAngle.isProperSubmanifold_fibre h, Tube.hasSlopeCurves_of_inter_eq
        (TrefoilAngle.fibre_inter_boundaryTorus h)
        ((TrefoilAngle.trefoilTube h).isSlopeCurve_parallel 0)⟩
  refine ⟨TrefoilAngle.isTwoSided_fibre h, TrefoilAngle.numBoundaryComponents_fibre h,
    TrefoilAngle.eulerCharacteristic_fibre h, fun p q => ⟨fun hs => ?_, ?_⟩⟩
  · rcases h0.eq_or_eq_neg hs with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact ⟨hp, Or.inl hq⟩
    · exact ⟨hp, Or.inr hq⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact h0
    · exact h0.neg

/-- Property: the boundary slope is a linking number, as in the proof of the source's Lemma 4.
Let `S` be a surface of boundary slope `a/b` in the exterior of a knot `K` of the 3-sphere, whose
boundary is the curve `t ↦ T 0 (t, e^{ipt})` of the boundary torus, which runs once along the
knot, in its direction.  Then `b = ±1` and the slope `a/b` is the linking number of the knot with
the boundary of the surface: the linking number of the two components of any link `J` made of
the knot and of this curve. -/
theorem hasBoundarySlope_eq_sphereLinkingNumber
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    (S : Set ↥T.exterior) (a b p : ℤ)
    (h : T.HasBoundarySlope (Manifold.sphereOrientation 3) S a b)
    (J : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hJ0 : ∀ t, J 0 t = K 0 t)
    (hJ1 : ∀ t, J 1 t = T 0 (t, Complex.exp (p * t * Complex.I)))
    (hS : Subtype.val '' S ∩ T.boundaryTorus 0 = range (J 1)) :
    (a = J.sphereLinkingNumber 0 1 ∧ b = 1) ∨ (a = -J.sphereLinkingNumber 0 1 ∧ b = -1) := by
  -- the link is the knot with the parallel of the twisted tube
  have hJ : J = (T.twist fun _ => p).corePair 0 := Link.ext fun j t => by
    fin_cases j
    · exact (hJ0 t).trans (Tube.corePair_zero _ 0 t).symm
    · show J 1 t = (T.twist fun _ => p) 0 (t, ((1 : ℕ) : ℂ))
      rw [hJ1, Tube.twist_apply, Nat.cast_one, mul_one]
  have hlk : J.sphereLinkingNumber 0 1 = p := by
    rw [hJ, Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation h.preservesOrientation,
      (T.abelianization_parallel_eq_one_iff 0 (T.parallelLoop 0) fun _ => rfl).1
        (h.isZeroFramed 0), zero_add]
  -- the boundary of the surface is a straight line of the torus
  have hline : range (J 1) = range fun t : ℝ =>
      T 0 (((1 : ℤ) : ℝ) * t + 0, Complex.exp ((((p : ℝ) * t + 0 : ℝ)) * Complex.I)) := by
    congr 1
    funext t
    rw [hJ1]
    congr 2
    · push_cast; ring
    · push_cast
      rw [add_zero]
  obtain ⟨⟨x, hx⟩, hall⟩ := h.hasSlopeCurves
  have hconn : IsPreconnected (Subtype.val '' S ∩ T.boundaryTorus 0) := by
    rw [hS]
    exact isPreconnected_range (J.contMDiff' 1).continuous
  have hc := hall x hx
  rw [hconn.connectedComponentIn hx, hS, hline,
    T.isSlopeCurve_line_iff 0 (isCoprime_one_right : IsCoprime p 1) 0 0] at hc
  rw [hlk]
  exact hc

/-- The boundary that the definition reads is the boundary of the surface.  A surface `S` of a
given boundary slope in the exterior of the tube `T` is a manifold of dimension `2` of its own,
and a point of `S` is a boundary point of this manifold exactly when it lies on the boundary
torus of `T`. -/
theorem boundary_eq_of_hasBoundarySlope [T2Space M] (T : Tube K) (S : Set ↥T.exterior)
    (p q : ℤ) (h : T.HasBoundarySlope o S p q) :
    TopManifold.boundary 2 ↥S =
      {x : ↥S | ((x : ↥T.exterior) : M) ∈ T.boundaryTorus 0} := by
  rw [h.isProperSubmanifold.boundary_subtype, T.boundary_exterior_knot]
  rfl

/-- The boundary slope of a surface does not depend on the parametrization of the tube.  Two
zero-framed tubes of a knot of the 3-sphere that preserve the orientation and have the same
solid torus have the same exterior, and give the same boundary slopes to the surfaces that a
subset of the sphere cuts out of it. -/
theorem hasBoundarySlope_iff_of_solidTorus_eq
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T T' : Tube K)
    (h0 : T.IsZeroFramed) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (h0' : T'.IsZeroFramed) (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3))
    (hsolid : T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1) =
      T' 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1))
    (D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (p q : ℤ) :
    T.HasBoundarySlope (Manifold.sphereOrientation 3) (Subtype.val ⁻¹' D) p q ↔
      T'.HasBoundarySlope (Manifold.sphereOrientation 3) (Subtype.val ⁻¹' D) p q :=
  Tube.hasBoundarySlope_preimage_iff_of_solidTorus_eq h0 hT h0' hT' hsolid D p q

/-- The boundary slope of a surface does not depend on the tube.  The exteriors of two
zero-framed tubes of a knot of the 3-sphere that preserve the orientation are homeomorphic by a
map that carries the surfaces of boundary slope `p/q` to surfaces of boundary slope `p/q`, and
essential surfaces to essential surfaces. -/
theorem exists_homeomorph_exterior_hasBoundarySlope
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T T' : Tube K)
    (h0 : T.IsZeroFramed) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (h0' : T'.IsZeroFramed) (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ e : ↥T.exterior ≃ₜ ↥T'.exterior, ∀ S : Set ↥T.exterior,
      (Manifold3.IsEssentialSurface S → Manifold3.IsEssentialSurface (e '' S)) ∧
        ∀ p q : ℤ, T.HasBoundarySlope (Manifold.sphereOrientation 3) S p q →
          T'.HasBoundarySlope (Manifold.sphereOrientation 3) (e '' S) p q :=
  Tube.exists_homeomorph_exterior_hasBoundarySlope h0 hT h0' hT'

end BoundarySlope

/-! ### Essential surfaces of a given boundary slope -/

section Surface

/-- Example: the spanning disc of the unknot is an essential surface of boundary slope `0/1` in
the exterior of the standard tube of the great circle of the 3-sphere. -/
theorem spanningDisc_isSlopeSurface :
    (SphereTube.tube 0).IsSlopeSurface (Manifold.sphereOrientation 3)
      SphereTube.spanningDisc 0 1 :=
  SphereTube.isSlopeSurface_spanningDisc

/-- Value: the spanning disc of the unknot has the slopes `0/1` and `0/(-1)` and no others; in
particular it has not the slope `1/0` of the meridian. -/
theorem spanningDisc_isSlopeSurface_iff (p q : ℤ) :
    (SphereTube.tube 0).IsSlopeSurface (Manifold.sphereOrientation 3)
      SphereTube.spanningDisc p q ↔ p = 0 ∧ (q = 1 ∨ q = -1) :=
  SphereTube.isSlopeSurface_spanningDisc_iff p q

/-- Non-example: a surface that is not essential.  The annulus cut out of the exterior of the
unknot by a great 2-sphere that crosses the great circle is properly embedded and two-sided, every
loop on it that bounds a disc of the exterior bounds a disc on it, and it has boundary slope
`1/0`; but it is not boundary-incompressible, and it is not an essential surface of a given
boundary slope. -/
theorem meridionalAnnulus_not_isSlopeSurface :
    Manifold3.IsProperlyEmbeddedSurface
        (Subtype.val ⁻¹' SphereTube.crossSphere : Set ↥(SphereTube.tube 0).exterior) ∧
      Manifold3.IsTwoSided
        (Subtype.val ⁻¹' SphereTube.crossSphere : Set ↥(SphereTube.tube 0).exterior) ∧
      Manifold3.IsLoopIncompressible
        (Subtype.val ⁻¹' SphereTube.crossSphere : Set ↥(SphereTube.tube 0).exterior) ∧
      (SphereTube.tube 0).HasBoundarySlope (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' SphereTube.crossSphere) 1 0 ∧
      ∀ p q : ℤ, ¬ (SphereTube.tube 0).IsSlopeSurface (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' SphereTube.crossSphere) p q :=
  ⟨SphereTube.isProperSubmanifold_preimage_crossSphere,
    SphereTube.isTwoSided_preimage_crossSphere,
    SphereTube.isLoopIncompressible_preimage_crossSphere,
    SphereTube.hasBoundarySlope_crossSphere, SphereTube.not_isSlopeSurface_crossSphere⟩

/-- Value: the cabling annulus of the torus knot `T(p, q)` is an essential surface of boundary
slope `a/b` in the exterior of the zero-framed tube exactly when it is an essential surface and
`a/b` is `p q / 1`, written with either sign. -/
theorem cablingAnnulus_isSlopeSurface_iff (p q : ℤ) (h : Int.gcd p q = 1) (a b : ℤ) :
    (TorusKnotTube.tube p q h (-(p * q))).IsSlopeSurface (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' cliffordTorus) a b ↔
      Manifold3.IsEssentialSurface
          (Subtype.val ⁻¹' cliffordTorus :
            Set ↥(TorusKnotTube.tube p q h (-(p * q))).exterior) ∧
        ((a = p * q ∧ b = 1) ∨ (a = -(p * q) ∧ b = -1)) :=
  TorusKnotTube.isSlopeSurface_cablingAnnulus_iff p q h a b

/-- Example: the cabling annulus of the trefoil `T(2, 3)` is an essential surface of boundary
slope `6/1` in the exterior of the zero-framed tube, and of no other slope. -/
theorem trefoil_cablingAnnulus_isSlopeSurface_iff (h : Int.gcd 2 3 = 1) (a b : ℤ) :
    (TorusKnotTube.tube 2 3 h (-(2 * 3))).IsSlopeSurface (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' cliffordTorus) a b ↔ (a = 6 ∧ b = 1) ∨ (a = -6 ∧ b = -1) :=
  TorusKnotTube.isSlopeSurface_cliffordAnnulus_two_three_iff h a b

/-- Value: every essential surface in the exterior of the unknot has boundary slope `0`.  If a
set is an essential surface of boundary slope `p/q` in the exterior of a zero-framed tube of the
great circle that preserves orientation, then `p = 0` and `q = ±1`, whether the surface is
two-sided or one-sided.  In particular no essential surface has the meridional slope `1/0` of
the annulus of `meridionalAnnulus_not_isSlopeSurface`. -/
theorem unknot_isSlopeSurface_slope (T : Tube SphereTube.greatCircle) (S : Set ↥T.exterior)
    (p q : ℤ) (h : T.IsSlopeSurface (Manifold.sphereOrientation 3) S p q) :
    p = 0 ∧ (q = 1 ∨ q = -1) := by
  have hp : p = 0 := SphereTube.eq_zero_of_isSlopeSurface T h
  have hco := h.isCoprime
  rw [hp] at hco
  exact ⟨hp, Int.isUnit_iff.1 (isCoprime_zero_left.1 hco)⟩

end Surface

/-! ### Boundary slopes of knots -/

section Knot

variable [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)

/-- Example: `0` is a boundary slope of the unknot, the slope of its spanning disc. -/
theorem unknot_isBoundarySlope_zero :
    IsBoundarySlope (Manifold.sphereOrientation 3) SphereTube.greatCircle 0 1 :=
  SphereTube.isBoundarySlope_greatCircle_zero_one

/-- Value: the integers of a boundary slope need not be coprime.  The slope `0` of the unknot
is a boundary slope with whatever non-zero denominator it is written, for instance as `0/5`. -/
theorem unknot_isBoundarySlope_zero_iff (b : ℤ) :
    IsBoundarySlope (Manifold.sphereOrientation 3) SphereTube.greatCircle 0 b ↔ b ≠ 0 :=
  ⟨fun h hb => not_isBoundarySlope_zero_zero (hb ▸ h),
    fun hb => SphereTube.isBoundarySlope_greatCircle_zero hb⟩

/-- Value: the boundary slopes of the unknot.  The slope `0` is the only boundary slope of the
unknot: the ratio `a/b` is a boundary slope of the great circle of the 3-sphere exactly when
`a = 0` and `b ≠ 0`. -/
theorem unknot_isBoundarySlope_iff (a b : ℤ) :
    IsBoundarySlope (Manifold.sphereOrientation 3) SphereTube.greatCircle a b ↔ a = 0 ∧ b ≠ 0 :=
  SphereTube.isBoundarySlope_greatCircle_iff a b

/-- The boundary slopes of a knot of the 3-sphere do not depend on the tube in which they are
read: `a/b` is a boundary slope of the knot exactly when `a`, `b` are not both zero and the
exterior of every zero-framed tube that preserves the orientation contains an essential surface
of boundary slope `p/q`, for a coprime pair `(p, q)` proportional to `(a, b)`. -/
theorem isBoundarySlope_iff_forall_tube
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (a b : ℤ) :
    IsBoundarySlope (Manifold.sphereOrientation 3) K a b ↔
      (a ≠ 0 ∨ b ≠ 0) ∧ ∀ T : Tube K, T.IsZeroFramed →
        T.PreservesOrientation (Manifold.sphereOrientation 3) →
          ∃ p q : ℤ, IsCoprime p q ∧ a * q = b * p ∧ ∃ S : Set ↥T.exterior,
            Manifold3.IsEssentialSurface S ∧
              T.HasBoundarySlope (Manifold.sphereOrientation 3) S p q :=
  Knot.isBoundarySlope_iff_forall_tube K a b

/-- Non-example: the meridional slope `1/0` is not a boundary slope of the unknot.  The exterior
of the unknot contains a properly embedded two-sided annulus of boundary slope `1/0` on which
every loop that bounds a disc of the exterior bounds a disc
(`meridionalAnnulus_not_isSlopeSurface`), but that annulus is not essential, and no essential
surface has this slope. -/
theorem unknot_not_isBoundarySlope_meridian :
    ¬ IsBoundarySlope (Manifold.sphereOrientation 3) SphereTube.greatCircle 1 0 := fun h => by
  have h0 := (SphereTube.isBoundarySlope_greatCircle_iff 1 0).1 h
  omega

/-- Non-example: the slope `6`, a boundary slope of the trefoil (`trefoil_isBoundarySlope_six`),
is not a boundary slope of the unknot. -/
theorem unknot_not_isBoundarySlope_six :
    ¬ IsBoundarySlope (Manifold.sphereOrientation 3) SphereTube.greatCircle 6 1 := fun h => by
  have h0 := (SphereTube.isBoundarySlope_greatCircle_iff 6 1).1 h
  omega

/-- Non-example: the pair `(0, 0)`, which has no ratio, is not a boundary slope. -/
theorem not_isBoundarySlope_zero_zero (K : Link (𝓡 3) M 1) : ¬ IsBoundarySlope o K 0 0 :=
  Knot.not_isBoundarySlope_zero_zero

/-- Value: if the cabling annulus of the torus knot `T(p, q)` is an essential surface of the
exterior of the zero-framed tube, then `p q` is a boundary slope of `T(p, q)`. -/
theorem torusKnot_isBoundarySlope_of_isEssentialSurface (p q : ℤ) (h : Int.gcd p q = 1)
    (hS : Manifold3.IsEssentialSurface
      (Subtype.val ⁻¹' cliffordTorus :
        Set ↥(TorusKnotTube.tube p q h (-(p * q))).exterior)) :
    IsBoundarySlope (Manifold.sphereOrientation 3) (torusKnot p q h) (p * q) 1 :=
  TorusKnotTube.isBoundarySlope_torusKnot_of_isEssentialSurface p q h hS

/-- Example: `6` is a boundary slope of the trefoil `T(2, 3)`, the slope of its cabling
annulus. -/
theorem trefoil_isBoundarySlope_six (h : Int.gcd 2 3 = 1) :
    IsBoundarySlope (Manifold.sphereOrientation 3) (torusKnot 2 3 h) 6 1 :=
  TorusKnotTube.isBoundarySlope_torusKnot_two_three h

/-- The slope of an essential surface in the exterior of a knot is a boundary slope of the
knot. -/
theorem isBoundarySlope_of_isSlopeSurface (T : Tube K) (S : Set ↥T.exterior) (p q : ℤ)
    (h : T.IsSlopeSurface o S p q) : IsBoundarySlope o K p q :=
  h.isBoundarySlope

/-- For coprime integers `a` and `b`, the ratio `a/b` is a boundary slope of the knot exactly
when the exterior of the knot contains an essential surface every boundary circle of which has
slope `a/b`. -/
theorem isBoundarySlope_iff_of_isCoprime (K : Link (𝓡 3) M 1) (a b : ℤ) (hab : IsCoprime a b) :
    IsBoundarySlope o K a b ↔
      ∃ (T : Tube K) (S : Set ↥T.exterior), T.IsSlopeSurface o S a b :=
  Knot.isBoundarySlope_iff_of_isCoprime hab

/-- A boundary slope is a ratio: multiplying numerator and denominator by a non-zero integer
does not change it. -/
theorem isBoundarySlope_mul_left_iff (K : Link (𝓡 3) M 1) (a b c : ℤ) (hc : c ≠ 0) :
    IsBoundarySlope o K (c * a) (c * b) ↔ IsBoundarySlope o K a b :=
  Knot.isBoundarySlope_mul_left_iff hc

/-- A boundary slope is a ratio: two pairs of integers, neither of them `(0, 0)`, that are
proportional are boundary slopes together. -/
theorem isBoundarySlope_iff_of_mul_eq (K : Link (𝓡 3) M 1) (a b a' b' : ℤ)
    (hab : a ≠ 0 ∨ b ≠ 0) (hab' : a' ≠ 0 ∨ b' ≠ 0) (h : a * b' = b * a') :
    IsBoundarySlope o K a b ↔ IsBoundarySlope o K a' b' :=
  ⟨fun hs => hs.of_mul_eq h hab', fun hs => hs.of_mul_eq (by linear_combination -h) hab⟩

/-- Changing the signs of numerator and denominator does not change a boundary slope. -/
theorem isBoundarySlope_neg_iff (K : Link (𝓡 3) M 1) (a b : ℤ) :
    IsBoundarySlope o K (-a) (-b) ↔ IsBoundarySlope o K a b :=
  Knot.isBoundarySlope_neg_iff

end Knot

/-! ### Links with other notions of slope -/

/-- Link with `Knot.Tube.IsTorusCurve`, the curves of the cables of a knot: for coprime `p` and
`q`, a knot that runs along the boundary torus of a tube as the curve of type `(p, q)` has for
image a curve of slope `p/q`. -/
theorem isSlopeCurve_of_isTorusCurve
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K) {p q : ℤ}
    (h : IsCoprime p q) (C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hC : T.IsTorusCurve p q C) : T.IsSlopeCurve 0 (range (C 0)) p q := by
  have hr : range (C 0) = range fun t : ℝ =>
      T 0 ((q : ℝ) * t + 0, Complex.exp (((p : ℝ) * t + 0 : ℝ) * Complex.I)) := by
    congr 1
    funext t
    rw [hC t]
    simp
  rw [hr]
  exact T.isSlopeCurve_line 0 h 0 0

/-- Link with `Slope.ofPair`: whether `a/b` is a boundary slope of a knot depends only on the
point `Slope.ofPair a b` of `ℚ ∪ {∞}`. -/
theorem isBoundarySlope_iff_of_ofPair_eq [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (K : Link (𝓡 3) M 1) (a b a' b' : ℤ)
    (hab : a ≠ 0 ∨ b ≠ 0) (hab' : a' ≠ 0 ∨ b' ≠ 0) (h : Slope.ofPair a b = Slope.ofPair a' b') :
    IsBoundarySlope o K a b ↔ IsBoundarySlope o K a' b' := by
  have he : a * b' = b * a' := by
    unfold Slope.ofPair at h
    by_cases hb : b = 0
    · by_cases hb' : b' = 0
      · rw [hb, hb']; ring
      · simp [hb, hb'] at h
    · by_cases hb' : b' = 0
      · simp [hb, hb'] at h
      · simp only [hb, hb', if_false, OnePoint.coe_eq_coe] at h
        have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
        have hbq' : (b' : ℚ) ≠ 0 := by exact_mod_cast hb'
        rw [div_eq_div_iff hbq hbq'] at h
        have h' : ((a * b' : ℤ) : ℚ) = ((b * a' : ℤ) : ℚ) := by
          push_cast
          linear_combination h
        exact_mod_cast h'
  exact ⟨fun hs => hs.of_mul_eq he hab', fun hs => hs.of_mul_eq (by linear_combination -he) hab⟩

/-- Link with `Knot.Tube.torusLoop`, the loop of type `(p, q)` on the boundary torus whose
classes in the group of the link are `Knot.Tube.meridianClass` for `(1, 0)` and
`Knot.Tube.parallelClass` for `(0, 1)`: for coprime `p` and `q` the loop
`s ↦ T i (2π q s, e^{2π i p s})` runs through a curve of slope `p/q`. -/
theorem torusLoop_isSlopeCurve [T2Space M] (T : Tube L) (i : Fin n) {p q : ℤ}
    (h : IsCoprime p q) :
    T.IsSlopeCurve i
      (range fun s : unitInterval => ((T.torusLoop i p q s : L.complement) : M)) p q := by
  have hval : ∀ s : unitInterval, ((T.torusLoop i p q s : L.complement) : M) =
      T i ((q : ℝ) * (2 * Real.pi * s) + 0,
        Complex.exp (((p : ℝ) * (2 * Real.pi * s) + 0 : ℝ) * Complex.I)) := by
    intro s
    show T i (q * (2 * Real.pi * s), Complex.exp (p * (2 * Real.pi * s) * Complex.I)) = _
    congr 2
    · ring
    · push_cast
      ring_nf
  have hr : (range fun s : unitInterval => ((T.torusLoop i p q s : L.complement) : M)) =
      range fun t : ℝ =>
        T i ((q : ℝ) * t + 0, Complex.exp (((p : ℝ) * t + 0 : ℝ) * Complex.I)) := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨2 * Real.pi * s, (hval s).symm⟩
    · rintro ⟨t, rfl⟩
      have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
      have hmem : Int.fract (t / (2 * Real.pi)) ∈ unitInterval :=
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      refine ⟨⟨Int.fract (t / (2 * Real.pi)), hmem⟩, ?_⟩
      have ht : 2 * Real.pi * Int.fract (t / (2 * Real.pi)) =
          t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) := by
        rw [Int.fract]
        field_simp
      refine (hval _).trans ?_
      show T i ((q : ℝ) * (2 * Real.pi * Int.fract (t / (2 * Real.pi))) + 0, _) = _
      rw [ht, T.torus_apply_eq_iff]
      exact ⟨⟨-(q * ⌊t / (2 * Real.pi)⌋), by push_cast; ring⟩,
        ⟨-(p * ⌊t / (2 * Real.pi)⌋), by push_cast; ring⟩⟩
  rw [hr]
  exact T.isSlopeCurve_line i h 0 0

/-- Link with `Manifold3.IsCurveOfSlope`, on the straight lines of the torus.  The tube carries
the torus `Circle × Circle` onto its `i`-th boundary torus by `(u, v) ↦ T i (arg u, v)`.  For
coprime `p` and `q`, the image of the line `u ↦ (u ^ q, u ^ p)` is a curve of slope `p'/q'`
exactly when the line is a curve of slope `α` for the element `α` of the fundamental group of
the torus that winds `q'` times around the first factor and `p'` times around the second. -/
theorem line_isSlopeCurve_iff_isCurveOfSlope (T : Tube L) (i : Fin n) {p q : ℤ}
    (hpq : IsCoprime p q) (p' q' : ℤ) {z w : Circle}
    (α : FundamentalGroup (Circle × Circle) (z, w))
    (hα : FundamentalGroup.torusEquiv z w α = (Multiplicative.ofAdd q', Multiplicative.ofAdd p')) :
    T.IsSlopeCurve i ((fun x : Circle × Circle => T i (Complex.arg (x.1 : ℂ), (x.2 : ℂ))) ''
        range fun u : Circle => (u ^ q, u ^ p)) p' q' ↔
      Manifold3.IsCurveOfSlope α (range fun u : Circle => (u ^ q, u ^ p)) := by
  have hr : ((fun x : Circle × Circle => T i (Complex.arg (x.1 : ℂ), (x.2 : ℂ))) ''
      range fun u : Circle => (u ^ q, u ^ p)) = range fun t : ℝ =>
        T i ((q : ℝ) * t + 0, Complex.exp (((p : ℝ) * t + 0 : ℝ) * Complex.I)) := by
    have key : ∀ t : ℝ, T i (Complex.arg ((Circle.exp t ^ q : Circle) : ℂ),
        ((Circle.exp t ^ p : Circle) : ℂ)) =
        T i ((q : ℝ) * t + 0, Complex.exp (((p : ℝ) * t + 0 : ℝ) * Complex.I)) := by
      intro t
      rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, T.apply_arg_exp, Circle.coe_exp]
      simp
    ext x
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = u := ⟨_, Circle.exp_arg u⟩
      exact ⟨t, (key t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨Circle.exp t, rfl⟩, key t⟩
  rw [hr, T.isSlopeCurve_line_iff i hpq 0 0]
  have h2 := Torus.exists_embedding_range_slopeMap_iff hpq.symm α
  rw [hα] at h2
  refine Iff.trans ?_ (Iff.trans h2.symm ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩)
  · simp only [Prod.mk.injEq, Multiplicative.ofAdd.injective.eq_iff]
    tauto
  · rintro rfl
    rw [map_one] at hα
    have hq' : q' = 0 := by
      have := congrArg (fun x => Multiplicative.toAdd x.1) hα
      simpa using this.symm
    have hp' : p' = 0 := by
      have := congrArg (fun x => Multiplicative.toAdd x.2) hα
      simpa using this.symm
    have h3 := h2.mp h
    simp only [Prod.mk.injEq, Multiplicative.ofAdd.injective.eq_iff, hq', hp'] at h3
    have hq : q = 0 := by rcases h3 with h3 | h3 <;> omega
    have hp : p = 0 := by rcases h3 with h3 | h3 <;> omega
    rw [hp, hq] at hpq
    exact not_isCoprime_zero_zero hpq

end Knot.BoundarySlope.Sanity
