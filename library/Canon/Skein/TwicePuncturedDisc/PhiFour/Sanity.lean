/-
Tests for the curve `Φ₄` on the boundary of the thickened twice-punctured disc and its operator.
-/
import Canon.Skein.TwicePuncturedDisc.PhiFour
import Canon.Skein.TwicePuncturedDisc.ArcBoundaryCurves.Sanity
import Canon.Skein.TwicePuncturedDisc.DegreeSubmodule
import Canon.Skein.TwicePuncturedDisc.Generators.Sanity
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadSpectators
import Canon.Lemmas.Skein.SqrtSignUnion
import Canon.Lemmas.Skein.Threading
import Canon.Lemmas.Skein.TwicePuncturedDisc.LoopInvariants
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourDegree
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourLinear
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourLinking
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourValue.Chebyshev
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiFourValue.Recursion
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlaneFamily

/-!
# Tests for the curve `Φ₄` and its operator

The first part describes the curve `phiFourCurve` in coordinates.  It is the image of the
boundary of a rectangle under a map that is injective there, hence a simple closed curve,
compact and connected; it lies over a circle in the disc that goes around the left hole and
touches the circle of the right hole and the outer circle; it is carried
to itself by the half-turn about the horizontal axis and not by the reflection in the horizontal
plane, so that it is none of the curves `Φ₀`, …, `Φ₃`; and it meets the curves `Φ₀`, `Φ₁`, `Φ₂`,
`Φ₃` in a segment, a segment, the empty set and two points.

The second part is about the operator `phiFour`.  The knot that it inserts is the curve pushed
into the thickened disc, and the shrinking that makes room for it does not change the class of a
link.  The operator sends the unit to the loop `x₁`.  For `A + A⁻¹ = 1` it changes the sign of
the winding character of the left hole and keeps that of the right hole, on every element.  It
does not map the image of `V_N` in the skein algebra into itself.  It commutes with the
multiplication by the loop `x₁`, so that it is linear over the polynomials in `x₁` and sends
`x₁ ^ n` to `x₁ ^ (n + 1)`, which raises the double degree by one.  In `ℝ³` the skein `Φ₄(x₂)`
is a Hopf link, so that the operator is not the multiplication by `x₁`.

The last part computes the operator on all polynomials in `x₁` and `x₂`, over every commutative ring
and for every unit `A`.  It sends `x₂` to `(1 - A⁴) y + A⁻² x₁ x₂`, and the Chebyshev polynomials of
`x₂` to the values in the proof of Lemma 6.6 of the source; the skein `Φ₄(x₂³)` is one of them.
The mirror image of the curve has the values with `A⁻¹` in the place of `A`.  On the whole skein
algebra, the polynomial ring in `x₁`, `x₂` and `y`, the operator raises the double degree by at most
one.
-/

noncomputable section

namespace Skein.TwicePuncturedDisc.PhiFourSanity

open Set Real Metric TopologicalSpace Polynomial TwicePuncturedDiscSanity StandardArcsSanity
  ArcBoundaryCurvesSanity GeneratorsSanity
open scoped Manifold ContDiff

/-! ### The curve in coordinates -/

/-- The circle of radius `5 / 2` about `(-3 / 2, 0)` in coordinates. -/
theorem dist_eq_iff {a b : ℝ} :
    dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[-3 / 2, 0] = 5 / 2 ↔
      (a + 3 / 2) ^ 2 + b ^ 2 = 25 / 4 := by
  rw [dist_euclidean_two, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
  constructor <;> intro h <;> linarith

/-- The curve `Φ₄` in coordinates: the points `(a, b)` of the circle
`(a + 3 / 2)² + b² = 25 / 4` at the height `1` for `b > 0` and at the height `-1` for `b < 0`,
and the vertical segments from the height `-1` to the height `1` over its two points with
`b = 0`.  The circle lies in the disc, so that its points at the heights `1` and `-1` are on the
two faces, and over its points with `b = 0`, which are on the boundary circles of the disc, the
boundary of the thickened disc contains the whole vertical segments. -/
theorem mk_mem_phiFourCurve_iff {a b t : ℝ} :
    ((!₂[a, b] : EuclideanSpace ℝ (Fin 2)), t) ∈ phiFourCurve ↔
      (a + 3 / 2) ^ 2 + b ^ 2 = 25 / 4 ∧
        (0 < b ∧ t = 1 ∨ b < 0 ∧ t = -1 ∨ b = 0 ∧ -1 ≤ t ∧ t ≤ 1) := by
  change ((!₂[a, b] : EuclideanSpace ℝ (Fin 2)), t) ∈
      frontier (twicePuncturedDisc ×ˢ Icc (-1 : ℝ) 1) ∧
    dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[-3 / 2, 0] = 5 / 2 ∧
      (0 < b → t = 1) ∧ (b < 0 → t = -1) ↔ _
  rw [dist_eq_iff, frontier_thickened, mem_union, mem_prod, mem_prod, mk_mem_iff,
    mk_mem_frontier_iff, mem_insert_iff, mem_singleton_iff, mem_Icc]
  constructor
  · rintro ⟨hf, hc, hpos, hneg⟩
    refine ⟨hc, ?_⟩
    rcases lt_trichotomy b 0 with hb | hb | hb
    · exact Or.inr (Or.inl ⟨hb, hneg hb⟩)
    · refine Or.inr (Or.inr ⟨hb, ?_⟩)
      rcases hf with ⟨-, rfl | rfl⟩ | ⟨-, ht⟩
      · norm_num
      · norm_num
      · exact ht
    · exact Or.inl ⟨hb, hpos hb⟩
  · rintro ⟨hc, h⟩
    have hD : a ^ 2 + b ^ 2 ≤ 16 ∧ 1 ≤ (a + 2) ^ 2 + b ^ 2 ∧ 1 ≤ (a - 2) ^ 2 + b ^ 2 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg b, sq_nonneg (a + 4), sq_nonneg (a - 1)]
    rcases h with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, ht⟩
    · exact ⟨Or.inl ⟨hD, Or.inr rfl⟩, hc, fun _ => rfl, fun h => absurd h (by linarith)⟩
    · exact ⟨Or.inl ⟨hD, Or.inl rfl⟩, hc, fun h => absurd h (by linarith), fun _ => rfl⟩
    · refine ⟨Or.inr ⟨?_, ht⟩, hc, fun h => absurd h (by linarith),
        fun h => absurd h (by linarith)⟩
      rw [hb] at hc ⊢
      have h' : (a - 1) * (a + 4) = 0 := by linarith
      rcases mul_eq_zero.1 h' with h1 | h1
      · exact Or.inr (Or.inr (by rw [show a = 1 by linarith]; norm_num))
      · exact Or.inl (by rw [show a = -4 by linarith]; norm_num)

/-- The two points of the circle under `Φ₄` on the horizontal axis are `(1, 0)`, on the circle of
the right hole, and `(-4, 0)`, on the outer circle; the vertical segments over them belong to the
curve. -/
theorem mk_zero_mem_phiFourCurve_iff {a t : ℝ} :
    ((!₂[a, 0] : EuclideanSpace ℝ (Fin 2)), t) ∈ phiFourCurve ↔
      (a = 1 ∨ a = -4) ∧ -1 ≤ t ∧ t ≤ 1 := by
  rw [mk_mem_phiFourCurve_iff]
  have h : (a + 3 / 2) ^ 2 + (0 : ℝ) ^ 2 = 25 / 4 ↔ a = 1 ∨ a = -4 := by
    constructor
    · intro h
      have h' : (a - 1) * (a + 4) = 0 := by linarith
      rcases mul_eq_zero.1 h' with h1 | h1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> norm_num
  rw [h]
  simp

/-- Four points of the curve `Φ₄`: over `(0, 2)` on the upper face, over `(0, -2)` on the lower
face, and the midpoints of the two vertical segments. -/
theorem mem_phiFourCurve :
    ((!₂[0, 2] : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) ∈ phiFourCurve ∧
      ((!₂[0, -2] : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ)) ∈ phiFourCurve ∧
      ((!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∈ phiFourCurve ∧
      ((!₂[-4, 0] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∈ phiFourCurve := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mk_mem_phiFourCurve_iff] <;> norm_num

/-- Points that are not on the curve `Φ₄`: the points over `(0, 2)` on the lower face and over
`(0, -2)` on the upper face, which lie on the mirror image of the curve; the point of height `0`
over `(0, 2)`, which is inside the thickened disc; and the point over `(4, 0)`, on the side of
the right hole. -/
theorem notMem_phiFourCurve :
    ((!₂[0, 2] : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ)) ∉ phiFourCurve ∧
      ((!₂[0, -2] : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) ∉ phiFourCurve ∧
      ((!₂[0, 2] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∉ phiFourCurve ∧
      ((!₂[4, 0] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∉ phiFourCurve := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mk_mem_phiFourCurve_iff] <;> norm_num

/-- The half-turn about the horizontal axis of the plane, `(x, y, t) ↦ (x, -y, -t)`, carries the
curve `Φ₄` to itself: it exchanges the half on the upper face with the half on the lower face. -/
theorem mk_neg_mem_phiFourCurve_iff {a b t : ℝ} :
    ((!₂[a, -b] : EuclideanSpace ℝ (Fin 2)), -t) ∈ phiFourCurve ↔
      ((!₂[a, b] : EuclideanSpace ℝ (Fin 2)), t) ∈ phiFourCurve := by
  rw [mk_mem_phiFourCurve_iff, mk_mem_phiFourCurve_iff, neg_sq]
  constructor
  · rintro ⟨h, h1 | h1 | h1⟩
    · exact ⟨h, Or.inr (Or.inl ⟨by linarith [h1.1], by linarith [h1.2]⟩)⟩
    · exact ⟨h, Or.inl ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
    · exact ⟨h, Or.inr (Or.inr ⟨by linarith [h1.1], by linarith [h1.2.2], by linarith [h1.2.1]⟩)⟩
  · rintro ⟨h, h1 | h1 | h1⟩
    · exact ⟨h, Or.inr (Or.inl ⟨by linarith [h1.1], by linarith [h1.2]⟩)⟩
    · exact ⟨h, Or.inl ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
    · exact ⟨h, Or.inr (Or.inr ⟨by linarith [h1.1], by linarith [h1.2.2], by linarith [h1.2.1]⟩)⟩

/-- The reflection in the horizontal plane, `(x, y, t) ↦ (x, y, -t)`, does not carry the curve
`Φ₄` to itself: the mirror image is a different curve. -/
theorem exists_mem_phiFourCurve_neg_notMem :
    ∃ q ∈ phiFourCurve, (q.1, -q.2) ∉ phiFourCurve :=
  ⟨_, mem_phiFourCurve.1, by
    have h := notMem_phiFourCurve.1
    simpa using h⟩

/-! ### A closed curve on the boundary of the thickened disc -/

/-- The curve `Φ₄` is the image of the boundary of the rectangle `[0, π] × [-1, 1]`: the point
`(θ, z)` goes to the point of height `z` over `(-3 / 2 + 5 / 2 cos θ, 5 / 2 z sin θ)`. -/
theorem phiFourCurve_eq_image :
    phiFourCurve = (fun z : ℝ × ℝ =>
      ((!₂[-3 / 2 + 5 / 2 * cos z.1, 5 / 2 * z.2 * sin z.1] : EuclideanSpace ℝ (Fin 2)), z.2)) ''
        frontier (Icc 0 π ×ˢ Icc (-1) 1) := by
  rw [frontier_rectangle pi_pos.le (by norm_num)]
  ext ⟨p, t⟩
  rw [eq_mk p, mk_mem_phiFourCurve_iff]
  simp only [mem_image, mem_union, mem_prod, mem_Icc, mem_insert_iff, mem_singleton_iff,
    Prod.exists, Prod.mk.injEq, mk_eq_mk_iff]
  constructor
  · rintro ⟨hc, h⟩
    have hx : -1 ≤ (p 0 + 3 / 2) / (5 / 2) ∧ (p 0 + 3 / 2) / (5 / 2) ≤ 1 := by
      rw [le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
      constructor <;> nlinarith [sq_nonneg (p 1)]
    have hcos : cos (arccos ((p 0 + 3 / 2) / (5 / 2))) = (p 0 + 3 / 2) / (5 / 2) :=
      cos_arccos hx.1 hx.2
    have hsin : sin (arccos ((p 0 + 3 / 2) / (5 / 2))) = |p 1| / (5 / 2) := by
      have e : 1 - ((p 0 + 3 / 2) / (5 / 2)) ^ 2 = (|p 1| / (5 / 2)) ^ 2 := by
        have h2 : |p 1| ^ 2 = p 1 ^ 2 := sq_abs _
        field_simp
        nlinarith
      rw [sin_arccos, e, Real.sqrt_sq (by positivity)]
    have hθ := arccos_nonneg ((p 0 + 3 / 2) / (5 / 2))
    have hθ' := arccos_le_pi ((p 0 + 3 / 2) / (5 / 2))
    rcases h with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, ht⟩
    · refine ⟨arccos ((p 0 + 3 / 2) / (5 / 2)), 1, Or.inl ⟨⟨hθ, hθ'⟩, Or.inr rfl⟩, ⟨?_, ?_⟩, rfl⟩
      · rw [hcos]; ring
      · rw [hsin, abs_of_pos hb]; ring
    · refine ⟨arccos ((p 0 + 3 / 2) / (5 / 2)), -1, Or.inl ⟨⟨hθ, hθ'⟩, Or.inl rfl⟩, ⟨?_, ?_⟩, rfl⟩
      · rw [hcos]; ring
      · rw [hsin, abs_of_neg hb]; ring
    · have h' : (p 0 - 1) * (p 0 + 4) = 0 := by rw [hb] at hc; linarith
      rcases mul_eq_zero.1 h' with h1 | h1
      · exact ⟨0, t, Or.inr ⟨Or.inl rfl, ht⟩, ⟨by rw [cos_zero]; linarith,
          by rw [sin_zero, hb, mul_zero]⟩, rfl⟩
      · exact ⟨π, t, Or.inr ⟨Or.inr rfl, ht⟩, ⟨by rw [cos_pi]; linarith,
          by rw [sin_pi, hb, mul_zero]⟩, rfl⟩
  · rintro ⟨θ, z, h, ⟨h0, h1⟩, rfl⟩
    have hcs := sin_sq_add_cos_sq θ
    rcases h with ⟨⟨hθ0, hθπ⟩, rfl | rfl⟩ | ⟨rfl | rfl, hz⟩
    · have hs := sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
      refine ⟨by rw [← h0, ← h1]; nlinarith, ?_⟩
      rcases hs.eq_or_lt with hs0 | hs0
      · exact Or.inr (Or.inr ⟨by rw [← h1, ← hs0]; ring, by norm_num, by norm_num⟩)
      · exact Or.inr (Or.inl ⟨by rw [← h1]; nlinarith, rfl⟩)
    · have hs := sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
      refine ⟨by rw [← h0, ← h1]; nlinarith, ?_⟩
      rcases hs.eq_or_lt with hs0 | hs0
      · exact Or.inr (Or.inr ⟨by rw [← h1, ← hs0]; ring, by norm_num, by norm_num⟩)
      · exact Or.inl ⟨by rw [← h1]; nlinarith, rfl⟩
    · rw [cos_zero] at h0
      rw [sin_zero, mul_zero] at h1
      exact ⟨by rw [← h0, ← h1]; norm_num, Or.inr (Or.inr ⟨h1.symm, hz.1, hz.2⟩)⟩
    · rw [cos_pi] at h0
      rw [sin_pi, mul_zero] at h1
      exact ⟨by rw [← h0, ← h1]; norm_num, Or.inr (Or.inr ⟨h1.symm, hz.1, hz.2⟩)⟩

/-- The curve `Φ₄` is compact. -/
theorem isCompact_phiFourCurve : IsCompact phiFourCurve := by
  rw [phiFourCurve_eq_image]
  exact (isCompact_frontier_rectangle _ _ _ _).image (by fun_prop)

/-- The curve `Φ₄` is connected. -/
theorem isConnected_phiFourCurve : IsConnected phiFourCurve := by
  rw [phiFourCurve_eq_image]
  exact (isConnected_frontier_rectangle pi_pos.le (by norm_num)).image _
    (by fun_prop : Continuous _).continuousOn

/-- The curve `Φ₄` lies over the whole circle of radius `5 / 2` about `(-3 / 2, 0)`. -/
theorem fst_image_phiFourCurve :
    Prod.fst '' phiFourCurve = sphere (!₂[-3 / 2, 0] : EuclideanSpace ℝ (Fin 2)) (5 / 2) := by
  ext p
  rw [eq_mk p, mem_sphere, dist_eq_iff]
  constructor
  · rintro ⟨⟨p', t⟩, h, hp⟩
    rw [show p' = !₂[p 0, p 1] from hp, mk_mem_phiFourCurve_iff] at h
    exact h.1
  · intro h
    rcases lt_trichotomy (p 1) 0 with hb | hb | hb
    · exact ⟨(_, -1), mk_mem_phiFourCurve_iff.2 ⟨h, Or.inr (Or.inl ⟨hb, rfl⟩)⟩, rfl⟩
    · exact ⟨(_, 0), mk_mem_phiFourCurve_iff.2
        ⟨h, Or.inr (Or.inr ⟨hb, by norm_num, by norm_num⟩)⟩, rfl⟩
    · exact ⟨(_, 1), mk_mem_phiFourCurve_iff.2 ⟨h, Or.inl ⟨hb, rfl⟩⟩, rfl⟩

/-- The circle under the curve `Φ₄` lies in the twice-punctured disc and goes around the left
hole and not around the right hole: the centre `(-2, 0)` of the left hole is inside the circle
and the centre `(2, 0)` of the right hole is outside. -/
theorem sphere_subset_twicePuncturedDisc :
    sphere (!₂[-3 / 2, 0] : EuclideanSpace ℝ (Fin 2)) (5 / 2) ⊆ twicePuncturedDisc ∧
      dist (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-3 / 2, 0] < 5 / 2 ∧
      5 / 2 < dist (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-3 / 2, 0] := by
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · rw [eq_mk p, mem_sphere, dist_eq_iff] at hp
    rw [eq_mk p, mk_mem_iff]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 0 + 4), sq_nonneg (p 0 - 1)]
  · rw [dist_euclidean_two, Real.sqrt_lt' (by norm_num)]
    norm_num
  · rw [dist_euclidean_two, Real.lt_sqrt (by norm_num)]
    norm_num

/-- The circle under the curve `Φ₄` meets the boundary circles of the disc in two points: it
touches the circle of the right hole at `(1, 0)` and the outer circle at `(-4, 0)`.  These are
the points over which the curve changes faces. -/
theorem sphere_inter_frontier :
    sphere (!₂[-3 / 2, 0] : EuclideanSpace ℝ (Fin 2)) (5 / 2) ∩ frontier twicePuncturedDisc =
      {!₂[1, 0], !₂[-4, 0]} := by
  ext p
  rw [mem_inter_iff, mem_insert_iff, mem_singleton_iff, eq_mk p, mem_sphere, dist_eq_iff,
    mk_mem_frontier_iff, mk_eq_mk_iff, mk_eq_mk_iff]
  constructor
  · rintro ⟨hc, h | h | h⟩
    · have h0 : p 0 = -4 := by linarith
      exact Or.inr ⟨h0, by rw [h0] at hc; nlinarith⟩
    · have h0 : p 0 = -7 := by linarith
      rw [h0] at hc
      nlinarith [sq_nonneg (p 1)]
    · have h0 : p 0 = 1 := by linarith
      exact Or.inl ⟨h0, by rw [h0] at hc; nlinarith⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> rw [h0, h1] <;> norm_num

/-- The curve `Φ₄` is simple: the map of `phiFourCurve_eq_image` is injective on the boundary of
the rectangle. -/
theorem injOn_phiFourCurve_param :
    InjOn (fun z : ℝ × ℝ =>
      ((!₂[-3 / 2 + 5 / 2 * cos z.1, 5 / 2 * z.2 * sin z.1] : EuclideanSpace ℝ (Fin 2)), z.2))
        (frontier (Icc 0 π ×ˢ Icc (-1) 1)) := by
  rw [frontier_rectangle pi_pos.le (by norm_num)]
  rintro ⟨θ, z⟩ h ⟨θ', z'⟩ h' heq
  simp only [Prod.mk.injEq, mk_eq_mk_iff] at heq
  obtain ⟨⟨hc, -⟩, rfl⟩ := heq
  have hcos : cos θ = cos θ' := by linarith
  have hθ : θ ∈ Icc 0 π := by
    rcases h with ⟨h, -⟩ | ⟨rfl | rfl, -⟩
    · exact h
    · exact ⟨le_rfl, pi_pos.le⟩
    · exact ⟨pi_pos.le, le_rfl⟩
  have hθ' : θ' ∈ Icc 0 π := by
    rcases h' with ⟨h, -⟩ | ⟨rfl | rfl, -⟩
    · exact h
    · exact ⟨le_rfl, pi_pos.le⟩
    · exact ⟨pi_pos.le, le_rfl⟩
  rw [injOn_cos hθ hθ' hcos]

/-- **The curve `Φ₄` is a simple closed curve**: it is the image of the boundary of the rectangle
`[0, π] × [-1, 1]` under a continuous map that is injective there. -/
theorem phiFourCurve_simple :
    ∃ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ, Continuous f ∧
      InjOn f (frontier (Icc 0 π ×ˢ Icc (-1) 1)) ∧
      phiFourCurve = f '' frontier (Icc 0 π ×ˢ Icc (-1) 1) := by
  refine ⟨_, ?_, injOn_phiFourCurve_param, phiFourCurve_eq_image⟩
  refine Continuous.prodMk ?_ continuous_snd
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun z : ℝ × ℝ => -3 / 2 + 5 / 2 * cos z.1
    fun_prop
  · change Continuous fun z : ℝ × ℝ => 5 / 2 * z.2 * sin z.1
    fun_prop

/-! ### The curve `Φ₄` and the curves `Φ₀`, …, `Φ₃` -/

/-- The curve `Φ₄` is none of the curves `Φ₀`, …, `Φ₃`: each of those is carried to itself by the
reflection in the horizontal plane. -/
theorem phiFourCurve_ne_arcBoundaryCurve (i : Fin 4) : phiFourCurve ≠ arcBoundaryCurve i := by
  intro h
  obtain ⟨q, hq, hq'⟩ := exists_mem_phiFourCurve_neg_notMem
  rw [h] at hq hq'
  exact hq' ((neg_height_mem_arcBoundaryCurve_iff i).2 hq)

/-- The curves `Φ₄` and `Φ₀` share the vertical segment over `(1, 0)`, on the wall of the right
hole, and nothing else. -/
theorem phiFourCurve_inter_arcBoundaryCurve_zero :
    phiFourCurve ∩ arcBoundaryCurve 0 =
      {(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))} ×ˢ Icc (-1 : ℝ) 1 := by
  ext ⟨p, t⟩
  rw [eq_mk p]
  simp only [mem_inter_iff, mk_mem_phiFourCurve_iff, mk_mem_arcBoundaryCurve_zero_iff, mem_prod,
    mem_singleton_iff, mk_eq_mk_iff, mem_Icc]
  constructor
  · rintro ⟨⟨hc, h⟩, hb, h0⟩
    rw [hb] at hc
    have h' : (p 0 - 1) * (p 0 + 4) = 0 := by linarith
    have ha : p 0 = 1 := by
      rcases mul_eq_zero.1 h' with h1 | h1
      · linarith
      · rcases h0 with ⟨⟨h2, -⟩, -⟩ | ⟨h2 | h2, -⟩ <;> linarith
    refine ⟨⟨ha, hb⟩, ?_⟩
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
    · linarith
    · linarith
    · exact h1
  · rintro ⟨⟨ha, hb⟩, ht⟩
    rw [ha, hb]
    exact ⟨⟨by norm_num, Or.inr (Or.inr ⟨rfl, ht⟩)⟩, rfl, Or.inr ⟨Or.inr rfl, ht⟩⟩

/-- The curves `Φ₄` and `Φ₁` share the vertical segment over `(-4, 0)`, on the outer wall, and
nothing else. -/
theorem phiFourCurve_inter_arcBoundaryCurve_one :
    phiFourCurve ∩ arcBoundaryCurve 1 =
      {(!₂[-4, 0] : EuclideanSpace ℝ (Fin 2))} ×ˢ Icc (-1 : ℝ) 1 := by
  ext ⟨p, t⟩
  rw [eq_mk p]
  simp only [mem_inter_iff, mk_mem_phiFourCurve_iff, mk_mem_arcBoundaryCurve_one_iff, mem_prod,
    mem_singleton_iff, mk_eq_mk_iff, mem_Icc]
  constructor
  · rintro ⟨⟨hc, h⟩, hb, h0⟩
    rw [hb] at hc
    have h' : (p 0 - 1) * (p 0 + 4) = 0 := by linarith
    have ha : p 0 = -4 := by
      rcases mul_eq_zero.1 h' with h1 | h1
      · rcases h0 with ⟨⟨-, h2⟩, -⟩ | ⟨h2 | h2, -⟩ <;> linarith
      · linarith
    refine ⟨⟨ha, hb⟩, ?_⟩
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
    · linarith
    · linarith
    · exact h1
  · rintro ⟨⟨ha, hb⟩, ht⟩
    rw [ha, hb]
    exact ⟨⟨by norm_num, Or.inr (Or.inr ⟨rfl, ht⟩)⟩, rfl, Or.inr ⟨Or.inl rfl, ht⟩⟩

/-- The curve `Φ₄` does not meet the curve `Φ₂`, which lies on the other side of the right
hole. -/
theorem disjoint_phiFourCurve_arcBoundaryCurve_two :
    Disjoint phiFourCurve (arcBoundaryCurve 2) := by
  rw [Set.disjoint_left]
  rintro ⟨p, t⟩ h h2
  rw [eq_mk p] at h h2
  rw [mk_mem_phiFourCurve_iff] at h
  rw [mk_mem_arcBoundaryCurve_two_iff] at h2
  obtain ⟨hc, -⟩ := h
  obtain ⟨hb, h2⟩ := h2
  rw [hb] at hc
  have h' : (p 0 - 1) * (p 0 + 4) = 0 := by linarith
  rcases mul_eq_zero.1 h' with h1 | h1 <;>
    rcases h2 with ⟨⟨h3, h4⟩, -⟩ | ⟨h3 | h3, -⟩ <;> linarith

/-- The curve `Φ₄` crosses the curve `Φ₃` of the arc between the two holes exactly twice: over
`(0, 2)` on the upper face and over `(0, -2)` on the lower face.  So it goes once around the
left hole, passing between the holes on the wall of the right one. -/
theorem phiFourCurve_inter_arcBoundaryCurve_three :
    phiFourCurve ∩ arcBoundaryCurve 3 =
      {((!₂[0, 2] : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)), (!₂[0, -2], -1)} := by
  ext ⟨p, t⟩
  rw [eq_mk p]
  simp only [mem_inter_iff, mk_mem_phiFourCurve_iff, mk_mem_arcBoundaryCurve_three_iff,
    mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, mk_eq_mk_iff]
  constructor
  · rintro ⟨⟨hc, h⟩, ha, -⟩
    rw [ha] at hc
    have h' : (p 1 - 2) * (p 1 + 2) = 0 := by linarith
    rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, -⟩
    · refine Or.inl ⟨⟨ha, ?_⟩, rfl⟩
      rcases mul_eq_zero.1 h' with h2 | h2 <;> linarith
    · refine Or.inr ⟨⟨ha, ?_⟩, rfl⟩
      rcases mul_eq_zero.1 h' with h2 | h2 <;> linarith
    · rw [h1] at h'
      norm_num at h'
  · rintro (⟨⟨ha, hb⟩, rfl⟩ | ⟨⟨ha, hb⟩, rfl⟩)
    · rw [ha, hb]
      norm_num
    · rw [ha, hb]
      norm_num

/-! ### The operator on classes of links -/

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The framed knot of the curve `Φ₄` pushed into the thickened disc. -/
def phiFourKnot : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ) :=
  ⟨bandSet fun _ : Fin 1 => phiFourBand, 1, _, isBandFamily_phiFourBand, rfl⟩

/-- The operator `Φ₄` sends the class of a framed link `L` to the class of any framed link that
is the union of the shrunk copy of `L` and the pushed-in curve. -/
theorem phiFour_mk {L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiFourShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiFourBand) :
    phiFour R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A K := by
  rw [show K = phiFourInsert L from FramedLink.ext hK]
  exact SkeinModule.lift_mk _ R A _ _ _ _ L

/-- The operator `Φ₄` is the homomorphism `[L] ↦ [j(L) ∪ K]` of the library, for the shrinking
`j = phiFourShrink` and the pushed-in curve `K`. -/
theorem phiFour_eq_unionRight :
    phiFour R A = SkeinModule.unionRight (thickenedOrientation orientation)
      (thickenedOrientation orientation) R A phiFourShrink phiFourKnot := by
  refine SkeinModule.hom_ext (thickenedOrientation orientation) R A fun L => ?_
  rw [SkeinModule.unionRight_mk contMDiff_phiFourShrink injective_phiFourShrink
    preserves_phiFourShrink disjoint_range_phiFourShrink]
  exact phiFour_mk R A (FramedLink.coe_map_union contMDiff_phiFourShrink injective_phiFourShrink
    preserves_phiFourShrink L disjoint_range_phiFourShrink)

/-- **The shrinking does not change classes.**  A framed link `K` whose underlying set is the
shrunk copy `phiFourShrink '' L` of a framed link `L` has the class of `L`, and so the operator
`Φ₄` takes the same value on both: the shrinking only makes room for the curve. -/
theorem phiFour_mk_image_phiFourShrink
    {L K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hK : (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiFourShrink '' (L : Set (Opens.interior twicePuncturedDisc × ℝ))) :
    SkeinModule.mk (thickenedOrientation orientation) R A K =
        SkeinModule.mk (thickenedOrientation orientation) R A L ∧
      phiFour R A (SkeinModule.mk (thickenedOrientation orientation) R A K) =
        phiFour R A (SkeinModule.mk (thickenedOrientation orientation) R A L) := by
  have h := SkeinModule.map_mk_of_coe_eq (R := R) (A := A) contMDiff_phiFourShrink
    injective_phiFourShrink preserves_phiFourShrink hK
  rw [map_phiFourShrink, LinearMap.id_apply] at h
  exact ⟨h.symm, by rw [h]⟩

/-- The operator `Φ₄` sends the unit of the skein algebra, the class of the empty link, to the
class of the pushed-in curve alone. -/
theorem phiFour_one_eq_mk :
    phiFour R A 1 = SkeinModule.mk (thickenedOrientation orientation) R A phiFourKnot := by
  rw [SkeinAlgebra.one_def]
  refine phiFour_mk R A ?_
  rw [FramedLink.coe_empty, image_empty, empty_union]
  rfl

/-- **The knot that the operator inserts is the curve `Φ₄` pushed into the thickened disc.**
Moving a point of the knot away from the centre `(-3 / 2, 0)` by the factor `40 / 39`, from the
circle of radius `39 / 16` to the circle of radius `5 / 2`, and replacing its height by the sign
of its height gives a point of the curve: a point of the upper face, of the lower face or the
midpoint of a vertical segment. -/
theorem phiFourBand_push_mem_phiFourCurve (t : ℝ) :
    ((!₂[-3 / 2, 0] + (40 / 39 : ℝ) •
        (((phiFourBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) - !₂[-3 / 2, 0]) :
          EuclideanSpace ℝ (Fin 2)),
      ((SignType.sign (phiFourBand (t, 0)).2 : SignType) : ℝ)) ∈ phiFourCurve := by
  have e : (!₂[-3 / 2, 0] + (40 / 39 : ℝ) •
      (((phiFourBand (t, 0)).1 : EuclideanSpace ℝ (Fin 2)) - !₂[-3 / 2, 0]) :
        EuclideanSpace ℝ (Fin 2)) =
      !₂[-3 / 2 + 5 / 2 * cos (2 * π * t), 5 / 2 * sin (2 * π * t)] := by
    rw [coe_phiFourBand_fst]
    ext i
    fin_cases i
    · simp
      ring
    · simp
      ring
  rw [e, phiFourBand_snd, mul_zero, add_zero, mk_mem_phiFourCurve_iff]
  have hcs := sin_sq_add_cos_sq (2 * π * t)
  refine ⟨by nlinarith, ?_⟩
  rcases lt_trichotomy (sin (2 * π * t)) 0 with hs | hs | hs
  · refine Or.inr (Or.inl ⟨by linarith, ?_⟩)
    rw [sign_neg (by linarith)]
    simp
  · refine Or.inr (Or.inr ⟨by rw [hs, mul_zero], ?_⟩)
    rw [hs, mul_zero, _root_.sign_zero]
    norm_num
  · refine Or.inl ⟨by linarith, ?_⟩
    rw [sign_pos (by linarith)]
    simp

/-- Property. Outside the two places where it changes faces the pushed-in curve keeps away from
the shrunk links: where `|sin θ| ≥ 1 / 4`, every point of its band is above the image of the
shrinking over the upper half plane and below it over the lower half plane. -/
theorem phiFourBand_snd_outside_shrunk {t s : ℝ} (hs : |s| ≤ 1)
    (q : Opens.interior twicePuncturedDisc × ℝ) :
    (1 / 4 ≤ sin (2 * π * t) → (phiFourShrink q).2 < (phiFourBand (t, s)).2) ∧
      (sin (2 * π * t) ≤ -(1 / 4) → (phiFourBand (t, s)).2 < (phiFourShrink q).2) := by
  have h := abs_lt.1 (abs_phiFourShrink_snd_lt q)
  rw [abs_le] at hs
  rw [phiFourBand_snd]
  exact ⟨fun ht => by linarith, fun ht => by linarith⟩

/-! ### The value on the unit -/

/-- The pushed-in curve is isotopic to the loop `x₁` around the left hole: the tilted circles of
centre `(-3 / 2 - u / 2, 0)` and radius `39 / 16 - 15 u / 16`, for `u` from `0` to `1`, lead
from it to the circle of radius `3 / 2` about `(-2, 0)`. -/
theorem mk_phiFourKnot :
    SkeinModule.mk (thickenedOrientation orientation) R A phiFourKnot = generator R A 0 := by
  rw [← thread_X (thickenedOrientation orientation) A isBandFamily_phiFourBand phiFourKnot rfl,
    generator_zero_eq_thread_circle (R := R) (A := A) (ρ := 3 / 2) (r := 1 / 4)
      (h := fun t => 2 * sin (angle t)) (by norm_num) (by norm_num) (by norm_num)
      (by unfold angle; fun_prop)
      (fun t => by simp only [angle, mul_add, mul_one, sin_add_two_pi])]
  have key := thread_verticalBand_eq_of_planeFamily (thickenedOrientation orientation) A
    (n := 1)
    (c := fun _ q => !₂[(-3 / 2 - q.1 / 2) + (39 / 16 - 15 / 16 * q.1) * cos (angle q.2),
      (39 / 16 - 15 / 16 * q.1) * sin (angle q.2)])
    (c' := fun _ u t => !₂[(39 / 16 - 15 / 16 * u) * (-sin (2 * π * t) * (2 * π)),
      (39 / 16 - 15 / 16 * u) * (cos (2 * π * t) * (2 * π))])
    (h := fun _ q => 2 * sin (angle q.2)) (r := fun _ _ => 1 / 4)
    (fun _ => by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · simp only [angle]
        simpa using (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
          -3 / 2 - q.1 / 2 + (39 / 16 - 15 / 16 * q.1) * cos (2 * π * q.2))
      · simp only [angle]
        simpa using (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
          (39 / 16 - 15 / 16 * q.1) * sin (2 * π * q.2)))
    (fun _ => by unfold angle; fun_prop) (fun _ => contDiff_const)
    (fun _ u t => by simp only [angle, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi])
    (fun _ u t => by simp only [angle, mul_add, mul_one, sin_add_two_pi])
    (fun _ _ _ => by norm_num) (fun u hu _ t => ?_) (fun u hu _ t => ?_) (fun u hu _ t h0 => ?_)
    (fun u hu i j t t' heq => Or.inl ⟨Subsingleton.elim _ _, ?_⟩) (fun _ => (X : R[X]))
  · convert key using 3
    · funext _
      simp only [phiFourBand]
      congr 1
      funext t
      norm_num
    · funext _
      congr 1
      funext t
      norm_num
  · have hu0 := hu.1
    have hu1 := hu.2
    refine circle_mem_interior ?_ ?_ ?_ (by linarith) _
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      nlinarith
    · rw [abs_of_neg (by linarith)]
      nlinarith
  · exact hasDerivAt_euclidean_two
      (((hasDerivAt_two_pi_mul t).cos.const_mul (39 / 16 - 15 / 16 * u)).const_add
        (-3 / 2 - u / 2))
      ((hasDerivAt_two_pi_mul t).sin.const_mul (39 / 16 - 15 / 16 * u))
  · have hu1 := hu.2
    have h1 := euclidean_two_eq_iff.1 (h0.trans euclidean_two_zero.symm)
    have hpi : (2 * π) ≠ 0 := by positivity
    have hρ : (39 / 16 - 15 / 16 * u) ≠ 0 := by linarith
    have hs : sin (2 * π * t) = 0 := by
      have := (mul_eq_zero.1 ((mul_eq_zero.1 h1.1).resolve_left hρ)).resolve_right hpi
      linarith
    have hc : cos (2 * π * t) = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 h1.2).resolve_left hρ)).resolve_right hpi
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [hs, hc] at this
    norm_num at this
  · have hu1 := hu.2
    have hρ : (39 / 16 - 15 / 16 * u) ≠ 0 := by linarith
    rw [euclidean_two_eq_iff] at heq
    simp only [angle] at heq
    exact exists_int_eq_add_of_cos_eq_of_sin_eq
      (mul_left_cancel₀ hρ (by linarith [heq.1])) (mul_left_cancel₀ hρ heq.2)

/-- **The operator `Φ₄` sends the unit to the loop `x₁`**: the curve inserted next to the empty
link is a loop around the left hole. -/
theorem phiFour_one : phiFour R A 1 = generator R A 0 := by
  rw [phiFour_one_eq_mk, mk_phiFourKnot]

/-! ### Winding characters -/

/-- For `A + A⁻¹ = 1`, the winding character of the left hole, of centre `(-2, 0)`: the
homomorphism of algebras which sends the class of a framed link to `(-1) ^ k`, where `k` is the
number of its components that go an odd number of times around the left hole. -/
def leftWinding (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) : SkeinAlgebra orientation R A →ₐ[R] R :=
  windingChar R A (a := -2) (Or.inr rfl) hA

/-- For `A + A⁻¹ = 1`, the winding character of the right hole, of centre `(2, 0)`. -/
def rightWinding (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) : SkeinAlgebra orientation R A →ₐ[R] R :=
  windingChar R A (a := 2) (Or.inl rfl) hA

/-- The winding character of the left hole takes the values `-1`, `1`, `-1` on the loops `x₁`,
`x₂`, `y`: the loops `x₁` and `y` go around the left hole, the loop `x₂` does not. -/
theorem leftWinding_generator (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    leftWinding R A hA (generator R A 0) = -1 ∧ leftWinding R A hA (generator R A 1) = 1 ∧
      leftWinding R A hA (generator R A 2) = -1 :=
  (windingChar_generator A hA).1

/-- The winding character of the right hole takes the values `1`, `-1`, `-1` on the loops `x₁`,
`x₂`, `y`. -/
theorem rightWinding_generator (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    rightWinding R A hA (generator R A 0) = 1 ∧ rightWinding R A hA (generator R A 1) = -1 ∧
      rightWinding R A hA (generator R A 2) = -1 :=
  (windingChar_generator A hA).2

/-- For `A + A⁻¹ = 1`, the winding characters of the two holes on `Φ₄(1)`, computed from the
pushed-in curve: `-1` for the left hole, which the curve goes around, and `1` for the right hole,
which it leaves outside. -/
theorem windingChar_phiFour_one (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    leftWinding R A hA (phiFour R A 1) = -1 ∧ rightWinding R A hA (phiFour R A 1) = 1 := by
  rw [phiFour_one_eq_mk]
  exact ⟨(windingChar_mk_of_circle R A _ hA (by norm_num) isBandFamily_phiFourBand
      coe_phiFourBand_fst phiFourKnot rfl).1 (by norm_num),
    (windingChar_mk_of_circle R A _ hA (by norm_num) isBandFamily_phiFourBand
      coe_phiFourBand_fst phiFourKnot rfl).2 (by norm_num)⟩

/-- For `A + A⁻¹ = 1`, a winding character of `Φ₄(E)` is the product of its values on `Φ₄(1)`
and on `E`: inserting the curve next to a link multiplies the sign of the link by the sign of
the curve. -/
theorem windingChar_phiFour {a : ℝ} (ha : a = 2 ∨ a = -2)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (E : SkeinAlgebra orientation R A) :
    windingChar R A ha hA (phiFour R A E) =
      windingChar R A ha hA (phiFour R A 1) * windingChar R A ha hA E := by
  have key : (windingChar R A ha hA).toLinearMap ∘ₗ phiFour R A =
      (LinearMap.mulLeft R (windingChar R A ha hA (phiFour R A 1))) ∘ₗ
        (windingChar R A ha hA).toLinearMap := by
    refine SkeinModule.hom_ext (thickenedOrientation orientation) R A fun L => ?_
    have hd : Disjoint (((L.map phiFourShrink : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Opens.interior twicePuncturedDisc × ℝ)) : Set (Opens.interior twicePuncturedDisc × ℝ)))
        (phiFourKnot : Set (Opens.interior twicePuncturedDisc × ℝ)) := by
      rw [FramedLink.coe_map contMDiff_phiFourShrink injective_phiFourShrink
        preserves_phiFourShrink]
      exact disjoint_range_phiFourShrink.mono_left (image_subset_range _ _)
    have h1 : phiFour R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
        SkeinModule.mk (thickenedOrientation orientation) R A
          ((L.map phiFourShrink).union phiFourKnot) :=
      phiFour_mk R A (FramedLink.coe_map_union contMDiff_phiFourShrink injective_phiFourShrink
        preserves_phiFourShrink L disjoint_range_phiFourShrink)
    have h2 : SkeinModule.mk (thickenedOrientation orientation) R A (L.map phiFourShrink) =
        SkeinModule.mk (thickenedOrientation orientation) R A L := by
      rw [← SkeinModule.map_mk contMDiff_phiFourShrink injective_phiFourShrink
        preserves_phiFourShrink, map_phiFourShrink]
      rfl
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
    rw [h1, phiFour_one_eq_mk, windingChar_mk, FramedLink.sqrtSign_union _ hd, Int.cast_mul,
      ← windingChar_mk R A ha hA, ← windingChar_mk R A ha hA, h2, mul_comm]
  exact LinearMap.congr_fun key E

/-- For `A + A⁻¹ = 1`, the operator `Φ₄` changes the sign of the winding character of the left
hole and keeps the winding character of the right hole. -/
theorem windingChar_phiFour_eq (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (E : SkeinAlgebra orientation R A) :
    leftWinding R A hA (phiFour R A E) = -leftWinding R A hA E ∧
      rightWinding R A hA (phiFour R A E) = rightWinding R A hA E := by
  obtain ⟨h1, h2⟩ := windingChar_phiFour_one R A hA
  unfold leftWinding at h1 ⊢
  unfold rightWinding at h2 ⊢
  constructor
  · rw [windingChar_phiFour R A _ hA E, h1]
    ring
  · rw [windingChar_phiFour R A _ hA E, h2]
    ring

/-! ### The submodules `V_N` -/

/-- The monomials in the elements `x₁`, `x₂`, `y` of the skein algebra: the linear map from the
polynomial ring `R[x₁, x₂, y]` to the skein algebra of the twice-punctured disc which sends the
monomial with the exponents `m` to `x₁ ^ m 0 * x₂ ^ m 1 * y ^ m 2`. -/
def monomialMap : MvPolynomial (Fin 3) R →ₗ[R] SkeinAlgebra orientation R A :=
  (MvPolynomial.basisMonomials (Fin 3) R).constr R fun m =>
    generator R A 0 ^ m 0 * generator R A 1 ^ m 1 * generator R A 2 ^ m 2

/-- The value of `monomialMap` on a monomial. -/
theorem monomialMap_monomial (m : Fin 3 →₀ ℕ) :
    monomialMap R A (MvPolynomial.monomial m 1) =
      generator R A 0 ^ m 0 * generator R A 1 ^ m 1 * generator R A 2 ^ m 2 := by
  have h := (MvPolynomial.basisMonomials (Fin 3) R).constr_basis R
    (fun m => generator R A 0 ^ m 0 * generator R A 1 ^ m 1 * generator R A 2 ^ m 2) m
  rwa [MvPolynomial.coe_basisMonomials] at h

/-- The polynomial `1` goes to the unit of the skein algebra. -/
theorem monomialMap_one : monomialMap R A 1 = 1 := by
  have h := monomialMap_monomial R A 0
  simpa using h

/-- For `A + A⁻¹ = 1`, the winding characters of the two holes agree on the image of `V_N`: a
monomial `x₁ ^ a₁ * x₂ ^ a₂ * y ^ b` with `a₁ + a₂` even goes around each hole the same number
of times modulo `2`. -/
theorem windingChar_eq_of_mem_degreeSubmodule (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) {N : ℕ}
    {p : MvPolynomial (Fin 3) R} (hp : p ∈ degreeSubmodule R N) :
    leftWinding R A hA (monomialMap R A p) = rightWinding R A hA (monomialMap R A p) := by
  obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := windingChar_generator A hA
  unfold leftWinding rightWinding
  have hp' : ∀ m ∈ p.support, Even (doubleDegree m) := fun m hm =>
    ((MvPolynomial.mem_restrictSupport_iff R).1 hp (Finset.mem_coe.2 hm)).2.2
  rw [p.as_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e : MvPolynomial.monomial m (p.coeff m) = p.coeff m • MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, map_smul, map_smul, monomialMap_monomial]
  simp only [map_mul, map_pow, a0, a1, a2, b0, b1, b2, one_pow, one_mul, mul_one]
  have hev : Even (m 0 + m 1) := by
    have h := hp' m hm
    unfold doubleDegree leftDegree rightDegree at h
    have e2 : m 0 + m 2 + (m 1 + m 2) = m 0 + m 1 + 2 * m 2 := by ring
    rw [e2, Nat.even_add] at h
    exact h.2 (even_two_mul _)
  have hpow : (-1 : R) ^ m 0 = (-1) ^ m 1 := by
    rw [Nat.even_add] at hev
    rcases Nat.even_or_odd (m 0) with h0 | h0
    · rw [h0.neg_one_pow, (hev.1 h0).neg_one_pow]
    · have h1 : Odd (m 1) := by
        rw [← Nat.not_even_iff_odd] at h0 ⊢
        exact fun h => h0 (hev.2 h)
      rw [h0.neg_one_pow, h1.neg_one_pow]
  rw [hpow]

/-- **The operator `Φ₄` need not map `V_N` into itself.**  For `A + A⁻¹ = 1` and `2 ≠ 0`, the
unit lies in the image of `V_N` in the skein algebra, for every `N`, and its image `Φ₄(1) = x₁`
does not: the winding characters of the two holes agree on the image of `V_N` and differ on
`x₁`. -/
theorem exists_phiFour_notMem_degreeSubmodule (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (h2 : (2 : R) ≠ 0) (N : ℕ) :
    ∃ E ∈ (degreeSubmodule R N).map (monomialMap R A),
      phiFour R A E ∉ (degreeSubmodule R N).map (monomialMap R A) := by
  have h1 : (1 : MvPolynomial (Fin 3) R) ∈ degreeSubmodule R N := by
    refine (MvPolynomial.mem_restrictSupport_iff R).2 fun m hm => ?_
    have hm0 : m = 0 := by
      by_contra hne
      have hc : (1 : MvPolynomial (Fin 3) R).coeff m = 0 := by
        rw [MvPolynomial.coeff_one, if_neg (Ne.symm hne)]
      exact (MvPolynomial.mem_support_iff.1 (Finset.mem_coe.1 hm)) hc
    rw [hm0]
    exact ⟨by simp [leftDegree], by simp [rightDegree], by simp [doubleDegree, leftDegree,
      rightDegree]⟩
  refine ⟨1, ⟨1, h1, monomialMap_one R A⟩, ?_⟩
  rintro ⟨p, hp, hpE⟩
  obtain ⟨⟨a0, -, -⟩, b0, -, -⟩ := windingChar_generator A hA
  have h := windingChar_eq_of_mem_degreeSubmodule R A hA hp
  unfold leftWinding rightWinding at h
  rw [hpE, phiFour_one, a0, b0] at h
  exact h2 (by linear_combination -h)

/-! ### Linearity over the loop around the left hole -/

/-- **A link next to the left hole passes through the operator `Φ₄`.**  Let `L₀` be a framed link
over the box `[-13 / 4, -3 / 4] × [-5 / 4, 5 / 4]` about the left hole, which the curve `Φ₄` goes
around.  The operator commutes with the multiplication by the class of `L₀` on the left: the
link `L₀` on top of a link `L` and below the inserted curve is isotopic to `L₀` on top of both. -/
theorem phiFour_mk_mul_mk
    {L₀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL₀ : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)),
      (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (-13 / 4 : ℝ) (-3 / 4) ∧
        (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4)) :
    phiFour R A (SkeinModule.mk (thickenedOrientation orientation) R A L₀ *
        SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A L₀ *
        phiFour R A (SkeinModule.mk (thickenedOrientation orientation) R A L) := by
  have hK : ∀ L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
      ∃ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
        (K : Set (Opens.interior twicePuncturedDisc × ℝ)) =
          phiFourShrink '' (L' : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
            bandSet fun _ : Fin 1 => phiFourBand := fun L' =>
    ⟨(L'.map phiFourShrink).union phiFourKnot, FramedLink.coe_map_union contMDiff_phiFourShrink
      injective_phiFourShrink preserves_phiFourShrink L' disjoint_range_phiFourShrink⟩
  obtain ⟨K₁, hK₁⟩ := hK (L₀.stack L)
  obtain ⟨K₂, hK₂⟩ := hK ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (Opens.interior twicePuncturedDisc × ℝ)).stack L)
  have e2 : phiFour R A (SkeinModule.mk (thickenedOrientation orientation) R A L) =
      SkeinModule.mk (thickenedOrientation orientation) R A K₂ := by
    rw [← one_mul (SkeinModule.mk (thickenedOrientation orientation) R A L),
      SkeinAlgebra.one_def, SkeinAlgebra.mk_mul_mk]
    exact phiFour_mk R A hK₂
  rw [e2, SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk, phiFour_mk R A hK₁,
    ← one_mul (SkeinModule.mk (thickenedOrientation orientation) R A K₁), SkeinAlgebra.one_def,
    SkeinAlgebra.mk_mul_mk]
  exact mk_stack_phiFour_eq R A hL₀ hK₁ hK₂

/-- **The operator `Φ₄` commutes with the multiplication by the loop `x₁`**, which runs around
the left hole inside the curve: `Φ₄(x₁ E) = x₁ Φ₄(E)` for every element `E`. -/
theorem phiFour_generator_zero_mul (E : SkeinAlgebra orientation R A) :
    phiFour R A (generator R A 0 * E) = generator R A 0 * phiFour R A E := by
  haveI : T2Space (Opens.interior twicePuncturedDisc) := inferInstance
  induction E using SkeinModule.induction_on with
  | hmk L =>
    refine phiFour_mk_mul_mk R A fun q hq => ?_
    obtain ⟨_, t, s, -, rfl⟩ := hq
    have e : ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
        !₂[-2 + 5 / 4 * cos (2 * π * t), 5 / 4 * sin (2 * π * t)] :=
      coe_toDisc (circle_neg_two_mem_interior_twicePuncturedDisc _)
    have e0 : ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 =
        -2 + 5 / 4 * cos (2 * π * t) := by rw [e]; rfl
    have e1 : ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 =
        5 / 4 * sin (2 * π * t) := by rw [e]; rfl
    have hc := neg_one_le_cos (2 * π * t)
    have hc' := cos_le_one (2 * π * t)
    have hs := neg_one_le_sin (2 * π * t)
    have hs' := sin_le_one (2 * π * t)
    change ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (-13 / 4 : ℝ) (-3 / 4) ∧
      ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4)
    rw [e0, e1]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | hsmul r x hx => rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm]

/-- **The operator `Φ₄` is linear over the polynomials in `x₁`**:
`Φ₄(p(x₁) E) = p(x₁) Φ₄(E)` for every polynomial `p` and every element `E`. -/
theorem phiFour_aeval_generator_zero_mul (p : R[X]) (E : SkeinAlgebra orientation R A) :
    phiFour R A (aeval (generator R A 0) p * E) =
      aeval (generator R A 0) p * phiFour R A E := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, add_mul, map_add, hp, hq]
  | monomial n r =>
    rw [aeval_monomial, mul_assoc, mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
    congr 1
    induction n generalizing E with
    | zero => rw [pow_zero, one_mul, one_mul]
    | succ n ih =>
      rw [pow_succ, mul_assoc, mul_assoc, ih, phiFour_generator_zero_mul]

/-- The values of the operator on the powers of the loop `x₁`: `Φ₄(x₁ ^ n) = x₁ ^ (n + 1)`. -/
theorem phiFour_generator_zero_pow (n : ℕ) :
    phiFour R A (generator R A 0 ^ n) = generator R A 0 ^ (n + 1) := by
  have h := phiFour_aeval_generator_zero_mul R A (X ^ n) 1
  rwa [map_pow, aeval_X, mul_one, phiFour_one, ← pow_succ] at h

/-- **The degree bound on the powers of `x₁`.**  The source states that `Φ₄` raises the double
degree by at most one.  On the monomial `x₁ ^ n`, of double degree `n`, the bound is attained:
`Φ₄` sends it to the monomial `x₁ ^ (n + 1)`, of double degree `n + 1`. -/
theorem phiFour_monomialMap_single_zero (n : ℕ) :
    phiFour R A (monomialMap R A (MvPolynomial.monomial (Finsupp.single 0 n) 1)) =
        monomialMap R A (MvPolynomial.monomial (Finsupp.single 0 (n + 1)) 1) ∧
      doubleDegree (Finsupp.single 0 (n + 1)) = doubleDegree (Finsupp.single 0 n) + 1 := by
  refine ⟨?_, ?_⟩
  · rw [monomialMap_monomial, monomialMap_monomial]
    simp [phiFour_generator_zero_pow]
  · simp [doubleDegree, leftDegree, rightDegree]

/-! ### The operator on the loop around the right hole -/

/-- The loop `x₂` is the class of the framed knot at the height `0` over the circle of radius
`7 / 4` about the centre `(2, 0)` of the right hole. -/
theorem generator_one_eq_mk_sideBand
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL : (L : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      bandSet fun _ : Fin 1 => sideBand) :
    generator R A 1 = SkeinModule.mk (thickenedOrientation orientation) R A L := by
  rw [generator_one_eq_thread_circle (R := R) (A := A) (ρ := 7 / 4) (r := 1 / 4)
    (h := fun _ => 0) (by norm_num) (by norm_num) (by norm_num) contDiff_const (fun _ => rfl)]
  exact thread_X (thickenedOrientation orientation) A isBandFamily_sideBand L hL

/-- **In `ℝ³` the skein `Φ₄(x₂)` is a Hopf link.**  The curve `Φ₄` passes above the loop `x₂` on
one side of the horizontal axis and below it on the other side.  For `A ^ 12 = 1` the linking
functional of `ℝ³`, which is `(-A² - A⁻²) ^ c (-A³) ^ σ` on a framed link with `c` components
and total self-linking number `σ`, takes on `Φ₄(x₂)` the value `(-A² - A⁻²) ^ 2 * A ^ 6` of two
untwisted unknots that are linked once. -/
theorem linking_phiFour_generator_one (hA : A ^ 12 = 1) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (phiFour R A (generator R A 1))) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * (A : R) ^ 6 := by
  rw [generator_one_eq_mk_sideBand R A
      (L := ⟨bandSet fun _ : Fin 1 => sideBand, 1, _, isBandFamily_sideBand, rfl⟩) rfl,
    phiFour_mk R A (K := ⟨bandSet phiFourPair, _, _, isBandFamily_phiFourPair, rfl⟩)
      bandSet_phiFourPair]
  exact linkingFunctional_mk_phiFourPair R A hA rfl

/-- For `A ^ 12 = 1`, the linking functional of `ℝ³` takes on the product `x₁ x₂` the value
`(-A² - A⁻²) ^ 2` of two untwisted unknots that are not linked. -/
theorem linking_generator_zero_mul_generator_one (hA : A ^ 12 = 1) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (generator R A 0 * generator R A 1)) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 := by
  rw [generator_eq_thread_X A 0, generator_eq_thread_X A 1]
  exact LoopsSanity.linking_firstLoop_mul_secondLoop A hA

/-- **The value of `Φ₄(x₂)` in the source, seen in `ℝ³`.**  The proof of Lemma 6.6 of the source
gives, for `k = 1`, `Φ₄(x₂) = (1 - ξ⁴) y + ξ⁻² x₁ x₂`.  For `A ^ 12 = 1` the linking functional
of `ℝ³` takes the same value on the two sides of this formula. -/
theorem linking_phiFour_generator_one_eq (hA : A ^ 12 = 1) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (phiFour R A (generator R A 1))) =
      linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace ((1 - (A : R) ^ 4) • generator R A 2 +
            ((A⁻¹ : Rˣ) : R) ^ 2 • (generator R A 0 * generator R A 1))) := by
  rw [linking_phiFour_generator_one, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    linking_generator, linking_generator_zero_mul_generator_one, smul_eq_mul, smul_eq_mul]
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have h12 : (A : R) ^ 12 = 1 := by rw [← Units.val_pow_eq_pow_val, hA, Units.val_one]
  have hB : ((A⁻¹ : Rˣ) : R) = (A : R) ^ 11 := by
    linear_combination (-((A⁻¹ : Rˣ) : R)) * h12 + (A : R) ^ 11 * hab
  rw [hB]
  linear_combination
    (-(A : R) ^ 54 - (A : R) ^ 42 + (A : R) ^ 38 - 2 * (A : R) ^ 34 - (A : R) ^ 30 +
      (A : R) ^ 26 - 2 * (A : R) ^ 22 + (A : R) ^ 18 - (A : R) ^ 14 - (A : R) ^ 10 +
      (A : R) ^ 6 - (A : R) ^ 2) * h12

/-- **The operator `Φ₄` is not the multiplication by `x₁`**: the curve `Φ₄` is not the loop `x₁`
pushed to the upper face.  For `A² = -1` in a ring in which `8 ≠ 0`, as for `A = i` in `ℂ`, the
skein `Φ₄(x₂)` is not `x₁ x₂`: the linking functional of `ℝ³` takes the value `-4` on the
former and `4` on the latter. -/
theorem phiFour_generator_one_ne {A : Rˣ} (hA : (A : R) ^ 2 = -1) (h8 : (8 : R) ≠ 0) :
    phiFour R A (generator R A 1) ≠ generator R A 0 * generator R A 1 := by
  intro h
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hB : ((A⁻¹ : Rˣ) : R) = -(A : R) := by
    linear_combination ((A⁻¹ : Rˣ) : R) * hA - (A : R) * hab
  have hA12 : A ^ 12 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination
      ((A : R) ^ 10 - (A : R) ^ 8 + (A : R) ^ 6 - (A : R) ^ 4 + (A : R) ^ 2 - 1) * hA)
  have e1 := linking_phiFour_generator_one R A hA12
  have e2 := linking_generator_zero_mul_generator_one R A hA12
  rw [h, e2, hB] at e1
  exact h8 (by
    linear_combination e1 +
      (4 * (A : R) ^ 8 - 4 * (A : R) ^ 6 + 4 * (A : R) ^ 4 - 8 * (A : R) ^ 2 + 8) * hA)

/-- **The operator `Φ₄` is not the multiplication by its value on the unit.**  A curve stacked
on top of every skein would act by `E ↦ Φ₄(1) E`; the curve `Φ₄` is inserted around the skein,
half of it above and half of it below, and for `A² = -1` in a ring in which `8 ≠ 0` the skein
`Φ₄(x₂)` is not `Φ₄(1) x₂`. -/
theorem phiFour_generator_one_ne_phiFour_one_mul {A : Rˣ} (hA : (A : R) ^ 2 = -1)
    (h8 : (8 : R) ≠ 0) :
    phiFour R A (generator R A 1) ≠ phiFour R A 1 * generator R A 1 := by
  rw [phiFour_one]
  exact phiFour_generator_one_ne R hA h8

/-! ### The operator on the polynomials in the loop `x₂` -/

/-- The operator `Φ₄` sends the threading of polynomials along a family of bands to the threading
along the shrunk bands together with the pushed-in curve, the curve being taken once. -/
theorem phiFour_thread {n : ℕ} {a : Fin n → ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ}
    (ha : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) a) (P : Fin n → R[X]) :
    phiFour R A (threadFamily (thickenedOrientation orientation) A P a) =
      threadFamily (thickenedOrientation orientation) A (Fin.append P fun _ : Fin 1 => X)
        (Fin.append (fun i p => phiFourShrink (a i p)) fun _ : Fin 1 => phiFourBand) := by
  obtain ⟨Λ, hΛ⟩ := KCF.exists_linearMap_thread_append (R := R) (A := A) contMDiff_phiFourShrink
    injective_phiFourShrink preserves_phiFourShrink isBandFamily_phiFourBand
    disjoint_range_phiFourShrink fun _ : Fin 1 => X
  rw [← hΛ n a P ha]
  congr 1
  refine SkeinModule.hom_ext (thickenedOrientation orientation) R A fun L => ?_
  obtain ⟨m, b, hb, hL⟩ := L.exists_bands
  have hX : (Fin.append (fun _ : Fin m => (X : R[X])) fun _ : Fin 1 => X) = fun _ => X := by
    funext i
    induction i using Fin.addCases <;> simp
  have hbb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Fin.append (fun i p => phiFourShrink (b i p)) fun _ : Fin 1 => phiFourBand) :=
    (hb.comp_of_preserves contMDiff_phiFourShrink injective_phiFourShrink
      preserves_phiFourShrink).append isBandFamily_phiFourBand (by
        rw [bandSet_comp]
        exact disjoint_range_phiFourShrink.mono_left (image_subset_range _ _))
  rw [phiFour_mk R A (L := L) (K := phiFourInsert L) rfl,
    ← thread_X (thickenedOrientation orientation) A hb L hL, hΛ m b _ hb, hX]
  refine (thread_X (thickenedOrientation orientation) A hbb (phiFourInsert L) ?_).symm
  rw [coe_phiFourInsert, bandSet_append, bandSet_comp phiFourShrink b]
  exact congrArg (fun S => phiFourShrink '' S ∪ _) hL

/-- The operator `Φ₄` on the polynomials in the loop `x₂`: the value on `p(x₂)` is the threading
of `p` along the shrunk loop `x₂` together with the pushed-in curve. -/
theorem phiFour_aeval_generator_one (p : R[X]) :
    phiFour R A (aeval (generator R A 1) p) =
      threadFamily (thickenedOrientation orientation) A ![p, X] (tiltedPair 2) := by
  have hp : Fin.append (fun _ : Fin 1 => p) (fun _ : Fin 1 => (X : R[X])) = ![p, X] := by
    funext i
    fin_cases i <;> rfl
  rw [← (thread_eq_aeval_generator A p).2.1, ← thread_sideBand, phiFour_thread R A
    isBandFamily_sideBand, hp, tiltedPair_eq_append]
  rfl

/-- **The value of the operator `Φ₄` on the loop `x₂`**: `Φ₄(x₂) = (1 - A⁴) y + A⁻² x₁ x₂`.  It is
the formula of the proof of Lemma 6.6 of the source for `k = 1`, over every commutative ring and
for every unit `A`.  The curve `Φ₄` and the loop `x₂` cross twice, and the four smoothings of the
two crossings give the loop `y`, twice, the product `x₁ x₂`, and a trivial knot next to `y`. -/
theorem phiFour_generator_one :
    phiFour R A (generator R A 1) = (1 - (A : R) ^ 4) • generator R A 2 +
      ((A⁻¹ : Rˣ) : R) ^ 2 • (generator R A 0 * generator R A 1) := by
  have h := phiFour_aeval_generator_one R A X
  rw [aeval_X] at h
  rw [h, thread_X_tiltedPair, generator_eq_thread_X A 0, generator_eq_thread_X A 1,
    generator_eq_thread_X A 2]
  rfl

/-- **The recursion of the operator `Φ₄` along the powers of the loop `x₂`**. -/
theorem phiFour_mul_generator_one_sq (p : R[X]) :
    phiFour R A (aeval (generator R A 1) (p * X ^ 2)) +
        generator R A 1 ^ 2 * phiFour R A (aeval (generator R A 1) p) +
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 • phiFour R A (aeval (generator R A 1) p) =
      ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
        (generator R A 1 * phiFour R A (aeval (generator R A 1) (p * X))) := by
  have h := thread_tiltedPair_cubic A p
  rwa [(thread_eq_aeval_generator A (X ^ 2)).2.1, (thread_eq_aeval_generator A X).2.1, map_pow,
    aeval_X, ← phiFour_aeval_generator_one, ← phiFour_aeval_generator_one,
    ← phiFour_aeval_generator_one] at h

/-- **The formula of Lemma 6.6 of the source for the operator `Φ₄`**:
`Φ₄(T_k(x₂)) = A² (A^{-2k} - A^{2k}) y S_{k-1}(x₂) + x₁ (A^{-2k} S_k(x₂) - A^{2k} S_{k-2}(x₂))`,
with the Chebyshev polynomials `T_k = Chebyshev.C` and `S_k = Chebyshev.S`. -/
theorem phiFour_chebyshev (k : ℕ) :
    phiFour R A (aeval (generator R A 1) (Chebyshev.C R k)) =
      ((A : R) ^ 2 * (((A⁻¹ : Rˣ) : R) ^ (2 * k) - (A : R) ^ (2 * k))) •
          (generator R A 2 * aeval (generator R A 1) (Chebyshev.S R (k - 1))) +
        generator R A 0 *
          (((A⁻¹ : Rˣ) : R) ^ (2 * k) • aeval (generator R A 1) (Chebyshev.S R k) -
            (A : R) ^ (2 * k) • aeval (generator R A 1) (Chebyshev.S R (k - 2))) := by
  have h := apply_chebyshev_of_cubic (commute_generator A 1 0) (commute_generator A 1 2)
    (a := (A : R) ^ 2) (b := ((A⁻¹ : Rˣ) : R) ^ 2) (by rw [← mul_pow]; simp)
    (phiFour R A ∘ₗ (aeval (generator R A 1)).toLinearMap)
    (fun p => phiFour_mul_generator_one_sq R A p)
    (by simp [phiFour_one]) (by simp [phiFour_generator_one, ← pow_mul]) k
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← pow_mul] using h

/-- **The eigenvalue `A^{2N} x₁` of the source.**  For `A^{4N} = 1` the operator `Φ₄` multiplies
every element `a(x₁) T_N(x₂)` by `A^{2N} x₁`. -/
theorem phiFour_mul_chebyshev {N : ℕ} (hA : (A : R) ^ (4 * N) = 1) (a : R[X]) :
    phiFour R A (aeval (generator R A 0) a * aeval (generator R A 1) (Chebyshev.C R N)) =
      (A : R) ^ (2 * N) • (generator R A 0 *
        (aeval (generator R A 0) a * aeval (generator R A 1) (Chebyshev.C R N))) := by
  have : T2Space (Opens.interior twicePuncturedDisc) := inferInstance
  have hab : ((A⁻¹ : Rˣ) : R) ^ (2 * N) * (A : R) ^ (2 * N) = 1 := by rw [← mul_pow]; simp
  have hB : ((A⁻¹ : Rˣ) : R) ^ (2 * N) = (A : R) ^ (2 * N) := by
    have h4 : (A : R) ^ (2 * N) * (A : R) ^ (2 * N) = 1 := by
      rw [← pow_add, ← hA]
      congr 1
      ring
    linear_combination (A : R) ^ (2 * N) * hab - ((A⁻¹ : Rˣ) : R) ^ (2 * N) * h4
  have hC : Chebyshev.C R N = Chebyshev.S R N - Chebyshev.S R (N - 2) := by
    rw [Chebyshev.C_eq_S_sub_X_mul_S, Chebyshev.S_eq R N]
    ring
  have hx : aeval (generator R A 0) a * generator R A 0 =
      generator R A 0 * aeval (generator R A 0) a := by
    have h := congrArg (aeval (generator R A 0)) (mul_comm a X)
    rwa [map_mul, map_mul, aeval_X] at h
  rw [phiFour_aeval_generator_zero_mul, phiFour_chebyshev, hB, sub_self, mul_zero, zero_smul,
    zero_add, ← smul_sub, ← map_sub, ← hC, mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc,
    hx]

/-- **The skein `Φ₄(x₂³)`**, which the source draws next to the curve:
`Φ₄(x₂³) = ((A⁻⁴ - A⁸) x₂² + 3 - 3 A⁴ + A⁸ - A⁻⁴) y + (A⁻⁶ x₂² + 3 A⁻² - 2 A⁻⁶ - A⁶) x₁ x₂`. -/
theorem phiFour_generator_one_pow_three :
    phiFour R A (generator R A 1 ^ 3) =
      (((A⁻¹ : Rˣ) : R) ^ 4 - (A : R) ^ 8) • (generator R A 2 * generator R A 1 ^ 2) +
        (3 - 3 * (A : R) ^ 4 + (A : R) ^ 8 - ((A⁻¹ : Rˣ) : R) ^ 4) • generator R A 2 +
        ((A⁻¹ : Rˣ) : R) ^ 6 • (generator R A 0 * generator R A 1 ^ 3) +
        (3 * ((A⁻¹ : Rˣ) : R) ^ 2 - 2 * ((A⁻¹ : Rˣ) : R) ^ 6 - (A : R) ^ 6) •
          (generator R A 0 * generator R A 1) := by
  have : T2Space (Opens.interior twicePuncturedDisc) := inferInstance
  have hab : (A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow]; simp
  have h3 : Chebyshev.C R 3 = X ^ 3 - (3 : R) • X := by
    have h := Chebyshev.C_add_two R 1
    norm_num [Chebyshev.C_two, Chebyshev.C_one] at h
    rw [h, smul_eq_C_mul, map_ofNat]
    ring
  have s3 : Chebyshev.S R 3 = X ^ 3 - (2 : R) • X := by
    have h := Chebyshev.S_add_two R 1
    norm_num [Chebyshev.S_two, Chebyshev.S_one] at h
    rw [h, smul_eq_C_mul, map_ofNat]
    ring
  have h := phiFour_chebyshev R A 3
  norm_num [h3, s3, Chebyshev.S_two, Chebyshev.S_one] at h
  rw [sub_eq_iff_eq_add.1 h, phiFour_generator_one]
  simp only [mul_sub, mul_one, mul_smul_comm, smul_sub, smul_add, smul_smul]
  match_scalars
  · linear_combination ((A⁻¹ : Rˣ) : R) ^ 4 * hab
  · linear_combination -((A⁻¹ : Rˣ) : R) ^ 4 * hab
  · ring
  · ring

/-! ### The degree -/

/-- **The skein algebra is the polynomial ring in the loops `x₁`, `x₂` and `y`**: every element is a
combination of the monomials in one way. -/
theorem bijective_monomialMap : Function.Bijective (monomialMap R A) := by
  obtain ⟨e, he⟩ := Checks.TwicePuncturedDisc.exists_mvPolynomial_algEquiv R A
  have h : monomialMap R A = e.toLinearMap := by
    refine (MvPolynomial.basisMonomials (Fin 3) R).ext fun m => ?_
    rw [MvPolynomial.coe_basisMonomials, monomialMap_monomial, AlgEquiv.toLinearMap_apply]
    change _ = e (MvPolynomial.monomial m 1)
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun i => pow_zero _, Fin.prod_univ_three,
      MvPolynomial.C_1, one_mul, map_mul, map_mul, map_pow, map_pow, map_pow, he, he, he]
  rw [h]
  exact e.bijective

/-- The monomial `x₂ ^ b y ^ c` is the class of a stack of `b` circles around the right hole and `c`
circles around both holes. -/
theorem thread_circleBand (b c : ℕ) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin (b + c) => (X : R[X]))
        (fun i : Fin (b + c) => circleBand b i) = generator R A 1 ^ b * generator R A 2 ^ c := by
  have : T2Space (Opens.interior twicePuncturedDisc) := inferInstance
  have key : ∀ n : ℕ, threadFamily (thickenedOrientation orientation) A
      (fun _ : Fin n => (X : R[X])) (fun i : Fin n => circleBand b i) =
        generator R A 1 ^ min n b * generator R A 2 ^ (n - b) := by
    intro n
    induction n with
    | zero =>
      rw [thread_fin_zero, Nat.zero_min, Nat.zero_sub, pow_zero, pow_zero, mul_one]
      rfl
    | succ n ih =>
      have hX : (fun _ : Fin (n + 1) => (X : R[X])) =
          Fin.append (fun _ : Fin n => X) fun _ : Fin 1 => X := by
        funext i
        induction i using Fin.addCases <;> simp
      rw [hX, ← append_circleBand, thread_append_of_above orientation A
        (isBandFamily_circleBand b n) (isBandFamily_circleBand_one b n) (circleBand_above b n), ih]
      rcases circle_cases b n with ⟨h, ha, h1, h2⟩ | ⟨h, ha, h1, h2⟩
      · have e : threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
            (fun _ => circleBand b n) = generator R A 1 := by
          rw [circleBand, ha]
          exact (generator_one_eq_thread_circle A (by linarith) (by linarith) (by norm_num)
            contDiff_const fun _ => rfl).symm
        rw [e, min_eq_left h.le, min_eq_left h, Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le h,
          pow_zero, mul_one, mul_one, pow_succ]
      · have e : threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
            (fun _ => circleBand b n) = generator R A 2 := by
          rw [circleBand, ha]
          simp only [ellipseKnot, zero_add]
          exact (generator_two_eq_thread_circle A (by linarith) (by linarith) (by norm_num)
            contDiff_const fun _ => rfl).symm
        rw [e, min_eq_right h, min_eq_right (h.trans n.le_succ), Nat.succ_sub h, pow_succ,
          mul_assoc]
  rw [key, min_eq_right (Nat.le_add_right b c), Nat.add_sub_cancel_left]

/-- The value of the operator at a monomial is a combination of monomials which go at most once more
around the left hole and at most as often around the right hole. -/
theorem phiFour_monomial_mem (a b c : ℕ) :
    phiFour R A (generator R A 0 ^ a * generator R A 1 ^ b * generator R A 2 ^ c) ∈
      degreeSpan R A (a + c + 1) (b + c) := by
  have : T2Space (Opens.interior twicePuncturedDisc) := inferInstance
  have h1 : phiFour R A (generator R A 1 ^ b * generator R A 2 ^ c) ∈
      degreeSpan R A (c + 1) (b + c) := by
    have hX : (Fin.append (fun _ : Fin (b + c) => (X : R[X])) fun _ : Fin 1 => X) = fun _ => X := by
      funext i
      induction i using Fin.addCases <;> simp
    obtain ⟨L, hL⟩ : ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
        (L : Set (Opens.interior twicePuncturedDisc × ℝ)) = bandSet (phiFourStack b (b + c)) :=
      ⟨⟨_, _, _, isBandFamily_phiFourStack b (b + c), rfl⟩, rfl⟩
    rw [← thread_circleBand R A b c, phiFour_thread R A (isBandFamily_circleBand b (b + c)), hX]
    change threadFamily _ A _ (phiFourStack b (b + c)) ∈ _
    rw [thread_X _ A (isBandFamily_phiFourStack b (b + c)) L hL]
    exact mk_mem_degreeSpan_of_circleBand R A b c hL
  have h2 := phiFour_aeval_generator_zero_mul R A (X ^ a)
    (generator R A 1 ^ b * generator R A 2 ^ c)
  rw [map_pow, aeval_X] at h2
  rw [mul_assoc, h2, show a + c + 1 = a + (c + 1) from rfl, ← zero_add (b + c)]
  exact mul_mem_degreeSpan (Submodule.subset_span ⟨a, 0, 0, le_rfl, le_rfl, by simp⟩) h1

/-- **The monomials of `Φ₄(E)`.**  Let `p` and `q` be the polynomials of the skeins `E` and
`Φ₄(E)`.  For every monomial of `q` there is a monomial of `p` whose left degree is smaller by at
most one and whose right degree is not smaller. -/
theorem exists_mem_support_of_phiFour_eq {p q : MvPolynomial (Fin 3) R}
    (h : phiFour R A (monomialMap R A p) = monomialMap R A q) {m : Fin 3 →₀ ℕ}
    (hm : m ∈ q.support) :
    ∃ m' ∈ p.support, leftDegree m ≤ leftDegree m' + 1 ∧ rightDegree m ≤ rightDegree m' := by
  set S : Set (Fin 3 →₀ ℕ) :=
    {m | ∃ m' ∈ p.support, leftDegree m ≤ leftDegree m' + 1 ∧ rightDegree m ≤ rightDegree m'}
  have key : phiFour R A (monomialMap R A p) ∈
      (MvPolynomial.restrictSupport R S).map (monomialMap R A) := by
    rw [p.as_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun m' hm' => ?_
    have e : MvPolynomial.monomial m' (p.coeff m') = p.coeff m' • MvPolynomial.monomial m' 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, monomialMap_monomial]
    refine Submodule.smul_mem _ _ (Submodule.span_le.2 ?_ (phiFour_monomial_mem R A _ _ _))
    rintro _ ⟨a, b, c, h1, h2, rfl⟩
    refine ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![a, b, c]) 1, ?_, ?_⟩
    · refine (MvPolynomial.mem_restrictSupport_iff R).2 fun m'' hm'' => ?_
      rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm'')]
      exact ⟨m', hm', h1, h2⟩
    · rw [monomialMap_monomial]
      rfl
  obtain ⟨q', hq', h'⟩ := key
  rw [(bijective_monomialMap R A).1 (h'.trans h)] at hq'
  exact (MvPolynomial.mem_restrictSupport_iff R).1 hq' hm

/-- **The operator raises the double degree by at most one**, formula (22) of the source: if `p` and
`q` are the polynomials of the skeins `E` and `Φ₄(E)`, then `deg q ≤ deg p + 1`. -/
theorem sup_doubleDegree_le {p q : MvPolynomial (Fin 3) R}
    (h : phiFour R A (monomialMap R A p) = monomialMap R A q) :
    q.support.sup doubleDegree ≤ p.support.sup doubleDegree + 1 := by
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨m', hm', h1, h2⟩ := exists_mem_support_of_phiFour_eq R A h hm
  have h3 := Finset.le_sup (f := doubleDegree) hm'
  unfold doubleDegree at h3 ⊢
  omega

end Skein.TwicePuncturedDisc.PhiFourSanity

end
