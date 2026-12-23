/-
Tests for the shear parameters of an immersion of the universal covering space of a surface in
the hyperbolic plane.
-/
import Canon.Teichmuller.Shear
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Lemmas.Teichmuller.AnnulusShear
import Canon.Lemmas.Teichmuller.CoveringChange
import Canon.Lemmas.Teichmuller.Development
import Canon.Lemmas.Teichmuller.ShearExchange
import Canon.Lemmas.Teichmuller.ShearHolonomy
import Canon.Lemmas.Teichmuller.SimplyConnectedExamples
import Canon.Lemmas.Teichmuller.SphereShear
import Canon.Lemmas.Teichmuller.TriangleAlone
import Canon.Lemmas.Teichmuller.UniversalCover
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Tests for shear parameters

The first tests are about the normal form in which the definition is written.  The standard
ideal triangle is carried to itself by the Möbius transformation of order three that permutes
`-1`, `0`, `∞`; the map `z ↦ -z̄` is an isometry of the hyperbolic plane that fixes the points
of the half-line from `0` to `∞`, and the map `z ↦ t z` is an isometry that moves the points of
this half-line by the distance `|log t|`, upwards when `t > 1`; the image of the standard
triangle under `z ↦ -t z̄` is the ideal triangle with vertices `0`, `t`, `∞`; and the Möbius
transformation that puts a face in normal form acts in one way only.

The exchange of a diagonal is tested in this normal form.  The standard ideal triangle and the
ideal triangle with vertices `0`, `t`, `∞` make up an ideal quadrilateral, cut along a diagonal
with shear `t`.  The two triangles cut by the other diagonal have shear `1 / t`; and a triangle
next to a side of the quadrilateral, with shear `s` before the exchange, has the shear
`(1 + t) s` or `(1 + 1 / t)⁻¹ s` after it, the same for two opposite sides.

The examples are the ideal triangle alone and the ideal square.  On a single ideal triangle
the maps with shear parameters are the continuous maps that are, up to a Möbius transformation,
a parametrisation of the standard ideal triangle.  The square is made of two ideal triangles of
the upper half-plane, with vertices `∞, -1, 0` and `∞, 0, t`, glued along the vertical half-line
above `0`.  It is simply connected, so it is its own universal covering space; its shear
parameter along the diagonal is `t`, and `1` on the four sides.  The empty space, two copies of
a surface, a projection that exchanges two points of the surface, any space over a closed
surface, the mirror image of a map with shear parameters, and a map whose faces stay away from
the circle at infinity have no shear parameters.

The next tests are general.  A surface with shear parameters is connected.  The shear parameters
of a map are unique; they do not change when the map is followed by a Möbius transformation, or
when the universal covering space is replaced by another one, which is homeomorphic to it over
the surface; for a developing map, one lift of each face is enough to find them; the developed
image of a face and the shear parameters determine the developed images of the neighbouring
faces, so that the family of the developed triangles is unique up to an isometry of the
hyperbolic plane that preserves the orientation.  A covering transformation carries the
developed triangles to developed triangles by such an isometry, and these isometries form the
only homomorphism from the group of the covering transformations to `PSL(2, ℝ)` that does so:
the homomorphism of the source.

The last tests are about the construction of the source.  On every ideal triangulation of a
connected surface, the families of numbers that are shear parameters of some map on a universal
covering space are the families of positive numbers with the value `1` on the boundary edges.
Two surfaces that are not simply connected are worked out: the annulus made of two ideal
triangles, whose universal covering space is a strip of triangles on which the covering
transformations are the shifts and act on the hyperbolic plane by the dilations
`z ↦ exp (ℓ n) z`, and the sphere with three punctures made of two ideal triangles, whose
complete hyperbolic structure is developed by the identity of the upper half-plane and has the
shear parameters `1, 1, 1`.
-/

namespace Teichmuller

namespace ShearSanity

open UpperHalfPlane Topology Filter
open scoped MatrixGroups

universe u

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- The point with barycentric coordinates `y` of the ideal triangle of the upper half-plane with
vertices `∞`, `a`, `b`, in this order, for real numbers `a < b`: the point
`(a y₁ + b y₂ + i (y₀ + (b - a) √(y₁ y₂))) / (y₁ + y₂)`.  The side `y₂ = 0` runs along the
vertical half-line above `a`, the side `y₁ = 0` along the vertical half-line above `b`, and the
side `y₀ = 0` along the half-circle from `a` to `b`. -/
noncomputable def idealTrianglePoint (a b : ℝ) (y : Fin 3 → ℝ) : ℂ :=
  ((a * y 1 + b * y 2 : ℝ) + ((y 0 + (b - a) * Real.sqrt (y 1 * y 2) : ℝ) : ℂ) * Complex.I) /
    ((y 1 + y 2 : ℝ) : ℂ)

/-! ### The standard ideal triangle -/

/-- The standard ideal triangle is the region between the vertical half-lines above `-1` and
above `0` and outside the half-circle of diameter `[-1, 0]`, and it is carried to itself by the
Möbius transformation `z ↦ -1 / (z + 1)`, which has order three and sends `-1` to `∞`, `∞` to
`0` and `0` to `-1`: its three sides are the geodesics that join these three points. -/
theorem mem_standardTriangle_iff_norm (z w : ℍ) (hw : (w : ℂ) = -1 / ((z : ℂ) + 1)) :
    (z ∈ standardTriangle ↔ -1 ≤ z.re ∧ z.re ≤ 0 ∧ 1 / 2 ≤ ‖(z : ℂ) + 1 / 2‖) ∧
      (w ∈ standardTriangle ↔ z ∈ standardTriangle) := by
  constructor
  · have e : ‖(z : ℂ) + 1 / 2‖ ^ 2 = Complex.normSq (z : ℂ) + z.re + 1 / 4 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp
      ring
    have h2 : (1 / 2 ≤ ‖(z : ℂ) + 1 / 2‖) ↔ 0 ≤ Complex.normSq (z : ℂ) + z.re := by
      rw [← abs_of_nonneg (norm_nonneg ((z : ℂ) + 1 / 2)),
        ← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← sq_le_sq, e]
      constructor <;> intro h <;> linarith
    rw [mem_standardTriangle_iff, h2]
  · have e : w = standardRotation • z := UpperHalfPlane.ext (by rw [hw, standardRotation_smul_coe])
    rw [e, standardRotation_smul_mem_iff]

/-- The map `z ↦ -z̄` is the hyperbolic reflection across the geodesic from `0` to `∞`: it is an
isometry of the hyperbolic plane, and its fixed points are the points of this geodesic. -/
theorem dist_reflection {z w z' w' : ℍ} (hz : (z' : ℂ) = -(starRingEnd ℂ) (z : ℂ))
    (hw : (w' : ℂ) = -(starRingEnd ℂ) (w : ℂ)) :
    dist z' w' = dist z w ∧ (z' = z ↔ z.re = 0) := by
  have hzi : z'.im = z.im := by
    have := congrArg Complex.im hz
    simpa using this
  have hwi : w'.im = w.im := by
    have := congrArg Complex.im hw
    simpa using this
  constructor
  · rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq, hzi, hwi, hz, hw]
    congr 3
    rw [Complex.dist_eq, Complex.dist_eq, ← norm_neg, ← Complex.norm_conj]
    congr 1
    simp
    ring
  · constructor
    · intro h
      have := congrArg Complex.re hz
      rw [h] at this
      simp at this
      linarith
    · intro h
      apply UpperHalfPlane.ext
      rw [hz]
      apply Complex.ext
      · simp [h]
      · simp

/-- For `t > 0` the map `z ↦ t z` is the hyperbolic translation of length `log t` along the
geodesic from `0` to `∞`, directed from `0` to `∞`: it is an isometry of the hyperbolic plane,
and it moves each point of this geodesic to a point of the geodesic at the distance `|log t|`,
which is higher when `t > 1`. -/
theorem dist_translation {t : ℝ} (ht : 0 < t) {z w z' w' : ℍ} (hz : (z' : ℂ) = t * (z : ℂ))
    (hw : (w' : ℂ) = t * (w : ℂ)) :
    dist z' w' = dist z w ∧
      (z.re = 0 → z'.re = 0 ∧ dist z z' = |Real.log t| ∧ (1 < t → z.im < z'.im)) := by
  have hzi : z'.im = t * z.im := by
    have := congrArg Complex.im hz
    simpa using this
  have hwi : w'.im = t * w.im := by
    have := congrArg Complex.im hw
    simpa using this
  constructor
  · rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq, hzi, hwi, hz, hw]
    congr 2
    have e1 : dist ((t : ℂ) * (z : ℂ)) ((t : ℂ) * (w : ℂ)) = t * dist (z : ℂ) (w : ℂ) := by
      rw [Complex.dist_eq, Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht]
    have e2 : √(t * z.im * (t * w.im)) = t * √(z.im * w.im) := by
      rw [show t * z.im * (t * w.im) = t ^ 2 * (z.im * w.im) by ring,
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    rw [e1, e2]
    have h3 : 0 < √(z.im * w.im) := Real.sqrt_pos.2 (mul_pos z.im_pos w.im_pos)
    field_simp
  · intro h0
    have hre : z'.re = 0 := by
      have := congrArg Complex.re hz
      simpa [h0] using this
    refine ⟨hre, ?_, fun h1 => ?_⟩
    · rw [UpperHalfPlane.dist_of_re_eq (h0.trans hre.symm), hzi,
        Real.log_mul ht.ne' z.im_pos.ne', Real.dist_eq]
      rw [show Real.log z.im - (Real.log t + Real.log z.im) = -Real.log t by ring, abs_neg]
    · rw [hzi]
      nlinarith [z.im_pos]

/-- For `t > 0` the image of the standard ideal triangle under `z ↦ -t z̄` is the ideal triangle
with vertices `0`, `t`, `∞`: the region between the vertical half-lines above `0` and above `t`
and outside the half-circle of diameter `[0, t]`.  For `t ≤ 0` it is empty. -/
theorem mem_shearedTriangle_iff_norm (t : ℝ) (w : ℍ) :
    (0 < t → (w ∈ shearedTriangle t ↔ 0 ≤ w.re ∧ w.re ≤ t ∧ t / 2 ≤ ‖(w : ℂ) - t / 2‖)) ∧
      (t ≤ 0 → w ∉ shearedTriangle t) := by
  constructor
  · intro ht
    have e : ‖(w : ℂ) - t / 2‖ ^ 2 = Complex.normSq (w : ℂ) - t * w.re + t ^ 2 / 4 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp
      ring
    have h2 : (t / 2 ≤ ‖(w : ℂ) - t / 2‖) ↔ t * w.re ≤ Complex.normSq (w : ℂ) := by
      rw [← abs_of_nonneg (norm_nonneg ((w : ℂ) - t / 2)), ← abs_of_pos (by positivity : 0 < t / 2),
        ← sq_le_sq, e]
      constructor <;> intro h <;> nlinarith
    rw [mem_shearedTriangle_iff ht, h2]
  · rintro ht ⟨z, -, hz⟩
    have h := congrArg Complex.im hz
    simp at h
    nlinarith [w.im_pos, z.im_pos]

/-! ### Faces in normal form -/

/-- A parametrisation of the standard ideal triangle puts one corner only at `0`: the three
limits `0`, `∞`, `-1` at the three missing vertices are different. -/
theorem isStandardFace_index_unique {c : Surface.idealTriangle → ℍ} {k k' : Fin 3}
    (h : IsStandardFace c k) (h' : IsStandardFace c k') : k = k' := by
  have key : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
  rcases key k k' with rfl | rfl | rfl
  · rfl
  · exfalso
    have h0 : Tendsto (fun y => (c y).im) (cornerFilter (k + 1)) (𝓝 0) :=
      (Complex.continuous_im.tendsto 0).comp h'.2.2.1
    have := idealVertex_neBot (k + 1)
    exact not_tendsto_nhds_of_tendsto_atTop h.2.2.2.1 0 h0
  · exfalso
    have := idealVertex_neBot (k + 2)
    have e := tendsto_nhds_unique h'.2.2.1 h.2.2.2.2
    norm_num at e

/-- The parametrisation of the ideal triangle with vertices `∞, -1, 0` is a parametrisation of
the standard ideal triangle with the corner `2` at `0`, the corner `0` at `∞` and the corner `1`
at `-1`, and with no other corner at `0`. -/
theorem isStandardFace_idealTrianglePoint {c : Surface.idealTriangle → ℍ}
    (hc : ∀ y : Surface.idealTriangle, (c y : ℂ) = idealTrianglePoint (-1) 0 y) (k : Fin 3) :
    IsStandardFace c k ↔ k = 2 :=
  ⟨fun h => isStandardFace_index_unique h (isStandardFace_idealPoint hc),
    fun h => h ▸ isStandardFace_idealPoint hc⟩

/-- The Möbius transformation that puts a face in normal form is unique: if the matrices `g₁`
and `g₂` of `SL(2, ℝ)` both carry the map `d` to a parametrisation of the standard ideal
triangle with the corner `k` at `0`, then `g₁ = g₂` or `g₁ = -g₂`, and the two matrices act in
the same way on the hyperbolic plane. -/
theorem isStandardFace_smul_unique {d : Surface.idealTriangle → ℍ} {k : Fin 3} {g₁ g₂ : SL(2, ℝ)}
    (h₁ : IsStandardFace (fun y => g₁ • d y) k) (h₂ : IsStandardFace (fun y => g₂ • d y) k) :
    g₁ = g₂ ∨ g₁ = -g₂ := by
  have h : ∀ z : ℍ, (g₂⁻¹ * g₁) • z = z := fun z => by
    rw [mul_smul, IsStandardFace.smul_eq_smul h₁ h₂ z, inv_smul_smul]
  rcases sl2_eq_one_or_neg_one_of_eventually_fix (g₂⁻¹ * g₁) UpperHalfPlane.I
    (Eventually.of_forall h) with e | e
  · left
    rw [← mul_one g₂, ← e, mul_inv_cancel_left]
  · right
    rw [← mul_neg_one g₂, ← e, mul_inv_cancel_left]

/-- A face that can be put in normal form with one corner at `0` can be put in normal form with
any corner at `0`: the standard ideal triangle has a rotation of order three. -/
theorem exists_isStandardFace_iff (d : Surface.idealTriangle → ℍ) (k k' : Fin 3) :
    (∃ g : SL(2, ℝ), IsStandardFace (fun y => g • d y) k) ↔
      ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • d y) k' := by
  have step : ∀ j : Fin 3, (∃ g : SL(2, ℝ), IsStandardFace (fun y => g • d y) j) →
      ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • d y) (j + 1) := by
    rintro j ⟨g, hg⟩
    exact ⟨standardRotation * g, by simpa only [mul_smul] using hg.rotate⟩
  have all : ∀ j j' : Fin 3, (∃ g : SL(2, ℝ), IsStandardFace (fun y => g • d y) j) →
      ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • d y) j' := by
    intro j j' h
    have key : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 1 + 1 := by decide
    rcases key j j' with rfl | rfl | rfl
    · exact h
    · exact step j h
    · exact step _ (step j h)
  exact ⟨all k k', all k' k⟩

/-! ### The exchange of a diagonal -/

/-- The other diagonal.  The standard ideal triangle and the ideal triangle with vertices `0`,
`t`, `∞`, with shear `t` along their common side, make up the ideal quadrilateral with vertices
`-1`, `0`, `t`, `∞`.  Its other diagonal is the half-circle from `-1` to `t`, with centre
`(t - 1) / 2` and radius `(t + 1) / 2`.  The two ideal triangles that it cuts have shear `1 / t`:
a Möbius transformation carries the part of the quadrilateral inside the half-circle onto the
standard ideal triangle, and the part outside it onto the ideal triangle with vertices `0`,
`1 / t`, `∞`. -/
theorem shear_diagonal_exchange {t : ℝ} (ht : 0 < t) :
    ∃ g : SL(2, ℝ), ∀ z : ℍ,
      (g • z ∈ standardTriangle ↔
        z ∈ standardTriangle ∪ shearedTriangle t ∧ ‖(z : ℂ) - (t - 1) / 2‖ ≤ (t + 1) / 2) ∧
      (g • z ∈ shearedTriangle t⁻¹ ↔
        z ∈ standardTriangle ∪ shearedTriangle t ∧ (t + 1) / 2 ≤ ‖(z : ℂ) - (t - 1) / 2‖) :=
  ⟨exchangeInner t, fun z => ⟨exchangeInner_smul_mem_standardTriangle_iff ht z,
    exchangeInner_smul_mem_shearedTriangle_iff ht z⟩⟩

/-- Two opposite sides of the quadrilateral after the exchange of its diagonal: the side from
`∞` to `-1` and the side from `0` to `t`.  Before the exchange such a side belongs to one of the
two triangles cut by the diagonal from `0` to `∞`, and after it to one of the two triangles cut
by the half-circle from `-1` to `t`.  The transformation `g₁` puts the first triangle in normal
form and `g₂` the second one, and every triangle that has the shear `s` from the first has the
shear `(1 + t) s` from the second. -/
theorem shear_diagonal_exchange_mul {t : ℝ} (ht : 0 < t) :
    (∃ g₁ g₂ : SL(2, ℝ), ∀ z : ℍ, (g₁ • z ∈ standardTriangle ↔ z ∈ standardTriangle) ∧
      (g₂ • z ∈ standardTriangle ↔
        z ∈ standardTriangle ∪ shearedTriangle t ∧ (t + 1) / 2 ≤ ‖(z : ℂ) - (t - 1) / 2‖) ∧
      ∀ s : ℝ, 0 < s → (g₂ • z ∈ shearedTriangle ((1 + t) * s) ↔ g₁ • z ∈ shearedTriangle s)) ∧
    ∃ g₁ g₂ : SL(2, ℝ), ∀ z : ℍ, (g₁ • z ∈ standardTriangle ↔ z ∈ shearedTriangle t) ∧
      (g₂ • z ∈ standardTriangle ↔
        z ∈ standardTriangle ∪ shearedTriangle t ∧ ‖(z : ℂ) - (t - 1) / 2‖ ≤ (t + 1) / 2) ∧
      ∀ s : ℝ, 0 < s → (g₂ • z ∈ shearedTriangle ((1 + t) * s) ↔ g₁ • z ∈ shearedTriangle s) := by
  have hc : 0 < 1 + t := by positivity
  refine ⟨⟨standardRotation, exchangeOuter t, fun z => ⟨standardRotation_smul_mem_iff z,
    exchangeOuter_smul_mem_iff ht z, fun s hs =>
      mem_shearedTriangle_mul_iff hc hs (exchangeOuter_smul_coe_left ht z)⟩⟩,
    standardRotation * standardRotation * shearAffine t,
    standardRotation * standardRotation * exchangeInner t, fun z => ⟨?_, ?_, fun s hs =>
      mem_shearedTriangle_mul_iff hc hs (exchangeInner_smul_coe_right ht z)⟩⟩
  · rw [mul_smul, mul_smul, standardRotation_smul_mem_iff, standardRotation_smul_mem_iff,
      shearAffine_smul_mem_iff ht]
  · rw [mul_smul, mul_smul, standardRotation_smul_mem_iff, standardRotation_smul_mem_iff,
      exchangeInner_smul_mem_standardTriangle_iff ht]

/-- The two other sides of the quadrilateral after the exchange of its diagonal: the side from
`-1` to `0` and the side from `t` to `∞`.  The transformation `g₁` puts in normal form the
triangle to which the side belongs before the exchange and `g₂` the triangle to which it belongs
after it, and every triangle that has the shear `s` from the first has the shear
`(1 + 1 / t)⁻¹ s` from the second. -/
theorem shear_diagonal_exchange_div {t : ℝ} (ht : 0 < t) :
    (∃ g₁ g₂ : SL(2, ℝ), ∀ z : ℍ, (g₁ • z ∈ standardTriangle ↔ z ∈ standardTriangle) ∧
      (g₂ • z ∈ standardTriangle ↔
        z ∈ standardTriangle ∪ shearedTriangle t ∧ ‖(z : ℂ) - (t - 1) / 2‖ ≤ (t + 1) / 2) ∧
      ∀ s : ℝ, 0 < s →
        (g₂ • z ∈ shearedTriangle ((1 + t⁻¹)⁻¹ * s) ↔ g₁ • z ∈ shearedTriangle s)) ∧
    ∃ g₁ g₂ : SL(2, ℝ), ∀ z : ℍ, (g₁ • z ∈ standardTriangle ↔ z ∈ shearedTriangle t) ∧
      (g₂ • z ∈ standardTriangle ↔
        z ∈ standardTriangle ∪ shearedTriangle t ∧ (t + 1) / 2 ≤ ‖(z : ℂ) - (t - 1) / 2‖) ∧
      ∀ s : ℝ, 0 < s →
        (g₂ • z ∈ shearedTriangle ((1 + t⁻¹)⁻¹ * s) ↔ g₁ • z ∈ shearedTriangle s) := by
  have hc : 0 < (1 + t⁻¹)⁻¹ := by positivity
  refine ⟨⟨standardRotation * standardRotation, standardRotation * exchangeInner t, fun z =>
    ⟨?_, ?_, fun s hs => mem_shearedTriangle_mul_iff hc hs (exchangeInner_smul_coe_left ht z)⟩⟩,
    shearAffine t, standardRotation * standardRotation * exchangeOuter t, fun z =>
      ⟨shearAffine_smul_mem_iff ht z, ?_, fun s hs =>
        mem_shearedTriangle_mul_iff hc hs (exchangeOuter_smul_coe_right ht z)⟩⟩
  · rw [mul_smul, standardRotation_smul_mem_iff, standardRotation_smul_mem_iff]
  · rw [mul_smul, standardRotation_smul_mem_iff, exchangeInner_smul_mem_standardTriangle_iff ht]
  · rw [mul_smul, mul_smul, standardRotation_smul_mem_iff, standardRotation_smul_mem_iff,
      exchangeOuter_smul_mem_iff ht]

/-! ### The ideal square -/

/-- The ideal square made of the ideal triangles with vertices `∞, -1, 0` and `∞, 0, t`, glued
along the half-line above `0`, which is the diagonal of the square: the square is simply
connected and is its own universal covering space, the shear parameter along the diagonal is
`t`, and the four boundary edges carry the value `1`. -/
theorem isShearCoordinates_square_iff {S : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S (Fin 2) (Fin 5)) (hT : T.side = ![![1, 2, 0], ![0, 3, 4]])
    (dev : S → ℍ) (hc : Continuous dev) (hinj : Function.Injective dev) (t : ℝ) (ht : 0 < t)
    (h0 : ∀ y : Surface.idealTriangle, (dev (T.faceMap 0 y) : ℂ) = idealTrianglePoint (-1) 0 y)
    (h1 : ∀ y : Surface.idealTriangle, (dev (T.faceMap 1 y) : ℂ) = idealTrianglePoint 0 t y)
    (x : Fin 5 → ℝ) :
    IsShearCoordinates T id dev x ↔ x 0 = t ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1 ∧ x 4 = 1 := by
  have hb := square_isBoundaryEdge_iff hT
  have lift : ∀ f, IsFaceLift T id f (T.faceMap f) := fun f =>
    ⟨T.continuous_faceMap f, fun _ => rfl⟩
  constructor
  · intro h
    refine ⟨?_, h.2.2.2.1 1 ((hb 1).2 (by decide)), h.2.2.2.1 2 ((hb 2).2 (by decide)),
      h.2.2.2.1 3 ((hb 3).2 (by decide)), h.2.2.2.1 4 ((hb 4).2 (by decide))⟩
    have hside : T.side 0 2 = 0 := by
      rw [hT]
      rfl
    obtain ⟨g, hg, hr⟩ := h.2.2.2.2.2 0 1 2 0 (by decide) (by rw [hT]; rfl) (T.faceMap 0)
      (T.faceMap 1) (lift 0) (lift 1) (fun y y' _ _ h => h)
    rw [hside] at hr
    exact square_shear_eq dev ht h0 h1 (h.2.2.1 0) hg hr
  · rintro ⟨hx0, hx1, hx2, hx3, hx4⟩
    have hdev := isDevelopment_id_of_injective hc hinj
    refine ⟨⟨simplyConnectedSpace_of_side_eq_square T hT, isCoveringMap_id,
      Function.surjective_id⟩, ⟨hc, fun _ => ⟨Set.univ, Filter.univ_mem, hinj.injOn⟩⟩, ?_, ?_,
      developedFaces_of_lifts hdev (fun f => T.faceMap f) lift
        (square_exists_isStandardFace dev ht h0 h1) fun f f' k k' hne hs => ?_⟩
    · intro e
      fin_cases e <;> simp [hx0, hx1, hx2, hx3, hx4, ht]
    · intro e he
      have hne := (hb e).1 he
      fin_cases e
      · exact absurd rfl hne
      · exact hx1
      · exact hx2
      · exact hx3
      · exact hx4
    · obtain ⟨y, y', hy, hy', hyy⟩ := exists_glued_points T hne hs
      obtain ⟨hside, g, hg, hr⟩ := square_exists_sheared dev hT ht h0 h1 hne hs
      exact ⟨T.faceMap f', y, y', lift f', hy, hy', hyy, hyy, g, hg, by rw [hside, hx0]; exact hr⟩

/-- For every `t > 0` the ideal square exists: a surface cut into two ideal triangles by a
diagonal, with a continuous and injective developing map that sends the two faces onto the ideal
triangles with vertices `∞, -1, 0` and `∞, 0, t`.  Its shear parameters are `t` on the diagonal
and `1` on the four boundary edges. -/
theorem exists_isShearCoordinates_square (t : ℝ) (ht : 0 < t) :
    ∃ (S : Type) (_ : TopologicalSpace S) (T : Surface.IdealTriangulation S (Fin 2) (Fin 5))
      (dev : S → ℍ), T.side = ![![1, 2, 0], ![0, 3, 4]] ∧ Continuous dev ∧
      Function.Injective dev ∧
      (∀ y : Surface.idealTriangle, (dev (T.faceMap 0 y) : ℂ) = idealTrianglePoint (-1) 0 y) ∧
      (∀ y : Surface.idealTriangle, (dev (T.faceMap 1 y) : ℂ) = idealTrianglePoint 0 t y) ∧
      IsShearCoordinates T id dev ![t, 1, 1, 1, 1] := by
  obtain ⟨S, _, T, hT, H⟩ := exists_square_development
  obtain ⟨dev, hc, hinj, h0, h1⟩ := H t ht
  exact ⟨S, inferInstance, T, dev, hT, hc, hinj, h0, h1,
    (isShearCoordinates_square_iff T hT dev hc hinj t ht h0 h1 _).2 ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The ideal square with shear `2` along its diagonal does not have the shear parameter `1`
there, nor `1 / 2`. -/
theorem not_isShearCoordinates_square {S : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S (Fin 2) (Fin 5)) (hT : T.side = ![![1, 2, 0], ![0, 3, 4]])
    (dev : S → ℍ) (hc : Continuous dev) (hinj : Function.Injective dev)
    (h0 : ∀ y : Surface.idealTriangle, (dev (T.faceMap 0 y) : ℂ) = idealTrianglePoint (-1) 0 y)
    (h1 : ∀ y : Surface.idealTriangle, (dev (T.faceMap 1 y) : ℂ) = idealTrianglePoint 0 2 y) :
    ¬ IsShearCoordinates T id dev ![1, 1, 1, 1, 1] ∧
      ¬ IsShearCoordinates T id dev ![1 / 2, 1, 1, 1, 1] := by
  constructor
  · intro h
    have := ((isShearCoordinates_square_iff T hT dev hc hinj 2 (by norm_num) h0 h1 _).1 h).1
    norm_num at this
  · intro h
    have := ((isShearCoordinates_square_iff T hT dev hc hinj 2 (by norm_num) h0 h1 _).1 h).1
    norm_num at this

/-! ### The ideal triangle alone -/

/-- The ideal triangle alone.  A surface made of one ideal triangle with free sides is simply
connected, so it is its own universal covering space, and its three edges are boundary edges.
A map from it to the upper half-plane has shear parameters exactly when it is continuous and is,
up to a Möbius transformation, a parametrisation of the standard ideal triangle that preserves
the orientation; the parameters are then `1` on the three edges.  So a parametrisation of the
standard ideal triangle that is not continuous has no shear parameters. -/
theorem isShearCoordinates_triangle_iff {S : Type*} [TopologicalSpace S]
    (T : Surface.IdealTriangulation S Unit (Fin 3)) (hT : T.side = fun _ k => k) (dev : S → ℍ)
    (x : Fin 3 → ℝ) :
    IsShearCoordinates T id dev x ↔
      Continuous dev ∧ (∀ e, x e = 1) ∧
        ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (T.faceMap () y)) 0 := by
  have hb : ∀ e : Fin 3, T.IsBoundaryEdge e := fun e =>
    ⟨((), e), by rw [hT], fun q hq => Prod.ext rfl (by rw [hT] at hq; exact hq)⟩
  have lift : ∀ f, IsFaceLift T id f (T.faceMap f) := fun f =>
    ⟨T.continuous_faceMap f, fun _ => rfl⟩
  constructor
  · intro h
    exact ⟨h.2.1.1, fun e => h.2.2.2.1 e (hb e), h.2.2.2.2.1 () (T.faceMap ()) (lift ())⟩
  · rintro ⟨hc, hx, g, hg⟩
    have hinj : Function.Injective dev := by
      intro a b hab
      obtain ⟨f, y, rfl⟩ := T.exists_faceMap_eq a
      obtain ⟨f', y', rfl⟩ := T.exists_faceMap_eq b
      have e : y = y' := hg.1 (by simp only [hab])
      rw [e]
    have hdev := isDevelopment_id_of_injective hc hinj
    refine ⟨⟨simplyConnectedSpace_of_side_eq_triangle T hT, isCoveringMap_id,
      Function.surjective_id⟩, ⟨hc, fun _ => ⟨Set.univ, Filter.univ_mem, hinj.injOn⟩⟩,
      fun e => by rw [hx e]; exact one_pos, fun e _ => hx e,
      developedFaces_of_lifts hdev (fun f => T.faceMap f) lift (fun _ => ⟨g, hg⟩)
        fun f f' k k' hne hs => ?_⟩
    rw [hT] at hs
    exact absurd (Prod.ext (rfl : f = f') hs : (f, k) = (f', k')) hne

/-! ### Maps without shear parameters -/

/-- The empty space, over a surface that is not empty, has no shear parameters, whatever the
numbers: it has no lifted face at all, so the two conditions on the lifted faces say nothing,
but it is not a universal covering space of the surface, and its projection is not onto. -/
theorem not_isShearCoordinates_of_isEmpty [Nonempty S] [IsEmpty X]
    (T : Surface.IdealTriangulation S F E) (π : X → S) (dev : X → ℍ) (x : E → ℝ) :
    ¬ IsShearCoordinates T π dev x := by
  intro h
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨a, -⟩ := h.1.2.2 s
  exact isEmptyElim a

/-- Two sheets.  The covering space made of two copies of a surface is not the universal
covering space of the surface: it is not connected.  No map on it has shear parameters, even
one that develops each of the two copies as a map with shear parameters develops the surface:
the source reads the parameters on the universal covering space only. -/
theorem not_isShearCoordinates_double [Nonempty S] (T : Surface.IdealTriangulation S F E)
    (dev : S × Bool → ℍ) (x : E → ℝ) :
    ¬ IsShearCoordinates T (Prod.fst : S × Bool → S) dev x := by
  intro h
  have := h.1.1
  obtain ⟨s⟩ := ‹Nonempty S›
  have hpre : IsPreconnected (Prod.snd '' (Set.univ : Set (S × Bool))) :=
    isPreconnected_univ.image _ continuous_snd.continuousOn
  have e : true = false :=
    hpre.subsingleton ⟨(s, true), trivial, rfl⟩ ⟨(s, false), trivial, rfl⟩
  exact absurd e (by decide)

/-- The projection must be a covering map.  The bijection of a surface that exchanges two
points and fixes the others is onto, but it is not continuous: over it no map has shear
parameters, even on a simply connected surface. -/
theorem not_isShearCoordinates_swap [DecidableEq S] (T : Surface.IdealTriangulation S F E)
    {p q : S} (hpq : p ≠ q) (dev : S → ℍ) (x : E → ℝ) :
    ¬ IsShearCoordinates T (Equiv.swap p q) dev x := by
  intro h
  have := h.1.1
  have : ConnectedSpace S := h.1.2.2.connectedSpace h.1.2.1.continuous
  have := T.t2Space
  exact not_continuous_comp_swap continuous_id Function.injective_id hpq h.1.2.1.continuous

/-- A closed surface has no shear parameters: a compact space that is not empty has no ideal
triangulation at all, since the vertices of the faces are missing from it. -/
theorem not_isShearCoordinates_of_compactSpace [CompactSpace S] [Nonempty S]
    (T : Surface.IdealTriangulation S F E) (π : X → S) (dev : X → ℍ) (x : E → ℝ) :
    ¬ IsShearCoordinates T π dev x := by
  intro _
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨f, -, -⟩ := T.exists_faceMap_eq s
  have : Nonempty F := ⟨f⟩
  exact T.not_compactSpace inferInstance

/-- A map with a face that is not sent onto an ideal triangle has no shear parameters:
here a face is sent onto the ideal triangle with vertices `∞, -1, 0` pushed up by `i`, which
stays away from the real line. -/
theorem not_isShearCoordinates_shift (T : Surface.IdealTriangulation S F E) (dev : S → ℍ) (f : F)
    (hf : ∀ y : Surface.idealTriangle,
      (dev (T.faceMap f y) : ℂ) = idealTrianglePoint (-1) 0 y + Complex.I) (x : E → ℝ) :
    ¬ IsShearCoordinates T id dev x := by
  intro h
  obtain ⟨g, hg⟩ := h.2.2.2.2.1 f (T.faceMap f) ⟨T.continuous_faceMap f, fun _ => rfl⟩
  let c : Surface.idealTriangle → ℍ := fun y =>
    ⟨idealPoint (-1) 0 y, idealPoint_im_pos (by norm_num) y.2⟩
  have hc : Tendsto (fun y => (c y : ℂ)) (cornerFilter 1) (𝓝 ((-1 : ℝ) : ℂ)) :=
    tendsto_idealPoint_one (-1) 0 fun _ => rfl
  let p : ℍ := ⟨-1 + Complex.I, by simp⟩
  have hd : Tendsto (fun y => dev (T.faceMap f y)) (cornerFilter 1) (𝓝 p) := by
    rw [UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff]
    have e : (UpperHalfPlane.coe ∘ fun y => dev (T.faceMap f y)) =
        fun y => (c y : ℂ) + Complex.I := funext fun y => hf y
    rw [e]
    have := hc.add_const Complex.I
    simpa [p] using this
  have h1 : Tendsto (fun y => (g • dev (T.faceMap f y)).im) (cornerFilter 1) (𝓝 (g • p).im) :=
    (UpperHalfPlane.continuous_im.tendsto _).comp (((continuous_const_smul g).tendsto p).comp hd)
  have h2 : Tendsto (fun y => (g • dev (T.faceMap f y)).im) (cornerFilter 1) atTop := hg.2.2.2.1
  have := idealVertex_neBot 1
  exact not_tendsto_nhds_of_tendsto_atTop h2 _ h1

/-- The mirror image `z ↦ -z̄` of a map with shear parameters has none: the immersion of the
universal covering space must preserve the orientation. -/
theorem not_isShearCoordinates_mirror [Nonempty F] (T : Surface.IdealTriangulation S F E)
    (π : X → S) (dev dev' : X → ℍ)
    (hmir : ∀ a, (dev' a : ℂ) = -(starRingEnd ℂ) (dev a : ℂ)) (x x' : E → ℝ)
    (h : IsShearCoordinates T π dev x) : ¬ IsShearCoordinates T π dev' x' := by
  intro h'
  obtain ⟨f⟩ := ‹Nonempty F›
  obtain ⟨y₀, hy₀⟩ := Surface.isConnected_idealTriangle.nonempty
  obtain ⟨a, ha⟩ := h.1.2.2 (T.faceMap f ⟨y₀, hy₀⟩)
  obtain ⟨J, hJ, -⟩ := exists_isFaceLift T h.1.2.1 f ⟨y₀, hy₀⟩ ha
  obtain ⟨g, hg⟩ := h.2.2.2.2.1 f J hJ
  obtain ⟨g', hg'⟩ := h'.2.2.2.2.1 f J hJ
  have hmir' : ∀ y, ((mirrorConj g • dev' (J y) : ℍ) : ℂ) =
      -(starRingEnd ℂ) ((g • dev (J y) : ℍ) : ℂ) := fun y => mirrorConj_smul_coe g (hmir (J y))
  refine hg.not_mirror hmir' (g' * (mirrorConj g)⁻¹) ?_
  simpa only [mul_smul, inv_smul_smul] using hg'

/-! ### General properties -/

/-- The shear parameters of a map on the universal covering space are unique: the value on a
boundary edge is `1`, and along an interior edge the two conditions of the definition hold for
lifts of the two faces that agree along the edge, which exist; the Möbius transformation that
puts the first lift in normal form acts in one way only, and the ideal triangles with vertices
`0`, `t`, `∞` are different for different `t`. -/
theorem isShearCoordinates_unique (T : Surface.IdealTriangulation S F E) (π : X → S)
    (dev : X → ℍ) (x x' : E → ℝ) (h : IsShearCoordinates T π dev x)
    (h' : IsShearCoordinates T π dev x') : x = x' := by
  obtain ⟨⟨-, hcov, hsurj⟩, -, hpos, hbd, -, hint⟩ := h
  obtain ⟨-, -, hpos', hbd', -, hint'⟩ := h'
  funext e
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  by_cases hb : T.IsBoundaryEdge (T.side f k)
  · rw [hbd _ hb, hbd' _ hb]
  obtain ⟨f', k', hne, hs⟩ := exists_side_eq_of_not_isBoundaryEdge T f k hb
  exact eq_of_forall_isFaceLift_pair hcov hsurj hne hs (hpos _) (hpos' _)
    (hint f f' k k' hne hs) (hint' f f' k k' hne hs)

/-- The shear parameters do not change when the map is followed by a Möbius transformation: the
family of the developed triangles is only defined up to an orientation-preserving isometry of
the hyperbolic plane. -/
theorem isShearCoordinates_smul (T : Surface.IdealTriangulation S F E) (π : X → S)
    (dev : X → ℍ) (x : E → ℝ) (A : SL(2, ℝ)) :
    IsShearCoordinates T π (fun a => A • dev a) x ↔ IsShearCoordinates T π dev x := by
  refine ⟨fun h => ?_, fun h => h.smul A⟩
  have := h.smul A⁻¹
  simpa only [inv_smul_smul] using this

/-- One lift of each face is enough for a developing map.  Let `dev` be a developing map on the
universal covering space: a map that changes by a Möbius transformation under every covering
transformation.  The numbers `x e`, positive and equal to `1` on the boundary edges, are its
shear parameters as soon as one lift `J₀ f` of each face is developed onto an ideal triangle
and, for every pair of glued sides `(f, k)`, `(f', k')`, one lift of the face `f'` that agrees
with `J₀ f` at one pair of glued points is developed onto the image of the standard ideal
triangle under `z ↦ -(x e) z̄` when `J₀ f` is in normal form: the other lifts are the images of
these under the covering transformations. -/
theorem isShearCoordinates_of_lifts [SimplyConnectedSpace X]
    (T : Surface.IdealTriangulation S F E) (π : X → S)
    (dev : X → ℍ) (x : E → ℝ) (hdev : IsDevelopment π dev) (hsurj : Function.Surjective π)
    (hpos : ∀ e, 0 < x e) (hbd : ∀ e, T.IsBoundaryEdge e → x e = 1)
    (J₀ : F → Surface.idealTriangle → X) (hJ₀ : ∀ f, IsFaceLift T π f (J₀ f))
    (h1 : ∀ f, ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J₀ f y)) 0)
    (h2 : ∀ (f f' : F) (k k' : Fin 3), (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
      ∃ (J' : Surface.idealTriangle → X) (y y' : Surface.idealTriangle),
        IsFaceLift T π f' J' ∧ (y : Fin 3 → ℝ) (k + 2) = 0 ∧ (y' : Fin 3 → ℝ) (k' + 2) = 0 ∧
        T.faceMap f y = T.faceMap f' y' ∧ J₀ f y = J' y' ∧
        ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J₀ f y)) k ∧
          Set.range (fun y => g • dev (J' y)) = shearedTriangle (x (T.side f k))) :
    IsShearCoordinates T π dev x :=
  ⟨⟨inferInstance, hdev.1, hsurj⟩, ⟨hdev.2.1, hdev.2.2.1⟩, hpos, hbd,
    developedFaces_of_lifts hdev J₀ hJ₀ h1 h2⟩

/-- A surface with shear parameters is connected, as the surfaces of the source are: it is the
image of its universal covering space. -/
theorem connectedSpace_of_isShearCoordinates (T : Surface.IdealTriangulation S F E) (π : X → S)
    (dev : X → ℍ) (x : E → ℝ) (h : IsShearCoordinates T π dev x) : ConnectedSpace S :=
  have := h.1.1
  h.1.2.2.connectedSpace h.1.2.1.continuous

/-- The shear parameters do not depend on the universal covering space.  Two universal covering
spaces `X` and `X'` of the surface are homeomorphic over the surface, and a homeomorphism
`φ : X ≃ₜ X'` over the surface carries the maps with the shear parameters `x` on `X'` to the
maps with the shear parameters `x` on `X`. -/
theorem isShearCoordinates_universalCover_iff {X' : Type*} [TopologicalSpace X']
    [SimplyConnectedSpace X] [SimplyConnectedSpace X'] (T : Surface.IdealTriangulation S F E)
    (π : X → S) (π' : X' → S) (hπ : IsCoveringMap π) (hπ' : IsCoveringMap π')
    (hsurj : Function.Surjective π) :
    ∃ φ : X ≃ₜ X', π' ∘ φ = π ∧ ∀ (dev' : X' → ℍ) (x : E → ℝ),
      IsShearCoordinates T π (dev' ∘ φ) x ↔ IsShearCoordinates T π' dev' x := by
  obtain ⟨a'⟩ : Nonempty X' := inferInstance
  obtain ⟨a, ha⟩ := hsurj (π' a')
  obtain ⟨φ, hφ, -⟩ := T.exists_homeomorph_of_simplyConnected hπ hπ' a a' ha
  refine ⟨φ, hφ, fun dev' x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h' := h.comp_homeomorph φ.symm
    have e₁ : π ∘ φ.symm = π' := by
      rw [← hφ]
      funext c
      simp
    have e₂ : (dev' ∘ φ) ∘ φ.symm = dev' := by
      funext c
      simp
    rwa [e₁, e₂] at h'
  · have h' := h.comp_homeomorph φ
    rwa [hφ] at h'

/-- The image of one face determines the images of its neighbours.  Let two maps on the same
universal covering space have the same shear parameters, let two lifted faces meet along a lifted
edge, and let the Möbius transformations `g₁` and `g₂` put the two developed images of the first
face in the same normal form.  Then `g₁` and `g₂` carry the two developed images of the second
face to the same ideal triangle: the isometry `g₂⁻¹ g₁`, which carries the first triangle of
the one family to the first triangle of the other, corner by corner, carries the next triangle
to the next one.  Step by step along the lifted edges, the family of the developed triangles is
determined, up to an isometry that preserves the orientation, by the shear parameters. -/
theorem isShearCoordinates_adjacent_unique (T : Surface.IdealTriangulation S F E) (π : X → S)
    (dev₁ dev₂ : X → ℍ) (x : E → ℝ) (h₁ : IsShearCoordinates T π dev₁ x)
    (h₂ : IsShearCoordinates T π dev₂ x) (f f' : F) (k k' : Fin 3) (hne : (f, k) ≠ (f', k'))
    (hs : T.side f k = T.side f' k') (J J' : Surface.idealTriangle → X)
    (hJ : IsFaceLift T π f J) (hJ' : IsFaceLift T π f' J')
    (hag : ∀ y y' : Surface.idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
      (y' : Fin 3 → ℝ) (k' + 2) = 0 → T.faceMap f y = T.faceMap f' y' → J y = J' y')
    (g₁ g₂ : SL(2, ℝ)) (hg₁ : IsStandardFace (fun y => g₁ • dev₁ (J y)) k)
    (hg₂ : IsStandardFace (fun y => g₂ • dev₂ (J y)) k) :
    Set.range (fun y => g₁ • dev₁ (J' y)) = Set.range (fun y => g₂ • dev₂ (J' y)) := by
  obtain ⟨a₁, ha₁, hr₁⟩ := h₁.2.2.2.2.2 f f' k k' hne hs J J' hJ hJ' hag
  obtain ⟨a₂, ha₂, hr₂⟩ := h₂.2.2.2.2.2 f f' k k' hne hs J J' hJ hJ' hag
  have e₁ : (fun y => g₁ • dev₁ (J' y)) = fun y => a₁ • dev₁ (J' y) :=
    funext fun y => IsStandardFace.smul_eq_smul hg₁ ha₁ _
  have e₂ : (fun y => g₂ • dev₂ (J' y)) = fun y => a₂ • dev₂ (J' y) :=
    funext fun y => IsStandardFace.smul_eq_smul hg₂ ha₂ _
  rw [e₁, e₂, hr₁, hr₂]

/-- The family of the developed triangles is unique up to an isometry.  If two maps on the
same universal covering space have the same shear parameters, one Möbius transformation
`g` carries the triangle developed from every lifted face by the first map onto the triangle
developed from it by the second map, corner to corner: whenever `a` and `a'` put the two
developed images of a lifted face in the same normal form, `a'` after `g` acts as `a`. -/
theorem isShearCoordinates_family_unique
    (T : Surface.IdealTriangulation S F E) (π : X → S) (dev dev' : X → ℍ) (x : E → ℝ)
    (h : IsShearCoordinates T π dev x) (h' : IsShearCoordinates T π dev' x) :
    ∃ g : SL(2, ℝ), ∀ (f : F) (J : Surface.idealTriangle → X), IsFaceLift T π f J →
      Set.range (fun y => dev' (J y)) = Set.range (fun y => g • dev (J y)) ∧
      ∀ (k : Fin 3) (a a' : SL(2, ℝ)), IsStandardFace (fun y => a • dev (J y)) k →
        IsStandardFace (fun y => a' • dev' (J y)) k → ∀ z : ℍ, a' • g • z = a • z := by
  have := h.preconnectedSpace
  obtain ⟨g, hg⟩ := exists_smul_smul_eq_of_developedFaces h.1.2.1 h.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2 h'.2.2.2.2.1 h'.2.2.2.2.2
  refine ⟨g, fun f J hJ => ⟨?_, hg f J hJ⟩⟩
  obtain ⟨a, ha⟩ := h.2.2.2.2.1 f J hJ
  obtain ⟨a', ha'⟩ := h'.2.2.2.2.1 f J hJ
  have e := hg f J hJ 0 a a' ha ha'
  have hr : Set.range (fun y => a' • dev' (J y)) = Set.range (fun y => a' • g • dev (J y)) := by
    rw [ha'.2.1]
    simp only [e]
    exact ha.2.1.symm
  ext w
  constructor
  · rintro ⟨y, rfl⟩
    have hmem : a' • dev' (J y) ∈ Set.range (fun y => a' • g • dev (J y)) := hr ▸ ⟨y, rfl⟩
    obtain ⟨y₂, hy₂⟩ := hmem
    exact ⟨y₂, MulAction.injective a' hy₂⟩
  · rintro ⟨y, rfl⟩
    have hmem : a' • g • dev (J y) ∈ Set.range (fun y => a' • dev' (J y)) := hr ▸ ⟨y, rfl⟩
    obtain ⟨y₂, hy₂⟩ := hmem
    exact ⟨y₂, MulAction.injective a' hy₂⟩

/-- The holonomy is well defined.  If a transformation `φ` of the universal covering space
changes a map with shear parameters by the Möbius transformation of a matrix `g`, and also by
that of a matrix `g'`, then `g = g'` or `g = -g'`: the two matrices give the same isometry of
the hyperbolic plane, since they agree on a developed face, which is an ideal triangle. -/
theorem isShearCoordinates_holonomy_unique (T : Surface.IdealTriangulation S F E)
    (π : X → S) (dev : X → ℍ) (x : E → ℝ) (h : IsShearCoordinates T π dev x) (φ : X → X)
    (g g' : SL(2, ℝ)) (hg : ∀ c, dev (φ c) = g • dev c) (hg' : ∀ c, dev (φ c) = g' • dev c) :
    g = g' ∨ g = -g' := by
  obtain ⟨f, J, hJ⟩ := h.exists_isFaceLift
  obtain ⟨A, hA⟩ := h.2.2.2.2.1 f J hJ
  have h₁ : IsStandardFace (fun y => (A * g⁻¹) • dev (φ (J y))) 0 := by
    simpa only [hg, mul_smul, inv_smul_smul] using hA
  have h₂ : IsStandardFace (fun y => (A * g'⁻¹) • dev (φ (J y))) 0 := by
    simpa only [hg', mul_smul, inv_smul_smul] using hA
  rcases isStandardFace_smul_unique h₁ h₂ with e | e
  · left
    exact inv_injective (mul_left_cancel e)
  · right
    rw [← mul_neg] at e
    have e' := mul_left_cancel e
    rw [← inv_inv g, e', inv_neg, inv_inv]

/-- A covering transformation moves the developed triangles by an isometry.  Let `dev` have
shear parameters on the universal covering space and let `φ` be a continuous map of this space
to itself that commutes with the projection, such as a covering transformation.  Then one
Möbius transformation `g` carries the triangle developed from every lifted face `J` onto the
triangle developed from the lifted face `φ ∘ J`, and `g` is unique up to sign.  The source
writes this `f̃ (γ T̃) = r(γ) (f̃ (T̃))`. -/
theorem exists_range_comp_eq (T : Surface.IdealTriangulation S F E) (π : X → S) (dev : X → ℍ)
    (x : E → ℝ) (h : IsShearCoordinates T π dev x) (φ : X → X) (hφ : Continuous φ)
    (hφπ : ∀ c, π (φ c) = π c) :
    ∃ g : SL(2, ℝ), (∀ (f : F) (J : Surface.idealTriangle → X), IsFaceLift T π f J →
        IsFaceLift T π f (fun y => φ (J y)) ∧
        Set.range (fun y => dev (φ (J y))) = Set.range (fun y => g • dev (J y))) ∧
      ∀ g' : SL(2, ℝ), (∀ (f : F) (J : Surface.idealTriangle → X) (k : Fin 3) (a : SL(2, ℝ)),
        IsFaceLift T π f J → IsStandardFace (fun y => a • dev (J y)) k →
          IsStandardFace (fun y => (a * g'⁻¹) • dev (φ (J y))) k) → g' = g ∨ g' = -g := by
  obtain ⟨g, hg⟩ := h.exists_smul_smul_eq_comp hφ hφπ
  have hlift : ∀ {f : F} {J : Surface.idealTriangle → X}, IsFaceLift T π f J →
      IsFaceLift T π f fun y => φ (J y) := fun hJ =>
    ⟨hφ.comp hJ.1, fun y => (hφπ _).trans (hJ.2 y)⟩
  -- the matrix `g` carries the developed triangles corner to corner
  have hcarry : ∀ (f : F) (J : Surface.idealTriangle → X) (k : Fin 3) (a : SL(2, ℝ)),
      IsFaceLift T π f J → IsStandardFace (fun y => a • dev (J y)) k →
      IsStandardFace (fun y => (a * g⁻¹) • dev (φ (J y))) k := by
    intro f J k a hJ ha
    obtain ⟨a₀, ha₀⟩ := h.2.2.2.2.1 f _ (hlift hJ)
    obtain ⟨a', ha'⟩ := (exists_isStandardFace_iff (fun y => dev (φ (J y))) 0 k).1 ⟨a₀, ha₀⟩
    have e : (fun y => (a * g⁻¹) • dev (φ (J y))) = fun y => a' • dev (φ (J y)) :=
      funext fun y => by rw [mul_smul, ← hg f J hJ k a a' ha ha', smul_inv_smul]
    rw [e]
    exact ha'
  refine ⟨g, fun f J hJ => ⟨hlift hJ, ?_⟩, fun g' hg' => ?_⟩
  · obtain ⟨a, ha⟩ := h.2.2.2.2.1 f J hJ
    have hr : Set.range (fun y => (a * g⁻¹) • dev (φ (J y))) =
        Set.range (fun y => (a * g⁻¹) • g • dev (J y)) := by
      rw [(hcarry f J 0 a hJ ha).2.1]
      simp only [mul_smul, inv_smul_smul]
      exact ha.2.1.symm
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      have hmem : (a * g⁻¹) • dev (φ (J y)) ∈ Set.range (fun y => (a * g⁻¹) • g • dev (J y)) :=
        hr ▸ ⟨y, rfl⟩
      obtain ⟨y₂, hy₂⟩ := hmem
      exact ⟨y₂, MulAction.injective (a * g⁻¹) hy₂⟩
    · rintro ⟨y, rfl⟩
      have hmem : (a * g⁻¹) • g • dev (J y) ∈ Set.range (fun y => (a * g⁻¹) • dev (φ (J y))) :=
        hr ▸ ⟨y, rfl⟩
      obtain ⟨y₂, hy₂⟩ := hmem
      exact ⟨y₂, MulAction.injective (a * g⁻¹) hy₂⟩
  · obtain ⟨f, J, hJ⟩ := h.exists_isFaceLift
    obtain ⟨a, ha⟩ := h.2.2.2.2.1 f J hJ
    rcases isStandardFace_smul_unique (hg' f J 0 a hJ ha) (hcarry f J 0 a hJ ha) with e | e
    · left
      exact inv_injective (mul_left_cancel e)
    · right
      rw [← mul_neg] at e
      have e' := mul_left_cancel e
      rw [← inv_inv g', e', inv_neg, inv_inv]

/-- The homomorphism of the source.  Let `dev` have shear parameters on the universal covering
space, the quotient covering of the action of a group `G`, such as the group of the covering
transformations, a copy of the fundamental group of the surface.  There is exactly one
homomorphism `r : G → PSL(2, ℝ)` such that `r γ` carries the triangle developed from every
lifted face `J` to the triangle developed from the lifted face `γ • J`, corner to corner:
whenever `a` puts the first triangle in normal form, `a` after the inverse of `r γ` puts the
second one in normal form. -/
theorem existsUnique_monoidHom_faces {G : Type*} [Group G] [MulAction G X]
    (T : Surface.IdealTriangulation S F E) (π : X → S) (dev : X → ℍ) (x : E → ℝ)
    (h : IsShearCoordinates T π dev x) (hπ : IsQuotientCoveringMap π G) :
    ∃! r : G →* PSL(2, ℝ), ∀ (γ : G) (f : F) (J : Surface.idealTriangle → X),
      IsFaceLift T π f J → ∀ a : SL(2, ℝ), IsStandardFace (fun y => a • dev (J y)) 0 →
        ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = r γ ∧
          IsStandardFace (fun y => (a * A⁻¹) • dev (γ • J y)) 0 :=
  h.existsUnique_monoidHom_faces hπ

/-! ### The construction of the source -/

/-- The numbers that are shear parameters.  On an ideal triangulation of a connected surface, a
family of numbers is the family of the shear parameters of some map on a universal covering
space of the surface exactly when the numbers are positive and equal to `1` on the boundary
edges: for positive weights on the edges the universal covering space has an immersion in the
hyperbolic plane that sends the lifted faces onto ideal triangles in the relative positions
given by the weights.  A surface that is not connected has no shear parameters. -/
theorem exists_isShearCoordinates_iff {S : Type*} [TopologicalSpace S] {F : Type u} {E : Type*}
    (T : Surface.IdealTriangulation S F E) (x : E → ℝ) :
    (∃ (X : Type u) (_ : TopologicalSpace X) (π : X → S) (dev : X → ℍ),
      IsShearCoordinates T π dev x) ↔
      ConnectedSpace S ∧ (∀ e, 0 < x e) ∧ ∀ e, T.IsBoundaryEdge e → x e = 1 := by
  constructor
  · rintro ⟨X, _, π, dev, h⟩
    exact ⟨connectedSpace_of_isShearCoordinates T π dev x h, h.2.2.1, h.2.2.2.1⟩
  · rintro ⟨hS, hx, hb⟩
    obtain ⟨X, _, π, hX, hloc, hπ, hsurj⟩ := T.exists_universalCover
    obtain ⟨dev, hdev⟩ := exists_isShearCoordinates_of_isCoveringMap T hπ hsurj hx hb
    exact ⟨X, inferInstance, π, dev, hdev⟩

/-- The construction on a given universal covering space.  Positive numbers on the edges, equal
to `1` on the boundary edges, are the shear parameters of a map on any universal covering space
of the surface, and of no map on a covering space that is not simply connected. -/
theorem exists_isShearCoordinates_universalCover_iff {S : Type*} [TopologicalSpace S]
    {F : Type u} {E : Type*} (T : Surface.IdealTriangulation S F E) (π : X → S)
    (hπ : IsCoveringMap π) (hsurj : Function.Surjective π) (x : E → ℝ) (hx : ∀ e, 0 < x e)
    (hb : ∀ e, T.IsBoundaryEdge e → x e = 1) :
    (∃ dev : X → ℍ, IsShearCoordinates T π dev x) ↔ SimplyConnectedSpace X := by
  constructor
  · rintro ⟨dev, h⟩
    exact h.1.1
  · intro hX
    have := T.locallyPathConnectedSpace_of_isCoveringMap hπ
    exact exists_isShearCoordinates_of_isCoveringMap T hπ hsurj hx hb

/-- The annulus with one puncture on each boundary component, cut into two ideal triangles by
two arcs that join the punctures.  Its universal covering space is a strip of triangles,
developed for `ℓ > 0` and a real number `β` with the vertices of one side of the strip at the
points `exp (ℓ n)` and those of the other side at the points `- exp β * exp (ℓ n)`.  The shifts
of the strip are covering transformations, and the developing map turns the shift by `n` into
the dilation `z ↦ exp (ℓ n) z`: the holonomy of the core of the annulus is a hyperbolic
translation of length `ℓ`.  With `L = exp ℓ` and `B = exp β`, the shear parameters are
`L (1 + B) ^ 2 / (B (L - 1) ^ 2)` and `B (L - 1) ^ 2 / (L + B) ^ 2` along the two arcs, and `1`
along the two boundary edges. -/
theorem isShearCoordinates_annulus_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (β : ℝ) :
    (∀ (n : ℤ) (a : AnnulusCover), annulusProj (n +ᵥ a) = annulusProj a ∧
      (annulusDev ℓ β (n +ᵥ a) : ℂ) = Real.exp (ℓ * n) * (annulusDev ℓ β a : ℂ)) ∧
    ∀ x : Fin 4 → ℝ, IsShearCoordinates annulusTriangulation annulusProj (annulusDev ℓ β) x ↔
      x = ![Real.exp ℓ * (1 + Real.exp β) ^ 2 / (Real.exp β * (Real.exp ℓ - 1) ^ 2),
        Real.exp β * (Real.exp ℓ - 1) ^ 2 / (Real.exp ℓ + Real.exp β) ^ 2, 1, 1] := by
  have h : IsShearCoordinates annulusTriangulation annulusProj (annulusDev ℓ β)
      (annulusShear ℓ β) := isShearCoordinates_annulusDev hℓ β
  refine ⟨fun n a => ⟨annulusProj_eq_iff.2 ⟨n, rfl⟩, ?_⟩, fun x => ⟨fun h' => ?_, ?_⟩⟩
  · rw [annulusDev_vadd hℓ β n a, dil_smul_coe]
    congr 3
    ring
  · exact isShearCoordinates_unique _ _ _ _ _ h' h
  · rintro rfl
    exact h

/-- Every pair of positive numbers is the pair of the shear parameters, along the two interior
edges, of one of the hyperbolic structures of the annulus developed from the strip: for the
parameters `a ^ 2` and `b ^ 2` the dilation `z ↦ exp ℓ * z` of the shift has the trace
`exp (ℓ / 2) + exp (-ℓ / 2) = a b + a⁻¹ b + a⁻¹ b⁻¹`. -/
theorem exists_isShearCoordinates_annulus {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ ℓ β : ℝ, 0 < ℓ ∧
      Real.exp (ℓ / 2) + Real.exp (-(ℓ / 2)) = a * b + a⁻¹ * b + a⁻¹ * b⁻¹ ∧
      IsShearCoordinates annulusTriangulation annulusProj (annulusDev ℓ β)
        ![a ^ 2, b ^ 2, 1, 1] := by
  obtain ⟨ℓ, β, hℓ, hv, hx⟩ := exists_annulusShear_eq ha hb
  refine ⟨ℓ, β, hℓ, hv, ((isShearCoordinates_annulus_iff hℓ β).2 _).2 ?_⟩
  rw [← hx]
  rfl

/-- The sphere with three punctures, made of two ideal triangles glued along their three sides.
The upper half-plane is its universal covering space, the covering transformations being the
Möbius transformations of the integral matrices congruent to the identity modulo `2`, and the
lifted faces are the ideal triangles of the Farey tessellation.  With the identity as the
immersion, this complete hyperbolic structure has the shear parameter `1` along each of the
three edges, and no others. -/
theorem isShearCoordinates_sphere_iff (x : Fin 3 → ℝ) :
    IsShearCoordinates Hyperbolic.Pleated.sphereTriangulation
      (Hyperbolic.Pleated.sphereProj : ℍ → Surface.IdealRealization Hyperbolic.Pleated.sphereSide)
      id x ↔ ∀ e, x e = 1 := by
  have h : IsShearCoordinates Hyperbolic.Pleated.sphereTriangulation
      (Hyperbolic.Pleated.sphereProj :
        ℍ → Surface.IdealRealization Hyperbolic.Pleated.sphereSide) id fun _ => 1 :=
    isShearCoordinates_sphereProj
  constructor
  · intro h' e
    rw [isShearCoordinates_unique _ _ _ _ _ h' h]
  · intro hx
    rw [show x = fun _ => 1 from funext hx]
    exact h

end ShearSanity

end Teichmuller
