/-
Tests for the Maslov index and the multiplicities of Whitney polygons.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.Links2.WhitneyPolygon.Multiplicity
import Canon.Lemmas.Links2.WhitneyPolygon.PlanePolygon
import Canon.Published2.WhitneyPolygon.Basic.Sanity
import Canon.Published2.WhitneyPolygon.Index

/-!
# Tests for the index and the multiplicities of polygons

* Index: for two sides it is the library's Maslov index of Whitney disks, for three sides its index
  of Whitney triangles.  A polygon in the plane whose sides lie on lines that turn clockwise once
  around, as those of a convex polygon, has index `2 - m`; if the lines turn counterclockwise by
  less than half a turn, the index is `0`.
* The square: its class has index `-1` and no other, the multiplicity `1` inside and `0` outside.
* Multiplicities: for two and three sides they are the library's; a class has one multiplicity at
  most at a point off the curves; two classes are told apart by their multiplicities.
-/

namespace Published2.PolygonIndexSanity

noncomputable section

open Complex Metric Set

open HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel

open FloerAnalysis (IsWhitneyTriangle HasTriangleIndex IsTriangleIndex IsTriangleMultiplicity)

open FloerAnalysis.TriangleModel (single pt symDisk exists_eq_symDisk hasMultiplicity_symDisk_iff)

open WhitneyPolygon

open WhitneyPolygonSanity
  (half half_pos clip clip_of_le clip_of_ge squareVertices squareFold squareLines
  squareCorners isWhitneyPolygon_squareFold)

open scoped Real

section Links

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}
  {a b c : Fin d → Set S} {x y v : X} {u : C(closedBall (0 : ℂ) 1, X)} {μ : ℤ}

/-- The angle along a side, with the parameter of the side shifted by a full turn. -/
theorem isBoundaryAngle_shift {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ t₀' t₁' r : ℝ}
    {ϑ : ℝ → ℝ} (hr : r = 2 * π ∨ r = -(2 * π)) (h₀ : t₀' = t₀ - r) (h₁ : t₁' = t₁ - r)
    (h : IsBoundaryAngle q c u Ψ t₀ t₁ ϑ) : IsBoundaryAngle q c u Ψ t₀' t₁' fun t => ϑ (t + r) := by
  obtain ⟨hϑ, p, τ, D, hD⟩ := h
  have hm : ∀ t ∈ Icc t₀' t₁', t + r ∈ Icc t₀ t₁ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he : ∀ t : ℝ, Complex.exp ((t + r : ℝ) * I) = Complex.exp (t * I) := fun t => by
    rcases hr with rfl | rfl
    · rw [← Circle.coe_exp, ← Circle.coe_exp, Circle.exp_add_two_pi]
    · rw [← sub_eq_add_neg, ← Circle.coe_exp, ← Circle.coe_exp, Circle.exp_sub_two_pi]
  refine ⟨hϑ.comp (by fun_prop) hm, fun t => p (t + r), fun t => τ (t + r), fun t => D (t + r),
    fun t ht => ?_⟩
  have := hD (t + r) (hm t ht)
  rwa [he] at this

/-- Link. For polygons with two sides the index is the library's Maslov index of Whitney disks. -/
theorem hasPolygonIndex_disk_iff :
    HasPolygonIndex q diskVertices ![a, b] ![x] y u μ ↔ HasMaslovIndex q a b x y u μ := by
  constructor
  · rintro ⟨Ψ, ϑ, Θ, Θy, hΨ, hϑ, hx, hy, hμ⟩
    refine ⟨Ψ, ϑ 0, fun t => ϑ 1 (t + -(2 * π)), Θ 0, Θy, hΨ, hϑ 0,
      isBoundaryAngle_shift (.inr rfl) ?_ ?_ (hϑ 1), hx 0, hy, ?_⟩
    · change π / 2 = -(3 * π / 2) - -(2 * π)
      ring
    · change 3 * π / 2 = -(π / 2) - -(2 * π)
      ring
    · rw [hμ, Fin.sum_univ_two, Fin.sum_univ_one]
      change ϑ 0 (π / 2) - ϑ 0 (-(π / 2)) + (ϑ 1 (-(π / 2)) - ϑ 1 (-(3 * π / 2))) + _ = _
      beta_reduce
      rw [show 3 * π / 2 + -(2 * π) = -(π / 2) by ring,
        show π / 2 + -(2 * π) = -(3 * π / 2) by ring]
  · rintro ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, hα, hβ, hx, hy, hμ⟩
    refine ⟨Ψ, ![ϑα, fun t => ϑβ (t + 2 * π)], ![Θx], Θy, hΨ, fun j => ?_, fun i => ?_, hy, ?_⟩
    · fin_cases j
      · exact hα
      · refine isBoundaryAngle_shift (.inl rfl) ?_ ?_ hβ
        · change -(3 * π / 2) = π / 2 - 2 * π
          ring
        · change -(π / 2) = 3 * π / 2 - 2 * π
          ring
    · fin_cases i
      exact hx
    · rw [hμ, Fin.sum_univ_two, Fin.sum_univ_one]
      change _ = ϑα (π / 2) - ϑα (-(π / 2)) +
        (ϑβ (-(π / 2) + 2 * π) - ϑβ (-(3 * π / 2) + 2 * π)) + 2 * (Θy - Θx)
      rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring, show -(3 * π / 2) + 2 * π = π / 2 by ring]

/-- Link. For polygons with three sides the index is the library's index of Whitney triangles. -/
theorem hasPolygonIndex_triangle_iff :
    HasPolygonIndex q triangleVertices ![a, b, c] ![x, y] v u μ ↔
      HasTriangleIndex q a b c x y v u μ := by
  constructor
  · rintro ⟨Ψ, ϑ, Θ, Θv, hΨ, hϑ, hx, hv, hμ⟩
    refine ⟨Ψ, ϑ 0, fun t => ϑ 1 (t + -(2 * π)), fun t => ϑ 2 (t + -(2 * π)), Θ 0, Θ 1, Θv, hΨ,
      hϑ 0,
      isBoundaryAngle_shift (.inr rfl) ?_ ?_ (hϑ 2), isBoundaryAngle_shift (.inr rfl) ?_ ?_ (hϑ 1),
      hx 0, hx 1, hv, ?_⟩
    · change π / 2 = -(3 * π / 2) - -(2 * π)
      ring
    · change π = -π - -(2 * π)
      ring
    · change π = -π - -(2 * π)
      ring
    · change 3 * π / 2 = -(π / 2) - -(2 * π)
      ring
    · rw [hμ, Fin.sum_univ_three, Fin.sum_univ_two]
      change ϑ 0 (π / 2) - ϑ 0 (-(π / 2)) + (ϑ 1 (-(π / 2)) - ϑ 1 (-π)) +
        (ϑ 2 (-π) - ϑ 2 (-(3 * π / 2))) + _ = _
      beta_reduce
      rw [show π + -(2 * π) = -π by ring, show 3 * π / 2 + -(2 * π) = -(π / 2) by ring,
        show π / 2 + -(2 * π) = -(3 * π / 2) by ring]
      ring
  · rintro ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, ha, hc, hb, hx, hy, hv, hμ⟩
    refine ⟨Ψ, ![ϑa, fun t => ϑb (t + 2 * π), fun t => ϑc (t + 2 * π)], ![Θx, Θy], Θv, hΨ,
      fun j => ?_, fun i => ?_, hv, ?_⟩
    · fin_cases j
      · exact ha
      · refine isBoundaryAngle_shift (.inl rfl) ?_ ?_ hb
        · change -π = π - 2 * π
          ring
        · change -(π / 2) = 3 * π / 2 - 2 * π
          ring
      · refine isBoundaryAngle_shift (.inl rfl) ?_ ?_ hc
        · change -(3 * π / 2) = π / 2 - 2 * π
          ring
        · change -π = π - 2 * π
          ring
    · fin_cases i
      · exact hx
      · exact hy
    · rw [hμ, Fin.sum_univ_three, Fin.sum_univ_two]
      change _ = ϑa (π / 2) - ϑa (-(π / 2)) + (ϑb (-(π / 2) + 2 * π) - ϑb (-π + 2 * π)) +
        (ϑc (-π + 2 * π) - ϑc (-(3 * π / 2) + 2 * π)) + 2 * (Θv - (Θx + Θy))
      rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring, show -(3 * π / 2) + 2 * π = π / 2 by ring,
        show -π + 2 * π = π by ring]
      ring

end Links

section ClassLinks

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b c : Fin d → Set S} {x y v : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- Representatives of a class for two equivalent descriptions of one kind of disks. -/
theorem exists_rep_congr {X : Type*} [TopologicalSpace X] {r r' : C(closedBall (0 : ℂ) 1, X) → Prop}
    {Q Q' : C(closedBall (0 : ℂ) 1, X) → Prop} (hr : ∀ u, r u ↔ r' u) (hQ : ∀ u, Q u ↔ Q' u)
    {u : C(closedBall (0 : ℂ) 1, X)} (h : r u) (h' : r' u) :
    (∃ (w : C(closedBall (0 : ℂ) 1, X)) (hw : r w),
      Quot.mk (fun w₁ w₂ : {w // r w} => ContinuousMap.HomotopicWith w₁.1 w₂.1 r) ⟨w, hw⟩ =
        Quot.mk _ ⟨u, h⟩ ∧ Q w) ↔
      ∃ (w : C(closedBall (0 : ℂ) 1, X)) (hw : r' w),
        Quot.mk (fun w₁ w₂ : {w // r' w} => ContinuousMap.HomotopicWith w₁.1 w₂.1 r') ⟨w, hw⟩ =
          Quot.mk _ ⟨u, h'⟩ ∧ Q' w := by
  obtain rfl : r = r' := funext fun u => propext (hr u)
  obtain rfl : Q = Q' := funext fun u => propext (hQ u)
  rfl

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The polygons with two sides between the tori of two families are the Whitney disks. -/
theorem isWhitneyPolygon_tori_disk_iff :
    IsWhitneyPolygon diskVertices (fun j => torus (![a, b] j)) ![x] y u ↔
      IsWhitneyDisk (torus a) (torus b) x y u := by
  rw [← isWhitneyPolygon_disk_iff,
    show (fun j => torus (![a, b] j)) = ![torus a, torus b] from funext fun j =>
      by fin_cases j <;> rfl]

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The polygons with three sides between the tori of three families are the Whitney triangles. -/
theorem isWhitneyPolygon_tori_triangle_iff :
    IsWhitneyPolygon triangleVertices (fun j => torus (![a, b, c] j)) ![x, y] v u ↔
      IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u := by
  rw [← isWhitneyPolygon_triangle_iff,
    show (fun j => torus (![a, b, c] j)) = ![torus a, torus b, torus c] from
      funext fun j => by fin_cases j <;> rfl]

/-- Link. The index and the multiplicities of a class of polygons with two sides are those of the
class of Whitney disks. -/
theorem polygonClass_disk_iff
    (h : IsWhitneyPolygon diskVertices (fun j => torus (![a, b] j)) ![x] y u)
    (h' : IsWhitneyDisk (torus a) (torus b) x y u) :
    (∀ μ, IsPolygonIndex ![a, b] (Quot.mk _ ⟨u, h⟩) μ ↔ HasClassMaslovIndex SymmetricProductSpace.mk
      a b (Quot.mk _ ⟨u, h'⟩ : WhitneyClass (torus a) (torus b) x y) μ) ∧
    ∀ p n, IsPolygonMultiplicity p (Quot.mk _ ⟨u, h⟩ :
        PolygonClass diskVertices (fun j => torus (![a, b] j)) ![x] y) n ↔
      HasClassMultiplicity SymmetricProductSpace.mk a b p
        (Quot.mk _ ⟨u, h'⟩ : WhitneyClass (torus a) (torus b) x y) n :=
  ⟨fun _ =>
    exists_rep_congr (r := IsWhitneyPolygon diskVertices (fun j => torus (![a, b] j)) ![x] y)
      (r' := IsWhitneyDisk (torus a) (torus b) x y) (fun _ => isWhitneyPolygon_tori_disk_iff)
      (fun _ => hasPolygonIndex_disk_iff) h h',
    fun _ _ =>
      exists_rep_congr (r := IsWhitneyPolygon diskVertices (fun j => torus (![a, b] j)) ![x] y)
      (r' := IsWhitneyDisk (torus a) (torus b) x y) (fun _ => isWhitneyPolygon_tori_disk_iff)
      (fun _ => Iff.rfl) h h'⟩

/-- Link. The index and the multiplicities of a class of polygons with three sides are those of the
class of Whitney triangles. -/
theorem polygonClass_triangle_iff
    (h : IsWhitneyPolygon triangleVertices (fun j => torus (![a, b, c] j)) ![x, y] v u)
    (h' : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u) :
    (∀ μ, IsPolygonIndex ![a, b, c] (Quot.mk _ ⟨u, h⟩) μ ↔
      IsTriangleIndex a b c (Quot.mk _ ⟨u, h'⟩) μ) ∧
    ∀ p n, IsPolygonMultiplicity p (Quot.mk _ ⟨u, h⟩ :
        PolygonClass triangleVertices (fun j => torus (![a, b, c] j)) ![x, y] v) n ↔
      IsTriangleMultiplicity p (Quot.mk _ ⟨u, h'⟩ :
        FloerAnalysis.TriangleClass (torus a) (torus b) (torus c) x y v) n :=
  ⟨fun _ => exists_rep_congr
      (r := IsWhitneyPolygon triangleVertices (fun j => torus (![a, b, c] j)) ![x, y] v)
      (r' := IsWhitneyTriangle (torus a) (torus b) (torus c) x y v)
      (fun _ => isWhitneyPolygon_tori_triangle_iff) (fun _ => hasPolygonIndex_triangle_iff) h h',
    fun _ _ => exists_rep_congr
      (r := IsWhitneyPolygon triangleVertices (fun j => torus (![a, b, c] j)) ![x, y] v)
      (r' := IsWhitneyTriangle (torus a) (torus b) (torus c) x y v)
      (fun _ => isWhitneyPolygon_tori_triangle_iff) (fun _ => Iff.rfl) h h'⟩

/-- Property. At a point off the curves a class of polygons has one multiplicity at most. -/
theorem isPolygonMultiplicity_unique {m : ℕ} {P : PolygonVertices m}
    {e : Fin (m + 1) → Fin d → Set S} {z : Fin m → SymmetricProductSpace S d} {p : S}
    (hp : ∀ j k, p ∉ e j k) {φ : PolygonClass P (fun j => torus (e j)) z y} {n n' : ℤ}
    (hn : IsPolygonMultiplicity p φ n) (hn' : IsPolygonMultiplicity p φ n') : n = n' :=
  WhitneyPolygon.isPolygonMultiplicity_unique hp hn hn'

end ClassLinks

section Lines

variable {m : ℕ} {P : PolygonVertices m} {p : Fin (m + 1) → ℂ} {φ : Fin (m + 1) → ℝ} {x : Fin m → ℂ}
  {y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)} {μ : ℤ}

/-- Value. In the plane let the sides of a polygon lie on lines that turn clockwise, at each vertex
by less than half a turn and once around in all, as the sides of a convex polygon do.  Then it has
the index `2 - m` and no other. -/
theorem hasPolygonIndex_convex_iff (hu : IsWhitneyPolygon P (fun j => line (p j) (φ j)) x y u)
    (hφ : ∀ i : Fin m, φ i.castSucc - φ i.succ ∈ Ioo 0 π)
    (hφy : φ 0 - φ (Fin.last m) ∈ Ioo π (2 * π)) :
    HasPolygonIndex (fun p : Fin 1 → ℂ => p) P (fun j => single (line (p j) (φ j)))
      (fun i _ => x i) (fun _ => y) (planeDisk u) μ ↔ μ = 2 - m := by
  rw [hasPolygonIndex_lines_iff hu (Θ := fun i => π - (φ i.castSucc - φ i.succ))
    (Θy := 2 * π - (φ 0 - φ (Fin.last m)))
      (fun i => ⟨by linarith [(hφ i).2], by linarith [(hφ i).1]⟩)
    ⟨by linarith [hφy.2], by linarith [hφy.1]⟩ (fun i => ⟨-1, by push_cast; ring⟩)
    ⟨-2, by push_cast; ring⟩, Finset.sum_sub_distrib, sum_castSucc_sub_succ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor
  · intro h
    have h1 : π * (μ : ℝ) = π * (2 - m) := by linarith
    exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero h1
  · rintro rfl
    push_cast
    ring

/-- Value. If the lines turn counterclockwise instead, by less than half a turn in all, the index is
zero, as for a constant polygon at a common point of such lines. -/
theorem hasPolygonIndex_fan_iff (hu : IsWhitneyPolygon P (fun j => line (p j) (φ j)) x y u)
    (hφ : StrictMono φ) (hφy : φ (Fin.last m) < φ 0 + π) (hm : m ≠ 0) :
    HasPolygonIndex (fun p : Fin 1 → ℂ => p) P (fun j => single (line (p j) (φ j)))
      (fun i _ => x i) (fun _ => y) (planeDisk u) μ ↔ μ = 0 := by
  have h1 : φ 0 < φ (Fin.last m) := hφ (Fin.lt_def.2 (Nat.pos_of_ne_zero hm))
  have h2 : ∀ i : Fin m, φ i.castSucc < φ i.succ := fun i => hφ Fin.castSucc_lt_succ
  have h3 : ∀ i : Fin (m + 1), φ 0 ≤ φ i ∧ φ i ≤ φ (Fin.last m) := fun i =>
    ⟨hφ.monotone (Fin.zero_le i), hφ.monotone (Fin.le_last i)⟩
  rw [hasPolygonIndex_lines_iff hu (Θ := fun i => φ i.succ - φ i.castSucc)
    (Θy := φ (Fin.last m) - φ 0)
    (fun i => ⟨by linarith [h2 i], by linarith [(h3 i.castSucc).1, (h3 i.succ).2]⟩)
    ⟨by linarith, by linarith⟩ (fun i => ⟨0, by simp⟩) ⟨0, by simp⟩]
  have h4 : ∑ i : Fin m, (φ i.succ - φ i.castSucc) = φ (Fin.last m) - φ 0 := by
    have := sum_castSucc_sub_succ φ
    rw [Finset.sum_sub_distrib] at this ⊢
    linarith
  rw [h4, sub_self, mul_eq_zero]
  simp [Real.pi_ne_zero]

end Lines

section Square

/-- Points on the four lines through the sides of the square. -/
def squarePoints : Fin 4 → ℂ := ![half, -half * I, -half, half * I]

/-- The lines through the sides of the square, in clockwise order, with their directions: down, to
the left, up, to the right. -/
theorem squareLines_eq (j : Fin 4) :
    squareLines j = line (squarePoints j) (-(((j : ℕ) + 1 : ℝ) * (π / 2))) := by
  have e1 : Complex.exp ((-(π / 2) : ℝ) * I) = -I := by
    rw [← coe_circlePt, coe_circlePt_neg_pi_div_two]
  have e2 : Complex.exp ((-π : ℝ) * I) = -1 := by
    rw [ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have e3 : Complex.exp ((-(3 * (π / 2)) : ℝ) * I) = I := by
    rw [show (-(3 * (π / 2)) : ℝ) = π / 2 - 2 * π by ring, ← Circle.coe_exp, Circle.exp_sub_two_pi,
      Circle.coe_exp, ← coe_circlePt, coe_circlePt_pi_div_two]
  have e4 : Complex.exp ((-(2 * π) : ℝ) * I) = 1 := by
    rw [show (-(2 * π) : ℝ) = 0 - 2 * π by ring, ← Circle.coe_exp, Circle.exp_sub_two_pi,
      Circle.coe_exp]
    simp
  ext w
  fin_cases j
  · change w.re = half ↔ ∃ r : ℝ, (half : ℂ) + r * Complex.exp (((-((((0 : ℕ) : ℝ) + 1) *
      (π / 2)) : ℝ) : ℂ) * I) = w
    rw [show -((((0 : ℕ) : ℝ) + 1) * (π / 2)) = -(π / 2) by push_cast; ring, e1]
    exact ⟨fun h => ⟨-w.im, Complex.ext (by simp [h]) (by simp)⟩, fun ⟨r, hr⟩ => by simp [← hr]⟩
  · change w.im = -half ↔ ∃ r : ℝ, (-half * I : ℂ) + r * Complex.exp (((-((((1 : ℕ) : ℝ) + 1) *
      (π / 2)) : ℝ) : ℂ) * I) = w
    rw [show -((((1 : ℕ) : ℝ) + 1) * (π / 2)) = -π by push_cast; ring, e2]
    exact ⟨fun h => ⟨-w.re, Complex.ext (by simp) (by simp [h])⟩, fun ⟨r, hr⟩ => by simp [← hr]⟩
  · change w.re = -half ↔ ∃ r : ℝ, (-half : ℂ) + r * Complex.exp (((-((((2 : ℕ) : ℝ) + 1) *
      (π / 2)) : ℝ) : ℂ) * I) = w
    rw [show -((((2 : ℕ) : ℝ) + 1) * (π / 2)) = -(3 * (π / 2)) by push_cast; ring, e3]
    exact ⟨fun h => ⟨w.im, Complex.ext (by simp [h]) (by simp)⟩, fun ⟨r, hr⟩ => by simp [← hr]⟩
  · change w.im = half ↔ ∃ r : ℝ, (half * I : ℂ) + r * Complex.exp (((-((((3 : ℕ) : ℝ) + 1) *
      (π / 2)) : ℝ) : ℂ) * I) = w
    rw [show -((((3 : ℕ) : ℝ) + 1) * (π / 2)) = -(2 * π) by push_cast; ring, e4]
    exact ⟨fun h => ⟨w.re, Complex.ext (by simp) (by simp [h])⟩, fun ⟨r, hr⟩ => by simp [← hr]⟩

/-- The classes of rectangles in the first symmetric product of the plane, on the lines through the
sides of the square, which connect its corners. -/
abbrev SquareClass : Type :=
  PolygonClass squareVertices (fun j => torus (single (squareLines j)))
    (fun i => pt (squareCorners i))
    (pt (half + half * I))

/-- The class of the disk folded onto the square. -/
def squareClass : SquareClass :=
  Quot.mk _ ⟨symDisk squareFold, isWhitneyPolygon_symDisk_iff.2 isWhitneyPolygon_squareFold⟩

/-- Value. A class of rectangles on the sides of the square has the index `-1` and no other. -/
theorem isPolygonIndex_square_iff (φ : SquareClass) (μ : ℤ) :
    IsPolygonIndex (fun j => single (squareLines j)) φ μ ↔ μ = -1 := by
  have hπ := Real.pi_pos
  have key (u : C(closedBall (0 : ℂ) 1, ℂ))
      (hu : IsWhitneyPolygon squareVertices squareLines squareCorners (half + half * I) u) (μ : ℤ) :
      HasPolygonIndex SymmetricProductSpace.mk squareVertices (fun j => single (squareLines j))
        (fun i => pt (squareCorners i)) (pt (half + half * I)) (symDisk u) μ ↔ μ = -1 := by
    rw [hasPolygonIndex_symDisk_iff]
    have e : squareLines = fun j => line (squarePoints j) (-(((j : ℕ) + 1 : ℝ) * (π / 2))) :=
      funext squareLines_eq
    rw [e] at hu ⊢
    rw [hasPolygonIndex_convex_iff hu (fun i => ?_) ?_]
    · norm_num
    · change -((((0 : ℕ) : ℝ) + 1) * (π / 2)) - -((((3 : ℕ) : ℝ) + 1) * (π / 2)) ∈ Ioo π (2 * π)
      push_cast
      constructor <;> linarith
    · rw [Fin.val_castSucc, Fin.val_succ]
      push_cast
      constructor <;> linarith
  obtain ⟨⟨U, hU⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨u, rfl⟩ := exists_eq_symDisk U
  constructor
  · rintro ⟨U', hU', -, hμ⟩
    obtain ⟨u', rfl⟩ := exists_eq_symDisk U'
    exact (key u' (isWhitneyPolygon_symDisk_iff.1 hU') μ).1 hμ
  · rintro rfl
    exact ⟨_, hU, rfl, (key u (isWhitneyPolygon_symDisk_iff.1 hU) (-1)).2 rfl⟩

/-- A point off the lines through the sides of the square. -/
theorem notMem_squareLines {w : ℂ} (hr : w.re ≠ half ∧ w.re ≠ -half)
    (hi : w.im ≠ half ∧ w.im ≠ -half)
    (j : Fin 4) (k : Fin 1) : w ∉ single (squareLines j) k := by
  fin_cases j
  exacts [hr.1, hi.2, hr.2, hi.1]

/-- Value. The square has multiplicity `1` at its centre and `0` at the point `1` outside. -/
theorem isPolygonMultiplicity_square_iff (n : ℤ) :
    (IsPolygonMultiplicity 0 squareClass n ↔ n = 1) ∧
      (IsPolygonMultiplicity 1 squareClass n ↔ n = 0) := by
  have h0 := half_pos
  have h1 : half < 1 := by
    have : √2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
    unfold half
    linarith
  have hin : ∀ z : closedBall (0 : ℂ) 1, squareFold z = clip (z : ℂ).re + clip (z : ℂ).im * I :=
    fun _ => rfl
  have hc : ∀ r : ℝ, |r| < half → clip r = r := fun r hr => by
    rw [clip, min_eq_right (abs_lt.1 hr).2.le, max_eq_right (abs_lt.1 hr).1.le]
  have hc0 : ∀ r : ℝ, clip r = 0 → r = 0 := fun r hr => by
    rcases lt_or_ge |r| half with h | h
    · rwa [hc r h] at hr
    · rcases le_abs.1 h with h | h
      · rw [clip_of_le h] at hr
        linarith
      · rw [clip_of_ge (by linarith)] at hr
        linarith
  have m0 : HasMultiplicity (fun p : Fin 1 → ℂ => p) 0 (planeDisk squareFold) 1 := by
    refine (hasMultiplicity_iff_of_crossing (z₀ := 0) (by simp) (fun z hz => ?_)
      (L := ContinuousLinearMap.id ℝ ℂ) ?_ (.inl rfl) ?_).2 rfl
    · rw [diskExtension, dif_pos hz, hin]
      constructor
      · intro h
        refine Complex.ext (hc0 _ ?_) (hc0 _ ?_)
        · simpa using congrArg Complex.re h
        · simpa using congrArg Complex.im h
      · rintro rfl
        have : clip 0 = 0 := hc 0 (by simpa using h0)
        simp [this]
    · refine (hasFDerivAt_id (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) h0)] with z hz
      have hz' : ‖z‖ < half := mem_ball_zero_iff.1 hz
      have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (hz'.trans h1).le
      rw [diskExtension, dif_pos hzb, hin, hc _ ((Complex.abs_re_le_norm z).trans_lt hz'),
        hc _ ((Complex.abs_im_le_norm z).trans_lt hz'), Complex.re_add_im, id]
    · rw [ContinuousLinearMap.det]
      simp
  have m1 : HasMultiplicity (fun p : Fin 1 → ℂ => p) 1 (planeDisk squareFold) 0 := by
    refine (hasMultiplicity_iff_of_forall_ne fun z hz => ?_).2 rfl
    have h2 : clip (z : ℂ).re = 1 := by
      rw [hin] at hz
      simpa using congrArg Complex.re hz
    have h3 : clip (z : ℂ).re ≤ half := max_le (by linarith) (min_le_left _ _)
    linarith
  have u0 : ∀ j k, (0 : ℂ) ∉ single (squareLines j) k :=
    notMem_squareLines (by simpa using ⟨h0.ne, h0.ne'⟩) (by simpa using ⟨h0.ne, h0.ne'⟩)
  have u1 : ∀ j k, (1 : ℂ) ∉ single (squareLines j) k :=
    notMem_squareLines ⟨by simpa using h1.ne', fun h => by simp at h; linarith⟩
      (by simpa using ⟨h0.ne, h0.ne'⟩)
  exact ⟨⟨fun h => isPolygonMultiplicity_unique u0 h ⟨_, _, rfl, hasMultiplicity_symDisk_iff.2 m0⟩,
      fun h => h ▸ ⟨_, _, rfl, hasMultiplicity_symDisk_iff.2 m0⟩⟩,
    fun h => isPolygonMultiplicity_unique u1 h ⟨_, _, rfl, hasMultiplicity_symDisk_iff.2 m1⟩,
      fun h => h ▸ ⟨_, _, rfl, hasMultiplicity_symDisk_iff.2 m1⟩⟩

end Square

section Bigons

/-- The unit circle and the imaginary axis. -/
def circleAxis : Fin 2 → Set ℂ := ![sphere 0 1, {w | w.re = 0}]

/-- The two bigons between the circle and the axis, in the first symmetric product. -/
theorem isWhitneyPolygon_symDisk_bigons :
    IsWhitneyPolygon diskVertices (fun j => torus (single (circleAxis j))) (fun _ => pt (-I)) (pt I)
        (symDisk rightBigon) ∧
      IsWhitneyPolygon diskVertices (fun j => torus (single (circleAxis j))) (fun _ => pt (-I))
        (pt I)
        (symDisk leftBigon) := by
  have e : (fun _ : Fin 1 => -I) = ![-I] := funext fun i => by fin_cases i; rfl
  refine ⟨isWhitneyPolygon_symDisk_iff.2 ?_, isWhitneyPolygon_symDisk_iff.2 ?_⟩
  · exact e ▸ isWhitneyPolygon_disk_iff.2 PlaneModel.isWhitneyDisk_rightBigon
  · exact e ▸ isWhitneyPolygon_disk_iff.2 PlaneModel.isWhitneyDisk_leftBigon

/-- The classes of bigons between the circle and the axis, from `-i` to `i`. -/
abbrev BigonClass : Type :=
  PolygonClass diskVertices (fun j => torus (single (circleAxis j))) (fun _ => pt (-I)) (pt I)

/-- The class of the bigon on the side of `1`. -/
def rightClass : BigonClass := Quot.mk _ ⟨symDisk rightBigon, isWhitneyPolygon_symDisk_bigons.1⟩

/-- The class of the bigon on the side of `-1`. -/
def leftClass : BigonClass := Quot.mk _ ⟨symDisk leftBigon, isWhitneyPolygon_symDisk_bigons.2⟩

/-- The index of a class of bigons is that of a disk of the plane that represents it. -/
theorem isPolygonIndex_bigonClass_iff {v : C(closedBall (0 : ℂ) 1, ℂ)}
    (hv : IsWhitneyPolygon diskVertices (fun j => torus (single (circleAxis j))) (fun _ => pt (-I))
      (pt I) (symDisk v)) (μ : ℤ) :
    IsPolygonIndex (fun j => single (circleAxis j)) (Quot.mk _ ⟨symDisk v, hv⟩ : BigonClass) μ ↔
      HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
        (fun _ => {w : ℂ | w.re = 0})
        (fun _ => -I) (fun _ => I) (planeDisk v) μ := by
  have e1 : (fun j => single (circleAxis j)) =
      ![single (sphere (0 : ℂ) 1), single {w : ℂ | w.re = 0}] := funext fun j =>
        by fin_cases j <;> rfl
  have e2 : (fun (_ : Fin 1) (_ : Fin 1) => -I) = ![fun _ => -I] := funext fun i =>
    by fin_cases i; rfl
  have e3 : (fun _ : Fin 1 => -I) = ![-I] := funext fun i => by fin_cases i; rfl
  have key (w : C(closedBall (0 : ℂ) 1, ℂ)) :
      HasPolygonIndex SymmetricProductSpace.mk diskVertices (fun j => single (circleAxis j))
        (fun _ => pt (-I)) (pt I) (symDisk w) μ ↔
      HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
        (fun _ => {w : ℂ | w.re = 0})
        (fun _ => -I) (fun _ => I) (planeDisk w) μ := by
    rw [hasPolygonIndex_symDisk_iff, e1, e2]
    exact hasPolygonIndex_disk_iff
  constructor
  · rintro ⟨U, hU, e, hμ⟩
    obtain ⟨w, rfl⟩ := exists_eq_symDisk U
    have h := homotopicWith_of_symDisk (homotopicWith_of_mk_eq e)
    rw [e3] at h
    obtain ⟨H⟩ := h
    refine (hasMaslovIndex_planeDisk_congr (x := fun _ => -I) (y := fun _ => I)
      ⟨{ toHomotopy := H.toHomotopy, prop' := fun t => isWhitneyPolygon_disk_iff.1 (H.prop t) }⟩).1
      ((key w).1 hμ)
  · exact fun h => ⟨_, hv, rfl, (key v).2 h⟩

/-- Value. The two classes have the indices `1` and `-1`. -/
theorem isPolygonIndex_bigons_iff (μ : ℤ) :
    (IsPolygonIndex (fun j => single (circleAxis j)) rightClass μ ↔ μ = 1) ∧
      (IsPolygonIndex (fun j => single (circleAxis j)) leftClass μ ↔ μ = -1) :=
  ⟨(isPolygonIndex_bigonClass_iff _ μ).trans hasMaslovIndex_rightBigon_iff,
    (isPolygonIndex_bigonClass_iff _ μ).trans hasMaslovIndex_leftBigon_iff⟩

/-- Value. At the point `1 / 2` the two classes have the multiplicities `1` and `0`. -/
theorem isPolygonMultiplicity_bigons_iff (n : ℤ) :
    (IsPolygonMultiplicity (1 / 2) rightClass n ↔ n = 1) ∧
      (IsPolygonMultiplicity (1 / 2) leftClass n ↔ n = 0) := by
  have hre : 0 < (1 / 2 : ℂ).re := by norm_num
  have hn : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hoff : ∀ j k, (1 / 2 : ℂ) ∉ single (circleAxis j) k := by
    intro j k
    fin_cases j
    · exact fun h => hn.ne (mem_sphere_zero_iff_norm.1 h)
    · exact hre.ne'
  have h1 := hasMultiplicity_symDisk_iff.2 ((hasMultiplicity_rightBigon_iff hre hn).2 rfl)
  have h0 := hasMultiplicity_symDisk_iff.2
    ((hasMultiplicity_leftBigon_iff_of_notMem (.inl hre)).2 rfl)
  exact ⟨⟨fun h => isPolygonMultiplicity_unique hoff h ⟨_, _, rfl, h1⟩,
      fun h => h ▸ ⟨_, _, rfl, h1⟩⟩,
    fun h => isPolygonMultiplicity_unique hoff h ⟨_, _, rfl, h0⟩, fun h => h ▸ ⟨_, _, rfl, h0⟩⟩

end Bigons

end

end Published2.PolygonIndexSanity
