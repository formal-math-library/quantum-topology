import Canon.Skein.Cluster.FockGoncharov.Polygon
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace FockGoncharovPolygonSanity

open PolygonTriangulation
open scoped LinearAlgebra.Projectivization

/-- The diagonal `(0, 2)` of the square. -/
def sq02 : PolygonDiagonal 1 := ⟨(0, 2), by decide⟩

/-- The triangulation of the square by `(0, 2)`. -/
def square : PolygonTriangulation 1 where
  diagonals := {sq02}
  noncrossing := by decide
  maximal := by decide

/-- The diagonal `(0, 2)` of the pentagon. -/
def p02 : PolygonDiagonal 2 := ⟨(0, 2), by decide⟩

/-- The diagonal `(0, 3)` of the pentagon. -/
def p03 : PolygonDiagonal 2 := ⟨(0, 3), by decide⟩

/-- The fan of the pentagon at `0`: `{(0, 2), (0, 3)}`. -/
def pentagonFan : PolygonTriangulation 2 where
  diagonals := {p02, p03}
  noncrossing := by decide
  maximal := by decide

/-- The diagonal `(1, 3)` of the pentagon. -/
def p13 : PolygonDiagonal 2 := ⟨(1, 3), by decide⟩

/-- The flip of `pentagonFan` at `(0, 2)`: `{(1, 3), (0, 3)}`. -/
def pentagonFlip : PolygonTriangulation 2 where
  diagonals := {p13, p03}
  noncrossing := by decide
  maximal := by decide

/-- The diagonal `(0, 2)` of the hexagon. -/
def h02 : PolygonDiagonal 3 := ⟨(0, 2), by decide⟩

/-- The diagonal `(0, 3)` of the hexagon. -/
def h03 : PolygonDiagonal 3 := ⟨(0, 3), by decide⟩

/-- The diagonal `(0, 4)` of the hexagon. -/
def h04 : PolygonDiagonal 3 := ⟨(0, 4), by decide⟩

/-- The diagonal `(1, 3)` of the hexagon. -/
def h13 : PolygonDiagonal 3 := ⟨(1, 3), by decide⟩

/-- The diagonal `(2, 5)` of the hexagon. -/
def h25 : PolygonDiagonal 3 := ⟨(2, 5), by decide⟩

/-- The diagonal `(3, 5)` of the hexagon. -/
def h35 : PolygonDiagonal 3 := ⟨(3, 5), by decide⟩

/-- The zig-zag triangulation `{(0, 2), (2, 5), (5, 3)}` of the hexagon. -/
def zigzag : PolygonTriangulation 3 where
  diagonals := {h02, h25, h35}
  noncrossing := by decide
  maximal := by decide

/-- The fan `{(0, 2), (0, 3), (0, 4)}` of the hexagon at `0`. -/
def hexagonFan : PolygonTriangulation 3 where
  diagonals := {h02, h03, h04}
  noncrossing := by decide
  maximal := by decide

/-- Degenerate case: the triangle `P₃` has no diagonals (its sides, `(0, 2)` included, are not
diagonals), so its only triangulation is empty.
Catalogue: qt-def-adjacency-quiver-of-a-triangulated-polygon. -/
theorem polygonDiagonal_triangle_false : ∀ _d : PolygonDiagonal 0, False := by
  decide

/-- In the hexagon, `(0, 2)` crosses `(1, 3)`, while `(0, 3)` and `(1, 3)`, which share the
endpoint `3`, do not cross.
Catalogue: qt-def-adjacency-quiver-of-a-triangulated-polygon. -/
theorem crosses_hexagon : h02.Crosses h13 ∧ ¬h03.Crosses h13 ∧ ¬h13.Crosses h03 := by
  decide

/-- Non-instance: `{(0, 2)}` is not a triangulation of the pentagon, because `(0, 3)` can be
added. This is the maximality axiom.
Catalogue: qt-def-adjacency-quiver-of-a-triangulated-polygon. -/
theorem not_triangulation_pentagon_single :
    ¬∃ T : PolygonTriangulation 2, T.diagonals = {p02} := by
  rintro ⟨T, hT⟩
  have h := T.maximal p03 (by rw [hT]; decide)
  rw [hT] at h
  exact absurd h (by decide)

/-- The zig-zag triangulation of the hexagon gives a type `A₃` quiver. The adjacency
matrix on `((0,2), (2,5), (3,5))` is `[[0,1,0],[-1,0,-1],[0,1,0]]`, a path with arrows into
`(2,5)`.
Catalogue: qt-def-adjacency-quiver-of-a-triangulated-polygon. -/
theorem adjacency_zigzag :
    zigzag.adjacency ⟨h02, by decide⟩ ⟨h25, by decide⟩ = 1 ∧
    zigzag.adjacency ⟨h25, by decide⟩ ⟨h02, by decide⟩ = -1 ∧
    zigzag.adjacency ⟨h25, by decide⟩ ⟨h35, by decide⟩ = -1 ∧
    zigzag.adjacency ⟨h35, by decide⟩ ⟨h25, by decide⟩ = 1 ∧
    zigzag.adjacency ⟨h02, by decide⟩ ⟨h35, by decide⟩ = 0 ∧
    zigzag.adjacency ⟨h35, by decide⟩ ⟨h02, by decide⟩ = 0 ∧
    zigzag.adjacency ⟨h25, by decide⟩ ⟨h25, by decide⟩ = 0 := by
  decide

/-- The fan of the hexagon at `0` gives the linearly oriented `A₃` quiver
`(0,4) → (0,3) → (0,2)`. Here `(0,2)` and `(0,4)` are not adjacent, because `(0,3)` lies between
them at `0`.
Catalogue: qt-def-adjacency-quiver-of-a-triangulated-polygon. -/
theorem adjacency_hexagonFan :
    hexagonFan.adjacency ⟨h03, by decide⟩ ⟨h02, by decide⟩ = 1 ∧
    hexagonFan.adjacency ⟨h04, by decide⟩ ⟨h03, by decide⟩ = 1 ∧
    hexagonFan.adjacency ⟨h02, by decide⟩ ⟨h04, by decide⟩ = 0 ∧
    hexagonFan.adjacency ⟨h04, by decide⟩ ⟨h02, by decide⟩ = 0 := by
  decide

/-- FG's normalisation `r⁺(∞, -1, 0, z) = z`. In the square, the coordinate of the diagonal
`(0, 2)` at the configuration `(∞, -1, 0, z)`, lifted to `((1,0), (-1,1), (0,1), (z,1))`, is `z`.
Catalogue: qt-con-cluster-structure-on-the-moduli-space-m0-n-of-points-on-the. -/
theorem clusterXCoordinate_square {F : Type*} [Field F] (z : F) :
    square.clusterXCoordinate ![![1, 0], ![-1, 1], ![0, 1], ![z, 1]] ⟨sq02, by decide⟩ = z := by
  have hq : square.quadrilateral sq02 = ![0, 1, 2, 3] := by decide
  simp only [clusterXCoordinate, hq]
  simp [BlochGroup.det2]

/-- In the fan of the pentagon at `0`, `X_{(0,2)} = r⁺(x₀, x₁, x₂, x₃)` and
`X_{(0,3)} = r⁺(x₀, x₂, x₃, x₄)`. The quadrilateral is made of the triangles of `T`, not of the
polygon's neighbours of the endpoints.
Catalogue: qt-con-cluster-structure-on-the-moduli-space-m0-n-of-points-on-the. -/
theorem clusterXCoordinate_pentagonFan {F : Type*} [Field F] (x : Fin 5 → Fin 2 → F) :
    pentagonFan.clusterXCoordinate x ⟨p02, by decide⟩ =
      BlochGroup.det2 (x 0) (x 1) * BlochGroup.det2 (x 2) (x 3) /
        (BlochGroup.det2 (x 0) (x 3) * BlochGroup.det2 (x 1) (x 2)) ∧
    pentagonFan.clusterXCoordinate x ⟨p03, by decide⟩ =
      BlochGroup.det2 (x 0) (x 2) * BlochGroup.det2 (x 3) (x 4) /
        (BlochGroup.det2 (x 0) (x 4) * BlochGroup.det2 (x 2) (x 3)) := by
  have h2 : pentagonFan.quadrilateral p02 = ![0, 1, 2, 3] := by decide
  have h3 : pentagonFan.quadrilateral p03 = ![0, 2, 3, 4] := by decide
  simp only [clusterXCoordinate, h2, h3]
  exact ⟨rfl, rfl⟩

open BlochGroup in
/-- Test (the atlas): the flip of `pentagonFan` at `(0, 2)` to `pentagonFlip = {(1, 3), (0, 3)}`
is the X-mutation `mutateXCluster` at `(0, 2)` of `X^T` for the feed of `pentagonFan.seed`, FG (13),
the new diagonal `(1, 3)` taking the index `(0, 2)`. It holds for all lifts `x` with the
`Δ`'s that occur as denominators nonzero. Here `ε_{(0,3),(0,2)} = 1` and
`X^{T'}_{(0,3)} = X_{(0,3)} (1 + X_{(0,2)}⁻¹)⁻¹`, by the Plücker relation.
Catalogue: qt-con-cluster-structure-on-the-moduli-space-m0-n-of-points-on-the. -/
theorem mutateXCluster_pentagonFan_eq_pentagonFlip {F : Type*} [Field F]
    (x : Fin 5 → Fin 2 → F) (h01 : det2 (x 0) (x 1) ≠ 0) (h02 : det2 (x 0) (x 2) ≠ 0)
    (h04 : det2 (x 0) (x 4) ≠ 0) (h23 : det2 (x 2) (x 3) ≠ 0) :
    (pentagonFan.seed.unfrozenFeed rfl).mutateXCluster ⟨p02, by decide⟩
        (pentagonFan.clusterXCoordinate x) ⟨p03, by decide⟩ =
      pentagonFlip.clusterXCoordinate x ⟨p03, by decide⟩ ∧
    (pentagonFan.seed.unfrozenFeed rfl).mutateXCluster ⟨p02, by decide⟩
        (pentagonFan.clusterXCoordinate x) ⟨p02, by decide⟩ =
      pentagonFlip.clusterXCoordinate x ⟨p13, by decide⟩ := by
  have hadj : pentagonFan.adjacency ⟨p03, by decide⟩ ⟨p02, by decide⟩ = 1 := by decide
  have hε : (pentagonFan.seed.unfrozenFeed rfl).ε ⟨p03, by decide⟩ ⟨p02, by decide⟩ = 1 := by
    simp only [ClusterEnsemble.LatticeSeed.unfrozenFeed, Matrix.of_apply,
      ClusterEnsemble.LatticeSeed.toSeed, PolygonTriangulation.seed,
      ClusterEnsemble.Seed.toLatticeSeed]
    simp [Pi.basisFun_apply, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq', hadj]
  have hne : (⟨p03, by decide⟩ : pentagonFan.Diagonal) ≠ ⟨p02, by decide⟩ := by decide
  have q02 : pentagonFan.quadrilateral p02 = ![0, 1, 2, 3] := by decide
  have q03 : pentagonFan.quadrilateral p03 = ![0, 2, 3, 4] := by decide
  have r03 : pentagonFlip.quadrilateral p03 = ![0, 1, 3, 4] := by decide
  have r13 : pentagonFlip.quadrilateral p13 = ![1, 2, 3, 0] := by decide
  have X02 : pentagonFan.clusterXCoordinate x ⟨p02, by decide⟩ =
      det2 (x 0) (x 1) * det2 (x 2) (x 3) / (det2 (x 0) (x 3) * det2 (x 1) (x 2)) := by
    simp only [clusterXCoordinate, q02]; rfl
  have X03 : pentagonFan.clusterXCoordinate x ⟨p03, by decide⟩ =
      det2 (x 0) (x 2) * det2 (x 3) (x 4) / (det2 (x 0) (x 4) * det2 (x 2) (x 3)) := by
    simp only [clusterXCoordinate, q03]; rfl
  have Y03 : pentagonFlip.clusterXCoordinate x ⟨p03, by decide⟩ =
      det2 (x 0) (x 1) * det2 (x 3) (x 4) / (det2 (x 0) (x 4) * det2 (x 1) (x 3)) := by
    simp only [clusterXCoordinate, r03]; rfl
  have Y13 : pentagonFlip.clusterXCoordinate x ⟨p13, by decide⟩ =
      det2 (x 1) (x 2) * det2 (x 3) (x 0) / (det2 (x 1) (x 0) * det2 (x 2) (x 3)) := by
    simp only [clusterXCoordinate, r13]; rfl
  have hk : 1 + (det2 (x 0) (x 1) * det2 (x 2) (x 3) / (det2 (x 0) (x 3) * det2 (x 1) (x 2)))⁻¹ =
      det2 (x 0) (x 2) * det2 (x 1) (x 3) / (det2 (x 0) (x 1) * det2 (x 2) (x 3)) := by
    rw [inv_div, eq_div_iff (mul_ne_zero h01 h23), add_mul,
      div_mul_cancel₀ _ (mul_ne_zero h01 h23)]
    simp only [det2]
    ring
  simp only [ClusterAlgebra.Feed.mutateXCluster, hε, if_neg hne, ↓reduceIte, X02, X03, Y03, Y13,
    Int.sign_one, zpow_neg, zpow_one]
  rw [hk]
  refine ⟨?_, ?_⟩
  · simp only [det2] at *
    field_simp
  · have hs : ∀ u w : Fin 2 → F, det2 u w = -det2 w u := fun u w => by simp only [det2]; ring
    rw [inv_div, hs (x 3) (x 0), hs (x 1) (x 0), mul_neg, neg_mul, neg_div_neg_eq,
      mul_comm (det2 (x 1) (x 2))]

/-- Non-instance: the class of a configuration with a repeated point is not in `M_{0,n+3}`.
Catalogue: qt-con-cluster-structure-on-the-moduli-space-m0-n-of-points-on-the. -/
theorem mk_notMem_moduliSpacePointsLine {F : Type*} [Field F] (n : ℕ)
    (y : Fin (n + 3) → ℙ F (Fin 2 → F)) (hy : ¬Function.Injective y) :
    (Quotient.mk'' y : MulAction.orbitRel.Quotient (Matrix.ProjGenLinGroup (Fin 2) F) _) ∉
      moduliSpacePointsLine n F := by
  rintro ⟨x, hx, hxy⟩
  have h : x ∈ MulAction.orbit (Matrix.ProjGenLinGroup (Fin 2) F) y := Quotient.exact' hxy
  obtain ⟨g, rfl⟩ := h
  exact hy fun a b hab => hx (by simp only [Pi.smul_apply, hab])

/-- The defining values: `v_{A_k}(A_j) = δ_jk` in FG's additive normalisation,
`-log v`.
Catalogue: qt-def-divisorial-valuation-of-a-cluster-coordinate. -/
theorem neg_log_coordinateValuation_X {I : Type*} [DecidableEq I] (k j : I) :
    -WithZero.log (ClusterAlgebra.coordinateValuation k
      (algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (MvPolynomial.X j))) =
      if j = k then 1 else 0 := by
  have he : emultiplicity (MvPolynomial.X k : MvPolynomial I ℤ) (MvPolynomial.X j) =
      if j = k then 1 else 0 := by
    split_ifs with h
    · subst h
      exact (FiniteMultiplicity.of_prime_left MvPolynomial.X_prime
        (MvPolynomial.X_ne_zero j)).emultiplicity_self
    · exact emultiplicity_eq_zero.2 (by rw [MvPolynomial.X_dvd_X]; exact Ne.symm h)
  simp only [ClusterAlgebra.coordinateValuation, Valuation.extendToLocalization_apply_map_apply]
  change -WithZero.log (if emultiplicity (MvPolynomial.X k : MvPolynomial I ℤ) (MvPolynomial.X j)
    = ⊤ then 0 else WithZero.exp
      (-((emultiplicity (MvPolynomial.X k : MvPolynomial I ℤ) (MvPolynomial.X j)).toNat : ℤ))) = _
  rw [he]
  by_cases h : j = k <;> simp [h]

/-- `v_{A_k}` is the valuation of the divisor `A_k = 0`, not of the point `A = 0`:
`v_{A_k}(A_k + A_j) = 0` (Mathlib: `= 1`) for `j ≠ k`.
Catalogue: qt-def-divisorial-valuation-of-a-cluster-coordinate. -/
theorem coordinateValuation_X_add_X {I : Type*} {k j : I} (h : j ≠ k) :
    ClusterAlgebra.coordinateValuation k (algebraMap (MvPolynomial I ℤ)
      (FractionRing (MvPolynomial I ℤ)) (MvPolynomial.X k + MvPolynomial.X j)) = 1 := by
  have he : emultiplicity (MvPolynomial.X k : MvPolynomial I ℤ)
      (MvPolynomial.X k + MvPolynomial.X j) = 0 :=
    emultiplicity_eq_zero.2 (by
      rw [dvd_add_right (dvd_refl _), MvPolynomial.X_dvd_X]; exact Ne.symm h)
  simp only [ClusterAlgebra.coordinateValuation, Valuation.extendToLocalization_apply_map_apply]
  change (if emultiplicity (MvPolynomial.X k : MvPolynomial I ℤ)
    (MvPolynomial.X k + MvPolynomial.X j) = ⊤ then 0 else WithZero.exp (-((emultiplicity
      (MvPolynomial.X k : MvPolynomial I ℤ) (MvPolynomial.X k + MvPolynomial.X j)).toNat : ℤ))) = 1
  rw [he]
  simp

/-- The Bloch–Wigner function vanishes on the real line left of the cut: `L₂(x) = 0` for real
`x ≤ 1`, where `Li₂(x)` is real and `arg(1 - x) = 0`.
Catalogue: qt-def-bloch-wigner-dilogarithm. -/
theorem blochWigner_ofReal_of_le_one (x : ℝ) (hx : x ≤ 1) : Complex.blochWigner x = 0 := by
  have hc : ∫ t in (0 : ℝ)..1, Complex.log (1 - t * (x : ℂ)) / t =
      ∫ t in (0 : ℝ)..1, ((Real.log (1 - t * x) / t : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h0 : (0 : ℝ) ≤ 1 - t * x := by nlinarith [mul_nonneg ht.1 (sub_nonneg.2 hx), ht.2]
    dsimp only
    rw [Complex.ofReal_div, Complex.ofReal_log h0, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul]
  have harg : Complex.arg (1 - (x : ℂ)) = 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.arg_ofReal_of_nonneg (by linarith)
  rw [Complex.blochWigner, Complex.dilog, hc, intervalIntegral.integral_ofReal, harg]
  simp

/-- On the unit circle the correction term vanishes and `L₂(z) = Im Li₂(z)`, the Clausen value.
Catalogue: qt-def-bloch-wigner-dilogarithm. -/
theorem blochWigner_of_norm_eq_one (z : ℂ) (hz : ‖z‖ = 1) :
    Complex.blochWigner z = (Complex.dilog z).im := by
  simp [Complex.blochWigner, hz]

open MeasureTheory in
/-- On the cut `x > 1` the Bloch–Wigner function vanishes too: `Im Li₂(x) = -π log x` (the
principal `log (1 - t x)` has imaginary part `π` for `t > 1 / x`) and the correction
`arg(1 - x) log|x| = π log x` cancels it. This value depends on the correction term and on its
sign. The integrand `log (1 - t x) / t` is integrable across its logarithmic singularity at
`t = 1 / x`.
Catalogue: qt-def-bloch-wigner-dilogarithm. -/
theorem blochWigner_ofReal_of_one_lt (x : ℝ) (hx : 1 < x) : Complex.blochWigner x = 0 := by
  have hx0 : 0 < x := by linarith
  set g : ℝ → ℝ := fun t => Real.log (1 - t * x) / t with hg
  set h : ℝ → ℝ := fun t => if 1 < t * x then Real.pi / t else 0 with hh
  have hf : (fun t : ℝ => Complex.log (1 - t * (x : ℂ)) / t) =
      fun t => (g t : ℂ) + (h t : ℂ) * Complex.I := by
    funext t
    have hr : (1 - t * (x : ℂ)) = ((1 - t * x : ℝ) : ℂ) := by push_cast; ring
    apply Complex.ext
    · rw [hr, Complex.div_ofReal_re, Complex.log_re, Complex.norm_real, Real.norm_eq_abs,
        Real.log_abs]
      simp only [hg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
    · rw [hr, Complex.div_ofReal_im, Complex.log_im]
      simp only [hh, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
      by_cases h1 : 1 < t * x
      · rw [if_pos h1, Complex.arg_ofReal_of_neg (by linarith)]
      · rw [if_neg h1, Complex.arg_ofReal_of_nonneg (by linarith), zero_div]
  set c : ℝ := 1 / (2 * x) with hc
  have hc0 : 0 < c := by positivity
  have hcx : c * x = 1 / 2 := by rw [hc]; field_simp
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]; linarith
  have hg0 : IntervalIntegrable g volume 0 c := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => 2 * x) intervalIntegrable_const ?_ ?_
    · exact (by fun_prop : Measurable g).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_uIoc).mono fun t ht => ?_
      rw [Set.uIoc_of_le hc0.le] at ht
      have htx : t * x ≤ 1 / 2 := by rw [← hcx]; nlinarith [ht.2]
      have hs : 0 < 1 - t * x := by linarith
      have htx0 : 0 < t * x := mul_pos ht.1 hx0
      have hup := Real.log_le_sub_one_of_pos hs
      have hlo := Real.one_sub_inv_le_log_of_pos hs
      have hinv : (1 - t * x)⁻¹ ≤ 1 + 2 * (t * x) := by
        rw [inv_le_iff_one_le_mul₀ hs]; nlinarith
      simp only [hg, norm_div, Real.norm_eq_abs, abs_of_pos ht.1]
      rw [div_le_iff₀ ht.1, abs_le]
      constructor <;> nlinarith
  have hg1 : IntervalIntegrable g volume c 1 := by
    have hl : IntervalIntegrable (fun t => Real.log (1 - t * x)) volume c 1 := by
      have h1 := (intervalIntegral.intervalIntegrable_log' (a := 1 - c * x)
        (b := 1 - x)).comp_sub_left 1
      have h2 := h1.comp_mul_left (c := x)
      simp only [sub_sub_cancel] at h2
      rw [mul_div_cancel_right₀ _ hx0.ne', div_self hx0.ne'] at h2
      simpa only [mul_comm x] using h2
    have := hl.mul_continuousOn (g := fun t => t⁻¹) (continuousOn_inv₀.mono fun t ht => by
      rw [Set.uIcc_of_le hc1] at ht; exact (hc0.trans_le ht.1).ne')
    simpa only [hg, div_eq_mul_inv] using this
  have hgi : IntervalIntegrable g volume 0 1 := hg0.trans hg1
  have hx1 : 0 < 1 / x := by positivity
  have hx1' : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx.le
  have hh0 : ∀ t ∈ Set.uIcc 0 (1 / x), h t = 0 := by
    intro t ht
    rw [Set.uIcc_of_le hx1.le] at ht
    have : t * x ≤ 1 := by
      have := mul_le_mul_of_nonneg_right ht.2 hx0.le
      rwa [one_div, inv_mul_cancel₀ hx0.ne'] at this
    simp only [hh, not_lt.2 this, ↓reduceIte]
  have hh1 : ∀ t ∈ Set.uIoc (1 / x) 1, h t = Real.pi * t⁻¹ := by
    intro t ht
    rw [Set.uIoc_of_le hx1'] at ht
    have : 1 < t * x := by
      have := mul_lt_mul_of_pos_right ht.1 hx0
      rwa [one_div, inv_mul_cancel₀ hx0.ne'] at this
    simp only [hh, div_eq_mul_inv, this, ↓reduceIte]
  have hinvc : ContinuousOn (fun t : ℝ => Real.pi * t⁻¹) (Set.uIcc (1 / x) 1) :=
    continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => by
      rw [Set.uIcc_of_le hx1'] at ht; exact (hx1.trans_le ht.1).ne')
  have hhi0 : IntervalIntegrable h volume 0 (1 / x) :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht =>
      (hh0 t (Set.uIoc_subset_uIcc ht)).symm
  have hhi1 : IntervalIntegrable h volume (1 / x) 1 :=
    (hinvc.intervalIntegrable).congr fun t ht => (hh1 t ht).symm
  have hhi : IntervalIntegrable h volume 0 1 := hhi0.trans hhi1
  have hhint : ∫ t in (0 : ℝ)..1, h t = Real.pi * Real.log x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hhi0 hhi1,
      intervalIntegral.integral_congr hh0, intervalIntegral.integral_congr_ae
        (g := fun t => Real.pi * t⁻¹) (Filter.Eventually.of_forall fun t ht => hh1 t ht),
      intervalIntegral.integral_const_mul, integral_inv_of_pos hx1 one_pos]
    simp only [one_div, intervalIntegral.integral_zero, div_inv_eq_mul, one_mul, zero_add]
  have hint : ∫ t in (0 : ℝ)..1, Complex.log (1 - t * (x : ℂ)) / t =
      ((∫ t in (0 : ℝ)..1, g t : ℝ) : ℂ) + ((∫ t in (0 : ℝ)..1, h t : ℝ) : ℂ) * Complex.I := by
    have hgc : IntervalIntegrable (fun t => (g t : ℂ)) volume 0 1 :=
      ⟨hgi.1.ofReal, hgi.2.ofReal⟩
    have hhc : IntervalIntegrable (fun t => (h t : ℂ)) volume 0 1 :=
      ⟨hhi.1.ofReal, hhi.2.ofReal⟩
    rw [hf, intervalIntegral.integral_add hgc (hhc.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  have harg : Complex.arg (1 - (x : ℂ)) = Real.pi := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.arg_ofReal_of_neg (by linarith)
  rw [Complex.blochWigner, Complex.dilog, hint, hhint, harg, Complex.norm_real,
    Real.norm_of_nonneg hx0.le]
  simp only [Complex.ofReal_mul, neg_add_rev, Complex.add_im, Complex.neg_im, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.I_im,
    mul_one, zero_mul, add_zero, Complex.I_re, neg_zero, neg_add_cancel]

end FockGoncharovPolygonSanity
