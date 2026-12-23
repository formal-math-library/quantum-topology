import Canon.Published2.SimpleGeodesic
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Tests for simple closed geodesics

* The axis is the geodesic between the fixed points, and two axes cross when the fixed points of one
  matrix separate those of the other.
* A closed geodesic is simple, or avoids an arc, exactly when this holds for the points of the
  quotient.
* The core of an annulus is simple. In the modular group the matrix with the rows `(2, 1)` and
  `(1, 1)` has a closed geodesic that is not simple.
-/

namespace Published2.SimpleGeodesic.Sanity

open UpperHalfPlane Matrix OnePoint HyperbolicAxis

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {g h γ : GL (Fin 2) ℝ} {z : ℍ} {p q : OnePoint ℝ}

/-- Conjugation moves the axis. -/
theorem smul_mem_axis_iff : γ • z ∈ axis (γ * g * γ⁻¹) ↔ z ∈ axis g := by
  have hσ (w : ℂ) : (σ γ w).re = w.re ∧ Complex.normSq (σ γ w) = Complex.normSq w := by
    unfold σ
    split_ifs <;> simp [Complex.normSq_conj]
  set k := γ * g * γ⁻¹ with hk
  have h1 : k * γ = γ * g := by rw [hk, inv_mul_cancel_right]
  have h2 (i j : Fin 2) : k i 0 * γ 0 j + k i 1 * γ 1 j = γ i 0 * g 0 j + γ i 1 * g 1 j := by
    have := congrArg (fun m : GL (Fin 2) ℝ => m i j) h1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hD : Complex.normSq (denom γ z) ≠ 0 := (Complex.normSq_pos.2 (denom_ne_zero γ z)).ne'
  have hdet : γ.val.det ≠ 0 := γ.det.ne_zero
  have key : (k 1 0 * Complex.normSq ↑(γ • z) + (k 1 1 - k 0 0) * (γ • z).re - k 0 1) *
      Complex.normSq (denom γ z) =
      γ.val.det * (g 1 0 * Complex.normSq z + (g 1 1 - g 0 0) * z.re - g 0 1) := by
    rw [← coe_re, coe_smul, (hσ _).1, (hσ _).2, map_div₀, Complex.div_re, det_fin_two]
    field_simp
    simp only [num, denom, Complex.normSq_apply]
    simp
    linear_combination (γ 0 0 * (z.re ^ 2 + z.im ^ 2) + γ 0 1 * z.re) * h2 1 0 +
      (γ 0 0 * z.re + γ 0 1) * h2 1 1 - (γ 1 0 * (z.re ^ 2 + z.im ^ 2) + γ 1 1 * z.re) * h2 0 0 -
      (γ 1 0 * z.re + γ 1 1) * h2 0 1
  change k 1 0 * Complex.normSq ↑(γ • z) + (k 1 1 - k 0 0) * (γ • z).re - k 0 1 = 0 ↔
    g 1 0 * Complex.normSq z + (g 1 1 - g 0 0) * z.re - g 0 1 = 0
  rw [← mul_eq_zero_iff_right hD, key, mul_eq_zero_iff_left hdet]

/-- **The closed geodesic is simple** exactly when points of the axis lie over the same point of the
quotient only by elements of `Γ` that carry the axis to itself. -/
theorem isSimple_iff : IsSimple Γ g ↔ g ∈ Γ ∧ g.IsHyperbolic ∧
    ∀ γ ∈ Γ, ∀ z ∈ axis g, γ • z ∈ axis g → ∀ w, γ • w ∈ axis g ↔ w ∈ axis g := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun γ _ => ?_
  have h : axis g = axis (γ * g * γ⁻¹) ↔ ∀ w, γ • w ∈ axis g ↔ w ∈ axis g := by
    rw [Set.ext_iff, (MulAction.surjective γ).forall]
    simp only [smul_mem_axis_iff]
  rw [AxesCross, not_and', not_not, h]
  constructor
  · exact fun h z hz hz' => h ⟨γ • z, hz', smul_mem_axis_iff.2 hz⟩
  · rintro h ⟨w, hw, hw'⟩
    obtain ⟨z, rfl⟩ := MulAction.surjective γ w
    exact h z (smul_mem_axis_iff.1 hw') hw

/-- **The closed geodesic avoids the arc** exactly when no points of the axis and of the geodesic
between the end points lie over the same point of the quotient. -/
theorem avoidsArc_iff :
    AvoidsArc Γ g p q ↔ ∀ γ ∈ Γ, ∀ z ∈ axis g, γ • z ∉ line p q := by
  refine forall₂_congr fun γ _ => ?_
  rw [Set.disjoint_left, (MulAction.surjective γ).forall]
  simp only [smul_mem_axis_iff]

/-- The quadratic equation for the real fixed points of a matrix. -/
private theorem quadratic_of_smul_eq {x : ℝ} (hx : h • (x : OnePoint ℝ) = x) :
    h 1 0 * x ^ 2 + (h 1 1 - h 0 0) * x - h 0 1 = 0 := by
  rw [← GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff] at hx
  simpa [GeneralLinearGroup.fixpointPolynomial] using hx

/-- The axis is the geodesic between the fixed points. -/
theorem axis_eq_line (hh : h.IsHyperbolic) (hp : h • p = p) (hq : h • q = q) (hpq : p ≠ q) :
    axis h = line p q := by
  have hdisc : 0 < (h 0 0 - h 1 1) ^ 2 + 4 * h 0 1 * h 1 0 := by
    have h1 : 0 < h.val.discr := hh
    rw [discr_fin_two, trace_fin_two, det_fin_two] at h1
    linarith
  have hinf (x : ℝ) (h1 : h • (∞ : OnePoint ℝ) = ∞) (h2 : h • (x : OnePoint ℝ) = x) :
      axis h = {z | z.re = x} := by
    rw [smul_infty_eq_self_iff] at h1
    have h2 := quadratic_of_smul_eq h2
    have hd : h 1 1 - h 0 0 ≠ 0 := fun hd => by
      rw [h1, show h 0 0 - h 1 1 = 0 by linarith] at hdisc
      simp at hdisc
    ext z
    change h 1 0 * Complex.normSq z + (h 1 1 - h 0 0) * z.re - h 0 1 = 0 ↔ z.re = x
    rw [h1] at h2 ⊢
    rw [show 0 * Complex.normSq z + (h 1 1 - h 0 0) * z.re - h 0 1 =
      (h 1 1 - h 0 0) * (z.re - x) by linear_combination h2, mul_eq_zero_iff_left hd, sub_eq_zero]
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => exact (hpq rfl).elim
    | coe x => exact hinf x hp hq
  | coe x =>
    induction q using OnePoint.rec with
    | infty => exact hinf x hq hp
    | coe y =>
      have h1 := quadratic_of_smul_eq hp
      have h2 := quadratic_of_smul_eq hq
      have hxy : x - y ≠ 0 := sub_ne_zero.2 fun h => hpq (congrArg _ h)
      have h3 : h 1 1 - h 0 0 = -h 1 0 * (x + y) :=
        mul_left_cancel₀ hxy (by linear_combination h1 - h2)
      have h4 : h 0 1 = -h 1 0 * (x * y) := by linear_combination x * h3 - h1
      have hc : h 1 0 ≠ 0 := fun hc => by
        rw [hc] at h3
        rw [hc, show h 0 0 - h 1 1 = 0 by linarith] at hdisc
        simp at hdisc
      ext z
      change h 1 0 * Complex.normSq z + (h 1 1 - h 0 0) * z.re - h 0 1 = 0 ↔
        Complex.normSq z - (x + y) * z.re + x * y = 0
      rw [h3, h4, show h 1 0 * Complex.normSq z + -h 1 0 * (x + y) * z.re - -h 1 0 * (x * y) =
        h 1 0 * (Complex.normSq z - (x + y) * z.re + x * y) by ring, mul_eq_zero_iff_left hc]

/-- A geodesic between real points has a point over every number between them. -/
private theorem exists_mem_line {x y u : ℝ} (hu : (u - x) * (u - y) < 0) :
    ∃ z ∈ line x y, z.re = u := by
  refine ⟨⟨⟨u, √(-((u - x) * (u - y)))⟩, Real.sqrt_pos.2 (neg_pos.2 hu)⟩, ?_, rfl⟩
  change Complex.normSq ⟨_, _⟩ - (x + y) * u + x * y = 0
  rw [Complex.normSq_mk, Real.mul_self_sqrt (neg_pos.2 hu).le]
  ring

/-- **The axes cross** exactly when the fixed points of `g` separate those of `h`: the fixed-point
polynomial of `g` has different signs there. -/
theorem axesCross_iff {x y : ℝ} (hg : g.IsHyperbolic) (hh : h.IsHyperbolic)
    (hx : h • (x : OnePoint ℝ) = x) (hy : h • (y : OnePoint ℝ) = y) (hxy : x ≠ y) :
    AxesCross g h ↔ g.fixpointPolynomial.eval x * g.fixpointPolynomial.eval y < 0 := by
  have he (u : ℝ) : g.fixpointPolynomial.eval u =
      g 1 0 * u ^ 2 + (g 1 1 - g 0 0) * u - g 0 1 := by
    simp [GeneralLinearGroup.fixpointPolynomial]
  have hf {u : ℝ} (hu : g.fixpointPolynomial.eval u = 0) : g • (u : OnePoint ℝ) = u :=
    GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff.1 (by simpa using hu)
  rw [AxesCross, axis_eq_line hh hx hy (OnePoint.coe_eq_coe.not.2 hxy)]
  have hz {z : ℍ} (hz : z ∈ line x y) : (z.re - x) * (z.re - y) = -z.im ^ 2 ∧ (z ∈ axis g ↔
      g.fixpointPolynomial.eval x * (y - z.re) + g.fixpointPolynomial.eval y * (z.re - x) = 0) := by
    have h1 : Complex.normSq z - (x + y) * z.re + x * y = 0 := hz
    have h2 : Complex.normSq z = (x + y) * z.re - x * y := by linarith
    refine ⟨?_, ?_⟩
    · rw [Complex.normSq_apply] at h2
      change z.re * z.re + z.im * z.im = _ at h2
      linear_combination h2
    · change g 1 0 * Complex.normSq z + (g 1 1 - g 0 0) * z.re - g 0 1 = 0 ↔ _
      rw [h2, he, he, ← mul_eq_zero_iff_left (sub_ne_zero.2 hxy.symm)]
      ring_nf
  constructor
  · rintro ⟨hne, z, hzg, hzl⟩
    obtain ⟨h1, h2⟩ := hz hzl
    have h3 := h2.1 hzg
    set P := g.fixpointPolynomial.eval x
    set Q := g.fixpointPolynomial.eval y
    by_contra hPQ
    have h4 : (P * (y - z.re)) ^ 2 = -(P * Q * z.im ^ 2) := by
      linear_combination P * (y - z.re) * h3 + P * Q * h1
    have h5 : P * (y - z.re) = 0 := pow_eq_zero_iff two_ne_zero |>.1 <|
      le_antisymm (h4.trans_le (neg_nonpos.2 (mul_nonneg (not_lt.1 hPQ) (sq_nonneg _))))
        (sq_nonneg _)
    have h6 : z.im ^ 2 ≠ 0 := pow_ne_zero 2 z.im_pos.ne'
    have hP : P = 0 := (mul_eq_zero.1 h5).resolve_right fun h => h6 (by
      rw [← neg_eq_zero, ← h1]
      linear_combination (x - z.re) * h)
    have hQ : Q = 0 := (mul_eq_zero.1 ((zero_add _).symm.trans (h5 ▸ h3))).resolve_right fun h =>
      h6 (by rw [← neg_eq_zero, ← h1, h, zero_mul])
    exact hne (axis_eq_line hg (hf hP) (hf hQ) (OnePoint.coe_eq_coe.not.2 hxy))
  · intro hPQ
    set P := g.fixpointPolynomial.eval x
    set Q := g.fixpointPolynomial.eval y
    have hd : Q - P ≠ 0 := fun h => by
      rw [sub_eq_zero.1 h] at hPQ
      exact (mul_self_nonneg P).not_gt hPQ
    have hxy' : 0 < (y - x) ^ 2 := by positivity
    constructor
    · intro h
      obtain ⟨z, hzl, hz1⟩ := exists_mem_line (x := x) (y := y) (u := (x + y) / 2) (by nlinarith)
      obtain ⟨w, hwl, hw1⟩ :=
        exists_mem_line (x := x) (y := y) (u := (3 * x + y) / 4) (by nlinarith)
      have h1 := (hz hzl).2.1 (h ▸ hzl)
      have h2 := (hz hwl).2.1 (h ▸ hwl)
      rw [hz1] at h1
      rw [hw1] at h2
      have hP : P = 0 :=
        mul_left_cancel₀ (sub_ne_zero.2 hxy.symm) (by linear_combination 2 * h2 - h1)
      rw [hP, zero_mul] at hPQ
      exact hPQ.false
    · obtain ⟨z, hzl, hz1⟩ := exists_mem_line (x := x) (y := y) (u := (Q * x - P * y) / (Q - P)) (by
        rw [show ((Q * x - P * y) / (Q - P) - x) * ((Q * x - P * y) / (Q - P) - y) =
          P * Q * ((y - x) / (Q - P)) ^ 2 by field_simp; ring]
        exact mul_neg_of_neg_of_pos hPQ (by positivity))
      refine ⟨z, (hz hzl).2.2 ?_, hzl⟩
      rw [hz1]
      field_simp
      ring

/-- In a cyclic group the closed geodesic is simple: the quotient is an annulus with this core. -/
theorem isSimple_zpowers (hg : g.IsHyperbolic) : IsSimple (Subgroup.zpowers g) g := by
  refine ⟨Subgroup.mem_zpowers g, hg, ?_⟩
  rintro _ ⟨n, rfl⟩ ⟨h, -⟩
  exact h (by rw [((Commute.refl g).zpow_left n).eq, mul_inv_cancel_right])

/-- The arc between two real points, in the annulus of a diagonal matrix, avoids the core exactly
when the points do not lie on different sides of `0`. -/
theorem avoidsArc_diagonal_iff (hg : g = .mkOfDetNeZero !![2, 0; 0, 1] (by simp)) {x y : ℝ} :
    AvoidsArc (Subgroup.zpowers g) g x y ↔ 0 ≤ x * y := by
  have h1 (z : ℍ) : z ∈ axis g ↔ 0 * Complex.normSq z + (1 - 2) * z.re - 0 = 0 := by rw [hg]; rfl
  have h2 (z : ℍ) : z ∈ line x y ↔ Complex.normSq z - (x + y) * z.re + x * y = 0 := Iff.rfl
  constructor
  · intro h
    by_contra hxy
    have h3 (z : ℍ) (hz : z ∈ axis g) : z ∉ line x y :=
      Set.disjoint_left.1 (by simpa using h 1 (one_mem _)) hz
    refine h3 ⟨⟨0, √(-(x * y))⟩, Real.sqrt_pos.2 (neg_pos.2 (not_le.1 hxy))⟩ ((h1 _).2 ?_) ?_
    · change 0 * _ + (1 - 2) * (0 : ℝ) - 0 = 0
      ring
    · change Complex.normSq ⟨_, _⟩ - (x + y) * 0 + x * y = 0
      rw [Complex.normSq_mk, Real.mul_self_sqrt (neg_pos.2 (not_le.1 hxy)).le]
      ring
  · rintro h _ ⟨n, rfl⟩
    rw [((Commute.refl g).zpow_left n).eq, mul_inv_cancel_right, Set.disjoint_left]
    intro z hz hz'
    rw [h1] at hz
    rw [h2, show z.re = 0 by linarith] at hz'
    have := Complex.normSq_pos.2 z.ne_zero
    linarith

/-- The matrix with the rows `(2, 1)` and `(1, 1)`. -/
noncomputable def cat : GL (Fin 2) ℝ := .mkOfDetNeZero !![2, 1; 1, 1] (by norm_num)

/-- In the whole modular group its closed geodesic is not simple: the axis crosses its translate by
one unit. -/
theorem not_isSimple_cat (hΓ : .mkOfDetNeZero !![1, 1; 0, 1] (by norm_num) ∈ Γ) :
    ¬ IsSimple Γ cat := by
  set T : GL (Fin 2) ℝ := .mkOfDetNeZero !![1, 1; 0, 1] (by norm_num) with hT
  have h1 (z : ℍ) : ((T • z : ℍ) : ℂ) = z + 1 := by
    have h : 0 < T.det.val := by simp [hT, GeneralLinearGroup.mkOfDetNeZero]
    rw [coe_smul_of_det_pos h]
    simp [hT, num, denom, GeneralLinearGroup.mkOfDetNeZero]
  have h2 (z : ℍ) : z ∈ axis cat ↔ 1 * Complex.normSq z + (1 - 2) * (z : ℂ).re - 1 = 0 := Iff.rfl
  intro h
  have h3 := (isSimple_iff.1 h).2.2 T hΓ I (by simp [h2]) (by
    rw [h2, h1]
    norm_num [Complex.normSq_apply]) (T • I)
  rw [h2, h2, h1, h1] at h3
  norm_num [Complex.normSq_apply] at h3

end Published2.SimpleGeodesic.Sanity
