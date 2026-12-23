/-
Tests for the horocycles of vectors of the plane.
-/
import Canon.Lemmas.Links2.Penner.PlaneVectors
import Canon.Published2.Penner.Horocycle
import Canon.Skein.Teichmuller.Penner
import Canon.Teichmuller.Decorated
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tests for the horocycles of vectors of the plane

* The pairing is the form of the hyperboloid model (`conePairing_eq_mostlyMinusPairing`), so that
  the horocycle of a vector is the horocycle of its square there, and it is invariant under
  isometries (`conePairing_smul`).
* Horocycles correspond to the nonzero vectors up to sign (`horocycle_eq_horocycle_iff`), and the
  lifts of the horocycles of decorated Teichmüller space are horocycles
  (`liftedHorocycle_eq_horocycle`).
* Penner's formula: the horocycles of `v` and `w` are at the distance `2 log |det (v, w)|`
  (`log_det_sq_le_dist`, `exists_dist_eq`).
* Horoballs: a half-plane or a disc that touches the real line (`mem_horoball_zero_iff`,
  `mem_horoball_iff_dist_lt`); isometries carry horoballs to horoballs (`image_horoball`).
* Centres: the centre is the point of the projective line given by the vector
  (`horocycleCentre_eq`), and the horocycle accumulates there (`exists_mem_horocycle_dist_lt`).
* Example: the horocycles of `(1, 0)`, `(0, 1)` and `(1, 1)` touch each other
  (`mem_horocycle_touching`).
-/

namespace Published2.Penner.HorocycleSanity

open UpperHalfPlane Matrix
open scoped OnePoint MatrixGroups

/-! ### The pairing -/

/-- The pairing in real coordinates. -/
theorem conePairing_eq (v : Fin 2 → ℝ) (z : ℍ) :
    conePairing v z = ((v 0 - v 1 * z.re) ^ 2 + (v 1 * z.im) ^ 2) / z.im := by
  unfold conePairing
  congr 1
  rw [Complex.normSq_apply]
  simp
  ring

/-- Link with the hyperboloid: the point `z` of the upper half-plane is a point of the hyperboloid
and the vector `v` gives a vector of the light cone, such that the pairing is the value of the form
of signature `(1, 2)`; the horocycle of `v` is the horocycle of this light-like vector. -/
theorem conePairing_eq_mostlyMinusPairing (v : Fin 2 → ℝ) (z : ℍ) :
    let ξ : Fin 3 → ℝ := ![(Complex.normSq z + 1) / (2 * z.im), (Complex.normSq z - 1) / (2 * z.im),
      z.re / z.im]
    let x : Fin 3 → ℝ := ![v 0 ^ 2 + v 1 ^ 2, v 0 ^ 2 - v 1 ^ 2, 2 * (v 0 * v 1)]
    conePairing v z = Hyperboloid.mostlyMinusPairing ξ x ∧ (v ≠ 0 → x ∈ Hyperboloid.futureNullCone) ∧
      (z ∈ horocycle v ↔ ξ ∈ Hyperboloid.horocycle x) := by
  have hz := z.im_pos
  intro ξ x
  have h1 : conePairing v z = Hyperboloid.mostlyMinusPairing ξ x := by
    rw [conePairing_eq, Hyperboloid.mostlyMinusPairing_apply]
    simp only [ξ, x, Complex.normSq_apply, coe_re, coe_im, cons_val_zero, cons_val_one, cons_val]
    field_simp
    ring
  have h2 : ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2 := by
    refine ⟨?_, fun _ => ?_⟩
    · simp only [ξ, Fin.sum_univ_two, Complex.normSq_apply, coe_re, coe_im]
      simp
      field_simp
      ring
    · have h3 : 0 ≤ Complex.normSq z := Complex.normSq_nonneg _
      change 0 < (Complex.normSq z + 1) / (2 * z.im)
      positivity
  refine ⟨h1, fun hv => ⟨?_, ?_⟩, ?_⟩
  · rw [Hyperboloid.mostlyMinusPairing_apply]
    simp only [x, cons_val_zero, cons_val_one, cons_val]
    ring
  · change 0 < v 0 ^ 2 + v 1 ^ 2
    by_contra h
    have h3 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h4 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv (funext fun i => by fin_cases i <;> assumption)
  · change conePairing v z = 1 ↔ ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2 ∧ _ = 1
    rw [h1]
    exact ⟨fun h => ⟨h2, h⟩, fun h => h.2⟩

/-- The pairing is invariant under the isometries `z ↦ (p z + q) / (r z + s)` of the upper
half-plane. -/
theorem conePairing_smul (g : SL(2, ℝ)) (v : Fin 2 → ℝ) (z : ℍ) :
    conePairing ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) (g • z) = conePairing v z := by
  have h0 : (g 1 0 : ℂ) * z + g 1 1 ≠ 0 := denom_ne_zero (g : GL (Fin 2) ℝ) z
  have h1 : ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) :=
    coe_specialLinearGroup_apply g z
  have h2 : (g • z).im = z.im / Complex.normSq ((g 1 0 : ℂ) * z + g 1 1) := by
    have h := UpperHalfPlane.im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) z
    rw [SpecialLinearGroup.coeToGL_det, Units.val_one, abs_one, one_mul] at h
    exact h
  have hdet : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rw [det_fin_two] at h
    exact_mod_cast h
  have h3 : (((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 0 : ℂ) -
      ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1 * ((g • z : ℍ) : ℂ) =
      (v 0 - v 1 * z) / ((g 1 0 : ℂ) * z + g 1 1) := by
    rw [h1, mulVec_fin_two, eq_div_iff h0, sub_mul, mul_assoc, div_mul_cancel₀ _ h0]
    push_cast [cons_val_zero, cons_val_one]
    linear_combination (v 0 - v 1 * z : ℂ) * hdet
  have h4 : Complex.normSq ((g 1 0 : ℂ) * z + g 1 1) ≠ 0 := Complex.normSq_eq_zero.not.2 h0
  unfold conePairing
  rw [h3, h2, map_div₀, div_div_div_cancel_right₀ h4]

/-! ### Horocycles -/

/-- An isometry carries the horocycle of `v` to the horocycle of the image of `v`. -/
theorem image_horocycle (g : SL(2, ℝ)) (v : Fin 2 → ℝ) :
    (fun z : ℍ => g • z) '' horocycle v = horocycle ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (conePairing_smul g v w).trans hw
  · intro hz
    refine ⟨g⁻¹ • z, ?_, smul_inv_smul g z⟩
    have h := conePairing_smul g v (g⁻¹ • z)
    rw [smul_inv_smul] at h
    exact h.symm.trans hz

/-- The horocycles correspond to the nonzero vectors up to sign. -/
theorem horocycle_eq_horocycle_iff {v w : Fin 2 → ℝ} (hv : v ≠ 0) :
    horocycle w = horocycle v ↔ w = v ∨ w = -v := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_mulVec_one_zero_eq hv
    obtain ⟨u, rfl⟩ := exists_mulVec_eq g w
    have h2 : ∀ t : ℝ, (u 0 - u 1 * t) ^ 2 + u 1 ^ 2 = 1 := by
      intro t
      have h3 : (⟨⟨t, 1⟩, one_pos⟩ : ℍ) ∈ horocycle ![1, 0] := by
        change conePairing _ _ = 1
        rw [conePairing_eq]
        simp [UpperHalfPlane.im]
      have h4 := Set.mem_image_of_mem (fun z : ℍ => g • z) h3
      rw [image_horocycle, hg, ← h] at h4
      have h5 := (conePairing_smul g u _).symm.trans h4
      rw [conePairing_eq] at h5
      simpa [UpperHalfPlane.im, UpperHalfPlane.re] using h5
    have h3 := h2 0
    have h4 := h2 1
    have h5 := h2 (-1)
    have h6 : u 1 = 0 := by nlinarith
    have h7 : u 0 = 1 ∨ u 0 = -1 := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg]
      rw [h6] at h3
      linarith
    have h8 : u = ![u 0, 0] := funext fun i => by fin_cases i <;> simp [h6]
    rcases h7 with h7 | h7
    · left
      rw [h8, h7, hg]
    · right
      rw [h8, h7, ← hg, ← mulVec_neg]
      simp
  · rintro (rfl | rfl)
    · rfl
    · ext z
      change _ = _ ↔ _ = _
      rw [conePairing_eq, conePairing_eq]
      simp only [Pi.neg_apply]
      ring_nf


/-- Link with decorated Teichmüller space: the lift of a horocycle of length `h` under a coordinate
in which the cusp is `z ↦ z + 1` is the horocycle of the image of `(h ^ (-1/2), 0)`. -/
theorem liftedHorocycle_eq_horocycle (g : SL(2, ℝ)) {h : ℝ} (hh : 0 < h) :
    Teichmuller.liftedHorocycle g h =
      horocycle ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1 / √h, 0]) := by
  rw [← image_horocycle]
  refine congrArg (Set.image fun z : ℍ => g • z) (Set.ext fun z => ?_)
  have hz := z.im_pos
  change z.im = 1 / h ↔ conePairing _ _ = 1
  rw [conePairing_eq]
  simp only [cons_val_zero, cons_val_one, zero_mul, sub_zero, div_pow, one_pow, Real.sq_sqrt hh.le]
  rw [div_eq_one_iff_eq hz.ne']
  constructor <;> intro h1 <;> linarith

/-! ### Distances -/

/-- The determinant with the image of `(1, 0)`. -/
private theorem det_mulVec_one_zero (g : SL(2, ℝ)) (u : Fin 2 → ℝ) :
    det (of ![(g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0], (g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u]) =
      u 1 := by
  rw [det_mulVec_mulVec, det_fin_two]
  simp

/-- Penner's formula, first half: two points of the horocycles of `v` and `w` are at least at the
distance `2 log |det (v, w)|`. -/
theorem log_det_sq_le_dist {v w : Fin 2 → ℝ} {z z' : ℍ} (hz : z ∈ horocycle v)
    (hz' : z' ∈ horocycle w) : Real.log (det (of ![v, w]) ^ 2) ≤ dist z z' := by
  have hv : v ≠ 0 := by
    rintro rfl
    have h := hz.symm.trans (conePairing_eq 0 z)
    simp at h
  obtain ⟨g, rfl⟩ := exists_mulVec_one_zero_eq hv
  obtain ⟨u, rfl⟩ := exists_mulVec_eq g w
  rw [← image_horocycle] at hz hz'
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨y, hy, rfl⟩ := hz'
  have hx0 := x.im_pos
  have hy0 := y.im_pos
  replace hx := (conePairing_eq _ x).symm.trans hx
  replace hy := (conePairing_eq _ y).symm.trans hy
  rw [div_eq_one_iff_eq hx0.ne'] at hx
  rw [div_eq_one_iff_eq hy0.ne'] at hy
  have hx1 : x.im = 1 := by simpa using hx.symm
  rw [det_mulVec_one_zero, dist_smul]
  refine le_trans ?_ (dist_log_im_le x y)
  rw [hx1, Real.log_one, dist_comm, Real.dist_eq, sub_zero]
  by_cases hu : u 1 = 0
  · simp [hu]
  · refine le_trans ?_ (neg_le_abs _)
    rw [← Real.log_inv]
    refine Real.log_le_log (by positivity) ?_
    rw [le_inv_comm₀ (by positivity) hy0, ← one_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (u 0 - u 1 * y.re)]

/-- Penner's formula, second half: the distance is attained, by the points where the geodesic
between the centres meets the horocycles. -/
theorem exists_dist_eq {v w : Fin 2 → ℝ} (h : det (of ![v, w]) ≠ 0) :
    ∃ z ∈ horocycle v, ∃ z' ∈ horocycle w, dist z z' = |Real.log (det (of ![v, w]) ^ 2)| := by
  have hv : v ≠ 0 := by
    rintro rfl
    simp [det_fin_two] at h
  obtain ⟨g, rfl⟩ := exists_mulVec_one_zero_eq hv
  obtain ⟨u, rfl⟩ := exists_mulVec_eq g w
  rw [det_mulVec_one_zero] at h ⊢
  have h2 : 0 < (u 1 ^ 2)⁻¹ := by positivity
  refine ⟨g • ⟨⟨u 0 / u 1, 1⟩, one_pos⟩, ?_, g • ⟨⟨u 0 / u 1, (u 1 ^ 2)⁻¹⟩, h2⟩, ?_, ?_⟩
  · refine (conePairing_smul g _ _).trans ?_
    rw [conePairing_eq]
    simp [UpperHalfPlane.im]
  · refine (conePairing_smul g _ _).trans ?_
    rw [conePairing_eq]
    simp only [UpperHalfPlane.im, UpperHalfPlane.re]
    field_simp
    ring
  · rw [dist_smul, dist_of_re_eq (by rfl)]
    simp only [UpperHalfPlane.im]
    rw [Real.log_one, Real.log_inv, Real.dist_eq, zero_sub, neg_neg]

/-! ### Horoballs -/

/-- The horoball of `(a, 0)` is the half-plane above the height `a²`. -/
theorem mem_horoball_zero_iff (a : ℝ) (z : ℍ) : z ∈ horoball ![a, 0] ↔ a ^ 2 < z.im := by
  change conePairing _ _ < 1 ↔ _
  rw [conePairing_eq, div_lt_one z.im_pos]
  simp

/-- The horoball of `(a, b)` is the disc of diameter `b⁻²` that touches the real line at `a / b`. -/
theorem mem_horoball_iff_dist_lt {v : Fin 2 → ℝ} (hv : v 1 ≠ 0) (z : ℍ) :
    z ∈ horoball v ↔
      dist (z : ℂ) (⟨v 0 / v 1, 1 / (2 * v 1 ^ 2)⟩ : ℂ) < 1 / (2 * v 1 ^ 2) := by
  have h0 : 0 < v 1 ^ 2 := by positivity
  change conePairing _ _ < 1 ↔ _
  rw [conePairing_eq, div_lt_one z.im_pos, Complex.dist_eq_re_im, Real.sqrt_lt' (by positivity)]
  simp only [coe_re, coe_im]
  have h1 : (z.re - v 0 / v 1) ^ 2 + (z.im - 1 / (2 * v 1 ^ 2)) ^ 2 - (1 / (2 * v 1 ^ 2)) ^ 2 =
      ((v 0 - v 1 * z.re) ^ 2 + (v 1 * z.im) ^ 2 - z.im) / v 1 ^ 2 := by
    field_simp
    ring
  rw [← sub_neg, ← sub_neg (b := (1 / (2 * v 1 ^ 2)) ^ 2), h1, div_neg_iff]
  constructor
  · exact fun h => Or.inr ⟨h, h0⟩
  · rintro (h | h)
    · exact absurd h.2 h0.not_gt
    · exact h.1

/-- An isometry carries horoballs to horoballs: every horoball is the image of a half-plane. -/
theorem image_horoball (g : SL(2, ℝ)) (v : Fin 2 → ℝ) :
    (fun z : ℍ => g • z) '' horoball v = horoball ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (conePairing_smul g v w).trans_lt hw
  · intro hz
    refine ⟨g⁻¹ • z, ?_, smul_inv_smul g z⟩
    have h := conePairing_smul g v (g⁻¹ • z)
    rw [smul_inv_smul] at h
    exact h.symm.trans_lt hz

/-! ### Centres -/

/-- Link with the projective line: the centre is the point of the projective line given by the
vector. -/
theorem horocycleCentre_eq {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    horocycleCentre v = (OnePoint.equivProjectivization ℝ).symm (Projectivization.mk ℝ v hv) := by
  rw [OnePoint.equivProjectivization_symm_apply_mk, horocycleCentre, div_eq_inv_mul]

/-- The horocycle comes arbitrarily close to its centre. -/
theorem exists_mem_horocycle_dist_lt {v : Fin 2 → ℝ} (hv : v 1 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, horocycleCentre v = x ∧ ∃ z ∈ horocycle v, dist (z : ℂ) x < ε := by
  have h0 : 0 < v 1 ^ 2 := by positivity
  refine ⟨v 0 / v 1, if_neg hv, ?_⟩
  set s := 1 / (v 1 ^ 2 * ε) with hs
  have h1 : 0 < 1 / (v 1 ^ 2 * (1 + s ^ 2)) := by positivity
  refine ⟨⟨⟨v 0 / v 1 + s / (v 1 ^ 2 * (1 + s ^ 2)), 1 / (v 1 ^ 2 * (1 + s ^ 2))⟩, h1⟩, ?_, ?_⟩
  · change conePairing _ _ = 1
    rw [conePairing_eq]
    simp only [UpperHalfPlane.im, UpperHalfPlane.re]
    field_simp
    ring
  · rw [Complex.dist_eq_re_im, Real.sqrt_lt' hε]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    have h2 : (v 0 / v 1 + s / (v 1 ^ 2 * (1 + s ^ 2)) - v 0 / v 1) ^ 2 +
        (1 / (v 1 ^ 2 * (1 + s ^ 2)) - 0) ^ 2 = 1 / ((v 1 ^ 2) ^ 2 * (1 + s ^ 2)) := by
      field_simp
      ring
    rw [h2, div_lt_iff₀ (by positivity), hs]
    have h3 : ε ^ 2 * ((v 1 ^ 2) ^ 2 * (1 + (1 / (v 1 ^ 2 * ε)) ^ 2)) = 1 + (ε * v 1 ^ 2) ^ 2 := by
      field_simp
      ring
    rw [h3]
    have h4 : 0 < (ε * v 1 ^ 2) ^ 2 := by positivity
    linarith

/-! ### An example -/

/-- The horocycles of `(1, 0)`, `(0, 1)` and `(1, 1)` touch each other, at `i`, `1 + i` and
`(1 + i) / 2`. -/
theorem mem_horocycle_touching (z : ℍ) :
    (z ∈ horocycle ![1, 0] ∩ horocycle ![0, 1] ↔ (z : ℂ) = Complex.I) ∧
      (z ∈ horocycle ![1, 0] ∩ horocycle ![1, 1] ↔ (z : ℂ) = 1 + Complex.I) ∧
      (z ∈ horocycle ![0, 1] ∩ horocycle ![1, 1] ↔ (z : ℂ) = (1 + Complex.I) / 2) := by
  have hz := z.im_pos
  have h (v : Fin 2 → ℝ) : z ∈ horocycle v ↔ (v 0 - v 1 * z.re) ^ 2 + (v 1 * z.im) ^ 2 = z.im := by
    change conePairing _ _ = 1 ↔ _
    rw [conePairing_eq, div_eq_one_iff_eq hz.ne']
  simp only [Set.mem_inter_iff, h, Complex.ext_iff, coe_re, coe_im, cons_val_zero, cons_val_one]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩
    have h3 : z.im = 1 := by linarith
    have h4 : z.re = 0 := by nlinarith
    simp [h3, h4]
  · rintro ⟨h1, h2⟩
    simp_all
  · rintro ⟨h1, h2⟩
    have h3 : z.im = 1 := by linarith
    have h4 : 1 - z.re = 0 := by nlinarith
    constructor
    · simp; linarith
    · simp [h3]
  · rintro ⟨h1, h2⟩
    simp_all
  · rintro ⟨h1, h2⟩
    have h3 : z.re = 1 / 2 := by linarith
    have h4 : z.im - 1 / 2 = 0 := by nlinarith [sq_nonneg (z.im - 1 / 2)]
    constructor
    · simp [h3]
    · simp; linarith
  · rintro ⟨h1, h2⟩
    have h3 : z.re = 1 / 2 := by simpa using h1
    have h4 : z.im = 1 / 2 := by simpa using h2
    rw [h3, h4]
    norm_num

end Published2.Penner.HorocycleSanity
