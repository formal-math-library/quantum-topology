/-
Tests for complex lengths along an oriented geodesic.
-/
import Canon.Hyperbolic.GeneralizedDehnSurgery
import Canon.Lemmas.Hyperbolic.ConjugacyTrace
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Published2.ComplexLength

/-!
# Tests for complex lengths along an oriented geodesic

* `IsComplexLength`: the isometries with a complex length along the vertical geodesic; the choice of
  the coordinate does not matter; conjugation, reversal of the direction and products; the number is
  determined up to multiples of `2 π i`; its real part is the translation distance, and its
  hyperbolic cosine is given by the trace of the matrix; a parabolic translation has none; the
  complex length of an end of a hyperbolic structure is that of the holonomies along its axis.
* `AreComplexLengths`: the same in one coordinate; both signs for the two directions; isometries
  with complex lengths commute; two commuting matrices of determinant one, the first not `1` or
  `-1`, have complex lengths exactly when the first is not parabolic; two translations have none.
-/

namespace Published2.ComplexLengthSanity

open Hyperbolic Matrix Published2.ComplexLength UpperHalfSpace
open scoped MatrixGroups OnePoint

/-- The isometry `axial u` is that of the matrix `affineMatrix u 0`. -/
private theorem axial_eq_smul (u : ℂ) (p : UpperHalfSpace) :
    axial u p = affineMatrix u 0 • p :=
  UpperHalfSpace.ext (by rw [affineMatrix_smul_z, add_zero]; rfl) (by rw [affineMatrix_smul_t]; rfl)

/-- The shift by `c` is the isometry of the matrix `affineMatrix 0 c`. -/
private theorem shift_eq_smul (c : ℂ) (p : UpperHalfSpace) : shift c p = affineMatrix 0 c • p :=
  UpperHalfSpace.ext (by rw [affineMatrix_smul_z, Complex.exp_zero, one_mul]; rfl)
    (by rw [affineMatrix_smul_t, Complex.zero_re, Real.exp_zero, one_mul]; rfl)

/-- A matrix that fixes the points `0` and `∞` at infinity is diagonal, and commutes with the
translations along the vertical geodesic and the rotations about it. -/
private theorem commute_of_fixed {g : SL(2, ℂ)} (h0 : moebiusAtInfinity g (0 : ℂ) = (0 : ℂ))
    (h1 : moebiusAtInfinity g ∞ = ∞) (u : ℂ) : g * affineMatrix u 0 = affineMatrix u 0 * g := by
  have h10 : g 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.1 h1
  have hd : g 0 0 * g 1 1 = 1 := by
    have := g.det_coe
    rwa [det_fin_two, h10, mul_zero, sub_zero] at this
  have h11 : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hd
  have h01 : g 0 1 = 0 := by
    have h2 := h0
    rw [moebiusAtInfinity, OnePoint.smul_some_eq_ite] at h2
    simpa [SpecialLinearGroup.toGL, h10, h11] using h2
  refine Subtype.ext ?_
  rw [affineMatrix_mul_coe, mul_affineMatrix_coe, h01, h10]
  simp [mul_comm]

/-! ### One isometry -/

/-- **Along the vertical geodesic from `0` to `∞` the isometry of complex length `u` is
`(z, t) ↦ (exp u * z, exp (re u) * t)`.** -/
theorem isComplexLength_zero_infty_iff (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u : ℂ) :
    IsComplexLength h (0 : ℂ) ∞ u ↔
      ∀ p, (h p).z = Complex.exp u * p.z ∧ (h p).t = Real.exp u.re * p.t := by
  have key : (∀ p, (h p).z = Complex.exp u * p.z ∧ (h p).t = Real.exp u.re * p.t) ↔
      ∀ p, h p = axial u p :=
    forall_congr' fun p =>
      ⟨fun e => UpperHalfSpace.ext e.1 e.2, fun e => by rw [e]; exact ⟨rfl, rfl⟩⟩
  rw [key]
  constructor
  · rintro ⟨g, h0, h1, hg⟩ p
    have hp : p = g • g⁻¹ • p := by rw [← mul_smul, mul_inv_cancel, one_smul]
    rw [hp, hg, axial_eq_smul, axial_eq_smul, ← mul_smul, commute_of_fixed h0 h1, mul_smul]
  · intro hp
    exact ⟨1, moebiusAtInfinity_one _, moebiusAtInfinity_one _, fun p => by
      rw [one_smul, one_smul, hp]⟩

/-- A Möbius transformation carries the complex length of an isometry along a geodesic to that of
the conjugate isometry along the image of the geodesic. -/
theorem isComplexLength_conj_iff (k : SL(2, ℂ)) (h : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (a b : OnePoint ℂ) (u : ℂ) :
    IsComplexLength (moebius k * h * (moebius k)⁻¹) (moebiusAtInfinity k a)
      (moebiusAtInfinity k b) u ↔ IsComplexLength h a b u := by
  have key : ∀ (k : SL(2, ℂ)) (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (a b : OnePoint ℂ),
      IsComplexLength h a b u →
        IsComplexLength (moebius k * h * (moebius k)⁻¹) (moebiusAtInfinity k a)
          (moebiusAtInfinity k b) u := by
    rintro k h _ _ ⟨g, rfl, rfl, hg⟩
    refine ⟨k * g, moebiusAtInfinity_mul _ _ _, moebiusAtInfinity_mul _ _ _, fun p => ?_⟩
    have e : (moebius k)⁻¹ ((k * g) • p) = g • p := by
      rw [mul_smul]
      exact IsometryEquiv.inv_apply_self (moebius k) (g • p)
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, e, hg, mul_smul]
    rfl
  refine ⟨fun hh => ?_, key k h a b⟩
  have h2 := key k⁻¹ _ _ _ hh
  rw [moebiusAtInfinity_inv_apply, moebiusAtInfinity_inv_apply, map_inv, inv_inv] at h2
  rwa [show (moebius k)⁻¹ * (moebius k * h * (moebius k)⁻¹) * moebius k = h by group] at h2

/-- **The coordinate does not matter**: every coordinate that moves the geodesic to the vertical one
gives the same complex lengths. -/
theorem isComplexLength_iff_of_coordinate (g : SL(2, ℂ)) (h : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (u : ℂ) :
    IsComplexLength h (moebiusAtInfinity g (0 : ℂ)) (moebiusAtInfinity g ∞) u ↔
      ∀ p, h (g • p) = g • axial u p := by
  refine ⟨fun hh p => ?_, fun hg => ⟨g, rfl, rfl, hg⟩⟩
  have e : h = moebius g * ((moebius g)⁻¹ * h * moebius g) * (moebius g)⁻¹ := by group
  rw [e, isComplexLength_conj_iff, isComplexLength_zero_infty_iff] at hh
  have h1 : ((moebius g)⁻¹ * h * moebius g) p = axial u p :=
    UpperHalfSpace.ext (hh p).1 (hh p).2
  rw [← h1]
  exact (IsometryEquiv.apply_inv_self (moebius g) (h (g • p))).symm

/-- The end points of an axis are different. -/
theorem ne_of_isComplexLength {h : UpperHalfSpace ≃ᵢ UpperHalfSpace} {a b : OnePoint ℂ} {u : ℂ}
    (hu : IsComplexLength h a b u) : a ≠ b := by
  obtain ⟨g, rfl, rfl, -⟩ := hu
  intro e
  have h1 := congrArg (moebiusAtInfinity g⁻¹) e
  rw [moebiusAtInfinity_inv_apply, moebiusAtInfinity_inv_apply] at h1
  exact OnePoint.coe_ne_infty _ h1

/-- **Reversing the direction of the geodesic changes the sign.** -/
theorem isComplexLength_swap_iff (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (a b : OnePoint ℂ) (u : ℂ) :
    IsComplexLength h b a (-u) ↔ IsComplexLength h a b u := by
  have key : ∀ (a b : OnePoint ℂ) (u : ℂ),
      IsComplexLength h a b u → IsComplexLength h b a (-u) := by
    rintro _ _ u ⟨g, rfl, rfl, hg⟩
    have e0 : moebiusAtInfinity inversionMatrix (0 : ℂ) = ∞ := by
      rw [moebiusAtInfinity, OnePoint.smul_some_eq_ite]
      simp [SpecialLinearGroup.toGL, inversionMatrix]
    have e1 : moebiusAtInfinity inversionMatrix ∞ = (0 : ℂ) := by
      rw [moebiusAtInfinity, OnePoint.smul_infty_eq_ite]
      simp [SpecialLinearGroup.toGL, inversionMatrix]
    refine ⟨g * inversionMatrix, by rw [moebiusAtInfinity_mul, e0],
      by rw [moebiusAtInfinity_mul, e1], fun p => ?_⟩
    rw [mul_smul, hg, axial_eq_smul, axial_eq_smul, ← mul_smul (affineMatrix u 0),
      ← neg_neg u, ← inversionMatrix_mul_affineMatrix, mul_smul, mul_smul, neg_neg]
  refine ⟨fun hh => ?_, key a b u⟩
  have h2 := key _ _ _ hh
  rwa [neg_neg] at h2

/-- Complex lengths along the same oriented geodesic add under composition. -/
theorem isComplexLength_mul {h k : UpperHalfSpace ≃ᵢ UpperHalfSpace} {a b : OnePoint ℂ} {u v : ℂ}
    (hu : IsComplexLength h a b u) (hv : IsComplexLength k a b v) :
    IsComplexLength (h * k) a b (u + v) := by
  obtain ⟨g, rfl, rfl, hg⟩ := hu
  rw [isComplexLength_iff_of_coordinate] at hv ⊢
  intro p
  rw [IsometryEquiv.mul_apply, hv, hg, axial_eq_smul, axial_eq_smul, axial_eq_smul,
    ← mul_smul (affineMatrix u 0), affineMatrix_mul]
  simp

/-- **The isometry and the oriented geodesic determine the complex length up to multiples of
`2 π i`.** -/
theorem isComplexLength_iff_exp_eq {h : UpperHalfSpace ≃ᵢ UpperHalfSpace} {a b : OnePoint ℂ} {u : ℂ}
    (hu : IsComplexLength h a b u) (v : ℂ) :
    IsComplexLength h a b v ↔ Complex.exp v = Complex.exp u := by
  obtain ⟨g, rfl, rfl, hg⟩ := hu
  rw [isComplexLength_iff_of_coordinate]
  constructor
  · intro hv
    have h1 := MulAction.injective g ((hv (UpperHalfSpace.mk 1 1 one_pos)).symm.trans (hg _))
    have h2 : Complex.exp v * 1 = Complex.exp u * 1 := congrArg UpperHalfSpace.z h1
    rwa [mul_one, mul_one] at h2
  · intro e p
    have e' : Real.exp v.re = Real.exp u.re := by
      rw [← Complex.norm_exp, ← Complex.norm_exp, e]
    rw [hg]
    exact congrArg (g • ·) (UpperHalfSpace.ext
      (show Complex.exp u * p.z = Complex.exp v * p.z by rw [e])
      (show Real.exp u.re * p.t = Real.exp v.re * p.t by rw [e']))

/-- **The real part is the translation distance**: an isometry of complex length `u` moves every
point by at least `|re u|`, and some point by exactly this distance. -/
theorem isLeast_dist {h : UpperHalfSpace ≃ᵢ UpperHalfSpace} {a b : OnePoint ℂ} {u : ℂ}
    (hu : IsComplexLength h a b u) : IsLeast (Set.range fun p => dist p (h p)) |u.re| := by
  obtain ⟨g, -, -, hg⟩ := hu
  constructor
  · refine ⟨g • UpperHalfSpace.mk 0 1 one_pos, ?_⟩
    have h1 : axial u (UpperHalfSpace.mk 0 1 one_pos) =
        UpperHalfSpace.mk 0 (Real.exp u.re) (Real.exp_pos _) :=
      UpperHalfSpace.ext (mul_zero _) (mul_one _)
    show dist _ _ = _
    rw [hg, dist_smul, h1, dist_mk_mk_of_z_eq 0 one_pos, div_one, Real.log_exp]
  · rintro _ ⟨q, rfl⟩
    have hq : q = g • g⁻¹ • q := by rw [← mul_smul, mul_inv_cancel, one_smul]
    set p := g⁻¹ • q
    show _ ≤ dist q (h q)
    rw [hq, hg, dist_smul, ← abs_of_nonneg (dist_nonneg (x := p) (y := axial u p)),
      ← Real.cosh_le_cosh, cosh_dist]
    have ht := p.t_pos
    have he := Real.exp_pos u.re
    have h1 : (axial u p).t = Real.exp u.re * p.t := rfl
    have h2 := Complex.normSq_nonneg (p.z - (axial u p).z)
    have h3 : Real.cosh u.re = 1 + (p.t - Real.exp u.re * p.t) ^ 2 /
        (2 * p.t * (Real.exp u.re * p.t)) := by
      rw [Real.cosh_eq, Real.exp_neg]
      field_simp
      ring
    rw [h1, h3]
    gcongr
    linarith

/-- An isometry of complex length `u` is conjugate to the isometry of length `u` along the vertical
geodesic. -/
private theorem eq_conj_of_forall {h : UpperHalfSpace ≃ᵢ UpperHalfSpace} {g : SL(2, ℂ)} {u : ℂ}
    (hg : ∀ p, h (g • p) = g • axial u p) :
    h = moebius g * moebius (affineMatrix u 0) * (moebius g)⁻¹ := by
  have e : h * moebius g = moebius g * moebius (affineMatrix u 0) := IsometryEquiv.ext fun p => by
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, moebius_apply, moebius_apply,
      moebius_apply, hg, axial_eq_smul]
  rw [← e, mul_inv_cancel_right]

/-- An isometry with a complex length preserves orientation. -/
theorem mem_orientationPreserving_of_isComplexLength {h : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {a b : OnePoint ℂ} {u : ℂ} (hu : IsComplexLength h a b u) : h ∈ orientationPreserving := by
  obtain ⟨g, -, -, hg⟩ := hu
  exact ⟨g * affineMatrix u 0 * g⁻¹, by
    rw [map_mul, map_mul, map_inv, ← eq_conj_of_forall hg]⟩

/-- **The complex length is given by the trace**: for a matrix of determinant one whose isometry has
complex length `u`, the square of the trace is `2 + 2 cosh u`. -/
theorem trace_sq_of_isComplexLength {A : SL(2, ℂ)} {a b : OnePoint ℂ} {u : ℂ}
    (hu : IsComplexLength (moebius A) a b u) :
    (A : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 = 2 + 2 * Complex.cosh u := by
  obtain ⟨g, -, -, hg⟩ := hu
  have h1 : Complex.exp (u / 2) * Complex.exp (u / 2) = Complex.exp u := by
    rw [← Complex.exp_add, add_halves]
  have h2 : Complex.exp (-(u / 2)) * Complex.exp (-(u / 2)) = Complex.exp (-u) := by
    rw [← Complex.exp_add, ← neg_add, add_halves]
  have h3 : Complex.exp (u / 2) * Complex.exp (-(u / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h4 : (Complex.exp (u / 2) + Complex.exp (-(u / 2))) ^ 2 = 2 + 2 * Complex.cosh u := by
    rw [Complex.cosh]
    linear_combination h1 + h2 + 2 * h3
  rcases trace_eq_or_of_moebius_eq_conj (eq_conj_of_forall hg) with e | e
  · rw [e, trace_affineMatrix, h4]
  · rw [e, trace_affineMatrix, neg_sq, h4]

/-- **The isometry of a matrix has a complex length along some geodesic exactly when the matrix is
not parabolic.** -/
theorem exists_isComplexLength_iff (A : SL(2, ℂ)) :
    (∃ a b u, IsComplexLength (moebius A) a b u) ↔
      ¬ (A : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
  have hdiscr : (A : Matrix (Fin 2) (Fin 2) ℂ).discr =
      (A : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 - 4 := by
    rw [discr_fin_two, A.det_coe, mul_one]
  constructor
  · rintro ⟨a, b, u, hu⟩ ⟨h1, h2⟩
    have h3 := trace_sq_of_isComplexLength hu
    rw [hdiscr, h3, Complex.cosh, Complex.exp_neg] at h2
    have h4 := Complex.exp_ne_zero u
    have h5 : Complex.exp u = Complex.exp 0 := by
      have h6 : (Complex.exp u - 1) ^ 2 = 0 := by
        field_simp at h2
        linear_combination h2
      rw [Complex.exp_zero]
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)
    obtain ⟨g, -, -, hg⟩ := (isComplexLength_iff_exp_eq hu 0).2 h5.symm
    have h7 := eq_conj_of_forall hg
    rw [affineMatrix_zero_zero, map_one, mul_one, mul_inv_cancel, moebius_eq_one_iff] at h7
    rcases h7 with rfl | rfl
    · exact h1 ⟨1, map_one _⟩
    · exact h1 ⟨-1, by rw [map_neg, map_one]; rfl⟩
  · intro hA
    by_cases h1 : moebius A = 1
    · exact ⟨_, _, 0, (isComplexLength_zero_infty_iff _ 0).2 fun p => by simp [h1]⟩
    have h2 : (A : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 ≠ 4 := fun h => by
      refine hA ⟨?_, by rw [hdiscr, h, sub_self]⟩
      rintro ⟨c, hc⟩
      have hc' : c = 1 ∨ c = -1 := by
        have := A.det_coe
        rw [← hc] at this
        exact mul_self_eq_one_iff.1 (by simpa [sq] using this)
      refine h1 ((moebius_eq_one_iff A).2 (hc'.imp ?_ ?_))
      · rintro rfl
        exact Subtype.ext (hc.symm.trans (map_one _))
      · rintro rfl
        exact Subtype.ext (hc.symm.trans (by rw [map_neg, map_one]; rfl))
    obtain ⟨w, hw⟩ := Complex.cos_surjective ((A : Matrix (Fin 2) (Fin 2) ℂ).trace / 2)
    have htr : (affineMatrix (2 * (w * Complex.I)) 0 : Matrix (Fin 2) (Fin 2) ℂ).trace =
        (A : Matrix (Fin 2) (Fin 2) ℂ).trace := by
      rw [trace_affineMatrix, mul_div_cancel_left₀ _ two_ne_zero, ← neg_mul, ← Complex.two_cos, hw]
      ring
    have h3 : moebius (affineMatrix (2 * (w * Complex.I)) 0) ≠ 1 :=
      moebius_ne_one_of_trace_ne (fun e => h2 (by rw [← htr, e]; norm_num))
        fun e => h2 (by rw [← htr, e]; norm_num)
    obtain ⟨P, hP⟩ := exists_moebius_eq_conj_of_trace_eq h3 h1 (Or.inl htr.symm)
    exact ⟨_, _, _, P, rfl, rfl, fun p => by
      rw [hP, ← moebius_apply P p, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
        IsometryEquiv.inv_apply_self, axial_eq_smul]
      rfl⟩

/-- **The complex length of an end gives those of the holonomies**: if the end of a hyperbolic
structure with group generated by `m` and `l` is no cusp and has the complex length `L` for the
direction of its axis given by `g`, then the holonomy of `m ^ a * l ^ b` has the complex length
`L (a, b)` along this axis. -/
theorem isComplexLength_hol_of_isComplexLength {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} {P : DevelopingPair S.homeomorph} {m l : S.Γ} {g : SL(2, ℂ)}
    {L : ℝ × ℝ →ₗ[ℝ] ℂ} (hL : P.IsComplexLength m l g L) (hc : ¬ P.IsCuspEnd m l) (a b : ℤ) :
    IsComplexLength (P.hol (m ^ a * l ^ b)) (moebiusAtInfinity g (0 : ℂ)) (moebiusAtInfinity g ∞)
      (L (a, b)) := by
  obtain ⟨-, ⟨-, h⟩ | ⟨-, _, _, -, -, -, -, h⟩⟩ := hL
  · exact absurd h hc
  · exact ⟨g, rfl, rfl, (h a b).1⟩

/-! ### Two isometries -/

/-- Two isometries have the complex lengths `u` and `v` exactly when, in one coordinate, they are
the isometries of these lengths along the vertical geodesic. -/
theorem areComplexLengths_iff (h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u v : ℂ) :
    AreComplexLengths h₁ h₂ u v ↔ HasAxisLengths h₁ h₂ u v := by
  constructor
  · rintro ⟨_, _, ⟨g, rfl, rfl, hg⟩, hv⟩
    exact ⟨g, fun p => ⟨hg p, (isComplexLength_iff_of_coordinate g h₂ v).1 hv p⟩⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, _, ⟨g, rfl, rfl, fun p => (hg p).1⟩, g, rfl, rfl, fun p => (hg p).2⟩

/-- The other direction of the geodesic changes both signs. -/
theorem areComplexLengths_neg_iff (h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u v : ℂ) :
    AreComplexLengths h₁ h₂ (-u) (-v) ↔ AreComplexLengths h₁ h₂ u v := by
  have key (a b : OnePoint ℂ) : IsComplexLength h₁ b a (-u) ∧ IsComplexLength h₂ b a (-v) ↔
      IsComplexLength h₁ a b u ∧ IsComplexLength h₂ a b v :=
    and_congr (isComplexLength_swap_iff h₁ a b u) (isComplexLength_swap_iff h₂ a b v)
  exact ⟨fun ⟨a, b, h⟩ => ⟨b, a, (key b a).1 h⟩, fun ⟨a, b, h⟩ => ⟨b, a, (key a b).2 h⟩⟩

/-- Two isometries with complex lengths commute. -/
theorem commute_of_areComplexLengths {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u v : ℂ}
    (h : AreComplexLengths h₁ h₂ u v) : h₁ * h₂ = h₂ * h₁ := by
  obtain ⟨g, hg⟩ := (areComplexLengths_iff h₁ h₂ u v).1 h
  refine IsometryEquiv.ext fun q => ?_
  have hq : q = g • g⁻¹ • q := by rw [← mul_smul, mul_inv_cancel, one_smul]
  rw [hq, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, (hg _).2, (hg _).1, (hg _).1, (hg _).2,
    axial_eq_smul, axial_eq_smul, axial_eq_smul, axial_eq_smul, ← mul_smul (affineMatrix u 0),
    ← mul_smul (affineMatrix v 0), affineMatrix_mul, affineMatrix_mul, add_comm u v, mul_zero,
    mul_zero]

/-- If the matrices `A` and `B` commute and the isometry of `A` is conjugate to that of `D` by `P`,
then `D` commutes with `P⁻¹ B P`. -/
private theorem commute_conj {A B P D : SL(2, ℂ)} (h : A * B = B * A)
    (e : moebius A = moebius P * moebius D * (moebius P)⁻¹) :
    D * (P⁻¹ * B * P) = P⁻¹ * B * P * D := by
  have h1 : A = P * D * P⁻¹ ∨ A = -(P * D * P⁻¹) := by
    have h2 : moebius (A * (P * D * P⁻¹)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_mul, map_mul, map_inv, ← e, mul_inv_cancel]
    refine ((moebius_eq_one_iff _).1 h2).imp mul_inv_eq_one.1 fun h3 => ?_
    rw [mul_inv_eq_iff_eq_mul, neg_one_mul] at h3
    exact h3
  have h4 : P * D * P⁻¹ * B = B * (P * D * P⁻¹) := by
    rcases h1 with rfl | rfl
    · exact h
    · rwa [neg_mul, mul_neg, neg_inj] at h
  calc D * (P⁻¹ * B * P) = P⁻¹ * (P * D * P⁻¹ * B) * P := by group
    _ = P⁻¹ * (B * (P * D * P⁻¹)) * P := by rw [h4]
    _ = P⁻¹ * B * P * D := by group

/-- A matrix that commutes with a translation along the vertical geodesic or a rotation about it,
other than the identity, is another such isometry. -/
private theorem exists_axial_of_commute {K : SL(2, ℂ)} {u : ℂ} (hu : Complex.exp u ≠ 1)
    (h : affineMatrix u 0 * K = K * affineMatrix u 0) :
    ∃ v, ∀ p : UpperHalfSpace, K • p = axial v p := by
  have hK := congrArg (fun M : SL(2, ℂ) => (M : Matrix (Fin 2) (Fin 2) ℂ)) h
  simp only [affineMatrix_mul_coe, mul_affineMatrix_coe] at hK
  have h1 : Complex.exp (u / 2) - Complex.exp (-(u / 2)) ≠ 0 := fun e => hu (by
    rw [← add_halves u, Complex.exp_add]
    nth_rw 1 [sub_eq_zero.1 e]
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero])
  have h01 : K 0 1 = 0 := by
    have : Complex.exp (u / 2) * K 0 1 = K 0 1 * Complex.exp (-(u / 2)) := by
      simpa using congrFun (congrFun hK 0) 1
    exact (mul_eq_zero.1 (by linear_combination this :
      (Complex.exp (u / 2) - Complex.exp (-(u / 2))) * K 0 1 = 0)).resolve_left h1
  have h10 : K 1 0 = 0 := by
    have : Complex.exp (-(u / 2)) * K 1 0 = K 1 0 * Complex.exp (u / 2) := by
      simpa using congrFun (congrFun hK 1) 0
    exact (mul_eq_zero.1 (by linear_combination -this :
      (Complex.exp (u / 2) - Complex.exp (-(u / 2))) * K 1 0 = 0)).resolve_left h1
  have hd : K 0 0 * K 1 1 = 1 := by
    have := K.det_coe
    rwa [det_fin_two, h10, mul_zero, sub_zero] at this
  have h00 : K 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
  refine ⟨2 * Complex.log (K 0 0), fun p => ?_⟩
  rw [axial_eq_smul]
  congr 1
  refine Subtype.ext ?_
  conv_lhs => rw [Matrix.eta_fin_two (K : Matrix (Fin 2) (Fin 2) ℂ)]
  simp only [affineMatrix, mul_div_cancel_left₀ _ (two_ne_zero' ℂ), Complex.exp_neg,
    Complex.exp_log h00, h01, h10, zero_mul, eq_inv_of_mul_eq_one_right hd]

/-- **Two commuting matrices of determinant one, the first of which gives an isometry other than the
identity, have complex lengths exactly when the first one is not parabolic.** -/
theorem exists_areComplexLengths_iff {A B : SL(2, ℂ)} (h : A * B = B * A) (hA : moebius A ≠ 1) :
    (∃ u v, AreComplexLengths (moebius A) (moebius B) u v) ↔
      ¬ (A : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
  refine ⟨fun ⟨u, _, a, b, h, _⟩ => (exists_isComplexLength_iff A).1 ⟨a, b, u, h⟩, fun hp => ?_⟩
  obtain ⟨a, b, u, P, -, -, hg⟩ := (exists_isComplexLength_iff A).2 hp
  have hu : Complex.exp u ≠ 1 := fun hu => by
    have h1 := (isComplexLength_iff_exp_eq ⟨P, rfl, rfl, hg⟩ 0).2 (by rw [hu, Complex.exp_zero])
    rw [isComplexLength_iff_of_coordinate] at h1
    refine hA ((eq_conj_of_forall h1).trans ?_)
    rw [affineMatrix_zero_zero, map_one, mul_one, mul_inv_cancel]
  obtain ⟨v, hv⟩ := exists_axial_of_commute hu (commute_conj h (eq_conj_of_forall hg))
  refine ⟨u, v, (areComplexLengths_iff _ _ u v).2 ⟨P, fun p => ⟨hg p, ?_⟩⟩⟩
  rw [← hv, moebius_apply, ← mul_smul, ← mul_smul, ← mul_assoc, mul_inv_cancel_left]

/-- Two parabolic translations have no complex lengths. -/
theorem not_areComplexLengths_translation {c : ℂ} (hc : c ≠ 0) (d u v : ℂ) :
    ¬ AreComplexLengths (translation c) (translation d) u v := by
  rintro ⟨a, b, h1, -⟩
  have e : translation c = moebius (affineMatrix 0 c) :=
    IsometryEquiv.ext fun p => (shift_eq_smul c p).trans (moebius_apply _ p).symm
  rw [e] at h1
  refine absurd ((isParabolic_iff_of_upperTriangular rfl).2 ⟨?_, ?_⟩)
    ((exists_isComplexLength_iff _).1 ⟨a, b, u, h1⟩)
  · simp [affineMatrix]
  · simpa [affineMatrix] using hc

end Published2.ComplexLengthSanity
