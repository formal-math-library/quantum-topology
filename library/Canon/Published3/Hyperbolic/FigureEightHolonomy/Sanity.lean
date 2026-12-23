/-
Tests for the holonomy of the complement of the figure-eight knot.
-/
import Canon.Hyperbolic.Cusp
import Canon.Lemmas.Links3.Hyperbolic.FigureEightHolonomy
import Canon.Published2.RileyRepresentation
import Canon.Published3.Hyperbolic.FigureEightHolonomy
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Tests for the holonomy of the complement of the figure-eight knot

The values of the holonomy representation pair the faces of the two tetrahedra and act on the cusp
with the known factors of the meridian and the longitude; the representation is Riley's up to
conjugation.  The figure-eight group is its image for two regular tetrahedra, and its matrices have
entries in `ℤ[ω]`.  The periods of the cusp are those of the meridian and the longitude in this
group.
-/

namespace Published3.FigureEightHolonomySanity

open Hyperbolic Matrix OnePoint
open Published2.FigureEightGroup (a b longitude rileyPolynomial rileyRepresentation)

variable {z w : ℂ}

/-- The holonomy is given by two matrices of `SL(2, ℂ)`, which depend on a square root `μ` of
`w (1 - z)`; its inverse `ν` is a square root of `z (1 - w)`.  The matrix of `a b⁻¹ a⁻¹ b` does not
depend on `μ`. -/
theorem exists_matrices (h : z * w * (z - 1) * (w - 1) = 1) :
    ∃ (μ ν : ℂ) (A B : SpecialLinearGroup (Fin 2) ℂ), μ * ν = 1 ∧ μ ^ 2 = w * (1 - z) ∧
      ν ^ 2 = z * (1 - w) ∧ A.1 = !![μ, z * ν; 0, ν] ∧ B.1 = !![μ + ν, -ν; μ, 0] ∧
      (A * B⁻¹ * A⁻¹ * B).1 = !![w, z ^ 2 * (1 - w); w, z * (1 - w)] ∧
      figureEightHolonomy z w h a = moebius A ∧ figureEightHolonomy z w h b = moebius B :=
  Links.FigureEight.exists_matrices h

/-- The three isometries pair the faces of the two tetrahedra: with `v = z + w (1 - z)`, the pairing
`a` carries the ideal vertices `0, 1, ∞` to `z, v, ∞`, the pairing `b` carries `0, 1, z` to
`∞, 1, v` and `a b⁻¹ a⁻¹ b` carries `0, z, ∞` to `z, v, 1`. -/
theorem face_pairings (h : z * w * (z - 1) * (w - 1) = 1) :
    ∃ A B C : SpecialLinearGroup (Fin 2) ℂ,
      (figureEightHolonomy z w h a = moebius A ∧ figureEightHolonomy z w h b = moebius B ∧
        figureEightHolonomy z w h (a * b⁻¹ * a⁻¹ * b) = moebius C) ∧
      ((A : GL (Fin 2) ℂ) • ((0 : ℂ) : OnePoint ℂ) = z ∧
        (A : GL (Fin 2) ℂ) • ((1 : ℂ) : OnePoint ℂ) = ((z + w * (1 - z) : ℂ) : OnePoint ℂ) ∧
        (A : GL (Fin 2) ℂ) • (∞ : OnePoint ℂ) = ∞) ∧
      ((B : GL (Fin 2) ℂ) • ((0 : ℂ) : OnePoint ℂ) = ∞ ∧
        (B : GL (Fin 2) ℂ) • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) ∧
        (B : GL (Fin 2) ℂ) • (z : OnePoint ℂ) = ((z + w * (1 - z) : ℂ) : OnePoint ℂ)) ∧
      ((C : GL (Fin 2) ℂ) • ((0 : ℂ) : OnePoint ℂ) = z ∧
        (C : GL (Fin 2) ℂ) • (z : OnePoint ℂ) = ((z + w * (1 - z) : ℂ) : OnePoint ℂ) ∧
        (C : GL (Fin 2) ℂ) • (∞ : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ)) := by
  obtain ⟨μ, ν, A, B, hμν, hμ, hν, hA, hB, hC, ha, hb⟩ := exists_matrices h
  have hz : z ≠ 0 := by
    rintro rfl
    simp at h
  have hw : w ≠ 0 := by
    rintro rfl
    simp at h
  have hw' : 1 - w ≠ 0 := by grind
  have hμ' : μ ≠ 0 := left_ne_zero_of_mul_eq_one hμν
  have hν' : ν ≠ 0 := right_ne_zero_of_mul_eq_one hμν
  have hc : figureEightHolonomy z w h (a * b⁻¹ * a⁻¹ * b) = moebius (A * B⁻¹ * A⁻¹ * B) := by
    simp only [map_mul, map_inv, ha, hb]
  generalize A * B⁻¹ * A⁻¹ * B = C at hC hc
  refine ⟨A, B, C, ⟨ha, hb, hc⟩, ?_, ?_, ?_⟩
  · simp only [smul_some_eq_ite, smul_infty_eq_ite]
    simp [hA, hν']
    field_simp
    grind
  · simp only [smul_some_eq_ite]
    simp [hB, hμ', hz]
    field_simp
    grind
  · have e : w * z + z * (1 - w) = z := by ring
    simp only [smul_some_eq_ite, smul_infty_eq_ite]
    simp [hC, hz, hw, hw', e]
    constructor <;> field_simp
    ring

/-- An upper triangular matrix acts by a similarity that fixes the point `∞`. -/
theorem moebius_apply_of_triangular {A : SpecialLinearGroup (Fin 2) ℂ} {a b d : ℂ}
    (hA : A.1 = !![a, b; 0, d]) (p : UpperHalfSpace) :
    (moebius A p).z = a ^ 2 * p.z + a * b ∧ (moebius A p).t = ‖a‖ ^ 2 * p.t := by
  have hd : a * d = 1 := by
    have := A.2
    rw [hA, det_fin_two_of] at this
    linear_combination this
  have hd' : d ≠ 0 := right_ne_zero_of_mul_eq_one hd
  have hn : UpperHalfSpace.denom A p = Complex.normSq d := by
    simp [UpperHalfSpace.denom, hA]
  rw [moebius_apply, UpperHalfSpace.smul_z, UpperHalfSpace.smul_t, hn]
  constructor
  · simp [hA]
    rw [Complex.normSq_eq_conj_mul_self]
    have : (starRingEnd ℂ) d ≠ 0 := by simpa using hd'
    field_simp
    grind
  · rw [Complex.normSq_eq_norm_sq, div_eq_iff (by positivity)]
    have : ‖a‖ * ‖d‖ = 1 := by rw [← norm_mul, hd, norm_one]
    linear_combination -p.t * (‖a‖ * ‖d‖ + 1) * this

/-- The meridian `a` acts by a similarity with the factor `w (1 - z)`. -/
theorem meridian (h : z * w * (z - 1) * (w - 1) = 1) (p : UpperHalfSpace) :
    (figureEightHolonomy z w h a p).z = w * (1 - z) * p.z + z ∧
      (figureEightHolonomy z w h a p).t = ‖w * (1 - z)‖ * p.t := by
  obtain ⟨μ, ν, A, B, hμν, hμ, hν, hA, hB, hC, ha, hb⟩ := exists_matrices h
  rw [ha, (moebius_apply_of_triangular hA p).1, (moebius_apply_of_triangular hA p).2, ← hμ,
    norm_pow]
  exact ⟨by linear_combination z * hμν, rfl⟩

/-- A matrix of the inverse of the longitude. -/
theorem exists_matrix_longitude (h : z * w * (z - 1) * (w - 1) = 1) :
    ∃ L : SpecialLinearGroup (Fin 2) ℂ,
      figureEightHolonomy z w h longitude⁻¹ = moebius L ∧
      L.1 = !![-(z * (1 - z)), (1 + z + z ^ 2 * (1 - w)) * (z * (1 - w) + z ^ 2 * (1 - w) ^ 2 -
        z ^ 2 * (1 - w) - z) - z ^ 2 * (1 - w) ^ 2 - z ^ 3 * (1 - w) ^ 3; 0, -(w * (1 - w))] := by
  obtain ⟨μ, ν, A, B, hμν, hμ, hν, hA, hB, hC, ha, hb⟩ := exists_matrices h
  refine ⟨(A * B⁻¹ * A⁻¹ * B)⁻¹ * A⁻¹ * B * A * B⁻¹, ?_, ?_⟩
  · simp only [map_mul, map_inv, ← ha, ← hb]
    simp only [← map_mul, ← map_inv]
    exact congrArg _ (by simp only [longitude]; group)
  · change (A * B⁻¹ * A⁻¹ * B).1.adjugate * A.1.adjugate * B.1 * A.1 * B.1.adjugate = _
    rw [hC, hA, hB, adjugate_fin_two_of, adjugate_fin_two_of, adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind

/-- The inverse of the longitude acts by a similarity with the factor `z² (1 - z)²`. -/
theorem inv_longitude (h : z * w * (z - 1) * (w - 1) = 1) :
    ∃ c : ℂ, ∀ p : UpperHalfSpace,
      (figureEightHolonomy z w h longitude⁻¹ p).z = (z * (1 - z)) ^ 2 * p.z + c := by
  obtain ⟨L, hL, hL'⟩ := exists_matrix_longitude h
  exact ⟨_, fun p => by rw [hL, (moebius_apply_of_triangular hL' p).1, neg_sq]⟩

/-- The regular shapes satisfy the gluing equation. -/
theorem gluing_regularShape :
    regularShape * regularShape * (regularShape - 1) * (regularShape - 1) = 1 := by
  linear_combination (regularShape ^ 2 - regularShape - 1) * regularShape_sq

/-- In the complete structure the meridian and the inverse of the longitude act by translations, and
the periods of the cusp are their ratios to the translation `ω` of the meridian. -/
theorem cusp_translations (p : UpperHalfSpace) :
    figureEightHolonomy regularShape regularShape gluing_regularShape a p =
        UpperHalfSpace.shift (regularShape * figureEightCuspPeriods 0) p ∧
      figureEightHolonomy regularShape regularShape gluing_regularShape longitude⁻¹ p =
        UpperHalfSpace.shift (regularShape * figureEightCuspPeriods 1) p := by
  have e : regularShape * (1 - regularShape) = 1 := by linear_combination -regularShape_sq
  constructor
  · apply UpperHalfSpace.ext
    · rw [(meridian gluing_regularShape p).1, e]
      simp [UpperHalfSpace.shift, figureEightCuspPeriods]
    · rw [(meridian gluing_regularShape p).2, e]
      simp [UpperHalfSpace.shift]
  · obtain ⟨L, hL, hL'⟩ := exists_matrix_longitude gluing_regularShape
    rw [hL]
    apply UpperHalfSpace.ext
    · rw [(moebius_apply_of_triangular hL' p).1, e]
      have e' : (√3 : ℂ) * Complex.I = 2 * regularShape - 1 := by
        apply Complex.ext <;> simp [regularShape]
        ring
      simp [UpperHalfSpace.shift, figureEightCuspPeriods]
      grind [regularShape_sq]
    · rw [(moebius_apply_of_triangular hL' p).2, e]
      simp [UpperHalfSpace.shift]

/-- The torus of the cusp has the area of eight equilateral triangles with side `1`, the links of
the ideal vertices of two tetrahedra. -/
theorem cusp_area :
    ((starRingEnd ℂ) (figureEightCuspPeriods 0) * figureEightCuspPeriods 1).im = 8 * (√3 / 4) := by
  simp [figureEightCuspPeriods]
  ring

/-- The holonomy is conjugate to Riley's representation with the parameters `μ`, a square root of
`w (1 - z)`, and `1 + z w`. -/
theorem exists_conj_rileyRepresentation (h : z * w * (z - 1) * (w - 1) = 1) (hz : 0 < z.im) :
    ∃ (μ : ℂˣ) (hμ : (rileyPolynomial μ).IsRoot (1 + z * w)) (g : SpecialLinearGroup (Fin 2) ℂ),
      (μ : ℂ) ^ 2 = w * (1 - z) ∧ ∀ x, figureEightHolonomy z w h x =
        moebius (g * rileyRepresentation μ (1 + z * w) hμ x * g⁻¹) := by
  obtain ⟨μ, ν, A, B, hμν, hμ, hν, hA, hB, hC, ha, hb⟩ := exists_matrices h
  have hτ : 1 + z * w ≠ 0 := by
    intro h₀
    have h₁ : z ^ 2 = z + 1 := by grind
    have hr := congrArg Complex.re h₁
    have hi := congrArg Complex.im h₁
    simp [sq] at hr hi
    have hr' : z.re = 1 / 2 := by
      have : z.im * (2 * z.re - 1) = 0 := by linear_combination hi
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hz.ne'
      · linarith
    rw [hr'] at hr
    nlinarith
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β ^ 2 = (1 + z * w) * ν :=
    ⟨Complex.sqrt _, Complex.cpow_ofNat_inv_pow _ _⟩
  have hν' : ν ≠ 0 := right_ne_zero_of_mul_eq_one hμν
  have hβ' : β ≠ 0 := by
    rintro rfl
    simp [hτ, hν'] at hβ
  let u : ℂˣ := ⟨μ, ν, hμν, by rw [mul_comm, hμν]⟩
  have hu : (rileyPolynomial u).IsRoot (1 + z * w) := by
    rw [rileyPolynomial, Polynomial.IsRoot.def]
    simp [u]
    grind
  let g : SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![β, ν ^ 2 * β⁻¹; 0, β⁻¹], by rw [det_fin_two_of]; field_simp; ring⟩
  have key : figureEightHolonomy z w h =
      moebius.comp ((MulAut.conj g).toMonoidHom.comp (rileyRepresentation u (1 + z * w) hu)) := by
    have hg : ∀ D E : SpecialLinearGroup (Fin 2) ℂ, D.1 = g.1 * E.1 * g.1.adjugate →
        moebius D = moebius (g * E * g⁻¹) := fun D E hD => congrArg moebius (Subtype.ext hD)
    have h₀ : rileyRepresentation u (1 + z * w) hu a = Published2.RileyForm.firstMeridian u :=
      PresentedGroup.toGroup.of _
    have h₁ : rileyRepresentation u (1 + z * w) hu b =
        Published2.RileyForm.secondMeridian u (1 + z * w) := PresentedGroup.toGroup.of _
    refine PresentedGroup.ext fun i => ?_
    fin_cases i
    · refine ha.trans ((hg A _ ?_).trans (congrArg (fun E => moebius (g * E * g⁻¹)) h₀.symm))
      change A.1 = !![β, ν ^ 2 * β⁻¹; 0, β⁻¹] * !![μ, 1; 0, ν] *
        !![β, ν ^ 2 * β⁻¹; 0, β⁻¹].adjugate
      rw [hA, adjugate_fin_two_of]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> grind
    · refine hb.trans ((hg B _ ?_).trans (congrArg (fun E => moebius (g * E * g⁻¹)) h₁.symm))
      change B.1 = !![β, ν ^ 2 * β⁻¹; 0, β⁻¹] * !![μ, 0; 1 + z * w, ν] *
        !![β, ν ^ 2 * β⁻¹; 0, β⁻¹].adjugate
      rw [hB, adjugate_fin_two_of]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> grind
  exact ⟨u, hu, g, hμ, fun x => DFunLike.congr_fun key x⟩

/-- The figure-eight group is the image of the holonomy representation for two regular
tetrahedra. -/
theorem figureEightGroup_eq_range :
    figureEightGroup =
      (figureEightHolonomy regularShape regularShape gluing_regularShape).range :=
  (Links.FigureEight.range_figureEightHolonomy rfl rfl _).symm

/-- The matrices of the figure-eight group have entries in the ring `ℤ[ω]`. -/
theorem exists_integral_matrix {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ figureEightGroup) :
    ∃ A : SpecialLinearGroup (Fin 2) ℂ, moebius A = g ∧
      ∀ i j, A.1 i j ∈ Subring.closure {regularShape} := by
  have hω : regularShape ∈ Subring.closure {regularShape} := Subring.subset_closure rfl
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl | rfl
    · refine ⟨_, rfl, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [hω]
    · refine ⟨_, rfl, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [hω]
    · refine ⟨_, rfl, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [ofNat_mem]
  | one =>
    refine ⟨1, map_one _, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp
  | mul g h _ _ hg hh =>
    obtain ⟨A, rfl, hA⟩ := hg
    obtain ⟨B, rfl, hB⟩ := hh
    refine ⟨A * B, map_mul _ _ _, fun i j => ?_⟩
    change (A.1 * B.1) i j ∈ _
    rw [Matrix.mul_apply]
    exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hA i k) (hB k j)
  | inv g _ hg =>
    obtain ⟨A, rfl, hA⟩ := hg
    refine ⟨A⁻¹, map_inv _ _, fun i j => ?_⟩
    change A.1.adjugate i j ∈ _
    rw [adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [hA]

/-- The elements of `ℤ[ω]` are the numbers `m + n ω`. -/
theorem exists_int_of_mem_closure {x : ℂ} (hx : x ∈ Subring.closure {regularShape}) :
    ∃ m n : ℤ, x = m + n * regularShape := by
  induction hx using Subring.closure_induction with
  | mem x hx => exact ⟨0, 1, by simp [Set.mem_singleton_iff.1 hx]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨1, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, n, rfl⟩ := hx
    obtain ⟨m', n', rfl⟩ := hy
    exact ⟨m + m', n + n', by push_cast; ring⟩
  | neg x _ hx =>
    obtain ⟨m, n, rfl⟩ := hx
    exact ⟨-m, -n, by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, n, rfl⟩ := hx
    obtain ⟨m', n', rfl⟩ := hy
    exact ⟨m * m' - n * n', m * n' + n * m' + n * n', by
      push_cast
      linear_combination (n : ℂ) * n' * regularShape_sq⟩

/-- The translation by `1/2` does not belong to the figure-eight group. -/
theorem shift_half_notMem {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : ∀ p, g p = UpperHalfSpace.shift (1 / 2) p) : g ∉ figureEightGroup := by
  intro h
  obtain ⟨A, rfl, hA⟩ := exists_integral_matrix h
  obtain ⟨T, hT⟩ : ∃ T : SpecialLinearGroup (Fin 2) ℂ, T.1 = !![1, 1 / 2; 0, 1] :=
    ⟨⟨_, by rw [det_fin_two_of]; ring⟩, rfl⟩
  have e : moebius (A * T⁻¹) = 1 := by
    rw [map_mul, map_inv, mul_inv_eq_one]
    refine IsometryEquiv.ext fun p => ?_
    rw [hg]
    apply UpperHalfSpace.ext
    · rw [(moebius_apply_of_triangular hT p).1]
      simp [UpperHalfSpace.shift]
    · rw [(moebius_apply_of_triangular hT p).2]
      simp [UpperHalfSpace.shift]
  have hmem : (1 / 2 : ℂ) ∈ Subring.closure {regularShape} := by
    rcases (moebius_eq_one_iff _).1 e with e | e
    · have := hA 0 1
      rw [mul_inv_eq_one.1 e, hT] at this
      simpa using this
    · have := hA 0 1
      rw [mul_inv_eq_iff_eq_mul.1 e, neg_one_mul, SpecialLinearGroup.coe_neg, hT] at this
      simpa using this
  obtain ⟨m, n, hmn⟩ := exists_int_of_mem_closure hmem
  have hi := congrArg Complex.im hmn
  have hr := congrArg Complex.re hmn
  simp [regularShape] at hi hr
  rw [hi] at hr
  have : (2 * m : ℝ) = 1 := by
    simp at hr
    rw [← hr]
    norm_num
  norm_cast at this
  omega

end Published3.FigureEightHolonomySanity
