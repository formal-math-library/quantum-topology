/-
Tests for marked Fuchsian representations and twisted periods.
-/
import Canon.QuantumRep.SUn.Teichmuller
import Canon.QuantumRep.SUn.Moduli.Sanity
import Canon.Geometry.Manifold.FlatConnection.SUnModuli.Sanity
import Canon.Lemmas.FlatConnection.CommutingHom
import Canon.Lemmas.QuantumRep.InducedMarking.MarkedSurface
import Canon.Lemmas.QuantumRep.RelatorAreaValue
import Canon.Lemmas.QuantumRep.RightAngledHexagon
import Canon.Lemmas.QuantumRep.RightAngledHexagonCover
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for `QuantumRep.SUn.IsTeichmullerPoint` and twisted periods

The area of the relator polygon is the integral of `dx / y`, is a multiple of `2π`, does not
depend on the base point, is kept by orientation-preserving isometries and negated by the
reflection.  A representation of the genus two surface group built on a right-angled hexagon is
a point of Teichmüller space with area `4π`; its mirror image is not one.  Periods of twisted
harmonic forms satisfy the cocycle rule and are computed on a hyperbolic generator.  Shearing a point
gives a smooth path with the expected velocity; a path with a corner is not smooth.
-/

noncomputable section

namespace QuantumRep.SUn.Teichmuller.Sanity

open FlatConnection UpperHalfPlane
open scoped MatrixGroups ComplexConjugate Real

variable {g : ℕ}

/-! ### The integral of `dx / y` along a geodesic -/

/-- Along the arc `c + r e^{iθ}` of a geodesic one has `dx / y = -dθ`: from the angle `α` to the
angle `β` the integral is `α - β`. -/
theorem geodesicAreaIntegral_arc (c r α β : ℝ) (hr : 0 < r) (hα : α ∈ Set.Ioo 0 π)
    (hβ : β ∈ Set.Ioo 0 π) (z w : ℍ) (hz : z.re = c + r * Real.cos α) (hz' : z.im = r * Real.sin α)
    (hw : w.re = c + r * Real.cos β) (hw' : w.im = r * Real.sin β) :
    geodesicAreaIntegral z w = α - β := by
  have hm : 0 < Real.sin ((β + α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, hβ.1]) (by linarith [hα.2, hβ.2])
  have hd : 0 < Real.cos ((α - β) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, hβ.2], by linarith [hα.2, hβ.1]⟩
  have key : (w.re - z.re) / (z.im + w.im) = Real.tan ((α - β) / 2) := by
    rw [hz, hz', hw, hw', Real.tan_eq_sin_div_cos, ← mul_add, add_sub_add_left_eq_sub, ← mul_sub,
      mul_div_mul_left _ _ hr.ne', Real.cos_sub_cos, Real.sin_add_sin, add_comm α β,
      show (β - α) / 2 = -((α - β) / 2) by ring, Real.sin_neg]
    field_simp
  rw [geodesicAreaIntegral, key, Real.arctan_tan (by linarith [hα.1, hβ.2])
    (by linarith [hα.2, hβ.1])]
  ring

/-- Along a vertical geodesic the integral of `dx / y` vanishes. -/
theorem geodesicAreaIntegral_of_re_eq {z w : ℍ} (h : w.re = z.re) :
    geodesicAreaIntegral z w = 0 := by
  simp [geodesicAreaIntegral, h]

/-- Run backwards, a side has the opposite integral. -/
theorem geodesicAreaIntegral_swap (z w : ℍ) :
    geodesicAreaIntegral w z = -geodesicAreaIntegral z w := by
  rw [geodesicAreaIntegral, geodesicAreaIntegral, ← neg_sub w.re, add_comm w.im, neg_div,
    Real.arctan_neg, mul_neg]

/-- The anticlockwise triangle with corners `i`, `1 + i`, `2i` has positive area. -/
theorem geodesicAreaIntegral_triangle (a b c : ℍ) (ha : (a : ℂ) = Complex.I)
    (hb : (b : ℂ) = 1 + Complex.I) (hc : (c : ℂ) = 2 * Complex.I) :
    0 < geodesicAreaIntegral a b + geodesicAreaIntegral b c + geodesicAreaIntegral c a := by
  have h1 : a.re = 0 ∧ a.im = 1 := by simp [← coe_re, ← coe_im, ha]
  have h2 : b.re = 1 ∧ b.im = 1 := by simp [← coe_re, ← coe_im, hb]
  have h3 : c.re = 0 ∧ c.im = 2 := by simp [← coe_re, ← coe_im, hc]
  simp only [geodesicAreaIntegral, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  norm_num [Real.arctan_neg]

/-- Orientation-reversing reflection negates the integral. -/
theorem geodesicAreaIntegral_reflect (z w : ℍ) :
    geodesicAreaIntegral (UpperHalfPlane.J • z) (UpperHalfPlane.J • w) =
      -geodesicAreaIntegral z w := by
  have hre : ∀ u : ℍ, (UpperHalfPlane.J • u).re = -u.re ∧ (UpperHalfPlane.J • u).im = u.im :=
    fun u => by simp [← coe_re, ← coe_im, coe_J_smul]
  simp only [geodesicAreaIntegral, (hre z).1, (hre z).2, (hre w).1, (hre w).2]
  rw [show -w.re - -z.re = -(w.re - z.re) by ring, neg_div, Real.arctan_neg, mul_neg]

/-- The integral depends continuously on both ends. -/
theorem continuous_geodesicAreaIntegral {X : Type*} [TopologicalSpace X] {f f' : X → ℍ}
    (hf : Continuous f) (hf' : Continuous f') :
    Continuous fun x => geodesicAreaIntegral (f x) (f' x) := by
  refine continuous_const.mul (Real.continuous_arctan.comp (Continuous.div ?_ ?_ fun x => ?_))
  · exact (continuous_re.comp hf').sub (continuous_re.comp hf)
  · exact (continuous_im.comp hf).add (continuous_im.comp hf')
  · exact (add_pos (f x).im_pos (f' x).im_pos).ne'

/-- Modulo `2π`, twice the argument of the automorphy factor measures the failure of the
integral to be invariant. -/
theorem geodesicAreaIntegral_smul_angle (a : SL(2, ℝ)) (z w : ℍ) :
    (geodesicAreaIntegral (a • z) (a • w) : Real.Angle) = geodesicAreaIntegral z w +
      (2 * (automorphyFactor a w).arg : ℝ) - (2 * (automorphyFactor a z).arg : ℝ) := by
  have hexp : ∀ z w : ℍ, (geodesicAreaIntegral z w : Real.Angle) =
      -((2 : ℕ) • ((-Complex.I * ((w : ℂ) - conj (z : ℂ))).arg : Real.Angle)) := by
    intro z w
    set u := -Complex.I * ((w : ℂ) - conj (z : ℂ)) with hu
    have h1 : u.re = z.im + w.im := by simp [hu]; ring
    have h2 : u.im = -(w.re - z.re) := by simp [hu]
    have h3 : u.arg = -Real.arctan ((w.re - z.re) / (z.im + w.im)) := by
      rw [← Real.arctan_neg, ← neg_div, ← h1, ← h2, ← Complex.tan_arg, Real.arctan_tan]
      · exact (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2
          (Or.inl (h1 ▸ add_pos z.im_pos w.im_pos)))).1
      · exact (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2
          (Or.inl (h1 ▸ add_pos z.im_pos w.im_pos)))).2
    rw [h3, geodesicAreaIntegral, Real.Angle.coe_neg, smul_neg, two_nsmul, ← Real.Angle.coe_add,
      two_mul]
    simp
  have hJ : ∀ u : ℍ, automorphyFactor a u ≠ 0 := fun u => by
    simpa [automorphyFactor, denom] using denom_ne_zero (Matrix.SpecialLinearGroup.toGL a) u
  have hdet : (a.1 0 0 : ℂ) * a.1 1 1 - (a.1 0 1 : ℂ) * a.1 1 0 = 1 := by
    exact_mod_cast (Matrix.det_fin_two a.1).symm.trans a.2
  have hu : -Complex.I * ((w : ℂ) - conj (z : ℂ)) ≠ 0 := by
    refine mul_ne_zero (by simp) (sub_ne_zero.2 fun h => ?_)
    have := congrArg Complex.im h
    simp at this
    linarith [z.im_pos, w.im_pos]
  have key : -Complex.I * (((a • w : ℍ) : ℂ) - conj ((a • z : ℍ) : ℂ)) =
      -Complex.I * ((w : ℂ) - conj (z : ℂ)) /
        (automorphyFactor a w * conj (automorphyFactor a z)) := by
    have aux : ∀ A B C D W Z : ℂ, C * W + D ≠ 0 → C * Z + D ≠ 0 → A * D - B * C = 1 →
        -Complex.I * ((A * W + B) / (C * W + D) - (A * Z + B) / (C * Z + D)) =
          -Complex.I * (W - Z) / ((C * W + D) * (C * Z + D)) := by
      intro A B C D W Z h1 h2 h3
      rw [div_sub_div _ _ h1 h2, mul_div_assoc]
      congr 2
      linear_combination (W - Z) * h3
    have h1 := hJ w
    have h2 : conj (automorphyFactor a z) ≠ 0 := (map_ne_zero _).2 (hJ z)
    simp only [automorphyFactor, map_add, map_mul, Complex.conj_ofReal] at h1 h2
    simp only [coe_specialLinearGroup_apply, automorphyFactor, map_div₀, map_add, map_mul,
      Complex.conj_ofReal, Algebra.algebraMap_self, RingHom.id_apply]
    exact aux _ _ _ _ _ _ h1 h2 hdet
  rw [hexp, hexp, key, Complex.arg_div_coe_angle hu (mul_ne_zero (hJ w) ((map_ne_zero _).2 (hJ z))),
    Complex.arg_mul_coe_angle (hJ w) ((map_ne_zero _).2 (hJ z)), Complex.arg_conj_coe_angle,
    two_mul, two_mul, Real.Angle.coe_add, Real.Angle.coe_add]
  simp only [two_nsmul]
  abel

/-- A continuous angle that is `0` modulo `2π` and vanishes somewhere on a connected space
vanishes everywhere. -/
theorem eq_zero_of_angle_eq_zero {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → ℝ}
    (hf : Continuous f) (h : ∀ x, (f x : Real.Angle) = 0) {x₀ : X} (h₀ : f x₀ = 0) (x : X) :
    f x = 0 := by
  by_contra hx
  have hne : ∀ y, f y ≠ π ∧ f y ≠ -π := fun y => by
    obtain ⟨m, hm⟩ := Real.Angle.coe_eq_zero_iff.1 (h y)
    rw [zsmul_eq_mul] at hm
    constructor <;> intro e <;> rw [e] at hm
    · have : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast
        exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have := Int.cast_injective this
      omega
    · have : ((2 * m : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
        push_cast
        exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have := Int.cast_injective this
      omega
  obtain ⟨m, hm⟩ := Real.Angle.coe_eq_zero_iff.1 (h x)
  rw [zsmul_eq_mul] at hm
  rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
    obtain ⟨y, hy⟩ := intermediate_value_univ x x₀ hf
      (show (-π) ∈ Set.Icc (f x) (f x₀) from
        ⟨by nlinarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    exact (hne y).2 hy
  · exact hx (by rw [← hm, hm0]; simp)
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    obtain ⟨y, hy⟩ := intermediate_value_univ x₀ x hf
      (show π ∈ Set.Icc (f x₀) (f x) from
        ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
    exact (hne y).1 hy

/-- The argument of the automorphy factor is continuous on the upper half-plane. -/
theorem continuous_arg_automorphyFactor (a : SL(2, ℝ)) :
    Continuous fun z : ℍ => (automorphyFactor a z).arg := by
  rcases eq_or_ne (a.1 1 0) 0 with hc | hc
  · simp only [automorphyFactor, hc, Complex.ofReal_zero, zero_mul, zero_add]
    exact continuous_const
  · refine continuous_iff_continuousAt.2 fun z => (Complex.continuousAt_arg ?_).comp
      ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const).continuousAt
    refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    simp [automorphyFactor, hc, z.im_pos.ne']

/-- An orientation-preserving isometry changes the integral by an exact difference. -/
theorem geodesicAreaIntegral_smul (a : SL(2, ℝ)) (z w : ℍ) :
    geodesicAreaIntegral (a • z) (a • w) = geodesicAreaIntegral z w +
      2 * (automorphyFactor a w).arg - 2 * (automorphyFactor a z).arg := by
  have hsmul : Continuous fun u : ℍ => a • u := continuous_const_smul a
  have key := eq_zero_of_angle_eq_zero (x₀ := z) (f := fun u : ℍ =>
      geodesicAreaIntegral (a • z) (a • u) - (geodesicAreaIntegral z u +
        2 * (automorphyFactor a u).arg - 2 * (automorphyFactor a z).arg))
    ((continuous_geodesicAreaIntegral continuous_const hsmul).sub
      (((continuous_geodesicAreaIntegral continuous_const continuous_id).add
        (continuous_const.mul (continuous_arg_automorphyFactor a))).sub continuous_const))
    (fun u => by
      rw [Real.Angle.coe_sub, Real.Angle.coe_sub, Real.Angle.coe_add,
        geodesicAreaIntegral_smul_angle, sub_self])
    (by simp [geodesicAreaIntegral]) w
  exact sub_eq_zero.1 key

/-! ### The area of the relator polygon -/

/-- The corner `j` is the translate by the product of the first `j` letters. -/
theorem relatorVertex_eq (h : SurfaceGroupExtension g →* SL(2, ℝ)) (p : ℍ) (j : ℕ) :
    relatorVertex h p j = (((surfaceWord g).map fun y =>
      cond y.2 (markedGenerator h y.1) (markedGenerator h y.1)⁻¹).take j).prod • p := by
  have e : (h.comp (PresentedGroup.mk (surfaceExtensionRels g))).comp (FreeGroup.map some) =
      FreeGroup.lift (markedGenerator h) :=
    FreeGroup.ext_hom _ _ fun x => by
      simp [markedGenerator, PresentedGroup.of]
  rw [relatorVertex, ← List.map_take, ← FreeGroup.lift_mk, ← e]
  rfl

/-- The product of all the letters of the relator is the value at the central generator. -/
theorem prod_relator (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    ((surfaceWord g).map fun y =>
      cond y.2 (markedGenerator h y.1) (markedGenerator h y.1)⁻¹).prod =
      h (SurfaceGroupExtension.centre g) := by
  have e : (h.comp (PresentedGroup.mk (surfaceExtensionRels g))).comp (FreeGroup.map some) =
      FreeGroup.lift (markedGenerator h) :=
    FreeGroup.ext_hom _ _ fun x => by
      simp [markedGenerator, PresentedGroup.of]
  rw [← FreeGroup.lift_mk, ← e, MonoidHom.comp_apply, MonoidHom.comp_apply,
    ← FlatConnection.SUnModuli.Sanity.centre_eq_mk_surfaceWord]

/-- The integral from `p` to `l • p`, corrected by twice the argument of the automorphy factor
of `l`. -/
def correctedSide (p : ℍ) (l : SL(2, ℝ)) : Real.Angle :=
  (geodesicAreaIntegral p (l • p) - 2 * (automorphyFactor l p).arg : ℝ)

/-- The automorphy factor of a product. -/
theorem automorphyFactor_mul (a b : SL(2, ℝ)) (p : ℍ) :
    automorphyFactor (a * b) p =
      automorphyFactor a (b • p : ℍ) * automorphyFactor b p := by
  have hb : automorphyFactor b p ≠ 0 := by
    simpa [automorphyFactor, denom] using denom_ne_zero (Matrix.SpecialLinearGroup.toGL b) p
  simp only [automorphyFactor] at hb ⊢
  simp [coe_specialLinearGroup_apply, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- The argument of the automorphy factor of a product, modulo `2π`. -/
theorem arg_automorphyFactor_mul (a b : SL(2, ℝ)) (p : ℍ) :
    ((2 * (automorphyFactor (a * b) p).arg : ℝ) : Real.Angle) =
      (2 * (automorphyFactor a (b • p : ℍ)).arg : ℝ) + (2 * (automorphyFactor b p).arg : ℝ) := by
  have hne : ∀ (c : SL(2, ℝ)) (u : ℍ), automorphyFactor c u ≠ 0 := fun c u => by
    simpa [automorphyFactor, denom] using denom_ne_zero (Matrix.SpecialLinearGroup.toGL c) u
  rw [two_mul, two_mul, two_mul, Real.Angle.coe_add, Real.Angle.coe_add, Real.Angle.coe_add,
    automorphyFactor_mul, Complex.arg_mul_coe_angle (hne a _) (hne b p)]
  abel

/-- A letter and its inverse have opposite corrected sides. -/
theorem correctedSide_inv (p : ℍ) (l : SL(2, ℝ)) :
    correctedSide p l⁻¹ = -correctedSide p l := by
  have h1 := arg_automorphyFactor_mul l l⁻¹ p
  rw [mul_inv_cancel] at h1
  have h0 : automorphyFactor 1 p = 1 := by simp [automorphyFactor]
  rw [h0, Complex.arg_one, mul_zero, Real.Angle.coe_zero] at h1
  have h2 := geodesicAreaIntegral_smul l p (l⁻¹ • p)
  rw [smul_inv_smul, geodesicAreaIntegral_swap p (l • p)] at h2
  have h3 := congrArg (fun t : ℝ => (t : Real.Angle)) h2
  simp only [Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_neg] at h3
  rw [eq_neg_of_add_eq_zero_left h1.symm] at h3
  simp only [correctedSide, Real.Angle.coe_sub]
  rw [neg_sub, sub_eq_iff_eq_add, ← sub_eq_zero]
  rw [← sub_eq_zero] at h3
  rw [← neg_eq_zero, ← h3]
  abel

/-- Modulo `2π` a polygon of translates is the sum of the corrected sides of its letters and
the argument of the product. -/
theorem sum_geodesicAreaIntegral (p : ℍ) (L : List SL(2, ℝ)) :
    ((∑ j ∈ Finset.range L.length, geodesicAreaIntegral ((L.take j).prod • p)
        ((L.take (j + 1)).prod • p) : ℝ) : Real.Angle) =
      (L.map (correctedSide p)).sum + (2 * (automorphyFactor L.prod p).arg : ℝ) := by
  induction L using List.reverseRecOn with
  | nil => simp [automorphyFactor]
  | append_singleton L l ih =>
    have htake : ∀ j ≤ L.length, (L ++ [l]).take j = L.take j := fun j hj =>
      List.take_append_of_le_length hj
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ,
      Finset.sum_congr rfl (g := fun j => geodesicAreaIntegral ((L.take j).prod • p)
        ((L.take (j + 1)).prod • p)) fun j hj => by
          rw [htake j (Finset.mem_range.1 hj).le, htake (j + 1) (Finset.mem_range.1 hj)],
      htake _ le_rfl, List.take_length, List.take_of_length_le (by simp), List.prod_append,
      List.prod_singleton, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Real.Angle.coe_add, ih, mul_smul,
      geodesicAreaIntegral_smul_angle, arg_automorphyFactor_mul, correctedSide, Real.Angle.coe_sub]
    abel

/-- The area is a multiple of `2π` when the relation holds. -/
theorem relatorArea_angle {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) (p : ℍ) :
    (relatorArea h p : Real.Angle) = 0 := by
  have hl := sum_geodesicAreaIntegral p ((surfaceWord g).map fun y =>
    cond y.2 (markedGenerator h y.1) (markedGenerator h y.1)⁻¹)
  rw [List.length_map, prod_relator, hc, List.map_map] at hl
  simp only [← relatorVertex_eq] at hl
  rw [← relatorArea] at hl
  have hsum : ∀ L : List (Fin g), ((L.flatMap fun i =>
      [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]).map
        (correctedSide p ∘ fun y : (Fin g × Fin 2) × Bool =>
          cond y.2 (markedGenerator h y.1) (markedGenerator h y.1)⁻¹)).sum = 0 := by
    intro L
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, add_zero]
      simp [correctedSide_inv]
  rw [hl, surfaceWord, hsum]
  simp [automorphyFactor]

/-- Property. The area of the relator polygon of a representation is a whole multiple of `2π`:
it is the Euler number of the representation. -/
theorem exists_relatorArea_eq {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) (p : ℍ) :
    ∃ k : ℤ, relatorArea h p = 2 * π * k := by
  obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.1 (relatorArea_angle hc p)
  exact ⟨k, by rw [← hk, zsmul_eq_mul]; ring⟩

/-- Property. The area does not depend on the base point. -/
theorem relatorArea_eq_of_point {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) (p q : ℍ) :
    relatorArea h q = relatorArea h p := by
  have hcont : Continuous fun u : ℍ => relatorArea h u :=
    continuous_finsetSum _ fun j _ =>
      continuous_geodesicAreaIntegral (continuous_const_smul _) (continuous_const_smul _)
  have key := eq_zero_of_angle_eq_zero (x₀ := p) (f := fun u => relatorArea h u - relatorArea h p)
    (hcont.sub continuous_const)
    (fun u => by rw [Real.Angle.coe_sub, relatorArea_angle hc, relatorArea_angle hc, sub_zero])
    (sub_self _) q
  exact sub_eq_zero.1 key

/-- The polygon begins and ends at the base point. -/
theorem relatorVertex_zero_length {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) (p : ℍ) :
    relatorVertex h p 0 = p ∧ relatorVertex h p (surfaceWord g).length = p := by
  constructor
  · simp [relatorVertex_eq]
  · rw [relatorVertex_eq, List.take_of_length_le (by simp), prod_relator, hc, one_smul]

/-- Property. An orientation-preserving isometry that carries one action to another keeps the
area. -/
theorem relatorArea_conj {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) (a : SL(2, ℝ))
    (e : ∀ y (p : ℍ), h' y • a • p = a • h y • p) (p : ℍ) :
    relatorArea h' (a • p) = relatorArea h p := by
  have hv : ∀ j, relatorVertex h' (a • p) j = a • relatorVertex h p j := fun j => e _ p
  simp only [relatorArea, hv, geodesicAreaIntegral_smul, add_sub_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_range_sub
    fun j => 2 * (automorphyFactor a (relatorVertex h p j : ℍ)).arg]
  simp [relatorVertex_zero_length hc p]

/-- Property. The reflection `z ↦ -z̄` negates the area. -/
theorem relatorArea_reflect {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (e : ∀ y (p : ℍ), h' y • UpperHalfPlane.J • p = UpperHalfPlane.J • h y • p) (p : ℍ) :
    relatorArea h' (UpperHalfPlane.J • p) = -relatorArea h p := by
  have hv : ∀ j, relatorVertex h' (UpperHalfPlane.J • p) j =
      UpperHalfPlane.J • relatorVertex h p j := fun j => e _ p
  simp only [relatorArea, hv, geodesicAreaIntegral_reflect, Finset.sum_neg_distrib]

/-! ### Points of Teichmüller space -/

/-- Two matrices with one image in `PSL(2, ℝ)` act on the upper half-plane in one way. -/
theorem smul_eq_of_mk_eq {a b : SL(2, ℝ)}
    (e : QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) a = QuotientGroup.mk' _ b) (z : ℍ) :
    a • z = b • z := by
  obtain ⟨c, hc, rfl⟩ := (QuotientGroup.mk'_eq_mk' _).1 e
  obtain ⟨r, hr, hrc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hc
  rw [mul_smul]
  congr 1
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by rintro rfl; simp at hr)
  ext1
  rw [coe_specialLinearGroup_apply]
  simp [← hrc, h0]

/-- A point of Teichmüller space kills exactly the centre: two elements have the same image
exactly when they differ by a power of the central generator. -/
theorem apply_eq_iff_of_isTeichmullerPoint {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (x y : SurfaceGroupExtension g) :
    h x = h y ↔ y⁻¹ * x ∈ Subgroup.zpowers (SurfaceGroupExtension.centre g) := by
  constructor
  · intro e
    rw [← hh.2.1, Subgroup.mem_comap, map_mul, map_inv, e, inv_mul_cancel]
    exact one_mem _
  · intro e
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 e
    rw [eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul, ← hk, map_zpow, hh.1, one_zpow]

/-- Property. A point of Teichmüller space takes no value `-1`: its image maps isomorphically to
a subgroup of `PSL(2, ℝ)`. -/
theorem apply_ne_neg_one_of_isTeichmullerPoint {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (x : SurfaceGroupExtension g) : h x ≠ -1 := by
  intro e
  have hx : x ∈ (Subgroup.center SL(2, ℝ)).comap h := by
    rw [Subgroup.mem_comap, e, Matrix.SpecialLinearGroup.mem_center_iff]
    exact ⟨-1, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  rw [hh.2.1] at hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  rw [map_zpow, hh.1, one_zpow] at e
  have := congrArg (fun a : SL(2, ℝ) => a.1 0 0) e
  norm_num at this

/-- Property. The group of a point of Teichmüller space acts properly discontinuously on the
upper half-plane: only finitely many of its elements carry a given point into a given compact
set.  This is the discreteness of the image; a dense image has infinitely many such elements. -/
theorem finite_setOf_smul_mem_of_isTeichmullerPoint {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (p : ℍ) {K : Set ℍ} (hK : IsCompact K) :
    {a : h.range | a • p ∈ K}.Finite := by
  have : DiscreteTopology h.range := hh.2.2.1
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := h.range)
    (isCompact_singleton (x := p)) hK).subset fun a ha => ?_
  exact ⟨a • p, ⟨p, rfl, rfl⟩, ha⟩

/-- Property. An element of the group of a point of Teichmüller space with a fixed point in the
upper half-plane has finite order, so that no value is a rotation by an irrational angle. -/
theorem exists_pow_eq_one_of_smul_eq {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {y : SurfaceGroupExtension g} {p : ℍ} (hy : h y • p = p) :
    ∃ k : ℕ, 0 < k ∧ h y ^ k = 1 := by
  have hk : ∀ k : ℕ, h y ^ k • p = p := fun k => by
    induction k with
    | zero => rw [pow_zero, one_smul]
    | succ k ih => rw [pow_succ, mul_smul, hy, ih]
  let a : h.range := ⟨h y, y, rfl⟩
  have ha : ∀ k : ℕ, a ^ k ∈ {b : h.range | b • p ∈ ({p} : Set ℍ)} := fun k => hk k
  obtain ⟨m, -, k, -, hne, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := fun k : ℕ => a ^ k) (fun k _ => ha k)
    (finite_setOf_smul_mem_of_isTeichmullerPoint hh p isCompact_singleton)
  rcases hne.lt_or_gt with hlt | hlt
  · refine ⟨k - m, by omega, ?_⟩
    have e' : h y ^ m = h y ^ k := congrArg Subtype.val e
    exact mul_left_cancel (a := h y ^ m)
      (by rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, e'])
  · refine ⟨m - k, by omega, ?_⟩
    have e' : h y ^ m = h y ^ k := congrArg Subtype.val e
    exact mul_left_cancel (a := h y ^ k)
      (by rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, e'])

/-- The relation holds for a lift as soon as it holds for another lift of the same homomorphism
to `PSL(2, ℝ)`, up to conjugation. -/
theorem apply_centre_eq_one {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) {a : SL(2, ℝ)}
    (e : ∀ x : Fin g × Fin 2, ∃ z ∈ Subgroup.center SL(2, ℝ),
      markedGenerator h' x = a * markedGenerator h x * a⁻¹ * z) :
    h' (SurfaceGroupExtension.centre g) = 1 := by
  have hcomm : ∀ (x y z w : SL(2, ℝ)), z ∈ Subgroup.center SL(2, ℝ) →
      w ∈ Subgroup.center SL(2, ℝ) →
      a * x * a⁻¹ * z * (a * y * a⁻¹ * w) * (a * x * a⁻¹ * z)⁻¹ * (a * y * a⁻¹ * w)⁻¹ =
        a * (x * y * x⁻¹ * y⁻¹) * a⁻¹ := by
    intro x y z w hz hw
    have hz' : ∀ u, u * z = z * u := Subgroup.mem_center_iff.1 hz
    have hw' : ∀ u, u * w = w * u := Subgroup.mem_center_iff.1 hw
    calc _ = a * x * a⁻¹ * (z * (a * y * a⁻¹ * w)) * z⁻¹ * (a * x⁻¹ * a⁻¹) * w⁻¹ *
          (a * y⁻¹ * a⁻¹) := by group
      _ = a * x * a⁻¹ * (a * y * a⁻¹) * (w * (a * x⁻¹ * a⁻¹)) * w⁻¹ * (a * y⁻¹ * a⁻¹) := by
        rw [← hz']; group
      _ = _ := by rw [← hw']; group
  have hL : ∀ L : List (Fin g), ((L.flatMap fun i =>
      [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]).map
        fun y => cond y.2 (markedGenerator h' y.1) (markedGenerator h' y.1)⁻¹).prod =
      a * ((L.flatMap fun i =>
      [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]).map
        fun y => cond y.2 (markedGenerator h y.1) (markedGenerator h y.1)⁻¹).prod * a⁻¹ := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      obtain ⟨z, hz, e0⟩ := e (i, 0)
      obtain ⟨w, hw, e1⟩ := e (i, 1)
      simp only [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, cond_true, cond_false, e0, e1]
      rw [show ∀ p q r t u : SL(2, ℝ), p * (q * (r * t)) * u = p * q * r * t * u from
        fun p q r t u => by group, hcomm _ _ z w hz hw]
      group
  have h1 := prod_relator h'
  rw [surfaceWord, hL, ← surfaceWord, prod_relator, hc, mul_one, mul_inv_cancel] at h1
  exact h1.symm

/-- A subgroup whose elements near `1` are trivial is discrete. -/
theorem discreteTopology_of_nhds {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (S : Subgroup G) {U : Set G} (hU : IsOpen U) (h1 : 1 ∈ U) (h : ∀ x ∈ S, x ∈ U → x = 1) :
    DiscreteTopology S := by
  refine discreteTopology_iff_isOpen_singleton_one.2 ?_
  have : ({1} : Set S) = Subtype.val ⁻¹' U := by
    ext x
    exact ⟨fun hx => by rw [Set.mem_singleton_iff.1 hx]; exact h1,
      fun hx => Subtype.ext (h x x.2 hx)⟩
  rw [this]
  exact hU.preimage continuous_subtype_val

/-- Property: the choice of the lift and of the representative of a conjugacy class is harmless.
A homomorphism whose image in `PSL(2, ℝ)` is conjugate to that of a point is a point. -/
theorem isTeichmullerPoint_of_projective_conj {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)
    (e : ∀ x, projectiveHom h' x = a * projectiveHom h x * a⁻¹) : IsTeichmullerPoint h' := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective _ a
  have e' : ∀ x, QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) (h' x) =
      QuotientGroup.mk' _ (A * h x * A⁻¹) := fun x => by
    rw [map_mul, map_mul, map_inv]; exact e x
  have ez : ∀ x, ∃ z ∈ Subgroup.center SL(2, ℝ), h' x = A * h x * A⁻¹ * z := fun x => by
    obtain ⟨z, hz, hz'⟩ := (QuotientGroup.mk'_eq_mk' _).1 (e' x)
    refine ⟨z⁻¹, inv_mem hz, ?_⟩
    rw [← hz', mul_inv_cancel_right]
  have hc' : h' (SurfaceGroupExtension.centre g) = 1 :=
    apply_centre_eq_one hh.1 fun x => ez _
  have hker : (Subgroup.center SL(2, ℝ)).comap h' =
      Subgroup.zpowers (SurfaceGroupExtension.centre g) := by
    rw [← hh.2.1]
    ext x
    obtain ⟨z, hz, hx⟩ := ez x
    rw [Subgroup.mem_comap, Subgroup.mem_comap, hx, Subgroup.mul_mem_cancel_right _ hz]
    constructor
    · intro h1
      have := (inferInstance : (Subgroup.center SL(2, ℝ)).Normal).conj_mem _ h1 A⁻¹
      simpa [mul_assoc] using this
    · exact fun h1 => (inferInstance : (Subgroup.center SL(2, ℝ)).Normal).conj_mem _ h1 A
  refine ⟨hc', hker, ?_, ?_⟩
  · have : DiscreteTopology h.range := hh.2.2.1
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set h.range))
    have h1U : (1 : SL(2, ℝ)) ∈ U := by
      have h1 : (1 : h.range) ∈ Subtype.val ⁻¹' U := by
        rw [hUeq]; exact Set.mem_singleton _
      exact h1
    have hneg : Continuous fun b : SL(2, ℝ) => -b :=
      continuous_induced_rng.2 continuous_subtype_val.neg
    have hcl : IsClosed (h.range : Set SL(2, ℝ)) := Subgroup.isClosed_of_discrete
    refine discreteTopology_of_nhds _
      (U := (fun b => A⁻¹ * b * A) ⁻¹' (U ∩ (fun b => -b) ⁻¹' (h.range : Set SL(2, ℝ))ᶜ))
      ((hU.inter (hcl.isOpen_compl.preimage hneg)).preimage
        ((continuous_const.mul continuous_id).mul continuous_const)) ?_ ?_
    · refine ⟨by simpa using h1U, ?_⟩
      simp only [Set.mem_preimage, mul_one, inv_mul_cancel, Set.mem_compl_iff]
      rintro ⟨y, hy⟩
      exact apply_ne_neg_one_of_isTeichmullerPoint hh y hy
    · rintro _ ⟨y, rfl⟩ ⟨hyU, hyN⟩
      obtain ⟨z, hz, hy⟩ := ez y
      have hzc := Subgroup.mem_center_iff.1 hz
      have hconj : A⁻¹ * h' y * A = h y * z := by
        rw [hy, mul_assoc (A⁻¹), mul_assoc (A * h y * A⁻¹), ← hzc A]
        group
      obtain ⟨r, hr, hrz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hz
      rcases mul_self_eq_one_iff.1 (show r * r = 1 by simpa [pow_two] using hr) with rfl | rfl
      · have hz1 : z = 1 := Subtype.ext (by rw [← hrz]; simp)
        rw [hz1, mul_one] at hconj hy
        simp only [hconj] at hyU
        have h1 : (⟨h y, y, rfl⟩ : h.range) ∈ Subtype.val ⁻¹' U := hyU
        rw [hUeq] at h1
        have : h y = 1 := congrArg Subtype.val (Set.mem_singleton_iff.1 h1)
        rw [hy, this, mul_one, mul_inv_cancel]
      · have hz1 : z = -1 := by
          ext i j; rw [← hrz]; fin_cases i <;> fin_cases j <;> simp
        rw [hz1, mul_neg, mul_one] at hconj
        exact absurd ⟨y, by simp only [hconj, neg_neg]⟩ hyN
  · have ea : ∀ y (p : ℍ), h' y • A • p = A • h y • p := fun y p => by
      rw [smul_eq_of_mk_eq (e' y), mul_smul, mul_smul, inv_smul_smul]
    rw [relatorArea_eq_of_point hc' (A • UpperHalfPlane.I), relatorArea_conj hh.1 A ea]
    exact hh.2.2.2

/-- **The area tells the orientation**: for `g ≥ 2` the polygon of an injective homomorphism of the
surface group onto a discrete subgroup of `PSL(2, ℝ)` has the area `4π(g - 1)` or `-4π(g - 1)`. -/
theorem relatorArea_eq_or_eq_neg (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1)
    (hk : (Subgroup.center SL(2, ℝ)).comap h = Subgroup.zpowers (SurfaceGroupExtension.centre g))
    (hd : DiscreteTopology h.range) :
    relatorArea h I = 4 * π * (g - 1) ∨ relatorArea h I = -(4 * π * (g - 1)) := by
  rcases lt_or_ge 0 (relatorArea h I) with ha | ha
  · exact .inl (FurtherTheory.Faithful.relatorArea_eq hg ⟨hc, hk, hd, ha⟩ I)
  · obtain ⟨ι, rfl, hι⟩ := FurtherTheory.Faithful.Marking.exists_isProperCocompact hg hc hk hd
    have hr := FurtherTheory.Faithful.Marking.isTeichmullerPoint_comp_reversal hc hk hd
      (ha.lt_of_ne (FurtherTheory.Faithful.relatorArea_inflate_ne_zero (by omega) hι))
    have := FurtherTheory.Faithful.relatorArea_eq hg hr.1 I
    rw [FurtherTheory.Faithful.Marking.relatorArea_comp_reversal hc] at this
    exact .inr (by linarith)

/-- **The points of Teichmüller space are the marked hyperbolic surfaces**: for `g ≥ 2`, `h` is one
exactly when it is the holonomy of a closed oriented surface `S` of genus `g` with a marking `μ` that
preserves the orientation.  Here `S` is the quotient of the half-plane by the image of `h`, and the
lift of any loop `γ` from a point `z₀` over the base point ends at `h γ • z₀`. -/
theorem isTeichmullerPoint_iff_exists_marking (hg : 2 ≤ g)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    IsTeichmullerPoint h ↔ ∃ (S : BordismB.ClosedOrientedManifold 2) (p : S.carrier)
      (q : ({p}ᶜ : Set S.carrier)) (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
      (P : ℂ → S.carrier) (z₀ : ℍ), Surface.IsOfType S.carrier g 0 0 ∧
        MarkingPreservesOrientation S.orientation μ ∧
          LaszloRoute.IsSmoothUniformisation S h.range P ∧ P z₀ = q ∧
            ∀ (γ : Path q q) (L : C(unitInterval, ℍ)), L 0 = z₀ → (∀ t, P (L t) = γ t) →
              L 1 = h (μ (QuotientGroup.mk (FundamentalGroup.Concat.mk γ))) • z₀ :=
  LaszloTransport.isTeichmullerPoint_iff_exists_marking hg

/-- Non-example. The trivial representation is no point of Teichmüller space. -/
theorem not_isTeichmullerPoint_one (hg : 0 < g) :
    ¬ IsTeichmullerPoint (1 : SurfaceGroupExtension g →* SL(2, ℝ)) := by
  intro h
  let a : Fin g × Fin 2 := (⟨0, hg⟩, 0)
  obtain ⟨φ, hφc, hφ⟩ := exists_extensionHom_of_commute
    (fun x => Multiplicative.ofAdd (if x = a then (1 : ℤ) else 0)) fun _ _ => Commute.all _ _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (((apply_eq_iff_of_isTeichmullerPoint h
    (PresentedGroup.of (some a)) 1).1 rfl))
  have := congrArg φ hk
  rw [map_zpow, hφc, one_zpow, inv_one, one_mul, hφ a, if_pos rfl] at this
  exact absurd (congrArg Multiplicative.toAdd this) (by simp)

/-- Degenerate case. The sphere has no point of Teichmüller space. -/
theorem not_isTeichmullerPoint_genus_zero (h : SurfaceGroupExtension 0 →* SL(2, ℝ)) :
    ¬ IsTeichmullerPoint h := by
  intro hh
  have := hh.2.2.2
  simp [relatorArea, surfaceWord] at this

/-- Each point gives the same point of Teichmüller space as itself. -/
theorem sameMarkedStructure_refl {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) : SameMarkedStructure h h :=
  ⟨hh, hh, 1, fun x => by simp⟩

/-- The relation of giving one point is symmetric. -/
theorem sameMarkedStructure_symm {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (H : SameMarkedStructure h h') : SameMarkedStructure h' h := by
  obtain ⟨h1, h2, a, ha⟩ := H
  exact ⟨h2, h1, a⁻¹, fun x => by rw [ha x]; group⟩

/-- The relation of giving one point is transitive. -/
theorem sameMarkedStructure_trans {h h' h'' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (H : SameMarkedStructure h h') (H' : SameMarkedStructure h' h'') :
    SameMarkedStructure h h'' := by
  obtain ⟨h1, -, a, ha⟩ := H
  obtain ⟨-, h3, b, hb⟩ := H'
  exact ⟨h1, h3, b * a, fun x => by rw [hb x, ha x]; group⟩

/-- Property. Conjugate markings give one point of Teichmüller space. -/
theorem sameMarkedStructure_conj {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (a : SL(2, ℝ)) :
    SameMarkedStructure h ((MulAut.conj a).toMonoidHom.comp h) := by
  have e : ∀ x, projectiveHom ((MulAut.conj a).toMonoidHom.comp h) x =
      QuotientGroup.mk' _ a * projectiveHom h x * (QuotientGroup.mk' _ a)⁻¹ := fun x => by
    simp only [projectiveHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      map_mul, map_inv]
  exact ⟨hh, isTeichmullerPoint_of_projective_conj hh _ e, _, e⟩

/-- Property. Lifts that differ by signs give one point of Teichmüller space. -/
theorem sameMarkedStructure_of_sign {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (e : ∀ x, h' x = h x ∨ h' x = -h x) :
    SameMarkedStructure h h' := by
  have key : ∀ x, projectiveHom h' x = 1 * projectiveHom h x * 1⁻¹ := fun x => by
    rw [one_mul, inv_one, mul_one]
    refine (QuotientGroup.mk'_eq_mk' _).2 ?_
    rcases e x with e | e
    · exact ⟨1, one_mem _, by rw [e, mul_one]⟩
    · exact ⟨-1, Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨-1, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
        by rw [e, mul_neg, mul_one, neg_neg]⟩
  exact ⟨hh, isTeichmullerPoint_of_projective_conj hh 1 key, 1, key⟩

/-- Markings whose traces differ at an element, even up to sign, give different points. -/
theorem not_sameMarkedStructure_of_trace {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (x : SurfaceGroupExtension g) (H : |(h x).1.trace| ≠ |(h' x).1.trace|) :
    ¬ SameMarkedStructure h h' := by
  rintro ⟨-, -, a, ha⟩
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective _ a
  have e : QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) (h' x) =
      QuotientGroup.mk' _ (A * h x * A⁻¹) := by
    rw [map_mul, map_mul, map_inv]; exact ha x
  obtain ⟨z, hz, hz'⟩ := (QuotientGroup.mk'_eq_mk' _).1 e
  obtain ⟨r, hr, hrz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hz
  have ht : (A * h x * A⁻¹ : SL(2, ℝ)).1.trace = (h x).1.trace := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  have hr1 : |r| = 1 := by
    rcases mul_self_eq_one_iff.1 (show r * r = 1 by simpa [pow_two] using hr) with rfl | rfl <;> simp
  apply H
  rw [← ht, ← hz', Matrix.SpecialLinearGroup.coe_mul, ← hrz]
  simp [Matrix.mul_diagonal, Matrix.trace_fin_two, ← add_mul, abs_mul, hr1]

/-- Non-example. The trivial representation is conjugate to itself, but it gives no point of
Teichmüller space, so it is not equivalent to itself. -/
theorem not_sameMarkedStructure_one (hg : 0 < g) :
    ¬ SameMarkedStructure (1 : SurfaceGroupExtension g →* SL(2, ℝ)) 1 := fun H =>
  not_isTeichmullerPoint_one hg H.1

/-! ### Smooth paths of markings -/

/-- Non-example. Staying at the trivial representation is no path in Teichmüller space, although its
matrices are smooth. -/
theorem not_isSmoothMarkingCurve_one (hg : 0 < g) :
    ¬ IsSmoothMarkingCurve fun _ : ℝ => (1 : SurfaceGroupExtension g →* SL(2, ℝ)) := fun h =>
  not_isTeichmullerPoint_one hg (h.1 0)

/-- Property. Along a smooth path of markings the trace of a generator, which gives the length of its
geodesic, changes continuously. -/
theorem continuous_trace {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (x : Fin g × Fin 2) :
    Continuous fun t => (markedGenerator (c t) x).1.trace :=
  continuous_finsetSum _ fun i _ => (hc.2 x i i).continuous

/-- The shear `z ↦ z + t`. -/
def shear (t : ℝ) : SL(2, ℝ) :=
  ⟨!![1, t; 0, 1], by simp⟩

/-- The matrix of a generator after a shear. -/
theorem markedGenerator_shear (h : SurfaceGroupExtension g →* SL(2, ℝ)) (x : Fin g × Fin 2)
    (t : ℝ) : (markedGenerator ((MulAut.conj (shear t)).toMonoidHom.comp h) x).1 =
      !![(markedGenerator h x).1 0 0 + t * (markedGenerator h x).1 1 0,
        (markedGenerator h x).1 0 1 + t * ((markedGenerator h x).1 1 1 -
          (markedGenerator h x).1 0 0) - t ^ 2 * (markedGenerator h x).1 1 0;
        (markedGenerator h x).1 1 0,
        (markedGenerator h x).1 1 1 - t * (markedGenerator h x).1 1 0] := by
  change (shear t * markedGenerator h x * (shear t)⁻¹).1 = _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, shear, Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- Example. Shearing a point of Teichmüller space gives a smooth path.  Its velocity at a generator
is the commutator of the infinitesimal shear with the matrix of the generator. -/
theorem isSmoothMarkingCurve_shear {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) :
    IsSmoothMarkingCurve (fun t => (MulAut.conj (shear t)).toMonoidHom.comp h) ∧
      ∀ t x, markingVelocity (fun t => (MulAut.conj (shear t)).toMonoidHom.comp h) t x =
        ⁅(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ),
          (markedGenerator ((MulAut.conj (shear t)).toMonoidHom.comp h) x).1⁆ := by
  refine ⟨⟨fun t => (sameMarkedStructure_conj hh (shear t)).2.1, fun x i j => ?_⟩, fun t x => ?_⟩
  · simp only [markedGenerator_shear]
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · simp only [markingVelocity, markedGenerator_shear]
    ext i j
    have hd : ∀ a b c : ℝ, deriv (fun τ => a + τ * b - τ ^ 2 * c) t = b - 2 * t * c :=
      fun a b c => by
        simpa using ((((hasDerivAt_id t).mul_const b).const_add a).fun_sub
          ((hasDerivAt_pow 2 t).mul_const c)).deriv
    fin_cases i <;> fin_cases j <;> simp [Ring.lie_def, hd]
    ring

/-! ### An example in genus two -/

/-- The representation of the surface group of genus two from the right-angled hexagon, on the
central extension. -/
def hexagonMarking : SurfaceGroupExtension 2 →* SL(2, ℝ) :=
  Hexagon.extensionRep

/-- Its values at `a₁, b₁, a₂, b₂`. -/
theorem markedGenerator_hexagonMarking (x : Fin 2 × Fin 2) :
    markedGenerator hexagonMarking x = Hexagon.genMatrix x :=
  Hexagon.extensionRep_of x

/-- It kills the centre. -/
theorem hexagonMarking_centre : hexagonMarking (SurfaceGroupExtension.centre 2) = 1 :=
  Hexagon.extensionRep_centre

/-- It is injective on the surface group, also into `PSL(2, ℝ)`. -/
theorem hexagonMarking_kernel : (Subgroup.center SL(2, ℝ)).comap hexagonMarking =
    Subgroup.zpowers (SurfaceGroupExtension.centre 2) :=
  Hexagon.extensionRep_comap_center

/-- Its image is discrete. -/
theorem discreteTopology_hexagonMarking : DiscreteTopology hexagonMarking.range :=
  Hexagon.discreteTopology_range_extensionRep

/-- Value. The area of the polygon of the example is `4π`, the area of a surface of genus
two. -/
theorem relatorArea_hexagonMarking : relatorArea hexagonMarking UpperHalfPlane.I = 4 * π := by
  obtain ⟨k, hk⟩ := exists_relatorArea_eq hexagonMarking_centre UpperHalfPlane.I
  have hsum : 2 * π < relatorArea hexagonMarking UpperHalfPlane.I ∧
      relatorArea hexagonMarking UpperHalfPlane.I < 6 * π :=
    Hexagon.extensionArea_bounds
  have h1 : (1 : ℝ) < k := by nlinarith [Real.pi_pos, hsum.1]
  have h3 : (k : ℝ) < 3 := by nlinarith [Real.pi_pos, hsum.2]
  have : k = 2 := by
    have h1' : 1 < k := by exact_mod_cast h1
    have h3' : k < 3 := by exact_mod_cast h3
    omega
  rw [hk, this]
  push_cast
  ring

/-- Example. The representation from the hexagon is a point of Teichmüller space. -/
theorem isTeichmullerPoint_hexagonMarking : IsTeichmullerPoint hexagonMarking :=
  ⟨hexagonMarking_centre, hexagonMarking_kernel, discreteTopology_hexagonMarking,
    relatorArea_hexagonMarking ▸ mul_pos (by norm_num) Real.pi_pos⟩

/-- The dilation by `(1 + |t|)²`. -/
def stretch (t : ℝ) : SL(2, ℝ) :=
  ⟨!![1 + |t|, 0; 0, (1 + |t|)⁻¹], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, mul_inv_cancel₀ (by positivity)]⟩

/-- Non-example. Dilating the example by `(1 + |t|)²` keeps the diagonals of all matrices, but it is
no smooth path, since the other entries are not smooth at `0`. -/
theorem not_isSmoothMarkingCurve_stretch :
    ¬ IsSmoothMarkingCurve fun t => (MulAut.conj (stretch t)).toMonoidHom.comp hexagonMarking := by
  intro h
  have e : ∀ t, (markedGenerator ((MulAut.conj (stretch t)).toMonoidHom.comp hexagonMarking)
      (0, 0)).1 0 1 = (1 + |t|) ^ 2 * (305 / 168) := fun t => by
    change (stretch t * markedGenerator hexagonMarking (0, 0) * (stretch t)⁻¹).1 0 1 = _
    rw [markedGenerator_hexagonMarking, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, stretch,
      Matrix.adjugate_fin_two_of, Hexagon.genMatrix]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h1 := ((h.2 (0, 0) 0 1).differentiable (by simp)) 0
  simp only [e] at h1
  refine not_differentiableAt_abs_zero ?_
  have h2 := (((h1.mul_const (168 / 305)).sub_const 1).fun_sub
    (differentiableAt_fun_id.fun_pow 2)).div_const 2
  refine h2.congr_of_eventuallyEq (.of_forall fun t => ?_)
  linear_combination -sq_abs t / 2

/-- The reflection `z ↦ -z̄` acting on `SL(2, ℝ)` by conjugation. -/
def mirror : SL(2, ℝ) →* SL(2, ℝ) where
  toFun a := ⟨!![a.1 0 0, -a.1 0 1; -a.1 1 0, a.1 1 1], by
    rw [Matrix.det_fin_two_of]
    have h : a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0 = 1 :=
      (Matrix.det_fin_two a.1).symm.trans a.2
    linarith⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    refine Subtype.ext ?_
    change !![(a * b).1 0 0, -(a * b).1 0 1; -(a * b).1 1 0, (a * b).1 1 1] =
      !![a.1 0 0, -a.1 0 1; -a.1 1 0, a.1 1 1] * !![b.1 0 0, -b.1 0 1; -b.1 1 0, b.1 1 1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The matrix of a mirrored element. -/
theorem coe_mirror (a : SL(2, ℝ)) :
    (mirror a).1 = !![a.1 0 0, -a.1 0 1; -a.1 1 0, a.1 1 1] :=
  rfl

/-- The mirrored action. -/
theorem mirror_smul (a : SL(2, ℝ)) (p : ℍ) :
    mirror a • UpperHalfPlane.J • p = UpperHalfPlane.J • a • p := by
  ext1
  rw [coe_specialLinearGroup_apply, coe_J_smul, coe_J_smul, coe_specialLinearGroup_apply]
  simp [coe_mirror]
  rw [← neg_div]
  congr 1
  ring

/-- The mirror of a faithful discrete marking is faithful, with discrete image. -/
theorem mirror_hexagonMarking :
    (mirror.comp hexagonMarking) (SurfaceGroupExtension.centre 2) = 1 ∧
      (Subgroup.center SL(2, ℝ)).comap (mirror.comp hexagonMarking) =
        Subgroup.zpowers (SurfaceGroupExtension.centre 2) ∧
      DiscreteTopology (mirror.comp hexagonMarking).range := by
  have hinv : ∀ a, mirror (mirror a) = a := fun a => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_mirror]
  have hcen : ∀ a, mirror a ∈ Subgroup.center SL(2, ℝ) ↔ a ∈ Subgroup.center SL(2, ℝ) := by
    have key : ∀ a ∈ Subgroup.center SL(2, ℝ), mirror a ∈ Subgroup.center SL(2, ℝ) := by
      intro a ha
      refine Subgroup.mem_center_iff.2 fun b => ?_
      rw [← hinv b, ← map_mul, ← map_mul, Subgroup.mem_center_iff.1 ha]
    exact fun a => ⟨fun h => hinv a ▸ key _ h, key a⟩
  refine ⟨by rw [MonoidHom.comp_apply, hexagonMarking_centre, map_one], ?_, ?_⟩
  · rw [← hexagonMarking_kernel]
    ext x
    exact hcen _
  · have hcont : Continuous (mirror : SL(2, ℝ) → SL(2, ℝ)) := by
      refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    have := discreteTopology_hexagonMarking
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1
      (isOpen_discrete ({1} : Set hexagonMarking.range))
    refine discreteTopology_of_nhds _ (U := mirror ⁻¹' U) (hU.preimage hcont) ?_ ?_
    · have h1 : (1 : hexagonMarking.range) ∈ Subtype.val ⁻¹' U := by
        rw [hUeq]; exact Set.mem_singleton _
      rw [Set.mem_preimage, map_one]
      exact h1
    · rintro _ ⟨y, rfl⟩ hy
      have h1 : (⟨hexagonMarking y, y, rfl⟩ : hexagonMarking.range) ∈ Subtype.val ⁻¹' U := by
        simpa [hinv] using hy
      rw [hUeq] at h1
      rw [MonoidHom.comp_apply, show hexagonMarking y = 1 from
        congrArg Subtype.val (Set.mem_singleton_iff.1 h1), map_one]

/-- Non-example. The mirror image of the example has area `-4π`: it reverses the orientation, so
it is no point of Teichmüller space, although it is faithful and discrete. -/
theorem not_isTeichmullerPoint_mirror :
    relatorArea (mirror.comp hexagonMarking) UpperHalfPlane.I = -(4 * π) ∧
      ¬ IsTeichmullerPoint (mirror.comp hexagonMarking) := by
  have h : relatorArea (mirror.comp hexagonMarking) UpperHalfPlane.I = -(4 * π) := by
    rw [relatorArea_eq_of_point mirror_hexagonMarking.1 (UpperHalfPlane.J • UpperHalfPlane.I),
      relatorArea_reflect (h := hexagonMarking) (h' := mirror.comp hexagonMarking)
        (fun y p => mirror_smul (hexagonMarking y) p), relatorArea_hexagonMarking]
  refine ⟨h, fun hh => ?_⟩
  have := hh.2.2.2
  rw [h] at this
  linarith [Real.pi_pos]

/-- The example and its mirror image give different points. -/
theorem not_sameMarkedStructure_mirror :
    ¬ SameMarkedStructure hexagonMarking (mirror.comp hexagonMarking) :=
  fun h => not_isTeichmullerPoint_mirror.2 h.2.1

/-- Values at the generators of genus two, extended by `1` to the third handle: the letters of the
relator are those of genus two and four times `1`. -/
theorem map_surfaceWord_three {G : Type*} [Group G] (f : Fin 2 × Fin 2 → G) :
    (surfaceWord 3).map (fun y => cond y.2 (![f (0, y.1.2), f (1, y.1.2), 1] y.1.1)
      (![f (0, y.1.2), f (1, y.1.2), 1] y.1.1)⁻¹) =
    (surfaceWord 2).map (fun y => cond y.2 (f y.1) (f y.1)⁻¹) ++ List.replicate 4 1 := by
  simp [surfaceWord, List.finRange_succ, List.replicate_succ]

/-- The example of genus two read on a surface of genus three whose third handle is pinched to a
point. -/
def pinchedMarking : SurfaceGroupExtension 3 →* SL(2, ℝ) :=
  (PresentedGroup.toGroup (rels := {FreeGroup.mk (surfaceWord 3)}) (f := fun x =>
    ![Hexagon.genMatrix (0, x.2), Hexagon.genMatrix (1, x.2), 1] x.1) <| by
      rintro r rfl
      have h := Hexagon.genMatrix_relation _ rfl
      rw [FreeGroup.lift_mk] at h ⊢
      rw [map_surfaceWord_three, List.prod_append, h, List.prod_replicate, one_pow, one_mul]).comp
    (SurfaceGroupExtension.toSurfaceGroup 3)

/-- Its values at the generators. -/
theorem markedGenerator_pinchedMarking (x : Fin 3 × Fin 2) : markedGenerator pinchedMarking x =
    ![Hexagon.genMatrix (0, x.2), Hexagon.genMatrix (1, x.2), 1] x.1 := by
  simp [markedGenerator, pinchedMarking, SurfaceGroupExtension.toSurfaceGroup]

/-- The corners of the polygon of the relator are those of the example. -/
theorem relatorVertex_pinchedMarking (p : ℍ) (j : ℕ) :
    relatorVertex pinchedMarking p j = relatorVertex hexagonMarking p j := by
  simp only [relatorVertex_eq, markedGenerator_pinchedMarking, markedGenerator_hexagonMarking]
  rw [map_surfaceWord_three, List.take_append, List.take_replicate, List.prod_append,
    List.prod_replicate, one_pow, mul_one]

/-- Value. The area of the polygon stays that of a surface of genus two. -/
theorem relatorArea_pinchedMarking :
    relatorArea pinchedMarking UpperHalfPlane.I = 4 * π := by
  rw [← relatorArea_hexagonMarking]
  simp only [relatorArea, relatorVertex_pinchedMarking]
  show ∑ j ∈ Finset.range 12, _ = ∑ j ∈ Finset.range 8, _
  have h (j : ℕ) : relatorVertex hexagonMarking UpperHalfPlane.I (8 + j) = UpperHalfPlane.I := by
    rw [relatorVertex_eq, List.take_of_length_le (by simp [surfaceWord]), prod_relator,
      hexagonMarking_centre, one_smul]
  rw [show 12 = 8 + 4 from rfl, Finset.sum_range_add, add_eq_left]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [add_assoc, h, h, geodesicAreaIntegral_of_re_eq rfl]

/-- The image lies in that of the example, so it is discrete. -/
theorem discreteTopology_pinchedMarking : DiscreteTopology pinchedMarking.range := by
  have := discreteTopology_hexagonMarking
  refine DiscreteTopology.of_subset (s := (hexagonMarking.range : Set SL(2, ℝ))) this ?_
  rintro _ ⟨y, rfl⟩
  refine (Subgroup.closure_le (hexagonMarking.range.comap pinchedMarking)).2 ?_
    (PresentedGroup.closure_range_of (surfaceExtensionRels 3) ▸ Subgroup.mem_top y)
  rintro _ ⟨_ | ⟨i, j⟩, rfl⟩
  · exact ⟨1, by simp [pinchedMarking, SurfaceGroupExtension.toSurfaceGroup]⟩
  · have h (x) : Hexagon.genMatrix x ∈ hexagonMarking.range :=
      ⟨_, markedGenerator_hexagonMarking x⟩
    change markedGenerator pinchedMarking (i, j) ∈ hexagonMarking.range
    rw [markedGenerator_pinchedMarking]
    fin_cases i
    exacts [h _, h _, one_mem _]

/-- Non-example. With a handle pinched the marking is still discrete, of positive area, but it is
not injective, so it is no point of Teichmüller space. -/
theorem not_isTeichmullerPoint_pinchedMarking : ¬ IsTeichmullerPoint pinchedMarking := by
  intro h
  have h1 : PresentedGroup.of (some (2, 0)) ∈
      Subgroup.zpowers (SurfaceGroupExtension.centre 3) := by
    rw [← h.2.1, Subgroup.mem_comap]
    change markedGenerator pinchedMarking (2, 0) ∈ Subgroup.center SL(2, ℝ)
    rw [markedGenerator_pinchedMarking]
    exact one_mem _
  let f : SurfaceGroupExtension 3 →* Multiplicative ℤ := PresentedGroup.toGroup
    (f := fun o => if o = some (2, 0) then Multiplicative.ofAdd 1 else 1) <| by
      rintro r (rfl | ⟨x, rfl⟩)
      · simp [surfaceWord, List.finRange_succ]
      · simp
  obtain ⟨k, hk⟩ := h1
  have := congrArg f hk
  simp only [map_zpow, f, SurfaceGroupExtension.centre, PresentedGroup.toGroup.of, reduceCtorEq,
    if_false, if_true, one_zpow] at this
  exact absurd this (by decide)

/-! ### Periods of twisted harmonic forms -/

/-- Three points of the upper half-plane lie in one disc inside it. -/
theorem exists_ball {a b c : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) (hc : 0 < c.im) :
    ∃ R : ℝ, a ∈ Metric.ball (R * Complex.I) R ∧ b ∈ Metric.ball (R * Complex.I) R ∧
      c ∈ Metric.ball (R * Complex.I) R ∧ Metric.ball (R * Complex.I) R ⊆ {z | 0 < z.im} := by
  set R := Complex.normSq a / a.im + Complex.normSq b / b.im + Complex.normSq c / c.im + 1 with hR
  have ha' : 0 ≤ Complex.normSq a / a.im := div_nonneg (Complex.normSq_nonneg _) ha.le
  have hb' : 0 ≤ Complex.normSq b / b.im := div_nonneg (Complex.normSq_nonneg _) hb.le
  have hc' : 0 ≤ Complex.normSq c / c.im := div_nonneg (Complex.normSq_nonneg _) hc.le
  have hmem : ∀ z : ℂ, 0 < z.im → Complex.normSq z / z.im < 2 * R →
      z ∈ Metric.ball (R * Complex.I) R := by
    intro z hz h
    rw [div_lt_iff₀ hz, Complex.normSq_apply] at h
    rw [Metric.mem_ball, Complex.dist_eq, ← abs_norm, ← Real.sqrt_sq_eq_abs,
      Real.sqrt_lt (sq_nonneg _) (by linarith), Complex.sq_norm, Complex.normSq_apply]
    simp
    nlinarith
  refine ⟨R, hmem a ha (by linarith), hmem b hb (by linarith), hmem c hc (by linarith),
    fun z hz => ?_⟩
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  have := (Complex.abs_im_le_norm (z - R * Complex.I)).trans_lt hz
  simp [abs_lt] at this
  exact this.1

/-- A segment in the upper half-plane stays in it. -/
theorem im_segment_pos {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < (a + t * (b - a)).im := by
  simp
  nlinarith [ht.1, ht.2, mul_nonneg ht.1 hb.le, mul_nonneg (sub_nonneg.2 ht.2) ha.le]

/-- The integral of a complex derivative along a segment. -/
theorem integral_segment {φ F : ℂ → ℂ} {a b : ℂ}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (φ (a + t * (b - a))) (a + t * (b - a)))
    (hφ : ContinuousOn (fun t : ℝ => φ (a + t * (b - a))) (Set.Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, (b - a) * φ (a + t * (b - a)) = F b - F a := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => F (a + t * (b - a)))]
  · simp
  · intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt (fun s : ℝ => a + s * (b - a)) (b - a) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).mul_const (b - a)).const_add a
    have := (hF t ht).comp t h1
    rw [mul_comm] at this
    exact this
  · exact (continuousOn_const.mul hφ).intervalIntegrable_of_Icc zero_le_one

/-- A function that is holomorphic in the upper half-plane has a primitive there. -/
theorem exists_primitive {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ {z | 0 < z.im}) :
    ∃ F : ℂ → ℂ, ∀ z : ℂ, 0 < z.im → HasDerivAt F (φ z) z := by
  have hI : (0 : ℝ) < Complex.I.im := by simp
  refine ⟨fun w => ∫ t in (0 : ℝ)..1, (w - Complex.I) * φ (Complex.I + t * (w - Complex.I)),
    fun z hz => ?_⟩
  obtain ⟨R, hIR, hzR, -, hsub⟩ := exists_ball hI hz hz
  obtain ⟨G, hG⟩ := (hφ.mono hsub).isExactOn_ball
  have hev : ∀ w ∈ Metric.ball ((R : ℂ) * Complex.I) R,
      (∫ t in (0 : ℝ)..1, (w - Complex.I) * φ (Complex.I + t * (w - Complex.I))) =
        G w - G Complex.I := by
    intro w hw
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.I + (t : ℂ) * (w - Complex.I) ∈
        Metric.ball ((R : ℂ) * Complex.I) R := fun t ht => by
      simpa [Complex.real_smul] using
        (convex_ball _ R).add_smul_sub_mem hIR hw ht
    exact integral_segment (fun t ht => hG _ (hmem t ht))
      ((hφ.mono hsub).continuousOn.comp (by fun_prop) hmem)
  exact ((hG z hzR).sub_const (G Complex.I)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzR) hev)

/-- The period along a segment is computed by primitives of the entries. -/
theorem segmentPeriod_eq {n : ℕ} {f F : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ i j, DifferentiableOn ℂ (fun z => f z i j) {z | 0 < z.im})
    (hF : ∀ i j (z : ℂ), 0 < z.im → HasDerivAt (fun u => F u i j) (f z i j) z) {a b : ℂ}
    (ha : 0 < a.im) (hb : 0 < b.im) :
    segmentPeriod f a b = (F b - F a) - star (F b - F a) := by
  ext i j
  have hc : ∀ k l, ContinuousOn (fun t : ℝ => (b - a) * f (a + t * (b - a)) k l) (Set.Icc 0 1) :=
    fun k l => continuousOn_const.mul
      ((hf k l).continuousOn.comp (by fun_prop) fun t ht => im_segment_pos ha hb ht)
  have hi : ∀ k l, IntervalIntegrable (fun t : ℝ => (b - a) * f (a + t * (b - a)) k l)
      MeasureTheory.volume 0 1 := fun k l => (hc k l).intervalIntegrable_of_Icc zero_le_one
  have hi' : IntervalIntegrable (fun t : ℝ => conj ((b - a) * f (a + t * (b - a)) j i))
      MeasureTheory.volume 0 1 :=
    (Complex.continuous_conj.comp_continuousOn (hc j i)).intervalIntegrable_of_Icc zero_le_one
  have e : ∀ k l, ∫ t in (0 : ℝ)..1, (b - a) * f (a + t * (b - a)) k l = F b k l - F a k l :=
    fun k l => integral_segment (φ := fun z => f z k l) (F := fun z => F z k l)
      (fun t ht => hF k l _ (im_segment_pos ha hb ht))
      ((hf k l).continuousOn.comp (by fun_prop) fun t ht => im_segment_pos ha hb ht)
  simp only [segmentPeriod, harmonicForm, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.star_apply, smul_eq_mul, RCLike.star_def]
  rw [intervalIntegral.integral_sub (hi i j) hi']
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_conj, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one, e, e, map_sub]

/-- Value. Along any segment, also one that is not horizontal, the period of the form of a
constant `A` is `vA - (vA)*`, where `v` is the vector of the segment. -/
theorem segmentPeriod_const {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (a b : ℂ) :
    segmentPeriod (fun _ => A) a b = (b - a) • A - star ((b - a) • A) := by
  ext i j
  simp [segmentPeriod, harmonicForm]

/-- Property. Periods along segments add up: they depend only on the ends of a path. -/
theorem segmentPeriod_add {n : ℕ} {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ i j, DifferentiableOn ℂ (fun z => f z i j) {z | 0 < z.im}) {a b c : ℂ}
    (ha : 0 < a.im) (hb : 0 < b.im) (hc : 0 < c.im) :
    segmentPeriod f a b + segmentPeriod f b c = segmentPeriod f a c := by
  choose F hF using fun i j => exists_primitive (hf i j)
  let G : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => Matrix.of fun i j => F i j z
  rw [segmentPeriod_eq (F := G) hf hF ha hb, segmentPeriod_eq (F := G) hf hF hb hc,
    segmentPeriod_eq (F := G) hf hF ha hc]
  simp only [star_sub]
  abel

variable {n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
  {f : ℂ → Matrix (Fin n) (Fin n) ℂ}

/-- The translate of a segment by a generator has the conjugated period. -/
theorem segmentPeriod_smul (hf : IsAdjointDifferential h ρ f) (x : Fin g × Fin 2) (a b : ℍ) :
    segmentPeriod f (markedGenerator h x • a : ℍ) (markedGenerator h x • b : ℍ) =
      ρ.holonomy (FreeGroup.of x) * segmentPeriod f a b *
        star (ρ.holonomy (FreeGroup.of x)) := by
  set M := markedGenerator h x
  set A := ρ.holonomy (FreeGroup.of x)
  choose F hF using fun i j => exists_primitive (hf.1 i j)
  let G : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => Matrix.of fun i j => F i j z
  set m : ℂ → ℂ := fun u =>
    ((M.1 0 0 : ℂ) * u + M.1 0 1) / ((M.1 1 0 : ℂ) * u + M.1 1 1) with hm
  have hsmul : ∀ u : ℍ, ((M • u : ℍ) : ℂ) = m u := fun u => by
    rw [coe_specialLinearGroup_apply]; simp [hm]
  have hderiv : ∀ u : ℍ, HasDerivAt m ((automorphyFactor M u ^ 2)⁻¹) u := by
    intro u
    have hne : (M.1 1 0 : ℂ) * u + M.1 1 1 ≠ 0 := by
      simpa [denom] using denom_ne_zero (Matrix.SpecialLinearGroup.toGL M) u
    have hdet : (M.1 0 0 : ℂ) * M.1 1 1 - (M.1 0 1 : ℂ) * M.1 1 0 = 1 := by
      exact_mod_cast (Matrix.det_fin_two M.1).symm.trans M.2
    refine ((((hasDerivAt_id (u : ℂ)).const_mul _).add_const _).div
      (((hasDerivAt_id (u : ℂ)).const_mul _).add_const _) hne).congr_deriv ?_
    simp only [id_eq, mul_one, automorphyFactor]
    rw [eq_comm, inv_eq_one_div, ← hdet]
    congr 1
    ring
  have hzero : ∀ i j (u : ℍ),
      HasDerivAt (fun z => G (m z) i j - (A * G z * star A) i j) 0 u := by
    intro i j u
    have hR : HasDerivAt (fun z => (A * G z * star A) i j) ((A * f u * star A) i j) u := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ =>
        (((hF l k (u : ℂ) u.im_pos).const_mul (A i l)).mul_const _)
    have hL : HasDerivAt (fun z => G (m z) i j) (f (m u) i j * (automorphyFactor M u ^ 2)⁻¹) u :=
      (hF i j (m u) (by rw [← hsmul]; exact (M • u).im_pos)).comp _ (hderiv u)
    refine (hL.sub hR).congr_deriv ?_
    rw [← hf.2.2 x u, ← hsmul, Matrix.smul_apply, smul_eq_mul, mul_comm, sub_self]
  have hconst : G (m b) - A * G b * star A = G (m a) - A * G a * star A := by
    ext i j
    exact (convex_halfSpace_im_gt 0).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (f := fun z => G (m z) i j - (A * G z * star A) i j)
      (fun z hz => (hzero i j ⟨z, hz⟩).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_eq_fderiv
          ((isOpen_lt continuous_const Complex.continuous_im).uniqueDiffWithinAt hz)
          (hzero i j ⟨z, hz⟩).differentiableAt]
        ext
        simp [(hzero i j ⟨z, hz⟩).deriv])
      b.im_pos a.im_pos
  have hD : G (M • b : ℍ) - G (M • a : ℍ) = A * (G b - G a) * star A := by
    rw [hsmul, hsmul, mul_sub, sub_mul, sub_eq_sub_iff_sub_eq_sub, hconst]
  rw [segmentPeriod_eq (F := G) hf.1 hF (M • a).im_pos (M • b).im_pos, hD,
    segmentPeriod_eq (F := G) hf.1 hF a.im_pos b.im_pos]
  simp only [star_mul, star_sub, star_star, mul_sub, sub_mul, mul_assoc]

/-- Property. The periods are a cocycle for the adjoint action: along `x y` the period is that
along `x` plus the conjugate of that along `y`. -/
theorem harmonicPeriod_mul (hh : IsTeichmullerPoint h) (hf : IsAdjointDifferential h ρ f)
    (x : Fin g × Fin 2)
    (y : SurfaceGroupExtension g) :
    harmonicPeriod h hh hf (PresentedGroup.of (some x) * y) =
      harmonicPeriod h hh hf (PresentedGroup.of (some x)) +
        ρ.holonomy (FreeGroup.of x) * harmonicPeriod h hh hf y *
          star (ρ.holonomy (FreeGroup.of x)) := by
  simp only [harmonicPeriod, map_mul, mul_smul]
  rw [← markedGenerator, ← UpperHalfPlane.coe_I, ← segmentPeriod_smul hf]
  exact (segmentPeriod_add hf.1 UpperHalfPlane.I.im_pos
    (markedGenerator h x • UpperHalfPlane.I).im_pos
    (markedGenerator h x • h y • UpperHalfPlane.I).im_pos).symm

/-- Property. Another base point `p` changes the periods by a coboundary, so that the class of
the cocycle does not depend on it. -/
theorem segmentPeriod_base_point (hh : IsTeichmullerPoint h) (hf : IsAdjointDifferential h ρ f)
    (x : Fin g × Fin 2) (p : ℍ) :
    segmentPeriod f p (markedGenerator h x • p : ℍ) =
      harmonicPeriod h hh hf (PresentedGroup.of (some x)) +
        (ρ.holonomy (FreeGroup.of x) * segmentPeriod f Complex.I p *
            star (ρ.holonomy (FreeGroup.of x)) - segmentPeriod f Complex.I p) := by
  rw [← UpperHalfPlane.coe_I, ← segmentPeriod_smul hf, harmonicPeriod, ← markedGenerator,
    ← UpperHalfPlane.coe_I, add_sub, eq_sub_iff_add_eq, add_comm _ (segmentPeriod f _ (p : ℂ)),
    segmentPeriod_add hf.1 UpperHalfPlane.I.im_pos p.im_pos (markedGenerator h x • p).im_pos,
    segmentPeriod_add hf.1 UpperHalfPlane.I.im_pos
      (markedGenerator h x • UpperHalfPlane.I).im_pos (markedGenerator h x • p).im_pos]

/-- Property. The rotation `f dz ↦ √-1 f dz` of the harmonic forms, made twice, negates the
periods. -/
theorem harmonicPeriod_rotate_rotate (hh : IsTeichmullerPoint h) (hf : IsAdjointDifferential h ρ f)
    (y : SurfaceGroupExtension g) :
    harmonicPeriod h hh ((hf.const_smul Complex.I).const_smul Complex.I) y =
      -harmonicPeriod h hh hf y := by
  have e : ∀ z v, harmonicForm (fun z => Complex.I • Complex.I • f z) z v =
      -harmonicForm f z v := fun z v => by
    simp [harmonicForm, smul_smul, sub_eq_add_neg, add_comm]
  ext i j
  simp [harmonicPeriod, segmentPeriod, e]

/-- Property. Along an element that acts trivially the period vanishes. -/
theorem harmonicPeriod_eq_zero (hh : IsTeichmullerPoint h) (hf : IsAdjointDifferential h ρ f) {y : SurfaceGroupExtension g}
    (hy : h y = 1) : harmonicPeriod h hh hf y = 0 := by
  ext i j
  simp [harmonicPeriod, segmentPeriod, harmonicForm, hy]

/-- Property. The integrals from `i` to its translates have values in the skew-Hermitian matrices of trace
zero, for any homomorphism to `SL(2, ℝ)`. -/
theorem segmentPeriod_skewHermitian (hf : IsAdjointDifferential h ρ f)
    (y : SurfaceGroupExtension g) :
    star (segmentPeriod f Complex.I ((h y • UpperHalfPlane.I : ℍ) : ℂ)) =
        -segmentPeriod f Complex.I ((h y • UpperHalfPlane.I : ℍ) : ℂ) ∧
      Matrix.trace (segmentPeriod f Complex.I ((h y • UpperHalfPlane.I : ℍ) : ℂ)) = 0 := by
  choose F hF using fun i j => exists_primitive (hf.1 i j)
  let G : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => Matrix.of fun i j => F i j z
  have hI : (0 : ℝ) < Complex.I.im := by simp
  have key : ∀ w : ℍ, Matrix.trace (G w) = Matrix.trace (G Complex.I) := fun w =>
    (convex_halfSpace_im_gt 0).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (f := fun z => Matrix.trace (G z))
      (fun z hz => (HasDerivAt.fun_sum fun k _ => hF k k z hz).differentiableAt
        |>.differentiableWithinAt)
      (fun z hz => by
        have h0 : HasDerivAt (fun u => Matrix.trace (G u)) 0 z :=
          (HasDerivAt.fun_sum fun k _ => hF k k z hz).congr_deriv (hf.2.1 ⟨z, hz⟩)
        rw [fderivWithin_eq_fderiv
          ((isOpen_lt continuous_const Complex.continuous_im).uniqueDiffWithinAt hz)
          h0.differentiableAt]
        ext
        simp [h0.deriv])
      w.im_pos hI
  rw [segmentPeriod_eq (F := G) hf.1 hF hI (h y • UpperHalfPlane.I).im_pos]
  refine ⟨by simp only [star_sub, star_star, neg_sub], ?_⟩
  rw [Matrix.trace_sub, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Matrix.trace_sub,
    key, sub_self, star_zero, sub_zero]

/-- Property. The periods take values in the skew-Hermitian matrices of trace zero. -/
theorem harmonicPeriod_skewHermitian (hh : IsTeichmullerPoint h)
    (hf : IsAdjointDifferential h ρ f) (y : SurfaceGroupExtension g) :
    star (harmonicPeriod h hh hf y) = -harmonicPeriod h hh hf y ∧
      Matrix.trace (harmonicPeriod h hh hf y) = 0 :=
  segmentPeriod_skewHermitian hf y

/-- The zero form is a twisted form for every marking and representation. -/
theorem isAdjointDifferential_zero (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (ρ : IrreducibleRep g n d) : IsAdjointDifferential h ρ fun _ => 0 :=
  ⟨fun _ _ => differentiableOn_const 0, fun _ => Matrix.trace_zero _ _,
    fun _ _ => by simp⟩

/-- Example. At the hexagon's point of Teichmüller space the zero form has zero periods. -/
theorem harmonicPeriod_hexagonMarking_zero (ρ : IrreducibleRep 2 2 1)
    (y : SurfaceGroupExtension 2) :
    harmonicPeriod hexagonMarking isTeichmullerPoint_hexagonMarking
      (isAdjointDifferential_zero hexagonMarking ρ) y = 0 := by
  ext i j
  simp [harmonicPeriod, segmentPeriod, harmonicForm]

/-- Property. The period is the change of a primitive of `f` from `i` to its translate, less the
adjoint of that change: the class of `f dz` minus that of its adjoint. -/
theorem harmonicPeriod_eq_primitive (hh : IsTeichmullerPoint h)
    (hf : IsAdjointDifferential h ρ f) (G : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hG : ∀ i j (z : ℂ), 0 < z.im → HasDerivAt (fun u => G u i j) (f z i j) z)
    (y : SurfaceGroupExtension g) :
    harmonicPeriod h hh hf y =
      (G (h y • UpperHalfPlane.I : ℍ) - G Complex.I) -
        star (G (h y • UpperHalfPlane.I : ℍ) - G Complex.I) :=
  segmentPeriod_eq hf.1 hG (by simp) (h y • UpperHalfPlane.I).im_pos

/-- Property. The periods at the central generator vanish. -/
theorem harmonicPeriod_centre (hh : IsTeichmullerPoint h) (hf : IsAdjointDifferential h ρ f) :
    harmonicPeriod h hh hf (SurfaceGroupExtension.centre g) = 0 :=
  harmonicPeriod_eq_zero hh hf hh.1

/-- The squared Hilbert–Schmidt norm of a matrix. -/
def normSqMatrix (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (A i j)

/-- It is the real trace of `A A*`. -/
theorem normSqMatrix_eq (A : Matrix (Fin n) (Fin n) ℂ) :
    normSqMatrix A = (Matrix.trace (A * star A)).re := by
  simp [normSqMatrix, Matrix.trace, Matrix.mul_apply, Matrix.star_apply, Complex.mul_conj]

/-- It is invariant under conjugation by the values of a representation. -/
theorem normSqMatrix_conj (ρ : IrreducibleRep g n d) (w : FreeGroup (Fin g × Fin 2))
    (A : Matrix (Fin n) (Fin n) ℂ) :
    normSqMatrix (ρ.holonomy w * A * star (ρ.holonomy w)) = normSqMatrix A := by
  have h1 : star (ρ.holonomy w) * ρ.holonomy w = 1 :=
    mul_eq_one_comm.1 (ρ.holonomy_mul_star w)
  have h2 : ρ.holonomy w * A * star (ρ.holonomy w) *
      star (ρ.holonomy w * A * star (ρ.holonomy w)) =
      ρ.holonomy w * (A * star A) * star (ρ.holonomy w) := by
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star (ρ.holonomy w)) (ρ.holonomy w), h1, one_mul]
  rw [normSqMatrix_eq, normSqMatrix_eq, h2, Matrix.trace_mul_cycle, h1, one_mul]

/-- Property. A class of a harmonic form vanishes only for the zero form: where the marked group
moves every point into one compact set, a twisted form all whose periods at the generators vanish is
zero, by the maximum principle for the norm of the integral from `i`. -/
theorem eq_zero_of_harmonicPeriod_eq_zero (hh : IsTeichmullerPoint h)
    (hf : IsAdjointDifferential h ρ f) {K : Set ℍ} (hK : IsCompact K)
    (hcover : ∀ z : ℍ, ∃ y, h y • z ∈ K)
    (hzero : ∀ x, harmonicPeriod h hh hf (PresentedGroup.of (some x)) = 0) (z : ℍ) :
    f z = 0 := by
  choose F hF using fun i j => exists_primitive (hf.1 i j)
  let D : ℂ → Matrix (Fin n) (Fin n) ℂ := fun u => Matrix.of fun i j => F i j u - F i j Complex.I
  let Φ : ℂ → Matrix (Fin n) (Fin n) ℂ := fun u => D u - star (D u)
  have hΦ : ∀ w : ℍ, segmentPeriod f Complex.I w = Φ w := fun w => by
    rw [segmentPeriod_eq (F := fun u => Matrix.of fun i j => F i j u) hf.1 hF (by simp) w.im_pos]
    rfl
  have hgen : ∀ x (w : ℍ),
      normSqMatrix (Φ (markedGenerator h x • w : ℍ)) = normSqMatrix (Φ w) := by
    intro x w
    have e : segmentPeriod f Complex.I (markedGenerator h x • UpperHalfPlane.I : ℍ) = 0 := hzero x
    have hadd := segmentPeriod_add hf.1 UpperHalfPlane.I.im_pos
      (markedGenerator h x • UpperHalfPlane.I).im_pos (markedGenerator h x • w).im_pos
    rw [segmentPeriod_smul hf, UpperHalfPlane.coe_I, e, zero_add, hΦ, hΦ] at hadd
    rw [← hadd, normSqMatrix_conj]
  have hinv : ∀ y (w : ℍ), normSqMatrix (Φ (h y • w : ℍ)) = normSqMatrix (Φ w) := by
    intro y
    induction y using PresentedGroup.induction_on with
    | _ v =>
      induction v using FreeGroup.induction_on with
      | C1 => intro w; simp
      | of o =>
        intro w
        rcases o with _ | x
        · have e : h (PresentedGroup.of none) = 1 := hh.1
          simp only [PresentedGroup.of] at e
          rw [e, one_smul]
        · exact hgen x w
      | inv_of o ho =>
        intro w
        have e := ho (h (PresentedGroup.mk _ (FreeGroup.of o)⁻¹) • w)
        rw [map_inv, map_inv, smul_inv_smul] at e
        rw [map_inv, map_inv]
        exact e.symm
      | mul u v hu hv =>
        intro w
        rw [map_mul, map_mul, mul_smul, hu, hv]
  have hcont : Continuous fun w : ℍ => normSqMatrix (Φ w) := by
    have hc : ∀ i j, Continuous fun w : ℍ => F i j w := fun i j =>
      continuous_iff_continuousAt.2 fun w =>
        (hF i j w w.im_pos).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      Complex.continuous_normSq.comp ?_
    simp only [Φ, D, Matrix.sub_apply, Matrix.star_apply, Matrix.of_apply, RCLike.star_def]
    exact ((hc i j).sub continuous_const).sub
      (Complex.continuous_conj.comp ((hc j i).sub continuous_const))
  obtain ⟨y₁, hy₁⟩ := hcover UpperHalfPlane.I
  obtain ⟨z₀, -, hmax⟩ := hK.exists_isMaxOn ⟨_, hy₁⟩ hcont.continuousOn
  have hle : ∀ w : ℍ, normSqMatrix (Φ w) ≤ normSqMatrix (Φ z₀) := fun w => by
    obtain ⟨y, hy⟩ := hcover w
    exact (hinv y w).symm.trans_le (hmax hy)
  set A := Φ z₀ with hA
  let q : ℂ → ℂ := fun u => Matrix.trace (D u * star A)
  have hq : ∀ u, (Matrix.trace (Φ u * star A)).re = 2 * (q u).re := fun u => by
    have hAs : star A = -A := by simp [hA, Φ]
    have e : Matrix.trace (star (D u) * star A) = conj (Matrix.trace (D u * A)) := by
      rw [← star_mul, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose,
        Matrix.trace_mul_comm, RCLike.star_def]
    simp only [q, Φ, sub_mul, Matrix.trace_sub, e, Complex.sub_re, Complex.conj_re]
    rw [hAs, mul_neg, Matrix.trace_neg, Complex.neg_re]
    ring
  have hexp : ∀ B : Matrix (Fin n) (Fin n) ℂ, normSqMatrix (B - A) =
      normSqMatrix B + normSqMatrix A - 2 * (Matrix.trace (B * star A)).re := fun B => by
    have e : (Matrix.trace (A * star B)).re = (Matrix.trace (B * star A)).re := by
      rw [show A * star B = star (B * star A) by rw [star_mul, star_star],
        Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re]
    simp only [normSqMatrix_eq, star_sub, mul_sub, sub_mul, Matrix.trace_sub, Complex.sub_re, e]
    ring
  have hnonneg : ∀ B : Matrix (Fin n) (Fin n) ℂ, 0 ≤ normSqMatrix B := fun B =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hqA : (Matrix.trace (A * star A)).re = normSqMatrix A := (normSqMatrix_eq A).symm
  have hqd : DifferentiableOn ℂ (fun u => Complex.exp (q u)) {u | 0 < u.im} := fun u hu => by
    have e : q = fun u => ∑ i, ∑ j, (F i j u - F i j Complex.I) * star A j i := by
      funext u
      simp [q, D, Matrix.trace, Matrix.mul_apply]
    rw [e]
    exact (DifferentiableAt.cexp (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum
      fun j _ => ((hF i j u hu).differentiableAt.sub_const _).mul_const _)).differentiableWithinAt
  have hqmax : IsMaxOn (norm ∘ fun u => Complex.exp (q u)) {u | 0 < u.im} z₀ := fun u hu => by
    simp only [Set.mem_ofPred_eq, Function.comp_apply, Complex.norm_exp, Real.exp_le_exp]
    have h1 : 2 * (q z₀).re = normSqMatrix A := (hq z₀).symm.trans hqA
    have h2 := hexp (Φ u)
    rw [hq u] at h2
    linarith [hnonneg (Φ u - A), hle ⟨u, hu⟩]
  have hconst : ∀ w : ℍ, Φ w = A := fun w => by
    have e := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (convex_halfSpace_im_gt 0).isPreconnected (isOpen_lt continuous_const Complex.continuous_im)
      hqd z₀.im_pos hqmax w.im_pos
    simp only [Function.comp_apply, Function.const_apply, Complex.norm_exp, Real.exp_eq_exp] at e
    have h1 := hexp (Φ w)
    rw [hq w, e, (hq z₀).symm.trans hqA] at h1
    have h2 : normSqMatrix (Φ w - A) = 0 :=
      le_antisymm (by linarith [hle w]) (hnonneg _)
    ext i j
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Complex.normSq_nonneg ((Φ w - A) i j)).1 h2 i (Finset.mem_univ i)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Complex.normSq_nonneg ((Φ w - A) i j)).1 h3 j (Finset.mem_univ j)
    exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 h4)
  have hsym : ∀ i j (w : ℂ), 0 < w.im → D w i j = conj (D w j i) := fun i j w hw => by
    have h0 : Φ Complex.I = 0 := by ext k l; simp [Φ, D]
    have e : Φ w = 0 := (hconst ⟨w, hw⟩).trans ((hconst UpperHalfPlane.I).symm.trans h0)
    exact sub_eq_zero.1 (congrFun (congrFun e i) j)
  ext i j
  have hdF : ∀ k l, HasDerivAt (fun u => D u k l) (f z k l) z := fun k l =>
    (hF k l z z.im_pos).sub_const _
  have h1 := ((hdF i j).hasFDerivAt.restrictScalars ℝ)
  have h2 : HasFDerivAt (fun u => conj (D u j i))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((ContinuousLinearMap.toSpanSingleton ℂ
        (f z j i)).restrictScalars ℝ)) (z : ℂ) :=
    Complex.conjCLE.hasFDerivAt.comp _ ((hdF j i).hasFDerivAt.restrictScalars ℝ)
  have heq := h1.unique (h2.congr_of_eventuallyEq (Filter.eventually_of_mem
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos)
    fun u hu => hsym i j u hu))
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) heq
  have e2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) heq
  simp at e1 e2
  rw [← e1] at e2
  simp only [Matrix.zero_apply]
  have : 2 * Complex.I * f z i j = 0 := by linear_combination e2
  simpa using this

/-- Property at the example. At the point of Teichmüller space of the hexagon a harmonic form
whose class has all periods zero at `a₁, b₁, a₂, b₂` is zero. -/
theorem eq_zero_of_harmonicPeriod_hexagonMarking {ρ : IrreducibleRep 2 n d}
    {f : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential hexagonMarking ρ f)
    (hzero : ∀ x, harmonicPeriod hexagonMarking isTeichmullerPoint_hexagonMarking hf
      (PresentedGroup.of (some x)) = 0) (z : ℍ) : f z = 0 := by
  obtain ⟨K, hK, hcover⟩ := Hexagon.exists_isCompact_cover
  exact eq_zero_of_harmonicPeriod_eq_zero isTeichmullerPoint_hexagonMarking hf hK hcover hzero z

/-- The dilation `z ↦ 4z`. -/
def dilation : SL(2, ℝ) :=
  ⟨!![2, 0; 0, 1 / 2], by simp [Matrix.det_fin_two]⟩

/-- The exponent `π√-1 / log 4`, for which `4` has the power `-1`. -/
def exponent : ℂ :=
  (π : ℂ) * Complex.I / (Real.log 4 : ℂ)

/-- A diagonal twisted one-form on an annulus: `z ^ (exponent - 1) diag(1, -1)`. -/
def annulusForm (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp ((exponent - 1) * Complex.log z) • !![1, 0; 0, -1]

/-- A representation with quaternion values on the first handle. -/
def quaternionRep : IrreducibleRep 2 2 1 :=
  ⟨⟨Deformation.deformationValue 0 0, Deformation.deformationValue_mem 0 0⟩,
    Deformation.deformationValue_irreducible 0 0⟩

/-- When `b₁` acts by the dilation and the other generators trivially, the form is a twisted
one-form for the quaternion representation. -/
theorem isAdjointDifferential_annulusForm {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hv : ∀ x, markedGenerator h x = if x = (0, 1) then dilation else 1) :
    IsAdjointDifferential h quaternionRep annulusForm := by
  refine ⟨fun i j z hz => ?_, fun z => by simp [annulusForm, Matrix.trace_fin_two], fun x z => ?_⟩
  · have hs : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt hz))
    have := (((Complex.hasDerivAt_log hs).const_mul (exponent - 1)).cexp.mul_const
      ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) i j)).differentiableAt
    simpa [annulusForm] using this.differentiableWithinAt
  · have hlog : Complex.log ((dilation • z : ℍ) : ℂ) = (Real.log 4 : ℂ) + Complex.log z := by
      rw [coe_specialLinearGroup_apply, ← Complex.log_ofReal_mul (by norm_num) (ne_zero z)]
      congr 1
      simp [dilation]
      ring
    have h4 : Complex.exp ((exponent - 1) * (Real.log 4 : ℂ)) = -1 / 4 := by
      have hne : (Real.log 4 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.log_pos (by norm_num)).ne'
      rw [sub_mul, one_mul, Complex.exp_sub, exponent, div_mul_cancel₀ _ hne,
        Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
      norm_num
    have h5 : Complex.exp ((exponent - 1) * Complex.log ((dilation • z : ℍ) : ℂ)) =
        -1 / 4 * Complex.exp ((exponent - 1) * Complex.log z) := by
      rw [hlog, mul_add, Complex.exp_add, h4]
    have h10 : dilation.1 1 0 = 0 := rfl
    have h11 : dilation.1 1 1 = 1 / 2 := rfl
    obtain ⟨i, v⟩ := x
    rw [hv]
    fin_cases i <;> fin_cases v <;> ext k l <;> fin_cases k <;> fin_cases l <;>
      simp [automorphyFactor, quaternionRep, IrreducibleRep.holonomy, annulusForm,
        Deformation.deformationValue, Deformation.quatI, Deformation.quatJ,
        Deformation.diagonalPhase, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
        Fin.sum_univ_two, h5, h10, h11]
    all_goals ring_nf
    all_goals simp

/-- Example and value at a hyperbolic generator: there is a non-zero twisted form whose period
along `b₁`, which acts by `z ↦ 4z`, is `4√-1 (log 4 / π) exp(-π² / (2 log 4))` in the first
entry. -/
theorem exists_segmentPeriod_value :
    ∃ (h : SurfaceGroupExtension 2 →* SL(2, ℝ)) (hf : IsAdjointDifferential h quaternionRep
        annulusForm), markedGenerator h (0, 1) = dilation ∧
      annulusForm Complex.I ≠ 0 ∧
      segmentPeriod annulusForm Complex.I
          ((markedGenerator h (0, 0) • UpperHalfPlane.I : ℍ) : ℂ) = 0 ∧
      segmentPeriod annulusForm Complex.I
          ((markedGenerator h (0, 1) • UpperHalfPlane.I : ℍ) : ℂ) 0 0 =
        4 * Complex.I * ((Real.log 4 / π * Real.exp (-π ^ 2 / (2 * Real.log 4)) : ℝ) : ℂ) := by
  obtain ⟨h, -, hv⟩ := exists_extensionHom_of_commute (g := 2)
    (fun x => if x = (0, 1) then dilation else 1) fun x y => by split_ifs <;> simp
  have hf := isAdjointDifferential_annulusForm hv
  refine ⟨h, hf, by simpa [markedGenerator] using hv (0, 1), ?_, ?_, ?_⟩
  rotate_left
  · ext i j
    simp [markedGenerator, hv, segmentPeriod, harmonicForm]
  rotate_left
  · intro e
    have := congrFun (congrFun e 0) 0
    simp [annulusForm] at this
  have hL : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hLne : (Real.log 4 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
  have hβ : exponent ≠ 0 :=
    div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero) hLne
  let G : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z =>
    (Complex.exp (exponent * Complex.log z) / exponent) • !![1, 0; 0, -1]
  have hF : ∀ i j (z : ℂ), 0 < z.im → HasDerivAt (fun u => G u i j) (annulusForm z i j) z := by
    intro i j z hz
    have hs : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr hz.ne')
    have hz0 : z ≠ 0 := fun e => by simp [e] at hz
    refine ((((Complex.hasDerivAt_log hs).const_mul exponent).cexp.div_const exponent).mul_const
      ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) i j)).congr_deriv ?_
    simp only [annulusForm, Matrix.smul_apply, smul_eq_mul, sub_mul, one_mul, Complex.exp_sub,
      Complex.exp_log hz0]
    field_simp
  have hd : ((h (PresentedGroup.of (some (0, 1))) • UpperHalfPlane.I : ℍ) : ℂ) = 4 * Complex.I := by
    rw [show h (PresentedGroup.of (some (0, 1))) = dilation by simpa using hv (0, 1),
      coe_specialLinearGroup_apply]
    simp [dilation]
    ring
  rw [markedGenerator, hd, segmentPeriod_eq (F := G) hf.1 hF (by simp) (by simp)]
  have hlog : Complex.log (4 * Complex.I) = (Real.log 4 : ℂ) + (π : ℂ) / 2 * Complex.I := by
    rw [show (4 : ℂ) * Complex.I = ((4 : ℝ) : ℂ) * Complex.I by norm_num,
      Complex.log_ofReal_mul (by norm_num) Complex.I_ne_zero, Complex.log_I]
  have hhalf : exponent * ((π : ℂ) / 2 * Complex.I) =
      ((-π ^ 2 / (2 * Real.log 4) : ℝ) : ℂ) := by
    rw [exponent]
    push_cast
    field_simp
    linear_combination Complex.I_mul_I
  have hfull : exponent * (Real.log 4 : ℂ) = (π : ℂ) * Complex.I := by
    rw [exponent, div_mul_cancel₀ _ hLne]
  simp only [G, Matrix.sub_apply, Matrix.smul_apply, Matrix.star_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
    Matrix.cons_val_fin_one, mul_one, hlog, Complex.log_I, mul_add, Complex.exp_add, hfull,
    hhalf, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
  have hinv : (exponent)⁻¹ = -Complex.I * ((Real.log 4 / π : ℝ) : ℂ) := by
    rw [exponent, inv_div]
    push_cast
    rw [div_mul_eq_div_div]
    simp [Complex.div_I]
    ring
  simp only [div_eq_mul_inv _ exponent, hinv, RCLike.star_def, map_sub, map_mul, map_neg,
    map_one, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Non-example. A constant matrix is no twisted form there: conjugation by the quaternion `j`
changes its sign. -/
theorem not_isAdjointDifferential_const {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hv : markedGenerator h (0, 1) = 1) :
    ¬ IsAdjointDifferential h quaternionRep fun _ => !![1, 0; 0, -1] := by
  intro hf
  have e := congrFun (congrFun (hf.2.2 (0, 1) UpperHalfPlane.I) 0) 0
  simp [hv, automorphyFactor, quaternionRep, IrreducibleRep.holonomy,
    Deformation.deformationValue, Deformation.quatJ, Matrix.mul_apply, Fin.sum_univ_two] at e
  norm_num at e

end QuantumRep.SUn.Teichmuller.Sanity

end
