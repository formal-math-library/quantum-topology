import Canon.RepresentationTheory.GeometricLanglands.Oper.RegularSingularity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

noncomputable section

universe u

open scoped PowerSeries LaurentSeries
open AlgebraicGeometry

namespace OperRegularSingularitySanity

section Disc

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The class of `∂ₜ + t⁻ⁿ N` in `Op^{ord≤n}`. -/
abbrev cls (N : PoleOperForm k n) : PoleOrderOpers k n := PoleOrderOpers.mk N

/-- Characterisation (rt-con-canonical-form-oper-regular-singularity): the gauge action on a
canonical form, `(1, a; 0, 1) · (f + w e) = (a, w - a² - tⁿ a'; 1, -a)`. -/
theorem vadd_canonical_form (a w : k⟦X⟧) : (a +ᵥ PoleOperForm.canonical n w).form =
    !![a, w - a ^ 2 - PowerSeries.X ^ n * PowerSeries.derivative k a; 1, -a] :=
  Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp only [PoleOperForm.vadd_form, PoleOperForm.canonical,
      Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.sub_apply] <;> ring

/-- Characterisation (rt-con-canonical-form-oper-regular-singularity): `g = (1, -N₀₀; 0, 1)`
brings `∂ₜ + t⁻ⁿ N` to the canonical form with `v = N₀₁ - N₀₀ N₁₁ + tⁿ N₀₀'`. -/
theorem vadd_eq_canonical (N : PoleOperForm k n) : (-(N.form 0 0)) +ᵥ N =
    PoleOperForm.canonical n (N.form 0 1 - N.form 0 0 * N.form 1 1 +
      PowerSeries.X ^ n * PowerSeries.derivative k (N.form 0 0)) := by
  have h10 := N.form_one_zero
  have htr : N.form 0 0 + N.form 1 1 = 0 := by
    rw [← Matrix.trace_fin_two]; exact N.trace_form
  refine PoleOperForm.ext <| Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp only [PoleOperForm.vadd_form, PoleOperForm.canonical,
    map_neg, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.sub_apply] <;>
    first
    | linear_combination (-N.form 0 0) * h10
    | linear_combination (-N.form 0 0 ^ 2) * h10
    | linear_combination h10
    | linear_combination htr + N.form 0 0 * h10

/-- Characterisation (rt-con-canonical-form-oper-regular-singularity): distinct canonical forms
are not gauge equivalent. -/
theorem eq_of_cls_canonical_eq {v w : k⟦X⟧}
    (h : cls (PoleOperForm.canonical n v) = cls (PoleOperForm.canonical n w)) : w = v := by
  obtain ⟨a, ha⟩ := Quotient.exact h
  have e := congrArg PoleOperForm.form ha
  rw [vadd_canonical_form] at e
  have h00 := congrFun (congrFun e 0) 0
  have h01 := congrFun (congrFun e 0) 1
  simp [PoleOperForm.canonical] at h00 h01
  subst h00
  simpa using h01

/-- Test (rt-def-opers-singularity-order-most-k, rt-con-canonical-form-oper-regular-singularity):
`Op^{ord≤n}_{PGL₂}(D) ≅ k⟦t⟧`, every point has exactly one canonical form. -/
theorem existsUnique_canonical (x : PoleOrderOpers k n) :
    ∃! v : k⟦X⟧, x = cls (PoleOperForm.canonical n v) := by
  induction x using Quotient.inductionOn with
  | h N =>
    refine ⟨_, (Quotient.sound (vadd_eq_canonical N ▸ AddAction.mem_orbit N _)).symm,
      fun w hw => eq_of_cls_canonical_eq (hw.symm.trans
        (Quotient.sound (vadd_eq_canonical N ▸ AddAction.mem_orbit N _)).symm).symm⟩

/-- Non-instance (rt-def-opers-singularity-order-most-k): `∂ₜ + t⁻ⁿ f` and `∂ₜ + t⁻ⁿ (f + e)`
are different points (`k ≠ 0`). -/
theorem cls_canonical_zero_ne_one [Nontrivial k] :
    cls (PoleOperForm.canonical n (0 : k⟦X⟧)) ≠ cls (PoleOperForm.canonical n 1) :=
  fun h => one_ne_zero (eq_of_cls_canonical_eq h)

/-- Characterisation (rt-con-canonical-form-oper-regular-singularity, (9.1-4)): the residue of
the canonical form `∂ₜ + t⁻¹ (f + v(t) e)` is `v(0)`, its point of `𝔤^can ≅ 𝔥//W`. -/
theorem residue_canonical (v : k⟦X⟧) :
    (PoleOperForm.canonical 1 v).residue = PowerSeries.constantCoeff v := by
  simp [PoleOperForm.residue, PoleOperForm.canonical, slTwoCasimir, Matrix.det_fin_two]

/-- Agreement (rt-con-residue-map-res-rs-op-rs-g-h-w): `Res^RS` of a class is the residue of any
representative (`Quotient.lift`). -/
theorem residue_cls (N : PoleOperForm k 1) : PoleOrderOpers.residue (cls N) = N.residue := rfl

/-- Characterisation (rt-def-opers-regular-singularity-fixed-residue): every `ϖ ∈ 𝔥//W` is a
residue: `∂ₜ + t⁻¹ (f + ϖ e)` lies in `Op^RS_ϖ`. -/
theorem cls_canonical_mem_residueFiber (ϖ : k) :
    cls (PoleOperForm.canonical 1 (PowerSeries.C ϖ)) ∈ PoleOrderOpers.residueFiber ϖ := by
  simp [PoleOrderOpers.residueFiber, residue_cls, residue_canonical]

/-- Characterisation (rt-not-fiber-op-rs-varpi-g-residue-map): `ϖ` is `W`-invariant. -/
theorem cartanQuotientMap_neg (a : k) : cartanQuotientMap (-a) = cartanQuotientMap a := by
  simp [cartanQuotientMap, slTwoCasimir]

end Disc

/-- `∂ₜ + t⁻¹ (f + diag(t, -t))`. -/
def diagXForm : PoleOperForm ℚ 1 where
  form := !![PowerSeries.X, 0; 1, -PowerSeries.X]
  trace_form := by simp [Matrix.trace_fin_two]
  form_one_zero := by simp

/-- `∂ₜ + t⁻¹ (f + diag(c, -c))`, `c` constant. -/
def diagForm (c : ℚ) : PoleOperForm ℚ 1 where
  form := !![PowerSeries.C c, 0; 1, -PowerSeries.C c]
  trace_form := by simp [Matrix.trace_fin_two]
  form_one_zero := by simp

/-- The regular oper `∂ₜ + f + q e` gauged by `diag(t, 1) ∈ B_ad(k⸨t⸩)`:
`∂ₜ + t⁻¹ (f - ½ diag(1, -1) + t² q e)`. -/
def regularRS (q : ℚ⟦X⟧) : PoleOperForm ℚ 1 where
  form := !![-PowerSeries.C (1 / 2), PowerSeries.X ^ 2 * q; 1, PowerSeries.C (1 / 2)]
  trace_form := by simp [Matrix.trace_fin_two]
  form_one_zero := by simp

/-- Test (rt-def-opers-singularity-order-most-k): `∂ₜ + t⁻¹ (f + diag(t, -t))` has canonical
form `∂ₜ + t⁻¹ (f + (t + t²) e)` (gauge by `(1, -t; 0, 1)`). -/
theorem cls_diagXForm :
    cls diagXForm = cls (PoleOperForm.canonical 1 (PowerSeries.X + PowerSeries.X ^ 2)) := by
  have h : (-PowerSeries.X : ℚ⟦X⟧) +ᵥ diagXForm =
      PoleOperForm.canonical 1 (PowerSeries.X + PowerSeries.X ^ 2) := by
    refine PoleOperForm.ext <| Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [diagXForm, PoleOperForm.canonical]
    ring
  exact (Quotient.sound (h ▸ AddAction.mem_orbit diagXForm _)).symm

/-- Agreement (rt-def-opers-singularity-order-most-k): `PoleOrderOpers.mk` is `Quotient.mk` for the
`N⟦t⟧`-orbit relation, on the non-canonical form `∂ₜ + t⁻¹ (f + diag(t, -t))`. -/
theorem mk_diagXForm : PoleOrderOpers.mk diagXForm =
    Quotient.mk (AddAction.orbitRel ℚ⟦X⟧ (PoleOperForm ℚ 1)) diagXForm := rfl

/-- Test (rt-def-residue-oper): the residue of `∂ₜ + t⁻¹ (f + diag(3, -3))` is `9 = ϖ(3)`. -/
theorem residue_diagForm_three : (diagForm 3).residue = 9 := by
  simp [PoleOperForm.residue, diagForm, slTwoCasimir, Matrix.det_fin_two]
  norm_num

/-- Test (rt-def-residue-oper): the Chevalley map of `diag(3, -3)` is `9`. -/
theorem slTwoCasimir_diagonal_three :
    slTwoCasimir (Matrix.diagonal ![(3 : ℚ), -3]) = 9 := by
  simp [slTwoCasimir]
  norm_num

/-- Agreement (rt-def-residue-oper): `slTwoCasimir` is `-Matrix.det` on `(2, 1; 3, -2)`. -/
theorem slTwoCasimir_eq_neg_det :
    slTwoCasimir !![(2 : ℚ), 1; 3, -2] = -Matrix.det !![(2 : ℚ), 1; 3, -2] := rfl

/-- Test (rt-con-residue-map-res-rs-op-rs-g-h-w): regular opers have residue `1/4 = ϖ(-ρ̌)`. -/
theorem residue_cls_regularRS (q : ℚ⟦X⟧) : PoleOrderOpers.residue (cls (regularRS q)) = 1 / 4 := by
  simp [residue_cls, PoleOperForm.residue, regularRS, slTwoCasimir, Matrix.det_fin_two]
  norm_num

/-- Test (rt-def-opers-regular-singularity-fixed-residue): `∂ₜ + t⁻¹ (f + 2e)` has residue `2`,
not `3`. -/
theorem cls_canonical_two_mem_residueFiber :
    cls (PoleOperForm.canonical 1 (PowerSeries.C (2 : ℚ))) ∈ PoleOrderOpers.residueFiber 2 ∧
      cls (PoleOperForm.canonical 1 (PowerSeries.C (2 : ℚ))) ∉ PoleOrderOpers.residueFiber 3 := by
  simp [PoleOrderOpers.residueFiber, residue_cls, residue_canonical]

/-- Test (rt-not-fiber-op-rs-varpi-g-residue-map): `ϖ(-ρ̌) = ϖ(-1/2) = 1/4`. -/
theorem cartanQuotientMap_neg_half : cartanQuotientMap (-1 / 2 : ℚ) = 1 / 4 := by
  simp [cartanQuotientMap, slTwoCasimir]
  norm_num

/-- Test (rt-not-fiber-op-rs-varpi-g-residue-map): `Op^reg ⊂ Op^{RS,ϖ(-ρ̌)}`, and regular opers
are not in `Op^{RS,ϖ(0)}`. -/
theorem cls_regularRS_mem_coweightFiber (q : ℚ⟦X⟧) :
    cls (regularRS q) ∈ PoleOrderOpers.coweightFiber (-1 / 2 : ℚ) ∧
      cls (regularRS q) ∉ PoleOrderOpers.coweightFiber (0 : ℚ) := by
  simp only [PoleOrderOpers.coweightFiber, PoleOrderOpers.residueFiber, Set.mem_preimage,
    Set.mem_singleton_iff, residue_cls_regularRS, cartanQuotientMap_neg_half]
  refine ⟨trivial, ?_⟩
  simp [cartanQuotientMap, slTwoCasimir]

/-- Test (rt-con-canonical-form-oper-regular-singularity): `𝔤^can = f + ℚ e` contains
`(0, 5; 1, 0)` and not `1`. -/
theorem canonicalSlice_sample : !![(0 : ℚ), 5; 1, 0] ∈ canonicalSlice ℚ ∧
    (1 : Matrix (Fin 2) (Fin 2) ℚ) ∉ canonicalSlice ℚ := by
  simp only [canonicalSlice, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  refine ⟨⟨5, Matrix.ext fun i j => ?_⟩, fun ⟨a, ha⟩ => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  · have := congrFun (congrFun ha 0) 0
    simp [Matrix.single] at this

/-- Agreement (rt-con-canonical-form-oper-regular-singularity): `𝔤^can` is the affine subspace
`AffineSubspace.mk' f (ℚ e)`. -/
theorem canonicalSlice_eq_mk' : canonicalSlice ℚ =
    AffineSubspace.mk' (Matrix.single 1 0 1) (Submodule.span ℚ {Matrix.single 0 1 1}) := rfl

/-- Test (rt-not-notation-hitch-rs-g): `t⁻² dt² ∈ Hitch^RS_{𝔰𝔩₂}`, `t⁻³ dt² ∉`. -/
theorem single_mem_regSingHitchin : HahnSeries.single (-2 : ℤ) (1 : ℚ) ∈ regSingHitchin ℚ ∧
    HahnSeries.single (-3 : ℤ) (1 : ℚ) ∉ regSingHitchin ℚ := by
  refine ⟨mem_boundedPoleDifferentials.mpr fun i hi => ?_, fun h => ?_⟩
  · exact HahnSeries.coeff_single_of_ne (by omega)
  · have := mem_boundedPoleDifferentials.mp h (-3) (by norm_num)
    rw [HahnSeries.coeff_single_same] at this
    exact one_ne_zero this

/-- Test (rt-not-notation-hitch-rs-g): `t⁻² v(t) dt² ∈ Hitch^RS_{𝔰𝔩₂}` for every `v ∈ k⟦t⟧`, the
`t⁻² v(t)` of the canonical RS oper `∂ₜ + t⁻¹ (f + v e)` (a pole of order `2`, not `1`). -/
theorem single_neg_two_mul_mem_regSingHitchin {k : Type u} [CommRing k] (v : k⟦X⟧) :
    HahnSeries.single (-2 : ℤ) (1 : k) * (v : k⸨X⸩) ∈ regSingHitchin k := by
  refine mem_boundedPoleDifferentials.mpr fun i hi => ?_
  have hi' : i = (i + 2) + (-2) := by ring
  rw [hi', HahnSeries.coeff_single_mul_add, one_mul, PowerSeries.coeff_coe,
    if_pos (by push_cast at hi; omega)]

/-- Test (rt-con-connections-h-bundle-punctured-disc-regular-singularity-subs): `t⁻¹ μ` has a
regular singularity, `t⁻² μ` does not (`μ ≠ 0`, `𝔥 = ℚ`). -/
theorem single_mem_regSingCartanConnections :
    HahnSeries.single (-1 : ℤ) (2 : ℚ) ∈ regSingCartanConnections ℚ ℚ ∧
      HahnSeries.single (-2 : ℤ) (2 : ℚ) ∉ regSingCartanConnections ℚ ℚ := by
  refine ⟨fun i hi => HahnSeries.coeff_single_of_ne (by omega), fun h => ?_⟩
  have := h (-2) (by norm_num)
  rw [HahnSeries.coeff_single_same] at this
  norm_num at this

/-- `∂ₜ + 2 t⁻¹ + 5`, a connection with regular singularity (`𝔥 = ℚ`). -/
def sampleConn : regSingCartanConnections ℚ ℚ :=
  ⟨HahnSeries.single (-1) 2 + HahnSeries.single 0 5, fun i hi => by
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (by omega),
      HahnSeries.coeff_single_of_ne (by omega), add_zero]⟩

/-- Test (rt-con-residue-map-res-h-h-connections-regular-singularities): `Res_𝔥` of
`∂ₜ + 2 t⁻¹ + 5` is `2` (not the constant term `5`). -/
theorem cartanConnectionResidue_sampleConn : cartanConnectionResidue sampleConn = 2 := by
  simp [cartanConnectionResidue, sampleConn, HahnSeries.coeff_single_of_ne]

/-- Test (rt-con-connections-h-bundle-punctured-disc-regular-singularity-subs):
`∂ₜ + 2 t⁻¹ + 5 ∈ Conn^2`, `∉ Conn^{-2}`. -/
theorem sampleConn_mem_fiber : sampleConn ∈ cartanConnectionResidueFiber ℚ (2 : ℚ) ∧
    sampleConn ∉ cartanConnectionResidueFiber ℚ (-2 : ℚ) := by
  simp only [cartanConnectionResidueFiber, Set.mem_ofPred_eq, cartanConnectionResidue_sampleConn]
  norm_num

end OperRegularSingularitySanity
