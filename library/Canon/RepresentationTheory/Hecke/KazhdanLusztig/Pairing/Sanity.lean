import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Pairing
import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Basis.Sanity
import Canon.RepresentationTheory.Hecke.Parameters
import Canon.RepresentationTheory.Hecke.Trace.Sanity
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem.PairingSanity

open CoxeterSystem.HeckeTraceSanity CoxeterSystem.KLBasisSanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

omit [Group W] in
theorem end_apply_eq_sum (φ : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (u : W →₀ ℤ[T;T⁻¹])
    (x : W) : φ u x = u.sum fun z c ↦ c * φ (Finsupp.single z 1) x := by
  conv_lhs => rw [← u.sum_single]
  rw [map_finsuppSum, Finsupp.sum_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  change φ (Finsupp.single z (u z)) x = u z * φ (Finsupp.single z 1) x
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem heckeGenerator_apply_one (i : B) :
    (cs.heckeGenerator i : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single (cs.simple i) 1 := by
  classical
  change cs.heckeOperator i (Finsupp.single 1 1) = _
  simp only [heckeOperator, Finsupp.linearCombination_single, one_smul,
    cs.not_isLeftDescent_one i, ↓reduceIte, mul_one]

theorem coeff_eq_zero_of_mem_degreeLE {n m : ℤ} {f : ℤ[T;T⁻¹]}
    (hf : f ∈ LaurentPolynomial.degreeLE ℤ n) (hm : n < m) : f.coeff m = 0 :=
  AddMonoidAlgebra.mem_supported'.mp hf m fun h ↦ absurd (Set.mem_Iic.mp h) (not_le.mpr hm)

theorem T_mem_supported {s : Set ℤ} {k : ℤ} (hk : k ∈ s) :
    (T k : ℤ[T;T⁻¹]) ∈ AddMonoidAlgebra.supported ℤ ℤ s := by
  rw [AddMonoidAlgebra.supported_eq_span_single]
  exact Submodule.subset_span ⟨k, hk, rfl⟩

/-- `ε(1) = 1`. Catalogue: rt-def-standard-trace. -/
theorem standardTrace_one : cs.heckeTrace 1 = 1 := heckeTrace_one cs

/-- `ε(h_s) = 0`: the coefficient of `h_e`, not the augmentation.
Catalogue: rt-def-standard-trace. -/
theorem standardTrace_heckeGenerator (i : B) : cs.heckeTrace (cs.heckeGenerator i) = 0 :=
  heckeTrace_heckeGenerator cs i

/-- `ε(h_s²) = 1` (`h_s² = 1 + (v⁻¹ − v) h_s`). Catalogue: rt-def-standard-trace. -/
theorem standardTrace_heckeGenerator_mul_self (i : B) :
    cs.heckeTrace (cs.heckeGenerator i * cs.heckeGenerator i) = 1 :=
  heckeTrace_heckeGenerator_mul_self cs i

section Standard

variable (ω : cs.heckeAlgebra →+* cs.heckeAlgebraᵐᵒᵖ)
  (hb : ∀ i, ω (cs.klGenerator i) = MulOpposite.op (cs.klGenerator i))
  (hv : ∀ a, ω (algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra a) =
    MulOpposite.op (algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (invert a)))

/-- Characterisation (semilinearity): `(a x, y) = ā (x, y)`. Catalogue:
rt-def-semilinear-pairing-hecke-algebra. -/
theorem heckeStandardPairing_smul_left (a : ℤ[T;T⁻¹]) (x y : cs.heckeAlgebra) :
    cs.heckeStandardPairing ω hb hv (a • x) y = invert a * cs.heckeStandardPairing ω hb hv x y := by
  change cs.heckeTrace ((ω (a • x)).unop * y) = invert a * cs.heckeTrace ((ω x).unop * y)
  rw [Algebra.smul_def, map_mul ω, MulOpposite.unop_mul, hv, MulOpposite.unop_op,
    ← Algebra.commutes, mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Characterisation (Elias–Khovanov, `(1, b_i) = v^d` for `d = 1`): `(1, b_s) = v`. Catalogue:
rt-def-semilinear-pairing-hecke-algebra. -/
theorem heckeStandardPairing_one_klGenerator (i : B) :
    cs.heckeStandardPairing ω hb hv 1 (cs.klGenerator i) = T 1 := by
  change cs.heckeTrace ((ω 1).unop * cs.klGenerator i) = T 1
  rw [map_one, MulOpposite.unop_one, one_mul, heckeTrace_klGenerator]

/-- `(h_s, 1) = ε(h_s⁻¹) = v − v⁻¹`, whereas `ε(h_s · 1) = ⟨h_s, 1⟩ = 0`. Catalogue:
rt-def-semilinear-pairing-hecke-algebra. -/
theorem heckeStandardPairing_heckeGenerator_one (i : B) :
    cs.heckeStandardPairing ω hb hv (cs.heckeGenerator i) 1 = T 1 - T (-1) := by
  change cs.heckeTrace ((ω (cs.heckeGenerator i)).unop * 1) = _
  rw [mul_one]
  exact heckeTraceTau_heckeGenerator cs ω hb hv i

/-- Degenerate: `(1, 1) = ε(ω(1)) = ε(1) = 1`. Catalogue:
rt-def-semilinear-pairing-hecke-algebra. -/
theorem heckeStandardPairing_one_one : cs.heckeStandardPairing ω hb hv 1 1 = 1 := by
  change cs.heckeTrace ((ω 1).unop * 1) = 1
  rw [map_one, MulOpposite.unop_one, one_mul, standardTrace_one]

end Standard

/-- Agreement with `⟨T̃_x, T̃_y⟩ = δ_{x,y}`: `⟨F, G⟩ = Σ_z F_z G_z` on standard coordinates.
Catalogue: rt-con-standard-bilinear-form-iwahori-hecke-algebra. -/
theorem heckeBilinearForm_eq_sum (F G : cs.heckeAlgebra) :
    cs.heckeBilinearForm F G =
      ((G : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1)).sum fun z c ↦
        c * (F : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) z := by
  change ((cs.heckeIndexInversion F).unop : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
    ((G : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1)) 1 = _
  rw [end_apply_eq_sum]
  exact Finsupp.sum_congr fun z _ ↦ by rw [coeff_heckeIndexInversion]

/-- `⟨h_s, h_s⟩ = 1` (`⟨T̃_x, T̃_x⟩ = 1`). Catalogue:
rt-con-standard-bilinear-form-iwahori-hecke-algebra. -/
theorem heckeBilinearForm_heckeGenerator_self (i : B) :
    cs.heckeBilinearForm (cs.heckeGenerator i) (cs.heckeGenerator i) = 1 := by
  rw [heckeBilinearForm_eq_sum, heckeGenerator_apply_one,
    Finsupp.sum_single_index (zero_mul _), Finsupp.single_eq_same, one_mul]

/-- `⟨h_s, 1⟩ = 0` (`⟨T̃_s, T̃_e⟩ = 0`): the form is `v`-bilinear, not the standard pairing
(`(h_s, 1) = v − v⁻¹`). Catalogue: rt-con-standard-bilinear-form-iwahori-hecke-algebra. -/
theorem heckeBilinearForm_heckeGenerator_one (i : B) :
    cs.heckeBilinearForm (cs.heckeGenerator i) 1 = 0 := by
  change cs.heckeTrace ((cs.heckeIndexInversion (cs.heckeGenerator i)).unop * 1) = 0
  rw [mul_one, heckeTrace_heckeIndexInversion, heckeTrace_heckeGenerator]

/-- Degenerate: `⟨1, 1⟩ = ε(i(1)) = 1` (`⟨T̃_e, T̃_e⟩ = 1`). Catalogue:
rt-con-standard-bilinear-form-iwahori-hecke-algebra. -/
theorem heckeBilinearForm_one_one : cs.heckeBilinearForm 1 1 = 1 := by
  change cs.heckeTrace ((cs.heckeIndexInversion 1).unop * 1) = 1
  rw [map_one, MulOpposite.unop_one, one_mul, standardTrace_one]

/-- Agreement: Soergel's `⟨F, G⟩ = ε(i(F) G)` is `heckeForm` (Elias–Williamson, *The Hodge theory
of Soergel bimodules*, §3.2, `(h, h') = ε(a(h) h')`) at `a = i = heckeIndexInversion`. Catalogue:
rt-con-standard-bilinear-form-iwahori-hecke-algebra. -/
theorem heckeBilinearForm_eq_heckeForm : cs.heckeBilinearForm = cs.heckeForm :=
  rfl

section Dual

variable (c : ℤ)

/-- Agreement: `D_z(h)` is the `c_z`-coordinate `klBasisCoeff h z`. Catalogue:
rt-def-dual-basis-functionals-d-z-hecke-algebra. -/
theorem klDualFunctional_apply (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) (z : W)
    (h : cs.iwahoriHeckeAlgebra (.lusztig L hL)) :
    cs.klDualFunctional L hL z h = cs.klBasisCoeff L hL h z := by
  change Finsupp.linearCombination ℤ[T;T⁻¹] (fun w ↦ cs.klInversionChainSum L hL z w)
    ((h : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1)) = _
  rw [Finsupp.linearCombination_apply, klBasisCoeff]
  exact Finsupp.sum_congr fun _ _ ↦ by rw [smul_eq_mul, mul_comm]

/-- `D_s(c_s) = 1`. Catalogue: rt-def-dual-basis-functionals-d-z-hecke-algebra. -/
theorem klDualFunctional_simple_klBasis_simple (hc : 0 < c) (i : B) :
    cs.klDualFunctional (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i)
      (cs.klBasis (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i)) = 1 := by
  rw [klDualFunctional_apply, klBasisCoeff, klBasis_simple_apply cs c hc,
    Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
    Finsupp.sum_single_index (mul_zero _), Finsupp.sum_single_index (mul_zero _), chainSum_self,
    chainSum_eq_zero_of_not_le cs _ _ (not_bruhatLE_simple_one cs i)]
  simp

/-- `D_1(c_s) = 0`, although the `T_1`-coordinate of `c_s` is `v_s⁻¹`. Catalogue:
rt-def-dual-basis-functionals-d-z-hecke-algebra. -/
theorem klDualFunctional_one_klBasis_simple (hc : 0 < c) (i : B) :
    cs.klDualFunctional (fun _ ↦ c) (fun _ _ _ ↦ rfl) 1
      (cs.klBasis (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i)) = 0 := by
  rw [klDualFunctional_apply, klBasisCoeff, klBasis_simple_apply cs c hc,
    Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
    Finsupp.sum_single_index (mul_zero _), Finsupp.sum_single_index (mul_zero _),
    chainSum_one_simple cs c hc, chainSum_self]
  ring

/-- Degenerate: `D_1(c_1) = 1`. Catalogue: rt-def-dual-basis-functionals-d-z-hecke-algebra. -/
theorem klDualFunctional_one_klBasis_one (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) :
    cs.klDualFunctional L hL 1 (cs.klBasis L hL 1) = 1 := by
  rw [klDualFunctional_apply, klBasis_one, klBasisCoeff]
  simp [chainSum_self]

end Dual

end CoxeterSystem.PairingSanity

namespace LinearMap.BilinForm.PairingSanity

/-- The form `x y` on `ℝ` is `+1` definite. Catalogue:
rt-def-positive-negative-definite-bilinear-form. -/
theorem mul_isSignDefinite_one : IsSignDefinite (LinearMap.mul ℝ ℝ) 1 := by
  intro x hx
  simpa [LinearMap.BilinMap.toQuadraticMap_apply] using mul_self_pos.mpr hx

/-- Non-instance: `x y` on `ℝ` is not `−1` definite. Catalogue:
rt-def-positive-negative-definite-bilinear-form. -/
theorem mul_not_isSignDefinite_neg_one : ¬IsSignDefinite (LinearMap.mul ℝ ℝ) (-1) := by
  intro h
  have := h 1 one_ne_zero
  norm_num [LinearMap.BilinMap.toQuadraticMap_apply] at this

/-- Non-instance: the zero form on `ℝ` is not `+1` definite (definite is strict). Catalogue:
rt-def-positive-negative-definite-bilinear-form. -/
theorem zero_not_isSignDefinite_one : ¬IsSignDefinite (0 : LinearMap.BilinForm ℝ ℝ) 1 := by
  intro h
  have := h 1 one_ne_zero
  simp at this

/-- Degenerate: on the zero space every form is `ε`-definite for both signs. Catalogue:
rt-def-positive-negative-definite-bilinear-form. -/
theorem isSignDefinite_of_subsingleton (B : LinearMap.BilinForm ℝ PUnit) (ε : ℤˣ) :
    IsSignDefinite B ε := by
  intro x hx
  exact absurd (Subsingleton.elim x 0) hx

end LinearMap.BilinForm.PairingSanity

namespace MonoidAlgebra.PairingSanity

variable {k G : Type*} [CommRing k] [Group G]

/-- `τ(1) = 1`. Catalogue: rt-con-h-c-identified-group-algebra-c-w-trace-form. -/
theorem coeffOneTrace_one : MonoidAlgebra.coeffOneTrace k G 1 = 1 := by
  simp [MonoidAlgebra.coeffOneTrace, MonoidAlgebra.coeff_one_one]

/-- `τ(g) = 0` for `g ≠ 1` (not the augmentation). Catalogue:
rt-con-h-c-identified-group-algebra-c-w-trace-form. -/
theorem coeffOneTrace_single {g : G} (hg : g ≠ 1) :
    MonoidAlgebra.coeffOneTrace k G (MonoidAlgebra.single g 1) = 0 := by
  simp [MonoidAlgebra.coeffOneTrace, MonoidAlgebra.coeff_single, hg]

/-- Characterisation: the bases `(x)` and `(x⁻¹)` are dual for `(a, b) = τ(ab)`:
`τ(x y⁻¹) = δ_{x,y}`. Catalogue: rt-con-h-c-identified-group-algebra-c-w-trace-form. -/
theorem coeffOneTrace_single_mul_single_inv (x y : G) [Decidable (x = y)] :
    MonoidAlgebra.coeffOneTrace k G (MonoidAlgebra.single x 1 * MonoidAlgebra.single y⁻¹ 1) =
      if x = y then 1 else 0 := by
  rw [MonoidAlgebra.single_mul_single, one_mul]
  by_cases h : x = y
  · simp [MonoidAlgebra.coeffOneTrace, MonoidAlgebra.coeff_single, h]
  · have h' : x * y⁻¹ ≠ 1 := fun e ↦ h (mul_inv_eq_one.mp e)
    simp [MonoidAlgebra.coeffOneTrace, MonoidAlgebra.coeff_single, h, h']

end MonoidAlgebra.PairingSanity

namespace CoxeterSystem.PairingSanity

open CoxeterSystem.KLBasisSanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Test (`T_w ↦ w`): the specialisation sends `T_s` to `s`. Catalogue:
rt-con-h-c-identified-group-algebra-c-w-trace-form. -/
theorem specialiseOne_generator (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) (i : B) :
    cs.iwahoriHeckeSpecialiseOne ℂ (.lusztig L hL) (cs.iwahoriHeckeGenerator _ i) =
      MonoidAlgebra.single (cs.simple i) 1 := by
  change MonoidAlgebra.ofCoeff (Finsupp.mapRange
    (eval₂ (Int.castRingHom ℂ) (1 : ℂˣ)).toAddMonoidHom (map_zero _)
    ((cs.iwahoriHeckeGenerator (.lusztig L hL) i : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
      (Finsupp.single 1 1))) = _
  rw [generator_apply cs _ (cs.not_isLeftDescent_one i), mul_one, Finsupp.mapRange_single]
  exact congrArg (fun r ↦ MonoidAlgebra.ofCoeff (Finsupp.single (cs.simple i) r))
    (map_one (eval₂ (Int.castRingHom ℂ) (1 : ℂˣ)))

/-- Test (`v ↦ 1`): the specialisation sends `v · 1` to `1`. Catalogue:
rt-con-h-c-identified-group-algebra-c-w-trace-form. -/
theorem specialiseOne_T_one (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j) :
    cs.iwahoriHeckeSpecialiseOne ℂ (.lusztig L hL) ((T 1 : ℤ[T;T⁻¹]) • 1) = 1 := by
  change MonoidAlgebra.ofCoeff (Finsupp.mapRange
    (eval₂ (Int.castRingHom ℂ) (1 : ℂˣ)).toAddMonoidHom (map_zero _)
    ((T 1 : ℤ[T;T⁻¹]) • (Finsupp.single (1 : W) (1 : ℤ[T;T⁻¹])))) = _
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.mapRange_single]
  exact congrArg (fun r ↦ MonoidAlgebra.ofCoeff (Finsupp.single (1 : W) r))
    (show eval₂ (Int.castRingHom ℂ) (1 : ℂˣ) (T 1) = 1 by simp [eval₂_T])

/-- Agreement with Lusztig's `A_{≤n} = ⊕_{m ≤ n} R v^m`: the span of the `v^m` with `m ≤ n`.
Catalogue: rt-not-degree-submodules-h. -/
theorem degreeLE_eq_span (R : Type*) [Semiring R] (n : ℤ) :
    LaurentPolynomial.degreeLE R n = Submodule.span R (T '' Set.Iic n) := by
  rw [LaurentPolynomial.degreeLE, AddMonoidAlgebra.supported_eq_span_single]
  rfl

/-- `1 ∈ A_{≤0}` and `v⁻¹ ∈ A_{≤0}` (`A_{≤0} = ℤ[v⁻¹]`). Catalogue: rt-not-degree-submodules-h. -/
theorem one_mem_degreeLE_zero :
    (1 : ℤ[T;T⁻¹]) ∈ LaurentPolynomial.degreeLE ℤ 0 ∧
      (T (-1) : ℤ[T;T⁻¹]) ∈ LaurentPolynomial.degreeLE ℤ 0 :=
  ⟨by rw [← T_zero]; exact T_mem_supported Set.self_mem_Iic,
    T_mem_supported (Set.mem_Iic.mpr (by norm_num))⟩

/-- Non-instance: `v ∉ A_{≤0}`. Catalogue: rt-not-degree-submodules-h. -/
theorem T_one_not_mem_degreeLE_zero : (T 1 : ℤ[T;T⁻¹]) ∉ LaurentPolynomial.degreeLE ℤ 0 := by
  intro h
  have := coeff_eq_zero_of_mem_degreeLE h zero_lt_one
  rw [KLBasisSanity.coeff_T, if_pos rfl] at this
  exact one_ne_zero this

/-- `1 ∈ A_{≥0}` and `v ∈ A_{≥0}`. Catalogue: rt-not-degree-submodules-h. -/
theorem one_mem_degreeGE_zero :
    (1 : ℤ[T;T⁻¹]) ∈ LaurentPolynomial.degreeGE ℤ 0 ∧
      (T 1 : ℤ[T;T⁻¹]) ∈ LaurentPolynomial.degreeGE ℤ 0 :=
  ⟨by rw [← T_zero]; exact T_mem_supported Set.self_mem_Ici,
    T_mem_supported (Set.mem_Ici.mpr zero_le_one)⟩

/-- `v⁻¹ T_s ∈ H_{<0}`. Catalogue: rt-not-degree-submodules-h. -/
theorem T_neg_one_smul_generator_mem (p : M.HeckeParameters ℤ[T;T⁻¹]) (i : B) :
    (T (-1) : ℤ[T;T⁻¹]) • cs.iwahoriHeckeGenerator p i ∈
      cs.iwahoriHeckeCoeffIn p (LaurentPolynomial.degreeLE ℤ (-1)) := by
  classical
  rw [iwahoriHeckeCoeffIn, AddSubgroup.mem_iInf]
  intro w
  rw [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup]
  change ((T (-1) : ℤ[T;T⁻¹]) • ((cs.iwahoriHeckeGenerator p i :
    Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1))) w ∈ _
  rw [generator_apply cs _ (cs.not_isLeftDescent_one i), mul_one, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.single_apply]
  split_ifs
  · exact T_mem_supported Set.self_mem_Iic
  · exact Submodule.zero_mem _

/-- Non-instance: `1 ∉ H_{<0}` (its `T_1`-coordinate is `1 ∉ A_{<0}`), for `W ≠ 1`. Catalogue:
rt-not-degree-submodules-h. -/
theorem one_not_mem_coeffIn_neg (p : M.HeckeParameters ℤ[T;T⁻¹]) (_i : B) :
    (1 : cs.iwahoriHeckeAlgebra p) ∉
      cs.iwahoriHeckeCoeffIn p (LaurentPolynomial.degreeLE ℤ (-1)) := by
  intro h
  rw [iwahoriHeckeCoeffIn, AddSubgroup.mem_iInf] at h
  have h1 := h 1
  rw [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup] at h1
  change (Finsupp.single (1 : W) (1 : ℤ[T;T⁻¹])) 1 ∈ _ at h1
  rw [Finsupp.single_eq_same] at h1
  have := coeff_eq_zero_of_mem_degreeLE h1 (show (-1 : ℤ) < 0 by norm_num)
  rw [← T_zero, KLBasisSanity.coeff_T, if_pos rfl] at this
  exact one_ne_zero this

end CoxeterSystem.PairingSanity
