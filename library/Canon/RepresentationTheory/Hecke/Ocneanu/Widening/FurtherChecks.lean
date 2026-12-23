import Canon.RepresentationTheory.Hecke.Ocneanu
import Canon.GroupTheory.Coxeter.Exchange

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem.OcneanuFurtherChecks

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `h_s δ_x = δ_{sx} + (v⁻¹ − v) δ_x` when `ℓ(sx) < ℓ(x)`.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem heckeOperator_single_of_isLeftDescent {x : W} {i : B} (h : cs.IsLeftDescent x i) :
    cs.heckeOperator i (Finsupp.single x 1) =
      Finsupp.single (cs.simple i * x) 1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) • Finsupp.single x 1 := by
  simp only [heckeOperator, Finsupp.linearCombination_single, h, ↓reduceIte, one_smul]

/-- `h_s δ_x = δ_{sx}` when `ℓ(sx) > ℓ(x)`.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem heckeOperator_single_of_not_isLeftDescent {x : W} {i : B} (h : ¬cs.IsLeftDescent x i) :
    cs.heckeOperator i (Finsupp.single x 1) = Finsupp.single (cs.simple i * x) 1 := by
  simp only [heckeOperator, Finsupp.linearCombination_single, h, ↓reduceIte, one_smul]

/-- The left operator `h_s` commutes with any operator that acts on the basis as the right
operator of `t = s_j` (Humphreys §7.2).
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem heckeOperator_mul_comm_of_right (i j : B) (ρ : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
    (hρ₁ : ∀ w, cs.IsRightDescent w j → ρ (Finsupp.single w 1) =
      Finsupp.single (w * cs.simple j) 1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) • Finsupp.single w 1)
    (hρ₂ : ∀ w, ¬cs.IsRightDescent w j → ρ (Finsupp.single w 1) =
      Finsupp.single (w * cs.simple j) 1) :
    cs.heckeOperator i * ρ = ρ * cs.heckeOperator i := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply]
  have e1 := cs.isRightDescent_iff (w := w) (i := j)
  have e2 := cs.isLeftDescent_iff (w := w) (i := i)
  have e3 := cs.isLeftDescent_iff (w := w * cs.simple j) (i := i)
  have e4 := cs.isRightDescent_iff (w := cs.simple i * w) (i := j)
  have d1 := cs.length_mul_simple w j
  have d2 := cs.length_simple_mul w i
  have d3 := cs.length_simple_mul (w * cs.simple j) i
  have d4 := cs.length_mul_simple (cs.simple i * w) j
  have da : cs.length (cs.simple i * (w * cs.simple j)) =
      cs.length (cs.simple i * w * cs.simple j) := by rw [mul_assoc]
  by_cases hsw : cs.simple i * w = w * cs.simple j
  · have hb : cs.length (cs.simple i * w) = cs.length (w * cs.simple j) := by rw [hsw]
    have hd : cs.length (cs.simple i * w * cs.simple j) = cs.length w := by
      rw [hsw, simple_mul_simple_cancel_right]
    by_cases h1 : cs.IsRightDescent w j <;> by_cases h2 : cs.IsLeftDescent w i <;>
      by_cases h3 : cs.IsLeftDescent (w * cs.simple j) i <;>
      by_cases h4 : cs.IsRightDescent (cs.simple i * w) j <;>
      (try simp only [h1, h2, h3, h4, true_iff, false_iff] at e1 e2 e3 e4) <;>
      first
      | (exfalso; omega)
      | (simp only [map_add, map_smul, hρ₁, hρ₂, heckeOperator_single_of_isLeftDescent,
            heckeOperator_single_of_not_isLeftDescent, h1, h2, h3, h4, not_false_eq_true]
         try simp only [mul_assoc]
         try rw [hsw]
         try module)
  · have hH : ¬(cs.length (cs.simple i * w * cs.simple j) = cs.length w ∧
        cs.length (cs.simple i * w) = cs.length (w * cs.simple j)) :=
      fun h ↦ hsw (cs.simple_mul_eq_mul_simple h.1 h.2)
    by_cases h1 : cs.IsRightDescent w j <;> by_cases h2 : cs.IsLeftDescent w i <;>
      by_cases h3 : cs.IsLeftDescent (w * cs.simple j) i <;>
      by_cases h4 : cs.IsRightDescent (cs.simple i * w) j <;>
      (try simp only [h1, h2, h3, h4, true_iff, false_iff] at e1 e2 e3 e4) <;>
      first
      | (exfalso; omega)
      | (simp only [map_add, map_smul, hρ₁, hρ₂, heckeOperator_single_of_isLeftDescent,
            heckeOperator_single_of_not_isLeftDescent, h1, h2, h3, h4, not_false_eq_true]
         try simp only [mul_assoc]
         try module)

/-- An element of `H` is determined by its value on `δ_e`: it commutes with the right
operators, and these carry `δ_e` to every `δ_w`.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem eq_of_apply_single_one {φ ψ : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])}
    (hφ : φ ∈ cs.heckeAlgebra) (hψ : ψ ∈ cs.heckeAlgebra)
    (h : φ (Finsupp.single 1 1) = ψ (Finsupp.single 1 1)) : φ = ψ := by
  classical
  have hcomm : ∀ j : B, ∃ ρ : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]),
      (∀ w, ¬cs.IsRightDescent w j →
        ρ (Finsupp.single w 1) = Finsupp.single (w * cs.simple j) 1) ∧
      ∀ χ ∈ cs.heckeAlgebra, χ * ρ = ρ * χ := by
    intro j
    let ρ : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]) := Finsupp.linearCombination ℤ[T;T⁻¹] fun w ↦
      if cs.IsRightDescent w j then
        Finsupp.single (w * cs.simple j) 1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) • Finsupp.single w 1
      else Finsupp.single (w * cs.simple j) (1 : ℤ[T;T⁻¹])
    have hρ₁ : ∀ w, cs.IsRightDescent w j → ρ (Finsupp.single w 1) =
        Finsupp.single (w * cs.simple j) 1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) • Finsupp.single w 1 :=
      fun w hw ↦ by simp only [ρ, Finsupp.linearCombination_single, hw, ↓reduceIte, one_smul]
    have hρ₂ : ∀ w, ¬cs.IsRightDescent w j → ρ (Finsupp.single w 1) =
        Finsupp.single (w * cs.simple j) 1 :=
      fun w hw ↦ by simp only [ρ, Finsupp.linearCombination_single, hw, ↓reduceIte, one_smul]
    refine ⟨ρ, hρ₂, fun χ hχ ↦ ?_⟩
    induction hχ using Algebra.adjoin_induction with
    | mem χ hχ =>
      obtain ⟨i, rfl⟩ := hχ
      exact heckeOperator_mul_comm_of_right cs i j ρ hρ₁ hρ₂
    | algebraMap r => exact Algebra.commutes r ρ
    | add χ χ' _ _ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
    | mul χ χ' _ _ h₁ h₂ => rw [mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]
  have key : ∀ n, ∀ w : W, cs.length w = n →
      φ (Finsupp.single w 1) = ψ (Finsupp.single w 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hw
      by_cases hw1 : w = 1
      · rw [hw1]
        exact h
      obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
      obtain ⟨ρ, hρ, hc⟩ := hcomm j
      have hu : ¬cs.IsRightDescent (w * cs.simple j) j :=
        cs.isRightDescent_iff_not_isRightDescent_mul.mp hj
      have hl := cs.isRightDescent_iff.mp hj
      have e : Finsupp.single w (1 : ℤ[T;T⁻¹]) = ρ (Finsupp.single (w * cs.simple j) 1) := by
        rw [hρ _ hu, simple_mul_simple_cancel_right]
      have e₁ := LinearMap.congr_fun (hc φ hφ) (Finsupp.single (w * cs.simple j) 1)
      have e₂ := LinearMap.congr_fun (hc ψ hψ) (Finsupp.single (w * cs.simple j) 1)
      rw [Module.End.mul_apply, Module.End.mul_apply] at e₁ e₂
      rw [e, e₁, e₂, ih _ (by omega) _ rfl]
  exact Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring (by
    simpa only [LinearMap.comp_apply, Finsupp.lsingle_apply] using key _ w rfl)

/-- Along a reduced word, `h_{s₁} ⋯ h_{s_k} δ_e = δ_{s₁ ⋯ s_k}`.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem prod_heckeGenerator_apply_single_one_of_isReduced {ω : List B} (hω : cs.IsReduced ω) :
    ((ω.map cs.heckeGenerator).prod : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
      (Finsupp.single 1 1) = Finsupp.single (cs.wordProd ω) 1 := by
  induction ω with
  | nil =>
    simp only [List.map_nil, List.prod_nil, OneMemClass.coe_one, Module.End.one_apply,
      wordProd_nil]
  | cons i ω ih =>
    have hω' : cs.IsReduced ω := by
      simpa only [List.drop_succ_cons, List.drop_zero] using hω.drop 1
    have hnd : ¬cs.IsLeftDescent (cs.wordProd ω) i := by
      have h1 := hω.eq
      rw [wordProd_cons, List.length_cons, ← hω'.eq] at h1
      exact cs.not_isLeftDescent_iff.mpr h1
    rw [List.map_cons, List.prod_cons, Subalgebra.coe_mul, Module.End.mul_apply, ih hω']
    change cs.heckeOperator i _ = _
    rw [heckeOperator_single_of_not_isLeftDescent cs hnd, wordProd_cons]

/-- Two reduced words with the same product in `W` give the same product of the `h_s`
(the word property of the standard basis, without Matsumoto's theorem).
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem prod_heckeGenerator_eq_of_isReduced {ω ω' : List B} (hω : cs.IsReduced ω)
    (hω' : cs.IsReduced ω') (h : cs.wordProd ω = cs.wordProd ω') :
    (ω.map cs.heckeGenerator).prod = (ω'.map cs.heckeGenerator).prod :=
  Subtype.ext <| eq_of_apply_single_one cs (SetLike.coe_mem _) (SetLike.coe_mem _) <| by
    rw [prod_heckeGenerator_apply_single_one_of_isReduced cs hω,
      prod_heckeGenerator_apply_single_one_of_isReduced cs hω', h]

/-- The library's quadratic relation `h_s² = 1 + (v⁻¹ − v) h_s`, read off `h_s⁻¹`.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem heckeGenerator_mul_self (i : B) :
    cs.heckeGenerator i * cs.heckeGenerator i =
      1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) • cs.heckeGenerator i := by
  have key : cs.heckeGenerator i *
      (cs.heckeGenerator i + algebraMap ℤ[T;T⁻¹] _ (T 1 - T (-1))) = 1 :=
    (cs.heckeUnit i).mul_inv
  rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def] at key
  rw [← key, add_assoc, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, add_zero]

end CoxeterSystem.OcneanuFurtherChecks
