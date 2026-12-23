/-
Tests for the extended Bloch group on flattenings of every parity.
-/
import Canon.RingTheory.KTheory.FlattenedBloch
import Canon.RingTheory.KTheory.ExtendedBloch.Sanity
import Canon.RingTheory.KTheory.PreBloch.Sanity
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Complement
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Components
import Canon.Lemmas.FurtherTheory.FlattenedBloch.FigureEight
import Canon.Lemmas.FurtherTheory.FlattenedBloch.FiveTermComponent
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Inversion
import Canon.Lemmas.FurtherNotions.FlattenedBloch.Configurations
import Canon.Lemmas.FurtherNotions.FlattenedBloch.Triangle

/-!
# Tests for flattenings

* The log-parameters of flattenings are the combinatorial flattenings of ideal tetrahedra, each of
  one flattening, and form four path components, told apart by the parities.
* The lifted five-term configurations are the flattenings of the five tetrahedra of five points
  whose log-parameters add up to zero at every edge, and also the translates of one component of
  the 5-tuples over the five-term locus. Those of the two-component group give configurations
  here. Any two flattenings over different shapes are the third and fourth terms of one.
* The transfer relation is no consequence of the five-term relations:
  `κ = (z; 1, 1) + (z; 0, 0) - (z; 1, 0) - (z; 0, 1)` lies outside them, `2κ` and `κ - κ'` for every
  other shape lie inside, and with `κ` they give all transfer relations, so the quotient by the
  five-term relations alone is the group times a group of order two, and the same holds for the
  kernels of `ν`.
* Neumann's diagram, with exact rows and columns: the homomorphism `χ` from `ℂˣ` into the extended
  pre-Bloch group, the maps `ν` and `ν'`, and the extended Bloch group above the Bloch group with
  kernel `ℚ/ℤ`.
* The classes of a tetrahedron with reordered vertices, and the extended Rogers dilogarithm.
* The flattenings and the class of the complement of the figure-eight knot.
-/

namespace FlattenedBlochSanity

open FlattenedBloch Complex FurtherTheory

open scoped Real

/-- The log-parameters add up to zero. -/
theorem logParam_sum (F : Flattening) : F.logParam 0 + F.logParam 1 + F.logParam 2 = 0 := by
  simp [Flattening.logParam]

/-- A half period times an integer exponentiates to the sign of its parity. -/
theorem exp_int_pi (n : ℤ) : exp (n * π * I) = (-1 : ℂ) ^ (n : ZMod 2).val := by
  have h : ((n : ℂ) * π * I) = n * (π * I) := mul_assoc _ _ _
  rw [h, exp_int_mul, exp_pi_mul_I]
  rcases Int.even_or_odd n with hn | hn
  · rw [hn.neg_one_zpow, (ZMod.intCast_eq_zero_iff_even).2 hn]; simp
  · rw [hn.neg_one_zpow, (ZMod.intCast_eq_one_iff_odd).2 hn]; simp [ZMod.val_one]

/-- Two steps of either integer are one turn of that logarithm in the positive sense. -/
theorem logParam_add_two : ∀ (z : PreBloch.Shape) (p q : ℤ),
    (⟨z, p + 2, q⟩ : Flattening).logParam 0 =
        (⟨z, p, q⟩ : Flattening).logParam 0 + 2 * π * I ∧
      (⟨z, p, q + 2⟩ : Flattening).logParam 1 =
        (⟨z, p, q⟩ : Flattening).logParam 1 + 2 * π * I := by
  intro z p q
  constructor <;> simp [Flattening.logParam] <;> ring

/-- The elements of `ZMod 2`. -/
theorem two_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- The third log-parameter from the principal logarithm of `1 - 1/z`: the half periods of the
three add up to `-1` in the upper half-plane and to `1` in the lower one. -/
theorem logParam_two (F : Flattening) :
    (0 < F.z.1.im → F.logParam 2 = log (1 - F.z.1⁻¹) + (-1 - F.p - F.q) * π * I) ∧
      (F.z.1.im < 0 → F.logParam 2 = log (1 - F.z.1⁻¹) + (1 - F.p - F.q) * π * I) := by
  have h := PreBlochSanity.log_add_log_add_log F.z.1
  have hl : F.z.1.im ≠ 0 → log (1 - F.z.1)⁻¹ = -log (1 - F.z.1) := fun hz =>
    log_inv _ fun e => hz (by simpa using (arg_eq_pi_iff.1 e).2)
  have e : F.logParam 2 = -(log F.z.1 + F.p * π * I) - (-log (1 - F.z.1) + F.q * π * I) := rfl
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · linear_combination e - h.1 hz + hl hz.ne'
  · linear_combination e - h.2 hz + hl hz.ne

/-- At the cuts the logarithms have imaginary part `π`: that of `z` for negative `z`, that of
`1 - z` for real `z` greater than one. -/
theorem logParam_cut (F : Flattening) (x : ℝ) (hz : F.z.1 = x) :
    (x < 0 → F.logParam 0 = Real.log (-x) + (F.p + 1) * π * I) ∧
      (1 < x → F.logParam 1 = -Real.log (x - 1) + (F.q - 1) * π * I) := by
  have h : ∀ y : ℝ, y < 0 → log (y : ℂ) = Real.log (-y) + π * I := fun y hy => by
    rw [Complex.log, arg_ofReal_of_neg hy, norm_real, Real.norm_eq_abs, abs_of_neg hy]
  constructor <;> intro hx
  · show log F.z.1 + F.p * π * I = _
    rw [hz, h x hx]
    ring
  · show -log (1 - F.z.1) + F.q * π * I = _
    rw [hz, show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; rfl, h _ (by linarith), neg_sub]
    ring

/-- The log-parameters are logarithms of `z`, `1/(1 - z)` and `1 - 1/z`, each up to the sign of
its parity. -/
theorem exp_logParam (F : Flattening) : ∀ k, exp (F.logParam k) =
    (-1 : ℂ) ^ (F.parity k).val * ![F.z.1, (1 - F.z.1)⁻¹, 1 - F.z.1⁻¹] k := by
  have h₀ : F.z.1 ≠ 0 := F.z.2.1
  have h₁ : 1 - F.z.1 ≠ 0 := sub_ne_zero.2 F.z.2.2.symm
  have e₀ : exp (F.logParam 0) = (-1 : ℂ) ^ (F.parity 0).val * F.z.1 := by
    show exp (log F.z.1 + F.p * π * I) = _
    rw [exp_add, exp_log h₀, exp_int_pi, mul_comm]
    rfl
  have e₁ : exp (F.logParam 1) = (-1 : ℂ) ^ (F.parity 1).val * (1 - F.z.1)⁻¹ := by
    show exp (-log (1 - F.z.1) + F.q * π * I) = _
    rw [exp_add, exp_neg, exp_log h₁, exp_int_pi, mul_comm]
    rfl
  intro k
  fin_cases k
  · exact e₀
  · exact e₁
  · have s : exp (F.logParam 2) * (exp (F.logParam 0) * exp (F.logParam 1)) = 1 := by
      rw [← exp_add, ← exp_add, ← exp_zero]
      congr 1
      linear_combination logParam_sum F
    have sgn : ∀ a b : ZMod 2, (-1 : ℂ) ^ (a + b + 1).val * ((-1) ^ a.val * (-1) ^ b.val) = -1 := by
      intro a b
      have hv : ∀ a b : ZMod 2, ((a + b + 1).val + (a.val + b.val)) % 2 = 1 := by decide
      rw [← pow_add, ← pow_add, (Nat.odd_iff.2 (hv a b)).neg_one_pow]
    refine mul_right_cancel₀ (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) (s.trans ?_)
    rw [e₀, e₁]
    have := sgn (F.parity 0) (F.parity 1)
    simp only [Flattening.parity, Matrix.cons_val] at this ⊢
    linear_combination (norm := (simp; field_simp; ring)) (1 : ℂ) * this

/-- A point of the two-component cover, with its second logarithm negated, is a flattening with
even integers. -/
theorem exists_ofCover (w : ExtendedBloch.Cover) : ∃ F : Flattening, F.z.1 = w.proj ∧
    Even F.p ∧ Even F.q ∧ F.logParam 0 = w.1.1 ∧ F.logParam 1 = -w.1.2 := by
  have h1 : Complex.exp w.1.2 = 1 - w.proj := by
    rw [ExtendedBloch.Cover.proj]; linear_combination w.2
  have hne : w.proj ≠ 1 := fun h => exp_ne_zero w.1.2 (by rw [h1, h, sub_self])
  obtain ⟨a, ha⟩ := exp_eq_exp_iff_exists_int.1
    (show exp w.1.1 = exp (log w.proj) by
      rw [ExtendedBloch.Cover.proj, exp_log (exp_ne_zero _)])
  obtain ⟨b, hb⟩ := exp_eq_exp_iff_exists_int.1
    (show exp w.1.2 = exp (log (1 - w.proj)) by rw [exp_log (sub_ne_zero.2 hne.symm), h1])
  refine ⟨⟨⟨w.proj, exp_ne_zero _, hne⟩, 2 * a, -(2 * b)⟩, rfl, even_two_mul a,
    (even_two_mul b).neg, ?_, ?_⟩
  · simp [Flattening.logParam]; linear_combination -ha
  · simp [Flattening.logParam]; linear_combination hb

/-- Lifted five-term configurations of the two-component cover give configurations here. -/
theorem isLiftedFiveTerm_ofCover (w : Fin 5 → ExtendedBloch.Cover)
    (hw : ExtendedBloch.IsLiftedFiveTerm w) (F : Fin 5 → Flattening)
    (hF : ∀ i, (F i).z.1 = (w i).proj ∧ (F i).logParam 0 = (w i).1.1 ∧
      (F i).logParam 1 = -(w i).1.2) : IsLiftedFiveTerm F := by
  obtain ⟨⟨x, y, a, b, c, d, e, h⟩, h₂, h₃, h₄, k₃, k₄⟩ := hw
  refine ⟨⟨x, y, a, b, c, d, e, fun i => (hF i).1.trans (h i)⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [(hF _).2.1, (hF _).2.2, h₂, h₃, h₄, k₃, k₄] <;> ring

/-- For `0 < y < x < 1` there is a configuration. -/
theorem exists_isLiftedFiveTerm :
    ∃ F : Fin 5 → Flattening, IsLiftedFiveTerm F ∧ (F 0).z.1 = 1 / 2 := by
  obtain ⟨w, hw, h₀, -⟩ :=
    ExtendedBlochSanity.exists_isLiftedFiveTerm (1 / 2) (1 / 4) (by norm_num) (by norm_num)
      (by norm_num)
  choose F h₁ _ _ h₂ h₃ using fun i => exists_ofCover (w i)
  refine ⟨F, isLiftedFiveTerm_ofCover w hw F fun i => ⟨h₁ i, h₂ i, h₃ i⟩, ?_⟩
  rw [h₁, ExtendedBloch.Cover.proj, h₀]
  norm_num [← ofReal_exp, Real.exp_log]

/-- A constant family is not a configuration. -/
theorem not_isLiftedFiveTerm_const (F : Flattening) : ¬ IsLiftedFiveTerm fun _ => F := by
  rintro ⟨⟨x, y, -, -, -, -, hxy, h⟩, -⟩
  exact hxy ((h 0).symm.trans (h 1))

/-- Changing one integer of the last flattening destroys a configuration. -/
theorem not_isLiftedFiveTerm_update (F : Fin 5 → Flattening) (hF : IsLiftedFiveTerm F) :
    ¬ IsLiftedFiveTerm (Function.update F 4 ⟨(F 4).z, (F 4).p + 1, (F 4).q⟩) ∧
      ¬ IsLiftedFiveTerm (Function.update F 4 ⟨(F 4).z, (F 4).p, (F 4).q + 1⟩) := by
  obtain ⟨-, -, -, -, h₄, k₄⟩ := hF
  constructor
  · rintro ⟨-, -, -, -, h, -⟩
    simp only [Function.update, Fin.reduceEq, ↓reduceDIte] at h
    rw [← h₄] at h
    simp [Flattening.logParam, add_mul, Real.pi_ne_zero] at h
  · rintro ⟨-, -, -, -, -, h⟩
    simp only [Function.update, Fin.reduceEq, ↓reduceDIte] at h
    rw [← k₄] at h
    simp [Flattening.logParam, add_mul, Real.pi_ne_zero] at h

/-- The values of `ν` and of the forgetful map on a symbol. -/
theorem nu_symbol (F : Flattening) :
    nu (PreBlochGroup.symbol F) = exteriorPower.ιMulti ℤ 2 ![F.logParam 0, F.logParam 1] ∧
      toPreBloch (PreBlochGroup.symbol F) = PreBloch.Group.symbol F.z := by
  constructor
  · rw [nu, PreBlochGroup.symbol, QuotientAddGroup.mk'_apply]
    erw [QuotientAddGroup.lift_mk]
    simp
  · rw [toPreBloch, PreBlochGroup.symbol, QuotientAddGroup.mk'_apply]
    erw [QuotientAddGroup.lift_mk]
    simp

/-- The alternating sum of five elements of an abelian group. -/
def altSum {G : Type} [AddCommGroup G] (x : Fin 5 → G) : G :=
  ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • x i

/-- A lifted five-term relation is zero. -/
theorem symbol_fiveTerm (F : Fin 5 → Flattening) (hF : IsLiftedFiveTerm F) :
    altSum (fun i => PreBlochGroup.symbol (F i)) = 0 := by
  simp only [altSum, PreBlochGroup.symbol, ← map_zsmul, ← map_sum]
  exact (QuotientAddGroup.eq_zero_iff _).2
    (AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ⟨F, hF, rfl⟩))

/-- The parities of the first two log-parameters of a configuration satisfy the five linear
identities. -/
theorem parity_fiveTerm (F : Fin 5 → Flattening) (hF : IsLiftedFiveTerm F) :
    ((F 2).p : ZMod 2) = (F 1).p + (F 0).p ∧
      ((F 3).p : ZMod 2) = (F 1).p + (F 0).p + (F 1).q + (F 0).q ∧
      ((F 3).q : ZMod 2) = (F 2).q + (F 1).q ∧ ((F 4).p : ZMod 2) = (F 1).q + (F 0).q ∧
      ((F 4).q : ZMod 2) = (F 2).q + (F 1).q + (F 0).p := by
  obtain ⟨⟨x, y, hx₀, hx₁, hy₀, hy₁, hxy, h⟩, h₂, h₃, k₃, h₄, k₄⟩ := hF
  have ex : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 hx₁.symm
  have ey : (1 : ℂ) - y ≠ 0 := sub_ne_zero.2 hy₁.symm
  have ey' : y - 1 ≠ 0 := sub_ne_zero.2 hy₁
  have exy : x - y ≠ 0 := sub_ne_zero.2 hxy
  have sgn : ∀ a b : ZMod 2, ∀ c : ℂ, c ≠ 0 → (-1 : ℂ) ^ a.val * c = (-1) ^ b.val * c → a = b := by
    intro a b c hc he
    have := mul_right_cancel₀ hc he
    rcases two_cases a with rfl | rfl <;> rcases two_cases b with rfl | rfl <;>
      first | rfl | (norm_num [ZMod.val_one] at this)
  have mul : ∀ a b : ZMod 2, (-1 : ℂ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
    intro a b
    rw [← pow_add, ZMod.val_add, neg_one_pow_eq_pow_mod_two (R := ℂ) (n := a.val + b.val)]
  have inv : ∀ a : ZMod 2, ((-1 : ℂ) ^ a.val)⁻¹ = (-1) ^ a.val := by
    intro a
    rcases two_cases a with rfl | rfl <;> norm_num [ZMod.val_one]
  have E := fun i k => exp_logParam (F i) k
  refine ⟨sgn _ _ (y / x) (div_ne_zero hy₀ hx₀) ?_,
    sgn _ _ ((1 - x⁻¹) / (1 - y⁻¹)) ?_ ?_, sgn _ _ ((x * (1 - y)) / (x - y))
      (div_ne_zero (mul_ne_zero hx₀ ey) exy) ?_,
    sgn _ _ ((1 - x) / (1 - y)) (div_ne_zero ex ey) ?_,
    sgn _ _ ((1 - y) / (x - y)) (div_ne_zero ey exy) ?_⟩
  · have := congrArg exp h₂
    rw [E, exp_sub, E, E] at this
    simp only [Flattening.parity, Matrix.cons_val, h, mul] at this ⊢
    rw [this, div_eq_mul_inv, mul_inv, inv]
    ring
  · refine div_ne_zero ?_ ?_
    · rwa [ne_eq, sub_eq_zero, eq_comm, inv_eq_one]
    · rwa [ne_eq, sub_eq_zero, eq_comm, inv_eq_one]
  · have := congrArg exp h₃
    simp only [exp_sub, exp_add, E] at this
    simp only [Flattening.parity, Matrix.cons_val, h, mul] at this ⊢
    rw [this, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, inv, inv, inv_inv]
    field_simp
    ring
  · have := congrArg exp k₃
    simp only [exp_sub, E] at this
    simp only [Flattening.parity, Matrix.cons_val, h, mul] at this ⊢
    have e : (1 - (1 - x⁻¹) / (1 - y⁻¹))⁻¹ = x * (1 - y) / (x - y) := by
      rw [← inv_inj, inv_inv, inv_div]
      field_simp
      ring
    rw [e] at this
    rw [this, div_eq_mul_inv, mul_inv, inv, inv_inv]
    field_simp
  · have := congrArg exp h₄
    simp only [exp_sub, E] at this
    simp only [Flattening.parity, Matrix.cons_val, h, mul] at this ⊢
    rw [this, div_eq_mul_inv, mul_inv, inv, inv_inv]
    field_simp
  · have := congrArg exp k₄
    simp only [exp_sub, E] at this
    simp only [Flattening.parity, Matrix.cons_val, h, mul] at this ⊢
    have e : (1 - (1 - x) / (1 - y))⁻¹ = (1 - y) / (x - y) := by
      rw [← inv_inj, inv_inv, inv_div]
      field_simp
      ring
    rw [e] at this
    rw [this, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, inv, inv, inv_inv]
    field_simp

/-- The product of the two parities of a flattening. -/
def pqMod (F : Flattening) : ZMod 2 :=
  (F.p : ZMod 2) * F.q

/-- The transfer element `(z; 1, 1) + (z; 0, 0) - (z; 1, 0) - (z; 0, 1)`. -/
noncomputable def kappa (z : PreBloch.Shape) : Flattening →₀ ℤ :=
  Finsupp.single ⟨z, 1, 1⟩ 1 + Finsupp.single ⟨z, 0, 0⟩ 1 - Finsupp.single ⟨z, 1, 0⟩ 1 -
    Finsupp.single ⟨z, 0, 1⟩ 1

/-- The transfer element is not a consequence of the lifted five-term relations alone. -/
theorem kappa_notMem_fiveTermRelations (z : PreBloch.Shape) : kappa z ∉ fiveTermRelations := by
  let φ : (Flattening →₀ ℤ) →+ ZMod 2 :=
    Finsupp.liftAddHom fun F : Flattening => zmultiplesHom (ZMod 2) (pqMod F)
  have hφ : fiveTermRelations ≤ φ.ker := (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨h₂, h₃, k₃, h₄, k₄⟩ := parity_fiveTerm F hF
    have key : ∀ a b c d e : ZMod 2, a * b + c * d + (c + a) * e +
        (c + a + d + b) * (e + d) + (d + b) * (e + d + a) = 0 := by decide
    simp only [φ, SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum, map_zsmul,
      Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
    simp [Fin.sum_univ_five, pqMod, h₂, h₃, k₃, h₄, k₄, CharTwo.neg_eq]
    linear_combination key (F 0).p (F 0).q (F 1).p (F 1).q (F 2).q
  intro h
  have := hφ h
  simp only [AddMonoidHom.mem_ker, kappa, map_sub, map_add, φ,
    Finsupp.liftAddHom_apply_single] at this
  simp [pqMod] at this

/-- A logarithm of a complex number up to sign is its principal logarithm moved by half periods. -/
theorem exists_log_add (w c : ℂ) (h : exp w = c ∨ exp w = -c) :
    ∃ n : ℤ, w = log c + n * π * I := by
  have hc : c ≠ 0 := by rintro rfl; rcases h with h | h <;> simp [exp_ne_zero] at h
  rcases h with h | h
  · obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (h.trans (exp_log hc).symm)
    exact ⟨2 * k, by rw [hk]; push_cast; ring⟩
  · obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1
      (show exp w = exp (log c + π * I) by rw [exp_add, exp_log hc, exp_pi_mul_I, h]; ring)
    exact ⟨2 * k + 1, by rw [hk]; push_cast; ring⟩

/-- For all `x`, `y` there is a configuration with these two shapes first. -/
theorem exists_isLiftedFiveTerm_of_ne (x y : PreBloch.Shape) (hxy : x.1 ≠ y.1) :
    ∃ F : Fin 5 → Flattening, IsLiftedFiveTerm F ∧ (F 0).z = x ∧ (F 1).z = y := by
  obtain ⟨x, hx₀, hx₁⟩ := x
  obtain ⟨y, hy₀, hy₁⟩ := y
  simp only at hxy
  have ex : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 hx₁.symm
  have ey : (1 : ℂ) - y ≠ 0 := sub_ne_zero.2 hy₁.symm
  have exy : x - y ≠ 0 := sub_ne_zero.2 hxy
  have ix : (1 : ℂ) - x⁻¹ ≠ 0 := sub_ne_zero.2 fun e => hx₁ (inv_eq_one.1 e.symm)
  have iy : (1 : ℂ) - y⁻¹ ≠ 0 := sub_ne_zero.2 fun e => hy₁ (inv_eq_one.1 e.symm)
  have hz₂ : y / x ≠ 0 ∧ y / x ≠ 1 :=
    ⟨div_ne_zero hy₀ hx₀, fun e => hxy ((div_eq_one_iff_eq hx₀).1 e).symm⟩
  have hz₃ : (1 - x⁻¹) / (1 - y⁻¹) ≠ 0 ∧ (1 - x⁻¹) / (1 - y⁻¹) ≠ 1 :=
    ⟨div_ne_zero ix iy, fun e => hxy (by simpa using (div_eq_one_iff_eq iy).1 e)⟩
  have hz₄ : (1 - x) / (1 - y) ≠ 0 ∧ (1 - x) / (1 - y) ≠ 1 :=
    ⟨div_ne_zero ex ey, fun e => hxy (by simpa using (div_eq_one_iff_eq ey).1 e)⟩
  have e₀ : exp (log x) = x := exp_log hx₀
  have e₁ : exp (log y) = y := exp_log hy₀
  have f₀ : exp (-log (1 - x)) = (1 - x)⁻¹ := by rw [exp_neg, exp_log ex]
  have f₁ : exp (-log (1 - y)) = (1 - y)⁻¹ := by rw [exp_neg, exp_log ey]
  have f₂ : exp (-log (1 - y / x)) = (1 - y / x)⁻¹ := by
    rw [exp_neg, exp_log (sub_ne_zero.2 hz₂.2.symm)]
  obtain ⟨p₂, h₂⟩ := exists_log_add (log y - log x) (y / x)
    (Or.inl (by rw [exp_sub, e₀, e₁]))
  obtain ⟨p₃, h₃⟩ := exists_log_add (log y - log x + -log (1 - y) - -log (1 - x))
    ((1 - x⁻¹) / (1 - y⁻¹)) (Or.inl (by
      rw [exp_sub, exp_add, exp_sub, e₀, e₁, f₀, f₁]
      field_simp
      ring))
  obtain ⟨q₃, k₃⟩ := exists_log_add (log (1 - y / x) - log (1 - y))
    (1 - (1 - x⁻¹) / (1 - y⁻¹)) (Or.inl (by
      rw [exp_sub, exp_log ey, exp_log (sub_ne_zero.2 hz₂.2.symm)]
      field_simp
      ring))
  obtain ⟨p₄, h₄⟩ := exists_log_add (-log (1 - y) - -log (1 - x)) ((1 - x) / (1 - y))
    (Or.inl (by rw [exp_sub, f₀, f₁]; field_simp))
  obtain ⟨q₄, k₄⟩ := exists_log_add (log (1 - y / x) - log (1 - y) + log x)
    (1 - (1 - x) / (1 - y)) (Or.inl (by
      rw [exp_add, exp_sub, e₀, exp_log ey, exp_log (sub_ne_zero.2 hz₂.2.symm)]
      field_simp
      ring))
  refine ⟨![⟨⟨x, hx₀, hx₁⟩, 0, 0⟩, ⟨⟨y, hy₀, hy₁⟩, 0, 0⟩, ⟨⟨_, hz₂⟩, p₂, 0⟩,
    ⟨⟨_, hz₃⟩, p₃, -q₃⟩, ⟨⟨_, hz₄⟩, p₄, -q₄⟩], ⟨⟨x, y, hx₀, hx₁, hy₀, hy₁, hxy, fun i => ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · fin_cases i <;> rfl
  all_goals simp only [Flattening.logParam, Matrix.cons_val]; push_cast
  · linear_combination -h₂
  · linear_combination -h₃
  · linear_combination k₃
  · linear_combination -h₄
  · linear_combination k₄

/-- Forgetting the integers maps the lifted five-term relations onto the five-term relations of the
pre-Bloch group, and the transfer relations to zero. -/
theorem map_fiveTermRelations :
    fiveTermRelations.map (Finsupp.mapDomain.addMonoidHom Flattening.z) =
      PreBloch.fiveTermRelations ∧
    transferRelations.map (Finsupp.mapDomain.addMonoidHom Flattening.z) = ⊥ := by
  constructor
  · rw [PreBlochSanity.fiveTermRelations_eq, fiveTermRelations, AddMonoidHom.map_closure]
    refine congrArg AddSubgroup.closure (Set.ext fun r => ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨F, ⟨⟨x, y, -, -, -, -, hxy, hF⟩, -⟩, rfl⟩, rfl⟩
      refine ⟨fun i => (F i).z, by simp [hF, hxy], ?_, ?_, ?_,
        by simp [Finsupp.mapDomain_single]⟩
      all_goals simp [hF]
    · rintro ⟨s, hne, h₂, h₃, h₄, rfl⟩
      obtain ⟨F, hF, e₀, e₁⟩ := exists_isLiftedFiveTerm_of_ne (s 0) (s 1) hne
      obtain ⟨x, y, -, -, -, -, -, hz⟩ := hF.1
      have hx : (s 0).1 = x := by rw [← e₀, hz]; rfl
      have hy : (s 1).1 = y := by rw [← e₁, hz]; rfl
      have hs : ∀ i, (F i).z = s i := fun i => Subtype.ext <| by
        rw [hz]
        fin_cases i
        exacts [hx.symm, hy.symm, by simp [h₂, hx, hy], by simp [h₃, hx, hy], by simp [h₄, hx, hy]]
      exact ⟨_, ⟨F, hF, rfl⟩, by simp [Finsupp.mapDomain_single, hs]⟩
  · rw [eq_bot_iff, transferRelations, AddMonoidHom.map_closure, AddSubgroup.closure_le]
    rintro _ ⟨_, ⟨z, p, q, p', q', rfl⟩, rfl⟩
    simp only [map_sub, map_add]
    simp [Finsupp.mapDomain_single]

/-- The moves of the integers of a configuration: `v = (a, b, c, d, e)` adds `a`, `b` to the first
integers of the first two flattenings and `c`, `d`, `e` to the second of the first three, and
moves the others as the five equations require. -/
def move (F : Fin 5 → Flattening) (v : ℤ × ℤ × ℤ × ℤ × ℤ) : Fin 5 → Flattening :=
  match v with
  | (a, b, c, d, e) => ![⟨(F 0).z, (F 0).p + a, (F 0).q + c⟩, ⟨(F 1).z, (F 1).p + b, (F 1).q + d⟩,
      ⟨(F 2).z, (F 2).p + (b - a), (F 2).q + e⟩,
      ⟨(F 3).z, (F 3).p + (b - a + d - c), (F 3).q + (e - d)⟩,
      ⟨(F 4).z, (F 4).p + (d - c), (F 4).q + (e - d - a)⟩]

/-- A move of a configuration is a configuration. -/
theorem isLiftedFiveTerm_move (F : Fin 5 → Flattening) (hF : IsLiftedFiveTerm F)
    (v : ℤ × ℤ × ℤ × ℤ × ℤ) : IsLiftedFiveTerm (move F v) := by
  obtain ⟨a, b, c, d, e⟩ := v
  obtain ⟨⟨x, y, hx₀, hx₁, hy₀, hy₁, hxy, h⟩, h₂, h₃, k₃, h₄, k₄⟩ := hF
  simp only [Flattening.logParam, Matrix.cons_val] at h₂ h₃ k₃ h₄ k₄
  refine ⟨⟨x, y, hx₀, hx₁, hy₀, hy₁, hxy, fun i => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> exact h _
  all_goals simp only [move, Flattening.logParam, Matrix.cons_val]; push_cast
  · linear_combination h₂
  · linear_combination h₃
  · linear_combination k₃
  · linear_combination h₄
  · linear_combination k₄

/-- Two configurations of the same shapes are moves of each other. -/
theorem exists_move {F G : Fin 5 → Flattening} (hF : IsLiftedFiveTerm F) (hG : IsLiftedFiveTerm G)
    (h : ∀ i, (F i).z = (G i).z) : ∃ v, F = move G v := by
  obtain ⟨h₂, h₃, k₃, h₄, k₄⟩ := FlattenedBlochGroup.sub_eq_of_isLiftedFiveTerm hF hG h
  refine ⟨((F 0).p - (G 0).p, (F 1).p - (G 1).p, (F 0).q - (G 0).q, (F 1).q - (G 1).q,
    (F 2).q - (G 2).q), funext fun i => ?_⟩
  have e : ∀ (A : Flattening) (z : PreBloch.Shape) (p q : ℤ), A.z = z → A.p = p → A.q = q →
      A = ⟨z, p, q⟩ := by
    rintro _ _ _ _ rfl rfl rfl
    rfl
  fin_cases i
  · exact e (F 0) _ _ _ (h 0) (by ring) (by ring)
  · exact e (F 1) _ _ _ (h 1) (by ring) (by ring)
  · exact e (F 2) _ _ _ (h 2) (by linear_combination h₂) (by ring)
  · exact e (F 3) _ _ _ (h 3) (by linear_combination h₃) (by linear_combination k₃)
  · exact e (F 4) _ _ _ (h 4) (by linear_combination h₄) (by linear_combination k₄)

/-- The lifted five-term configurations are the moves of one component of the 5-tuples of
flattenings over the five-term locus: that of the 5-tuples with vanishing integers and all shapes
in the upper half-plane. -/
theorem isLiftedFiveTerm_iff_joinedIn (F : Fin 5 → Flattening) : IsLiftedFiveTerm F ↔
    ∃ (B G : Fin 5 → Flattening) (v : ℤ × ℤ × ℤ × ℤ × ℤ),
      (∀ i, 0 < (B i).z.1.im ∧ (B i).p = 0 ∧ (B i).q = 0) ∧
      JoinedIn {w | ∃ H : Fin 5 → Flattening, (∃ x y : ℂ, x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ x ≠ y ∧
          ∀ i, (H i).z.1 = ![x, y, y / x, (1 - x⁻¹) / (1 - y⁻¹), (1 - x) / (1 - y)] i) ∧
          w = fun i => (H i).logParam}
        (fun i => (B i).logParam) (fun i => (G i).logParam) ∧ F = move G v := by
  have hS : {w | ∃ H : Fin 5 → Flattening, (∃ x y : ℂ, x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ x ≠ y ∧
      ∀ i, (H i).z.1 = ![x, y, y / x, (1 - x⁻¹) / (1 - y⁻¹), (1 - x) / (1 - y)] i) ∧
      w = fun i => (H i).logParam} = FlattenedBlochGroup.fiveLocus := by
    refine Set.ext fun w => exists_congr fun H => and_congr_left' ?_
    exact ⟨fun ⟨x, y, h₀, h₁, h₂, h₃, h₄, h⟩ => ⟨(x, y), ⟨h₀, h₁, h₂, h₃, h₄⟩, h⟩,
      fun ⟨u, ⟨h₀, h₁, h₂, h₃, h₄⟩, h⟩ => ⟨u.1, u.2, h₀, h₁, h₂, h₃, h₄, h⟩⟩
  rw [hS]
  constructor
  · intro hF
    obtain ⟨⟨v, hv, hz⟩, -⟩ := (FlattenedBlochGroup.isLiftedFiveTerm_iff_defect F).1 hF
    have hu : ((1 + I) / 4, I) ∈ FlattenedBlochGroup.fivePairs := by
      refine ⟨fun h => ?_, fun h => ?_, I_ne_zero, fun h => ?_, fun h => ?_⟩ <;>
        simpa using congrArg Complex.im h
    let B : Fin 5 → Flattening := fun i => ⟨⟨FlattenedBlochGroup.fiveShapes ((1 + I) / 4) I i,
      (FlattenedBlochGroup.fiveShapes_ne hu i).1, fun h =>
        (FlattenedBlochGroup.fiveShapes_ne hu i).2 (sub_eq_zero.2 h.symm)⟩, 0, 0⟩
    have hB : ∀ i, 0 < (B i).z.1.im := by
      intro i
      show 0 < (FlattenedBlochGroup.fiveShapes ((1 + I) / 4) I i).im
      fin_cases i <;>
        norm_num [FlattenedBlochGroup.fiveShapes, Complex.div_im, Complex.div_re,
          Complex.normSq_apply]
    obtain ⟨G, hG, hj⟩ := FlattenedBlochGroup.exists_joinedIn (F := B) hu (fun i => rfl) hv
    obtain ⟨w, hw⟩ := exists_move hF (FlattenedBlochGroup.isLiftedFiveTerm_of_joinedIn
      (FlattenedBlochGroup.isLiftedFiveTerm_of_im_pos hu (fun i => rfl) hB (fun _ => rfl)
        fun _ => rfl) hj) fun i => Subtype.ext ((hz i).trans (hG i).symm)
    exact ⟨B, G, w, fun i => ⟨hB i, rfl, rfl⟩, hj, hw⟩
  · rintro ⟨B, G, v, hB, hj, rfl⟩
    obtain ⟨H, ⟨u, hu, hH⟩, e⟩ := hj.source_mem
    obtain rfl : B = H := funext fun i => FlattenedBlochGroup.logParam_injective (congrFun e i)
    exact isLiftedFiveTerm_move G (FlattenedBlochGroup.isLiftedFiveTerm_of_joinedIn
      (FlattenedBlochGroup.isLiftedFiveTerm_of_im_pos hu hH (fun i => (hB i).1)
        (fun i => (hB i).2.1) fun i => (hB i).2.2) hj) v

/-- The five shapes of `x ≠ y` are all in the upper half-plane exactly when `y` is there and `x` lies
inside the triangle with the corners `0`, `1` and `y`. -/
theorem im_pos_iff_mem_triangle {x y : ℂ} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (hy₀ : y ≠ 0) (hy₁ : y ≠ 1)
    (h : x ≠ y) :
    (∀ i, 0 < (![x, y, y / x, (1 - x⁻¹) / (1 - y⁻¹), (1 - x) / (1 - y)] i).im) ↔
      0 < y.im ∧ x ∈ interior (convexHull ℝ {0, 1, y}) :=
  FurtherNotions.FiveTermTriangle.forall_im_pos_iff ⟨hx₀, hx₁, hy₀, hy₁, h⟩

/-- The space of these pairs is contractible, so all five logarithms are continuous on it. -/
theorem contractibleSpace_im_pos : ContractibleSpace {u : ℂ × ℂ //
    (u.1 ≠ 0 ∧ u.1 ≠ 1 ∧ u.2 ≠ 0 ∧ u.2 ≠ 1 ∧ u.1 ≠ u.2) ∧ ∀ i, 0 < (![u.1, u.2, u.2 / u.1,
      (1 - u.1⁻¹) / (1 - u.2⁻¹), (1 - u.1) / (1 - u.2)] i).im} :=
  FurtherNotions.FiveTermTriangle.contractibleSpace

/-- Two lifted five-term configurations are joined by a path of such configurations exactly when the
parities of `p₀`, `q₀`, `p₁`, `q₁` and `q₂` agree. -/
theorem joinedIn_iff_parity {F G : Fin 5 → Flattening} (hF : IsLiftedFiveTerm F)
    (hG : IsLiftedFiveTerm G) :
    JoinedIn {w | ∃ H, IsLiftedFiveTerm H ∧ w = fun i => (H i).logParam}
        (fun i => (F i).logParam) (fun i => (G i).logParam) ↔
      ((F 0).p : ZMod 2) = (G 0).p ∧ ((F 0).q : ZMod 2) = (G 0).q ∧
        ((F 1).p : ZMod 2) = (G 1).p ∧ ((F 1).q : ZMod 2) = (G 1).q ∧
        ((F 2).q : ZMod 2) = (G 2).q := by
  refine (FurtherNotions.FiveTermComponents.joinedIn_iff_parity hF hG).trans ?_
  simp [FurtherNotions.FiveTermComponents.integers, Fin.forall_fin_succ]

/-- The space of the lifted five-term configurations has `2⁵` path components. -/
theorem card_components :
    Nat.card (ZerothHomotopy {w : Fin 5 → Fin 3 → ℂ | ∃ H, IsLiftedFiveTerm H ∧
      w = fun i => (H i).logParam}) = 2 ^ 5 :=
  FurtherNotions.FiveTermComponents.card_zerothHomotopy

/-- The index of the log-parameter at the edge of the vertices `s ≠ t` of a tetrahedron; opposite
edges have the same one. -/
def edge (s t : Fin 4) : Fin 3 :=
  ![![0, 0, 2, 1], ![0, 0, 1, 2], ![2, 1, 0, 0], ![1, 2, 0, 0]] s t

/-- The signed sum of the log-parameters at the edge of the vertices `a` and `b` over the three of
the five tetrahedra of five points that have this edge, the `i`-th of which lacks the vertex `i`. -/
noncomputable def edgeSum (F : Fin 5 → Flattening) (a b : Fin 5) : ℂ :=
  ∑ x : Fin 5 × Fin 4 × Fin 4 with x.1.succAbove x.2.1 = a ∧ x.1.succAbove x.2.2 = b,
    (-1) ^ (x.1 : ℕ) * (F x.1).logParam (edge x.2.1 x.2.2)

/-- The three terms of the sum at an edge. -/
theorem edgeSum_eq (F : Fin 5 → Flattening) {a b : Fin 5} (x y z : Fin 5 × Fin 4 × Fin 4)
    (h : ({w | w.1.succAbove w.2.1 = a ∧ w.1.succAbove w.2.2 = b} :
      Finset (Fin 5 × Fin 4 × Fin 4)) = {x, y, z}) (hn : x ∉ ({y, z} : Finset _) ∧ y ≠ z) :
    edgeSum F a b = (-1) ^ (x.1 : ℕ) * (F x.1).logParam (edge x.2.1 x.2.2) +
      ((-1) ^ (y.1 : ℕ) * (F y.1).logParam (edge y.2.1 y.2.2) +
        (-1) ^ (z.1 : ℕ) * (F z.1).logParam (edge z.2.1 z.2.2)) := by
  rw [edgeSum, h, Finset.sum_insert hn.1, Finset.sum_pair hn.2]

/-- Five flattenings are a lifted five-term configuration exactly when they are flattenings of the
five ideal tetrahedra of five distinct points whose log-parameters add up to zero at each of the
ten edges. -/
theorem isLiftedFiveTerm_iff_edgeSum (F : Fin 5 → Flattening) : IsLiftedFiveTerm F ↔
    (∃ (v : Fin 5 → OnePoint ℂ) (hv : Function.Injective v), ∀ i, (F i).z =
      PreBloch.shape (v ∘ i.succAbove) (hv.comp Fin.succAbove_right_injective)) ∧
    ∀ a b, a < b → edgeSum F a b = 0 := by
  have w₂ : ∀ i, (F i).logParam 2 = -(F i).logParam 0 - (F i).logParam 1 := fun i => by
    linear_combination logParam_sum (F i)
  have e₀₁ := edgeSum_eq F (a := 0) (b := 1) (2, 0, 1) (3, 0, 1) (4, 0, 1) (by decide) (by decide)
  have e₀₂ := edgeSum_eq F (a := 0) (b := 2) (1, 0, 1) (3, 0, 2) (4, 0, 2) (by decide) (by decide)
  have e₀₃ := edgeSum_eq F (a := 0) (b := 3) (1, 0, 2) (2, 0, 2) (4, 0, 3) (by decide) (by decide)
  have e₀₄ := edgeSum_eq F (a := 0) (b := 4) (1, 0, 3) (2, 0, 3) (3, 0, 3) (by decide) (by decide)
  have e₁₂ := edgeSum_eq F (a := 1) (b := 2) (0, 0, 1) (3, 1, 2) (4, 1, 2) (by decide) (by decide)
  have e₁₃ := edgeSum_eq F (a := 1) (b := 3) (0, 0, 2) (2, 1, 2) (4, 1, 3) (by decide) (by decide)
  have e₁₄ := edgeSum_eq F (a := 1) (b := 4) (0, 0, 3) (2, 1, 3) (3, 1, 3) (by decide) (by decide)
  have e₂₃ := edgeSum_eq F (a := 2) (b := 3) (0, 1, 2) (1, 1, 2) (4, 2, 3) (by decide) (by decide)
  have e₂₄ := edgeSum_eq F (a := 2) (b := 4) (0, 1, 3) (1, 1, 3) (3, 2, 3) (by decide) (by decide)
  have e₃₄ := edgeSum_eq F (a := 3) (b := 4) (0, 2, 3) (1, 2, 3) (2, 2, 3) (by decide) (by decide)
  simp only [edge, Matrix.cons_val, w₂] at e₀₁ e₀₂ e₀₃ e₀₄ e₁₂ e₁₃ e₁₄ e₂₃ e₂₄ e₃₄
  norm_num at e₀₁ e₀₂ e₀₃ e₀₄ e₁₂ e₁₃ e₁₄ e₂₃ e₂₄ e₃₄
  constructor
  · rintro ⟨⟨x, y, hx₀, hx₁, hy₀, hy₁, hxy, h⟩, k₂, k₃, l₃, k₄, l₄⟩
    obtain ⟨v, hv, v₀, v₁⟩ := PreBlochSanity.exists_relation (F 0).z (F 1).z
      fun e => hxy ((h 0).symm.trans (e.trans (h 1)))
    obtain ⟨-, v₂, v₃, v₄⟩ := PreBlochSanity.relation_values v hv
    simp only [v₀, v₁] at v₂ v₃ v₄
    have f₀ : (F 0).z.1 = x := h 0
    have f₁ : (F 1).z.1 = y := h 1
    refine ⟨⟨v, hv, fun i => Subtype.ext ?_⟩, fun a b hab => ?_⟩
    · fin_cases i
      · exact congrArg Subtype.val v₀.symm
      · exact congrArg Subtype.val v₁.symm
      · exact ((h 2).trans (by simp [f₀, f₁])).trans v₂.symm
      · exact ((h 3).trans (by simp [f₀, f₁])).trans v₃.symm
      · exact ((h 4).trans (by simp [f₀, f₁])).trans v₄.symm
    · simp only [k₂, k₃, l₃, k₄, l₄] at e₀₁ e₀₂ e₀₃ e₀₄ e₁₂ e₁₃ e₁₄ e₂₃ e₂₄ e₃₄
      ring_nf at e₀₁ e₀₂ e₀₃ e₀₄ e₁₂ e₁₃ e₁₄ e₂₃ e₂₄ e₃₄
      fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
      exacts [e₀₁, e₀₂, e₀₃, e₀₄, e₁₂, e₁₃, e₁₄, e₂₃, e₂₄, e₃₄]
  · rintro ⟨⟨v, hv, h⟩, he⟩
    obtain ⟨v₁, v₂, v₃, v₄⟩ := PreBlochSanity.relation_values v hv
    simp only [← h] at v₁ v₂ v₃ v₄
    refine ⟨⟨(F 0).z, (F 1).z, (F 0).z.2.1, (F 0).z.2.2, (F 1).z.2.1, (F 1).z.2.2, v₁, fun i => ?_⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i
      exacts [rfl, rfl, v₂, v₃, v₄]
    · linear_combination he 3 4 (by decide) - e₃₄
    · linear_combination e₂₄ - he 2 4 (by decide)
    · linear_combination e₀₄ - he 0 4 (by decide)
    · linear_combination he 2 3 (by decide) - e₂₃
    · linear_combination he 1 2 (by decide) - e₁₂ - he 0 4 (by decide) + e₀₄

/-- Three flattenings over the first three shapes extend to a lifted configuration exactly when
their log-parameters add up to zero at the common edge, and then in one way. -/
theorem existsUnique_isLiftedFiveTerm_iff (A B C : Flattening) (hAB : A.z.1 ≠ B.z.1)
    (hC : C.z.1 = B.z.1 / A.z.1) :
    (∃! F : Fin 5 → Flattening, IsLiftedFiveTerm F ∧ F 0 = A ∧ F 1 = B ∧ F 2 = C) ↔
      A.logParam 0 - B.logParam 0 + C.logParam 0 = 0 := by
  constructor
  · rintro ⟨F, ⟨hF, rfl, rfl, rfl⟩, -⟩
    linear_combination hF.2.1
  · intro h
    have hz : ∀ K, IsLiftedFiveTerm K → K 0 = A → K 1 = B → ∀ i, (K i).z.1 =
        ![A.z.1, B.z.1, B.z.1 / A.z.1, (1 - A.z.1⁻¹) / (1 - B.z.1⁻¹),
          (1 - A.z.1) / (1 - B.z.1)] i := by
      rintro K ⟨⟨x, y, -, -, -, -, -, hK⟩, -⟩ rfl rfl i
      rw [show (K 0).z.1 = x from hK 0, show (K 1).z.1 = y from hK 1]
      exact hK i
    obtain ⟨F, hF, h₀, h₁⟩ := exists_isLiftedFiveTerm_of_ne A.z B.z hAB
    have hG := isLiftedFiveTerm_move F hF (A.p - (F 0).p, B.p - (F 1).p, A.q - (F 0).q,
      B.q - (F 1).q, C.q - (F 2).q)
    set G := move F _ with hGF
    have g₀ : G 0 = A := by simp [hGF, move, h₀]
    have g₁ : G 1 = B := by simp [hGF, move, h₁]
    have g₂ : G 2 = C := by
      have e₀ : (G 2).logParam 0 = C.logParam 0 := by
        rw [hG.2.1, g₀, g₁]
        linear_combination -h
      have e₁ : (G 2).logParam 1 = C.logParam 1 := by
        have q : (G 2).q = C.q := by simp [hGF, move]
        have z : (G 2).z.1 = C.z.1 := (hz G hG g₀ g₁ 2).trans hC.symm
        simp only [Flattening.logParam, Matrix.cons_val, q, z]
      refine FlattenedBlochGroup.logParam_injective (funext fun k => ?_)
      fin_cases k
      exacts [e₀, e₁, show (G 2).logParam 2 = C.logParam 2 by
        linear_combination logParam_sum (G 2) - logParam_sum C - e₀ - e₁]
    refine ⟨G, ⟨hG, g₀, g₁, g₂⟩, fun H ⟨hH, k₀, k₁, k₂⟩ => ?_⟩
    have z : ∀ i, (H i).z = (G i).z := fun i =>
      Subtype.ext ((hz H hH k₀ k₁ i).trans (hz G hG g₀ g₁ i).symm)
    obtain ⟨⟨a, b, c, d, e⟩, rfl⟩ := exists_move hH hG z
    have a₀ := congrArg Flattening.p (k₀.trans g₀.symm)
    have c₀ := congrArg Flattening.q (k₀.trans g₀.symm)
    have b₀ := congrArg Flattening.p (k₁.trans g₁.symm)
    have d₀ := congrArg Flattening.q (k₁.trans g₁.symm)
    have e₀ := congrArg Flattening.q (k₂.trans g₂.symm)
    simp only [move, Matrix.cons_val, add_eq_left] at a₀ b₀ c₀ d₀ e₀
    subst a₀ b₀ c₀ d₀ e₀
    funext i
    fin_cases i <;> simp [move]

/-- Any two flattenings over different shapes are the third and the fourth term of a lifted
five-term configuration: the relation has all lifts that the five equations leave free. -/
theorem exists_isLiftedFiveTerm_prescribed (G H : Flattening) (hne : G.z.1 ≠ H.z.1) :
    ∃ F, IsLiftedFiveTerm F ∧ F 2 = G ∧ F 3 = H := by
  obtain ⟨⟨z, hz₀, hz₁⟩, p, q⟩ := G
  obtain ⟨⟨w, hw₀, hw₁⟩, p', q'⟩ := H
  simp only at hne
  have ew : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 hw₁.symm
  have ezw : z - w ≠ 0 := sub_ne_zero.2 hne
  let x := (z - w) / (z * (1 - w))
  let y := (z - w) / (1 - w)
  have hx₀ : x ≠ 0 := div_ne_zero ezw (mul_ne_zero hz₀ ew)
  have hy₀ : y ≠ 0 := div_ne_zero ezw ew
  have hx₁ : x ≠ 1 := fun e => by
    rw [div_eq_one_iff_eq (mul_ne_zero hz₀ ew)] at e
    exact mul_ne_zero hw₀ (sub_ne_zero.2 hz₁) (by linear_combination e)
  have hy₁ : y ≠ 1 := fun e => by
    rw [div_eq_one_iff_eq ew] at e
    exact hz₁ (by linear_combination e)
  have hyx : y / x = z := by simp only [x, y]; field_simp
  have hxy : x ≠ y := fun e => hz₁ (by rw [← hyx, e, div_self hy₀])
  obtain ⟨F, hF, h₀, h₁⟩ := exists_isLiftedFiveTerm_of_ne ⟨x, hx₀, hx₁⟩ ⟨y, hy₀, hy₁⟩ hxy
  obtain ⟨⟨a, b, -, -, -, -, -, h⟩, -⟩ := id hF
  have ha : x = a := by simpa [h₀] using h 0
  have hb : y = b := by simpa [h₁] using h 1
  subst ha hb
  let e := q - (F 2).q
  let d := e - (q' - (F 3).q)
  refine ⟨move F (0, p - (F 2).p, p - (F 2).p + d - (p' - (F 3).p), d, e),
    isLiftedFiveTerm_move F hF _, ?_, ?_⟩
  · have hz : (F 2).z = ⟨z, hz₀, hz₁⟩ := Subtype.ext ((h 2).trans hyx)
    simp [move, hz, e]
  · have hw : (F 3).z = ⟨w, hw₀, hw₁⟩ := Subtype.ext <| by
      rw [h 3]
      have : (1 : ℂ) - y⁻¹ ≠ 0 := sub_ne_zero.2 fun e => hy₁ (inv_eq_one.1 e.symm)
      simp only [Matrix.cons_val]
      rw [div_eq_iff this]
      simp only [x, y]
      field_simp
      ring
    simp [move, hw, e, d]

/-- The mixed second difference at a flattening. -/
noncomputable def mixed (F : Flattening) : Flattening →₀ ℤ :=
  Finsupp.single ⟨F.z, F.p + 1, F.q + 1⟩ 1 + Finsupp.single F 1 -
    Finsupp.single ⟨F.z, F.p + 1, F.q⟩ 1 - Finsupp.single ⟨F.z, F.p, F.q + 1⟩ 1

/-- The second difference in the first integer at a flattening. -/
noncomputable def second (F : Flattening) : Flattening →₀ ℤ :=
  Finsupp.single ⟨F.z, F.p + 1, F.q⟩ 1 + Finsupp.single ⟨F.z, F.p - 1, F.q⟩ 1 -
    2 • Finsupp.single F 1

/-- The relation of a moved configuration. -/
noncomputable def moved (F : Fin 5 → Flattening) (v : ℤ × ℤ × ℤ × ℤ × ℤ) : Flattening →₀ ℤ :=
  ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (move F v i) 1

/-- The relation of a moved configuration is a five-term relation. -/
theorem moved_mem (F : Fin 5 → Flattening) (hF : IsLiftedFiveTerm F) (v : ℤ × ℤ × ℤ × ℤ × ℤ) :
    moved F v ∈ fiveTermRelations :=
  AddSubgroup.subset_closure ⟨_, isLiftedFiveTerm_move F hF v, rfl⟩

/-- The mixed second differences at any two flattenings agree modulo the five-term relations:
the transfer element does not depend on the shape or on the integers. -/
theorem mixed_sub_mem (G H : Flattening) : mixed G - mixed H ∈ fiveTermRelations := by
  have key : ∀ G H : Flattening, G.z.1 ≠ H.z.1 → mixed G - mixed H ∈ fiveTermRelations := by
    intro G H hne
    obtain ⟨F, hF, rfl, rfl⟩ := exists_isLiftedFiveTerm_prescribed G H hne
    have h := add_mem (sub_mem (sub_mem (moved_mem F hF (0, 1, 0, 0, 1))
      (moved_mem F hF (0, 1, 0, 0, 0))) (moved_mem F hF (0, 0, 0, 0, 1)))
      (moved_mem F hF (0, 0, 0, 0, 0))
    convert h using 1
    simp [mixed, moved, move, Fin.sum_univ_five]
    abel
  by_cases h : G.z.1 = H.z.1
  · obtain ⟨K, hK⟩ : ∃ K : Flattening, K.z.1 ≠ G.z.1 := by
      by_cases h2 : G.z.1 = 2
      · exact ⟨⟨⟨3, by norm_num, by norm_num⟩, 0, 0⟩, by rw [h2]; norm_num⟩
      · exact ⟨⟨⟨2, by norm_num, by norm_num⟩, 0, 0⟩, fun e => h2 e.symm⟩
    simpa using sub_mem (key G K hK.symm) (key H K fun e => hK (h ▸ e.symm))
  · exact key G H h

/-- The second difference in the first integer is a five-term relation at every flattening. -/
theorem second_mem (H : Flattening) : second H ∈ fiveTermRelations := by
  have key : ∀ G H : Flattening, G.z.1 ≠ H.z.1 → second G - second H ∈ fiveTermRelations := by
    intro G H hne
    obtain ⟨F, hF, rfl, rfl⟩ := exists_isLiftedFiveTerm_prescribed G H hne
    have h := sub_mem (sub_mem (add_mem (moved_mem F hF (1, 1, 0, 0, 0))
      (moved_mem F hF (0, 0, 0, 0, 0))) (moved_mem F hF (1, 0, 0, 0, 0)))
      (moved_mem F hF (0, 1, 0, 0, 0))
    convert neg_mem h using 1
    simp [second, moved, move, Fin.sum_univ_five, two_nsmul, sub_eq_add_neg, -Finsupp.smul_single]
    abel
  obtain ⟨G, hG⟩ : ∃ G : Flattening, H.z.1 ≠ G.z.1 := by
    by_cases h2 : H.z.1 = 2
    · exact ⟨⟨⟨3, by norm_num, by norm_num⟩, 0, 0⟩, by rw [h2]; norm_num⟩
    · exact ⟨⟨⟨2, by norm_num, by norm_num⟩, 0, 0⟩, h2⟩
  obtain ⟨F, hF, rfl, hF₃⟩ := exists_isLiftedFiveTerm_prescribed H G hG
  have hF₁₃ : (F 1).z.1 ≠ (F 3).z.1 ∨ (F 1).z.1 ≠ (F 2).z.1 := by
    by_contra! h
    exact hG (by rw [← hF₃, ← h.1, h.2])
  have h := sub_mem (sub_mem (add_mem (moved_mem F hF (0, 1, 0, 0, 0))
    (moved_mem F hF (0, -1, 0, 0, 0))) (moved_mem F hF (0, 0, 0, 0, 0)))
    (moved_mem F hF (0, 0, 0, 0, 0))
  have h' : -second (F 1) + second (F 2) - second (F 3) ∈ fiveTermRelations := by
    convert h using 1
    simp [second, moved, move, Fin.sum_univ_five, two_nsmul, sub_eq_add_neg, -Finsupp.smul_single]
    abel
  have e₁ : second (F 2) - second (F 3) ∈ fiveTermRelations := key _ _ (by rw [hF₃]; exact hG)
  rcases hF₁₃ with hne | hne
  · convert add_mem (sub_mem (add_mem (neg_mem h') e₁) (key _ _ hne)) e₁ using 1
    abel
  · convert sub_mem (add_mem (neg_mem h') e₁) (key _ _ hne) using 1
    abel

/-- The transfer element at another shape or other integers is the same modulo the five-term
relations, and twice it is a five-term relation. -/
theorem kappa_fiveTermRelations (z w : PreBloch.Shape) :
    kappa z - kappa w ∈ fiveTermRelations ∧ 2 • kappa z ∈ fiveTermRelations := by
  have e : ∀ z, kappa z = mixed ⟨z, 0, 0⟩ := fun z => by simp [kappa, mixed]
  refine ⟨by rw [e, e]; exact mixed_sub_mem _ _, ?_⟩
  obtain ⟨F, hF, -⟩ := exists_isLiftedFiveTerm
  have h := sub_mem (sub_mem (add_mem (moved_mem F hF (1, 0, 1, 0, 0))
    (moved_mem F hF (0, 0, 0, 0, 0))) (moved_mem F hF (1, 0, 0, 0, 0)))
    (moved_mem F hF (0, 0, 1, 0, 0))
  let A : Flattening := ⟨(F 4).z, (F 4).p - 1, (F 4).q - 1⟩
  let B : Flattening := ⟨(F 3).z, (F 3).p - 1, (F 3).q⟩
  have h' : mixed (F 0) - second B + mixed A ∈ fiveTermRelations := by
    convert h using 1
    simp [A, B, mixed, second, moved, move, Fin.sum_univ_five, two_nsmul, sub_eq_add_neg,
      -Finsupp.smul_single]
    rw [show (F 3).p + -1 + -1 = (F 3).p + -2 by ring]
    abel
  rw [e, two_nsmul]
  convert sub_mem (add_mem (add_mem h' (second_mem B)) (mixed_sub_mem ⟨z, 0, 0⟩ (F 0)))
    (mixed_sub_mem A ⟨z, 0, 0⟩) using 1
  abel

/-- With the transfer element the five-term relations give every instance of the page's transfer
relation. -/
theorem transfer_mem_sup (z₀ z : PreBloch.Shape) (p q p' q' : ℤ) :
    Finsupp.single ⟨z, p, q⟩ 1 + Finsupp.single ⟨z, p', q'⟩ 1 - Finsupp.single ⟨z, p, q'⟩ 1 -
        Finsupp.single ⟨z, p', q⟩ 1 ∈
      fiveTermRelations ⊔ AddSubgroup.zmultiples (kappa z₀) := by
  set N := fiveTermRelations ⊔ AddSubgroup.zmultiples (kappa z₀) with hN
  have hm : ∀ G, mixed G ∈ N := fun G => by
    rw [show mixed G = (mixed G - mixed ⟨z₀, 0, 0⟩) + kappa z₀ by simp [kappa, mixed]]
    exact add_mem (AddSubgroup.mem_sup_left (mixed_sub_mem _ _))
      (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _))
  let f : ℤ → ℤ → Flattening →₀ ℤ := fun p q => Finsupp.single ⟨z, p, q⟩ 1
  have hp : ∀ n m : ℤ, f n m + f 0 (m + 1) - f n (m + 1) - f 0 m ∈ N := by
    intro n m
    induction n with
    | zero => simp
    | succ k hk =>
      convert sub_mem hk (hm ⟨z, k, m⟩) using 1
      simp [f, mixed]
      abel
    | pred k hk =>
      convert add_mem hk (hm ⟨z, -k - 1, m⟩) using 1
      simp [f, mixed]
      abel
  have hq : ∀ n m : ℤ, f n m + f 0 0 - f n 0 - f 0 m ∈ N := by
    intro n m
    induction m with
    | zero => simp
    | succ k hk =>
      convert sub_mem hk (hp n k) using 1
      abel
    | pred k hk =>
      convert add_mem hk (hp n (-k - 1)) using 1
      simp
      abel
  convert sub_mem (sub_mem (add_mem (hq p q) (hq p' q')) (hq p q')) (hq p' q) using 1
  simp [f]
  abel_nf

/-- The transfer relation holds between the symbols, for all shapes and integers. -/
theorem symbol_transfer (z : PreBloch.Shape) (p q p' q' : ℤ) :
    PreBlochGroup.symbol ⟨z, p, q⟩ + PreBlochGroup.symbol ⟨z, p', q'⟩ =
      PreBlochGroup.symbol ⟨z, p, q'⟩ + PreBlochGroup.symbol ⟨z, p', q⟩ := by
  rw [← sub_eq_zero, ← sub_sub]
  simp only [PreBlochGroup.symbol, ← map_add, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2
    (AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨z, p, q, p', q', rfl⟩))

/-- A symbol depends on the integers as a sum of a function of the first and one of the second. -/
theorem symbol_split (F : Flattening) : PreBlochGroup.symbol F =
    PreBlochGroup.symbol ⟨F.z, F.p, 0⟩ + PreBlochGroup.symbol ⟨F.z, 0, F.q⟩ -
      PreBlochGroup.symbol ⟨F.z, 0, 0⟩ :=
  eq_sub_of_add_eq (symbol_transfer F.z F.p F.q 0 0)

/-- The transfer element is a transfer relation, so its class is zero, and it is no five-term
relation. -/
theorem kappa_mem_transferRelations (z : PreBloch.Shape) :
    kappa z ∈ transferRelations ∧ kappa z ∉ fiveTermRelations ∧
      QuotientAddGroup.mk' (fiveTermRelations ⊔ transferRelations) (kappa z) = 0 :=
  have h : kappa z ∈ transferRelations := AddSubgroup.subset_closure ⟨z, 1, 1, 0, 0, rfl⟩
  ⟨h, kappa_notMem_fiveTermRelations z,
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_sup_right h)⟩

/-- The transfer relations are the combinations of flattenings whose coefficients add up to zero
over the second integer, for each shape and each first integer, and also over the first integer, for
each shape and each second one. -/
theorem mem_transferRelations_iff (r : Flattening →₀ ℤ) : r ∈ transferRelations ↔
    r.mapDomain (fun F => (F.z, F.p)) = 0 ∧ r.mapDomain (fun F => (F.z, F.q)) = 0 := by
  constructor
  · have h {X : Type} (f : Flattening → X)
        (hf : ∀ z p q p' q',
          Finsupp.single (f ⟨z, p, q⟩) (1 : ℤ) + Finsupp.single (f ⟨z, p', q'⟩) 1 =
            Finsupp.single (f ⟨z, p, q'⟩) 1 + Finsupp.single (f ⟨z, p', q⟩) 1) :
        transferRelations ≤ (Finsupp.mapDomain.addMonoidHom (M := ℤ) f).ker := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨z, p, q, p', q', rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add,
        Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
      rw [sub_sub, hf, sub_self]
    exact fun hr => ⟨h _ (fun _ _ _ _ _ => rfl) hr, h _ (fun _ _ _ _ _ => add_comm _ _) hr⟩
  · rintro ⟨h₁, h₂⟩
    have key (s : Flattening →₀ ℤ) : s -
        ((s.mapDomain fun F => (F.z, F.p)).mapDomain (fun x => ⟨x.1, x.2, 0⟩) +
          (s.mapDomain fun F => (F.z, F.q)).mapDomain (fun x => ⟨x.1, 0, x.2⟩) -
          (s.mapDomain fun F => (F.z, F.q)).mapDomain fun x => ⟨x.1, 0, 0⟩) ∈
        transferRelations := by
      induction s using Finsupp.induction_linear with
      | zero => simp only [Finsupp.mapDomain_zero, add_zero, sub_zero, zero_mem]
      | add s t hs ht =>
        simp only [Finsupp.mapDomain_add]
        convert add_mem hs ht using 1
        abel
      | single F n =>
        simp only [Finsupp.mapDomain_single]
        have h : Finsupp.single F 1 + Finsupp.single ⟨F.z, 0, 0⟩ 1 -
            Finsupp.single ⟨F.z, F.p, 0⟩ 1 - Finsupp.single ⟨F.z, 0, F.q⟩ 1 ∈ transferRelations :=
          AddSubgroup.subset_closure ⟨F.z, F.p, F.q, 0, 0, rfl⟩
        convert zsmul_mem h n using 1
        simp only [smul_sub, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
        abel
    have h := key r
    rwa [h₁, h₂, Finsupp.mapDomain_zero, Finsupp.mapDomain_zero, Finsupp.mapDomain_zero, add_zero,
      sub_zero, sub_zero] at h

/-- A single flattening is no consequence of the transfer relations, and neither is the difference
of two flattenings of different shapes. -/
theorem notMem_transferRelations (F G : Flattening) (h : F.z ≠ G.z) :
    Finsupp.single F 1 ∉ transferRelations ∧
      Finsupp.single F 1 - Finsupp.single G 1 ∉ transferRelations := by
  classical
  let φ : (Flattening →₀ ℤ) →+ ℤ :=
    Finsupp.liftAddHom fun H : Flattening => zmultiplesHom ℤ (if H.z = F.z then 1 else 0)
  have hφ : transferRelations ≤ φ.ker := (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨z, p, q, p', q', rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, φ, map_add, map_sub,
      Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
    abel
  constructor <;> intro hm <;> have := hφ hm <;>
    simp only [AddMonoidHom.mem_ker, φ, map_sub, Finsupp.liftAddHom_apply_single,
      zmultiplesHom_apply, one_smul] at this <;>
    simp [Ne.symm h] at this

/-- The sign of the two terms matters: `(z; 1, 0) - (z; 0, 1)` is no transfer relation. -/
theorem swap_notMem_transferRelations (z : PreBloch.Shape) :
    Finsupp.single (⟨z, 1, 0⟩ : Flattening) 1 - Finsupp.single ⟨z, 0, 1⟩ 1 ∉
      transferRelations := by
  let φ : (Flattening →₀ ℤ) →+ ℤ :=
    Finsupp.liftAddHom fun H : Flattening => zmultiplesHom ℤ H.p
  have hφ : transferRelations ≤ φ.ker := (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨z, p, q, p', q', rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, φ, map_add, map_sub,
      Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
    abel
  intro hm
  have := hφ hm
  simp only [AddMonoidHom.mem_ker, φ, map_sub, Finsupp.liftAddHom_apply_single,
    zmultiplesHom_apply, one_smul] at this
  simp at this

/-- Some symbol is outside the extended Bloch group. -/
theorem exists_notMem_blochGroup : ∃ F, PreBlochGroup.symbol F ∉ blochGroup := by
  obtain ⟨F, -, -, -, h₀, h₁⟩ := exists_ofCover ExtendedBlochSanity.overNegOne
  refine ⟨F, fun h => ExtendedBlochSanity.nu_overNegOne_ne_zero ?_⟩
  have h' : nu (PreBlochGroup.symbol F) = 0 := h
  rw [(nu_symbol F).1, h₀, h₁] at h'
  rw [ExtendedBlochSanity.nu_single]
  have hneg : ∀ a b : ℂ, exteriorPower.ιMulti ℤ 2 ![a, -b] =
      -exteriorPower.ιMulti ℤ 2 ![a, b] := fun a b => by
    apply Subtype.ext
    simp [Matrix.vecTail]
  rw [hneg, neg_eq_zero] at h'
  exact h'

/-- The extended Bloch group is not zero: at the shape `i` two steps of the second integer give an
element that `ν` kills, as the logarithm `π i / 2` is a rational multiple of `π i`, and whose
extended Rogers dilogarithm is `-π² / 2` modulo `π²`. -/
theorem exists_ne_zero_mem_blochGroup : ∃ x ∈ blochGroup, x ≠ 0 := by
  let z : PreBloch.Shape := ⟨I, I_ne_zero, fun h => by simpa using congrArg Complex.im h⟩
  refine ⟨PreBlochGroup.symbol ⟨z, 0, 2⟩ - PreBlochGroup.symbol ⟨z, 0, 0⟩, ?_, fun h => ?_⟩
  · show nu _ = 0
    rw [map_sub, (nu_symbol _).1, (nu_symbol _).1]
    apply Subtype.ext
    have hlog : log I = π / 2 * I := Complex.log_I
    have htwo : ((2 : ℤ) : ℂ) * π * I = (4 : ℤ) • ((π : ℂ) / 2 * I) := by
      rw [zsmul_eq_mul]; push_cast; ring
    simp [Flattening.logParam, Matrix.vecTail, z, hlog]
    norm_num at htwo ⊢
    rw [htwo, show (4 : ℂ) * ((π : ℂ) / 2 * I) = (4 : ℕ) • ((π : ℂ) / 2 * I) by simp, map_nsmul,
      mul_add, mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero, add_zero, mul_neg,
      neg_add_cancel]
  · have h' := congrArg FurtherTheory.ChernSimons.rogersHom h
    rw [map_sub, map_zero, FurtherTheory.ChernSimons.rogersHom_symbol,
      FurtherTheory.ChernSimons.rogersHom_symbol, FiniteTypeFoundations.extendedRogers,
      FiniteTypeFoundations.extendedRogers, ← QuotientAddGroup.mk_sub,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h'
    obtain ⟨k, hk⟩ := h'
    have hI : (I : ℂ) * I = -1 := I_mul_I
    simp only [z, Complex.log_I, zsmul_eq_mul] at hk
    push_cast at hk
    have h2 : ((2 * k + 1 : ℤ) : ℂ) * (π : ℂ) ^ 2 = 0 := by
      push_cast
      linear_combination 2 * hk + (π : ℂ) ^ 2 * hI
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [Int.cast_eq_zero] at h3
      omega
    · simp [Real.pi_ne_zero] at h3

/-- Odd integers are allowed. -/
theorem exists_odd : ∃ F : Flattening, Odd F.p :=
  ⟨⟨⟨-1, by norm_num, by norm_num⟩, 1, 0⟩, odd_one⟩

/-- Some configuration has an odd first integer: raise `p₀` by one and lower `p₂`, `p₃` and `q₄`. -/
theorem exists_isLiftedFiveTerm_odd :
    ∃ F : Fin 5 → Flattening, IsLiftedFiveTerm F ∧ Odd (F 0).p := by
  obtain ⟨F, hF, -⟩ := exists_isLiftedFiveTerm
  rcases Int.even_or_odd (F 0).p with he | ho
  swap
  · exact ⟨F, hF, ho⟩
  refine ⟨![⟨(F 0).z, (F 0).p + 1, (F 0).q⟩, F 1, ⟨(F 2).z, (F 2).p - 1, (F 2).q⟩,
    ⟨(F 3).z, (F 3).p - 1, (F 3).q⟩, ⟨(F 4).z, (F 4).p, (F 4).q - 1⟩], ?_, he.add_one⟩
  obtain ⟨⟨x, y, a, b, c, d, e, h⟩, h₂, h₃, k₃, h₄, k₄⟩ := hF
  simp only [Flattening.logParam, Matrix.cons_val] at h₂ h₃ k₃ h₄ k₄
  refine ⟨⟨x, y, a, b, c, d, e, fun i => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> exact h _
  all_goals simp only [Flattening.logParam, Matrix.cons_val]; push_cast
  · linear_combination h₂
  · linear_combination h₃
  · linear_combination k₃
  · linear_combination h₄
  · linear_combination k₄

/-- Forgetting the integers of a flattening of `3` leaves the Bloch group of `ℂ`. -/
theorem toPreBloch_symbol_three_notMem (p q : ℤ) :
    toPreBloch (PreBlochGroup.symbol ⟨⟨3, by norm_num, by norm_num⟩, p, q⟩) ∉
      PreBloch.blochGroup := by
  rw [(nu_symbol _).2]
  exact PreBlochSanity.symbol_three_notMem

/-- The extended pre-Bloch group of the two-component cover maps to this one, a point going to
its flattening with even integers, and the maps `ν` agree up to the sign of `w₁`. -/
theorem exists_map_ofCover : ∃ φ : ExtendedBloch.PreBlochGroup →+ PreBlochGroup,
    ∀ x, nu (φ x) = -ExtendedBloch.nu x := by
  choose F h₁ _ _ h₂ h₃ using exists_ofCover
  refine ⟨QuotientAddGroup.lift _ (Finsupp.liftAddHom fun w : ExtendedBloch.Cover =>
    zmultiplesHom PreBlochGroup (PreBlochGroup.symbol (F w))) ((AddSubgroup.closure_le _).2 ?_),
    fun x => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum, map_zsmul,
      Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
    simp only [PreBlochGroup.symbol, ← map_zsmul, ← map_sum]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_sup_left
      (AddSubgroup.subset_closure ⟨fun i => F (w i), isLiftedFiveTerm_ofCover w hw _ fun i =>
        ⟨h₁ _, h₂ _, h₃ _⟩, rfl⟩))
  · obtain ⟨r, rfl⟩ := ExtendedBlochSanity.mk_surjective x
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, neg_add]
    | single w n =>
      rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
        ExtendedBlochSanity.nu_single]
      refine Eq.trans (congrArg (fun z => n • z)
        (a₂ := -exteriorPower.ιMulti ℤ 2 ![w.1.1, w.1.2]) ?_) (by abel_nf; exact smul_comm _ _ _)
      show nu (QuotientAddGroup.lift _ _ _ (QuotientAddGroup.mk (Finsupp.single w 1))) = _
      erw [QuotientAddGroup.lift_mk]
      simp only [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
      rw [(nu_symbol _).1, h₂, h₃]
      apply Subtype.ext
      simp [Matrix.vecTail]

/-- The quotient by the five-term relations alone is the group times `ℤ/2`, by the class in the
group and `p q` modulo two; a combination of flattenings has `∑ w₀ ∧ w₁ = 0` exactly when its
first component lies in the extended Bloch group, so the primed Bloch group is this one times
`ℤ/2`. -/
theorem exists_addEquiv_transfer :
    ∃ e : (Flattening →₀ ℤ) ⧸ fiveTermRelations ≃+ PreBlochGroup × ZMod 2,
      (∀ F, e (QuotientAddGroup.mk (Finsupp.single F 1)) =
        (PreBlochGroup.symbol F, pqMod F)) ∧
      ∀ r : Flattening →₀ ℤ, (Finsupp.liftAddHom (fun F : Flattening => zmultiplesHom (⋀[ℤ]^2 ℂ)
          (exteriorPower.ιMulti ℤ 2 ![F.logParam 0, F.logParam 1])) r = 0 ↔
        (e (QuotientAddGroup.mk r)).1 ∈ blochGroup) := by
  let ε : (Flattening →₀ ℤ) ⧸ fiveTermRelations →+ ZMod 2 :=
    QuotientAddGroup.lift _ (Finsupp.liftAddHom fun F : Flattening =>
      zmultiplesHom (ZMod 2) (pqMod F)) <| (AddSubgroup.closure_le _).2 <| by
      rintro _ ⟨F, hF, rfl⟩
      obtain ⟨h₂, h₃, k₃, h₄, k₄⟩ := parity_fiveTerm F hF
      have key : ∀ a b c d e : ZMod 2, a * b + c * d + (c + a) * e +
          (c + a + d + b) * (e + d) + (d + b) * (e + d + a) = 0 := by decide
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum, map_zsmul,
        Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
      simp [Fin.sum_univ_five, pqMod, h₂, h₃, k₃, h₄, k₄, CharTwo.neg_eq]
      linear_combination key (F 0).p (F 0).q (F 1).p (F 1).q (F 2).q
  let pr : (Flattening →₀ ℤ) ⧸ fiveTermRelations →+ PreBlochGroup :=
    QuotientAddGroup.map _ _ (AddMonoidHom.id _) (by simp)
  let z₀ : PreBloch.Shape := ⟨-1, by norm_num, by norm_num⟩
  let κ : (Flattening →₀ ℤ) ⧸ fiveTermRelations := QuotientAddGroup.mk (kappa z₀)
  have hε : ε κ = 1 := by
    have e : ∀ F, ε (QuotientAddGroup.mk (Finsupp.single F 1)) = pqMod F := fun F => by
      erw [QuotientAddGroup.lift_mk]
      simp
    simp only [κ, kappa, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, map_sub, map_add, e]
    simp [pqMod]
  have hprκ : pr κ = 0 := (QuotientAddGroup.eq_zero_iff _).2 <|
    AddSubgroup.mem_sup_right <| AddSubgroup.subset_closure ⟨z₀, 1, 1, 0, 0, rfl⟩
  have h2 : (2 : ℤ) • κ = 0 := by
    rw [two_zsmul, ← two_nsmul, ← QuotientAddGroup.mk_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 (kappa_fiveTermRelations z₀ z₀).2
  have hker : ∀ x, pr x = 0 → ∃ n : ℤ, x = n • κ := fun x hx => by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hr : r ∈ fiveTermRelations ⊔ AddSubgroup.zmultiples (kappa z₀) := by
      refine (sup_le le_sup_left ((AddSubgroup.closure_le _).2 ?_))
        ((QuotientAddGroup.eq_zero_iff _).1 hx)
      rintro _ ⟨z, p, q, p', q', rfl⟩
      exact transfer_mem_sup z₀ z p q p' q'
    obtain ⟨a, ha, _, ⟨n, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hr
    refine ⟨n, ?_⟩
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff a).2 ha, zero_add]
    rfl
  refine ⟨AddEquiv.ofBijective (pr.prod ε) ⟨?_, ?_⟩, fun F => ?_, fun r => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨hx₁, hx₂⟩ := Prod.ext_iff.1 hx
    obtain ⟨n, rfl⟩ := hker x hx₁
    have hn : (n : ZMod 2) = 0 := by simpa [hε, zsmul_eq_mul] using hx₂
    obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).1 hn
    rw [mul_comm, mul_zsmul]
    simp [h2]
  · rintro ⟨c, a⟩
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (a - ε (QuotientAddGroup.mk r))
    refine ⟨QuotientAddGroup.mk r + n • κ, Prod.ext ?_ ?_⟩
    · show pr (QuotientAddGroup.mk r + n • κ) = _
      rw [map_add, map_zsmul, hprκ, smul_zero, add_zero]
      rfl
    · show ε (QuotientAddGroup.mk r + n • κ) = a
      rw [map_add, map_zsmul, hε, zsmul_eq_mul, mul_one, hn, add_sub_cancel]
  · refine Prod.ext rfl ?_
    show ε (QuotientAddGroup.mk (Finsupp.single F 1)) = pqMod F
    erw [QuotientAddGroup.lift_mk]
    simp
  · exact Iff.rfl

/-- The log-parameters determine the flattening. -/
theorem logParam_injective : Function.Injective Flattening.logParam :=
  FlattenedBlochGroup.logParam_injective

/-- The log-parameters of flattenings are the combinatorial flattenings of ideal tetrahedra: the
triples with sum zero of logarithms of `z`, `1/(1 - z)` and `1 - 1/z` moved by integer multiples of
`π i`. Each is that of one flattening. -/
theorem existsUnique_logParam_iff (w : Fin 3 → ℂ) : (∃! F : Flattening, F.logParam = w) ↔
    w 0 + w 1 + w 2 = 0 ∧ ∃ (z : PreBloch.Shape) (n : Fin 3 → ℤ),
      ∀ k, w k = log (![z.1, (1 - z.1)⁻¹, 1 - z.1⁻¹] k) + n k * π * I := by
  have h := FlattenedBlochGroup.range_logParam
  simp only [one_div] at h
  constructor
  · rintro ⟨F, rfl, -⟩
    obtain ⟨z, p, q, r, h₀, h₁, h₂, hs⟩ := h.subset ⟨F, rfl⟩
    refine ⟨hs, z, ![p, q, r], fun k => ?_⟩
    fin_cases k
    exacts [h₀, h₁, h₂]
  · rintro ⟨hs, z, n, hn⟩
    obtain ⟨F, hF⟩ := h.superset ⟨z, n 0, n 1, n 2, hn 0, hn 1, hn 2, hs⟩
    exact ⟨F, hF, fun G hG => logParam_injective (hG.trans hF.symm)⟩

/-- The flattenings fall into four path components, told apart by the parities of the two
integers. -/
theorem joinedIn_logParam_iff (F G : Flattening) :
    JoinedIn (Set.range Flattening.logParam) F.logParam G.logParam ↔
      Even (G.p - F.p) ∧ Even (G.q - F.q) := by
  have h : ∀ m n : ℤ, Even (n - m) ↔ (m : ZMod 2) = n := fun m n => by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, even_iff_two_dvd]
    rfl
  rw [h, h, ← FlattenedBlochGroup.joinedIn_iff_parity]
  constructor <;> intro h
  · refine (h.map (f := fun w => (w 0, w 1)) (by fun_prop)).mono ?_
    rintro _ ⟨_, ⟨H, rfl⟩, rfl⟩
    exact ⟨H, rfl⟩
  · have e : ∀ H : Flattening, ![H.logParam 0, H.logParam 1, -H.logParam 0 - H.logParam 1] =
        H.logParam := fun H => funext fun i => by fin_cases i <;> rfl
    rw [← e F, ← e G]
    refine (h.map (f := fun w : ℂ × ℂ => ![w.1, w.2, -w.1 - w.2]) (by fun_prop)).mono ?_
    rintro _ ⟨_, ⟨H, rfl⟩, rfl⟩
    exact ⟨H, (e H).symm⟩

/-- The flattenings of the complement of the figure-eight knot, two regular tetrahedra of which the
second has the opposite order of its vertices: the sums of log-parameters around the edge and along
the meridian and the longitude vanish exactly for `q = -1 - 2p` and `(r, s) = -(p, q)`. -/
theorem figureEight_flattening_iff (F G : Flattening) (hF : F.z.1 = exp (π * I / 3))
    (hG : G.z.1 = exp (-(π * I / 3))) :
    (2 * F.logParam 0 + F.logParam 1 - G.logParam 1 - 2 * G.logParam 2 = 0 ∧
      F.logParam 2 + G.logParam 2 = 0 ∧ 2 * F.logParam 0 - 2 * F.logParam 2 = 0) ↔
      F.q = -1 - 2 * F.p ∧ G.p = -F.p ∧ G.q = -F.q := by
  obtain ⟨z, p, q⟩ := F
  obtain ⟨y, r, s⟩ := G
  obtain rfl : z = FlattenedBlochGroup.regular := Subtype.ext hF
  obtain rfl : y = FlattenedBlochGroup.regularInv := Subtype.ext hG
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have key : ∀ (n : ℤ) (x : ℂ), x = n * (π * I) → (x = 0 ↔ n = 0) := fun n x hx => by
    rw [hx, mul_eq_zero, or_iff_left hpi, Int.cast_eq_zero]
  obtain ⟨l₀, l₁⟩ := FlattenedBlochGroup.log_regular
  obtain ⟨m₀, m₁⟩ := FlattenedBlochGroup.log_one_sub_regular
  simp only [Flattening.logParam, Matrix.cons_val, l₀, l₁, m₀, m₁]
  rw [key (2 * p + q + s + 2 * r) _ (by push_cast; ring), key (-p - q - r - s) _ (by push_cast; ring),
    key (2 + 4 * p + 2 * q) _ (by push_cast; ring)]
  omega

/-- **Neumann's homomorphism `χ`**: raising the second integer of a flattening of the shape `z` by
one adds `χ(z)` to its class, and raising the first adds `χ(1 - z)`. -/
theorem exists_chi : ∃ χ : Additive ℂˣ → PreBlochGroup, (∀ u v, χ (u + v) = χ u + χ v) ∧
    ∀ (z : PreBloch.Shape) (p q : ℤ),
      PreBlochGroup.symbol ⟨z, p, q + 1⟩ = PreBlochGroup.symbol ⟨z, p, q⟩ + χ z.units.1 ∧
      PreBlochGroup.symbol ⟨z, p + 1, q⟩ = PreBlochGroup.symbol ⟨z, p, q⟩ + χ z.units.2 :=
  ⟨FlattenedBlochGroup.chi, map_add _, fun z p q => by
    rw [FlattenedBlochGroup.symbol_eq_add_chi z p q, FlattenedBlochGroup.symbol_eq_add_chi,
      FlattenedBlochGroup.symbol_eq_add_chi z (p + 1)]
    constructor <;> module⟩

/-- **Neumann's exact sequence** `0 → ℂˣ → P̂(ℂ) → P(ℂ) → 0`: sending `z ≠ 1` to
`[z; 0, 1] - [z; 0, 0]` is an injective homomorphism, whose image is what forgetting the integers
kills, and forgetting them is surjective. -/
theorem exists_exact : ∃ χ : Additive ℂˣ →+ PreBlochGroup,
    (∀ z : PreBloch.Shape, χ z.units.1 =
      PreBlochGroup.symbol ⟨z, 0, 1⟩ - PreBlochGroup.symbol ⟨z, 0, 0⟩) ∧
    Function.Injective χ ∧ χ.range = toPreBloch.ker ∧ Function.Surjective toPreBloch :=
  ⟨FlattenedBlochGroup.chi, fun z => FlattenedBlochGroup.chi_units_fst z 0 0,
    FlattenedBlochGroup.chi_injective, FlattenedBlochGroup.ker_toPreBloch.symm,
    FlattenedBlochGroup.toPreBloch_surjective⟩

/-- Neumann's expansion of a symbol in the four with integers `0` and `1`. -/
theorem symbol_expansion (z : PreBloch.Shape) (p q : ℤ) : PreBlochGroup.symbol ⟨z, p, q⟩ =
    (p * q) • PreBlochGroup.symbol ⟨z, 1, 1⟩ - (p * q - p) • PreBlochGroup.symbol ⟨z, 1, 0⟩ -
      (p * q - q) • PreBlochGroup.symbol ⟨z, 0, 1⟩ +
      (p * q - p - q + 1) • PreBlochGroup.symbol ⟨z, 0, 0⟩ :=
  FlattenedBlochGroup.symbol_eq_corners z p q

/-- Exchanging two vertices of a tetrahedron: `[z; p, q] + [1 - z; -q, -p] = 2 [1/2; 0, 0]`. -/
theorem symbol_add_symbol_one_sub (z w h : PreBloch.Shape) (hw : w.1 = 1 - z.1) (hh : h.1 = 1 / 2)
    (p q : ℤ) : PreBlochGroup.symbol ⟨z, p, q⟩ + PreBlochGroup.symbol ⟨w, -q, -p⟩ =
      PreBlochGroup.symbol ⟨h, 0, 0⟩ + PreBlochGroup.symbol ⟨h, 0, 0⟩ := by
  obtain rfl : h = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext hh
  rw [FlattenedBlochGroup.symbol_add_symbol_one_sub hw, two_nsmul]

/-- An element without a shape whose extended Rogers dilogarithm is `πi u / 2` is `χ(e^u)`. -/
theorem eq_chi {x : PreBlochGroup} (hx : toPreBloch x = 0) {u : ℂ}
    (hR : ChernSimons.rogersHom x = QuotientAddGroup.mk (π * I / 2 * u)) :
    x = FlattenedBlochGroup.chi (DecoratedSimplex.expUnit u) := by
  obtain ⟨t, rfl⟩ : x ∈ FlattenedBlochGroup.chi.range := FlattenedBlochGroup.ker_toPreBloch ▸ hx
  rw [FlattenedBlochGroup.rogersHom_chi, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hR
  obtain ⟨k, hk⟩ := hR
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have hl : log t.toMul = u + k * (2 * π * I) := by
    refine mul_left_cancel₀ hπ ?_
    rw [zsmul_eq_mul] at hk
    linear_combination 2 * hk - 2 * k * π ^ 2 * I_sq
  refine congrArg _ (Additive.toMul.injective (Units.ext ?_))
  rw [← exp_log t.toMul.ne_zero, hl, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rfl

/-- The exchange of the first two vertices of a tetrahedron. -/
theorem symbol_add_symbol_inv {z w : PreBloch.Shape} (hz : 0 < z.1.im) (hw : w.1 = z.1⁻¹)
    (p q : ℤ) : PreBlochGroup.symbol ⟨z, p, q⟩ + PreBlochGroup.symbol ⟨w, -p, 1 + p + q⟩ =
      FlattenedBlochGroup.chi (DecoratedSimplex.expUnit (p * π * I)) := by
  refine eq_chi ?_ ?_
  · rw [map_add, FlattenedBlochGroup.toPreBloch_symbol, FlattenedBlochGroup.toPreBloch_symbol,
      ← PreBlochSanity.symbolExt_coe, ← PreBlochSanity.symbolExt_coe, hw,
      PreBlochSanity.symbolExt_add_inv]
  · rw [map_add, ChernSimons.rogersHom_symbol, ChernSimons.rogersHom_symbol,
      FiniteTypeFoundations.extendedRogers, FiniteTypeFoundations.extendedRogers,
      ← QuotientAddGroup.mk_add, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    have h := FlattenedBlochGroup.principal_add_principal_inv hz
    have hl := log_inv _ (slitPlane_arg_ne_pi (Or.inr hz.ne'))
    simp only [RogersSheets.principal, hl, FlattenedBlochGroup.log_one_sub_inv hz] at h
    simp only [hw, hl, FlattenedBlochGroup.log_one_sub_inv hz]
    refine ⟨-p, ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    linear_combination h - p * (π : ℂ) ^ 2 * I_sq

/-- The exchange of the middle vertices of a tetrahedron. -/
theorem symbol_add_symbol_one_sub_eq_chi {z w : PreBloch.Shape} (hw : w.1 = 1 - z.1) (p q : ℤ) :
    PreBlochGroup.symbol ⟨z, p, q⟩ + PreBlochGroup.symbol ⟨w, -q, -p⟩ =
      FlattenedBlochGroup.chi (DecoratedSimplex.expUnit (π * I / 3)) := by
  rw [FlattenedBlochGroup.symbol_add_symbol_one_sub hw]
  refine eq_chi ?_ ?_
  · have h := PreBlochSanity.symbolExt_add_one_sub (1 / 2)
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at h
    rw [map_nsmul, FlattenedBlochGroup.toPreBloch_symbol, ← PreBlochSanity.symbolExt_coe, two_nsmul,
      h]
  · have h := RogersSheets.principal_add_principal_one_sub (z := 1 / 2) (by norm_num [mem_slitPlane_iff])
      (by norm_num [mem_slitPlane_iff])
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, RogersSheets.principal] at h
    rw [map_nsmul, ChernSimons.rogersHom_symbol, FiniteTypeFoundations.extendedRogers, two_nsmul,
      ← QuotientAddGroup.mk_add]
    congr 1
    push_cast
    linear_combination h - (π : ℂ) ^ 2 / 6 * I_sq

/-- Neumann's formulas for the classes of a tetrahedron of positive orientation under reordering of
its vertices: every even reordering changes the class by a value of `χ` of order dividing six, every
odd one changes it to the opposite up to such a value. -/
theorem exists_reorder : ∃ χ : ℂ →+ PreBlochGroup,
    (∀ (z : PreBloch.Shape) (w : ℂ), exp w = z.1 →
      χ w = PreBlochGroup.symbol ⟨z, 0, 1⟩ - PreBlochGroup.symbol ⟨z, 0, 0⟩) ∧
    ∀ (z w : PreBloch.Shape) (p q : ℤ), 0 < z.1.im →
      (w.1 = 1 / (1 - z.1) → PreBlochGroup.symbol ⟨z, p, q⟩ -
        PreBlochGroup.symbol ⟨w, q, -1 - p - q⟩ = χ (π * I / 3 + q * π * I)) ∧
      (w.1 = 1 - 1 / z.1 → PreBlochGroup.symbol ⟨z, p, q⟩ -
        PreBlochGroup.symbol ⟨w, -1 - p - q, p⟩ = χ (-(π * I / 3) + p * π * I)) ∧
      (w.1 = 1 / z.1 → PreBlochGroup.symbol ⟨z, p, q⟩ +
        PreBlochGroup.symbol ⟨w, -p, 1 + p + q⟩ = χ (p * π * I)) ∧
      (w.1 = 1 - z.1 → PreBlochGroup.symbol ⟨z, p, q⟩ +
        PreBlochGroup.symbol ⟨w, -q, -p⟩ = χ (π * I / 3)) ∧
      (w.1 = z.1 / (z.1 - 1) → PreBlochGroup.symbol ⟨z, p, q⟩ +
        PreBlochGroup.symbol ⟨w, 1 + p + q, -q⟩ = χ (2 * π * I / 3 + q * π * I)) := by
  set χ := FlattenedBlochGroup.chi.comp DecoratedSimplex.expUnit with hχ
  have hper : ∀ (u : ℂ) (n : ℤ), χ (u - n * π * I) = χ (u + n * π * I) := fun u n => by
    have h : DecoratedSimplex.expUnit (n * (2 * π * I)) = 0 :=
      Additive.toMul.injective (Units.ext (exp_int_mul_two_pi_mul_I n))
    rw [show u + n * π * I = u - n * π * I + n * (2 * π * I) by ring, map_add χ]
    simp [hχ, h]
  have rot : ∀ (z w : PreBloch.Shape) (p q : ℤ), 0 < z.1.im → w.1 = 1 / (1 - z.1) →
      PreBlochGroup.symbol ⟨z, p, q⟩ - PreBlochGroup.symbol ⟨w, q, -1 - p - q⟩ =
        χ (π * I / 3 + q * π * I) := fun z w p q hz hw => by
    let v : PreBloch.Shape := ⟨1 - z.1, sub_ne_zero.2 z.2.2.symm, fun h => z.2.1 (sub_eq_self.1 h)⟩
    have hw' : 0 < w.1.im := by
      rw [hw, one_div, inv_im]
      exact div_pos (by simpa using hz) (normSq_pos.2 v.2.1)
    have h₁ : _ = χ (q * π * I) :=
      symbol_add_symbol_inv (w := v) hw' (by rw [hw]; simp [v]) q (-1 - p - q)
    have h₂ : _ = χ (π * I / 3) := symbol_add_symbol_one_sub_eq_chi (z := z) (w := v) rfl p q
    rw [show 1 + q + (-1 - p - q) = -p by ring] at h₁
    rw [← hper, map_sub χ]
    linear_combination (norm := abel) h₂ - h₁
  refine ⟨χ, fun z w hw => ?_, fun z w p q hz => ⟨rot z w p q hz, fun hw => ?_, fun hw => ?_,
    fun hw => symbol_add_symbol_one_sub_eq_chi hw p q, fun hw => ?_⟩⟩
  · have h := FlattenedBlochGroup.chi_units_fst z 0 0
    rw [zero_add] at h
    rw [← h]
    exact congrArg FlattenedBlochGroup.chi (Additive.toMul.injective (Units.ext
      (show ((DecoratedSimplex.expUnit w).toMul : ℂ) = z.units.1.toMul from hw)))
  · have hw' : 0 < w.1.im := by
      rw [hw, one_div, sub_im, inv_im, one_im, zero_sub, neg_div, neg_neg]
      exact div_pos hz (normSq_pos.2 z.2.1)
    have h := rot w z (-1 - p - q) p hw' (by rw [hw]; simp)
    rw [show -1 - (-1 - p - q) - p = q by ring] at h
    rw [← hper, show -(π * I / 3) - p * π * I = -(π * I / 3 + p * π * I) by ring, map_neg χ, ← h,
      neg_sub]
  · exact symbol_add_symbol_inv hz (by rw [hw, one_div]) p q
  · have hz₁ : (1 : ℂ) - z.1 ≠ 0 := sub_ne_zero.2 z.2.2.symm
    let v : PreBloch.Shape := ⟨1 / (1 - z.1), one_div_ne_zero hz₁, fun h => z.2.1
      (sub_eq_self.1 ((div_eq_one_iff_eq hz₁).1 h).symm)⟩
    have h₁ := rot z v p q hz rfl
    have h₂ : _ = χ (π * I / 3) := symbol_add_symbol_one_sub_eq_chi (z := v) (w := w) (by
      have hz₂ : z.1 - 1 ≠ 0 := sub_ne_zero.2 z.2.2
      show w.1 = 1 - 1 / (1 - z.1)
      rw [hw]
      field_simp
      ring) q (-1 - p - q)
    rw [show -(-1 - p - q) = 1 + p + q by ring] at h₂
    rw [show 2 * π * I / 3 + q * π * I = π * I / 3 + (π * I / 3 + q * π * I) by ring, map_add χ]
    linear_combination (norm := abel) h₁ + h₂

/-- The class of the complement of the figure-eight knot. -/
theorem sub_eq_figureEight {F G : Flattening} (hF : F.z.1 = exp (π * I / 3))
    (hG : G.z.1 = exp (-(π * I / 3))) (hp : G.p = -F.p) (hq : G.q = -F.q) :
    PreBlochGroup.symbol F - PreBlochGroup.symbol G = FlattenedBlochGroup.figureEight F.p F.q := by
  obtain ⟨z, p, q⟩ := F
  obtain ⟨y, r, s⟩ := G
  obtain rfl : z = FlattenedBlochGroup.regular := Subtype.ext hF
  obtain rfl : y = FlattenedBlochGroup.regularInv := Subtype.ext hG
  obtain rfl : r = -p := hp
  obtain rfl : s = -q := hq
  rfl

/-- The extended Rogers dilogarithm is a homomorphism on the extended pre-Bloch group, with values
modulo `π²`. It is injective on what forgetting the integers kills, and on the class of the
complement of the figure-eight knot it is `i` times the volume. -/
theorem exists_rogers : ∃ R : PreBlochGroup →+ ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2),
    (∀ (z : PreBloch.Shape) (p q : ℤ), R (PreBlochGroup.symbol ⟨z, p, q⟩) =
      QuotientAddGroup.mk (dilog z.1 + log z.1 * log (1 - z.1) / 2 +
        π * I / 2 * (q * log z.1 + p * log (1 - z.1)) - (π : ℂ) ^ 2 / 6)) ∧
    (∀ x ∈ toPreBloch.ker, R x = 0 → x = 0) ∧
    ∀ F G : Flattening, F.z.1 = exp (π * I / 3) → G.z.1 = exp (-(π * I / 3)) → G.p = -F.p →
      G.q = -F.q → R (PreBlochGroup.symbol F - PreBlochGroup.symbol G) =
        QuotientAddGroup.mk (6 * Hyperbolic.lobachevsky (π / 3) * I) := by
  refine ⟨ChernSimons.rogersHom, fun z p q => ChernSimons.rogersHom_symbol ⟨z, p, q⟩,
    fun x hx h => ?_, fun F G hF hG hp hq => ?_⟩
  · rw [eq_chi hx (u := 0) (by rw [h, mul_zero]; rfl), map_zero, map_zero]
  · rw [sub_eq_figureEight hF hG hp hq, FlattenedBlochGroup.rogersHom_figureEight]

/-- The difference `[z; 0, 1] - [z; 0, 0]` lies in the extended Bloch group exactly when `z` is a
root of unity. -/
theorem symbol_sub_symbol_mem_blochGroup_iff (z : PreBloch.Shape) :
    PreBlochGroup.symbol ⟨z, 0, 1⟩ - PreBlochGroup.symbol ⟨z, 0, 0⟩ ∈ blochGroup ↔
      ∃ n : ℕ, 0 < n ∧ z.1 ^ n = 1 := by
  have h := FlattenedBlochGroup.chi_units_fst z 0 0
  rw [zero_add] at h
  rw [← h, FlattenedBlochGroup.chi_mem_blochGroup_iff, isOfFinOrder_iff_pow_eq_one]
  exact exists_congr fun n => and_congr_right' Units.ext_iff

/-- Forgetting the integers maps the extended Bloch group onto the Bloch group, and its kernel
there is `ℚ/ℤ`, by `[z; 0, 1] - [z; 0, 0]` at the roots of unity `z = exp (2πir)`. -/
theorem exists_addEquiv_kernel : blochGroup.map toPreBloch = PreBloch.blochGroup ∧
    ∃ e : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) ≃+ (blochGroup ⊓ toPreBloch.ker : AddSubgroup _),
      ∀ (r : ℚ) (z : PreBloch.Shape), z.1 = exp (r * (2 * π * I)) →
        (e r : PreBlochGroup) = PreBlochGroup.symbol ⟨z, 0, 1⟩ - PreBlochGroup.symbol ⟨z, 0, 0⟩ := by
  obtain ⟨e, he⟩ := FlattenedBlochGroup.exists_equiv_kernel
  refine ⟨FlattenedBlochGroup.map_blochGroup, e, fun r z hz => ?_⟩
  have h := FlattenedBlochGroup.chi_units_fst z 0 0
  rw [zero_add] at h
  rw [he, ← h]
  exact congrArg _ (Additive.toMul.injective (Units.ext hz.symm))

/-- The class of the complement of the figure-eight knot lies in the extended Bloch group and has
infinite order. -/
theorem figureEight_mem_blochGroup (F G : Flattening) (hF : F.z.1 = exp (π * I / 3))
    (hG : G.z.1 = exp (-(π * I / 3))) (hp : G.p = -F.p) (hq : G.q = -F.q) :
    PreBlochGroup.symbol F - PreBlochGroup.symbol G ∈ blochGroup ∧
      ∀ n : ℤ, n ≠ 0 → n • (PreBlochGroup.symbol F - PreBlochGroup.symbol G) ≠ 0 := by
  rw [sub_eq_figureEight hF hG hp hq]
  exact ⟨FlattenedBlochGroup.figureEight_mem_blochGroup _ _, fun n hn =>
    FlattenedBlochGroup.zsmul_figureEight_ne_zero _ _ hn⟩

/-- Raising the second integer by one adds `w ∧ πi` to the value of `ν`, where `w` is any logarithm
of the shape. -/
theorem nu_symbol_sub_symbol (z : PreBloch.Shape) (w : ℂ) (hw : exp w = z.1) :
    nu (PreBlochGroup.symbol ⟨z, 0, 1⟩ - PreBlochGroup.symbol ⟨z, 0, 0⟩) =
      exteriorPower.ιMulti ℤ 2 ![w, π * I] := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (hw.trans (exp_log z.2.1).symm)
  have h := FlattenedBlochGroup.chi_units_fst z 0 0
  rw [zero_add] at h
  rw [← h, FlattenedBlochGroup.nu_chi, ← FlattenedBlochGroup.wedge_apply, hk,
    show (k : ℂ) * (2 * π * I) = (2 * k : ℤ) • (π * I) by rw [zsmul_eq_mul]; push_cast; ring,
    map_add, AddMonoidHom.add_apply, map_zsmul, AddMonoidHom.zsmul_apply,
    FlattenedBlochGroup.wedge_self, smul_zero, add_zero]
  rfl

/-- **Neumann's diagram**: with `ε(v ∧ w) = -2 (e^v ∧ e^w)` the square `ε ∘ ν = ν' ∘ π` commutes, and
`ν` has the same cokernel as `ν'`. -/
theorem exists_epsilon : ∃ ε : ⋀[ℤ]^2 ℂ →+ ⋀[ℤ]^2 (Additive ℂˣ),
    (∀ v w : ℂ, ε (exteriorPower.ιMulti ℤ 2 ![v, w]) = (-2 : ℤ) • exteriorPower.ιMulti ℤ 2
      ![Additive.ofMul (Units.mk0 (exp v) (exp_ne_zero v)),
        Additive.ofMul (Units.mk0 (exp w) (exp_ne_zero w))]) ∧
    (∀ x, ε (nu x) = PreBloch.nu (toPreBloch x)) ∧
    Function.Surjective ε ∧ nu.range = PreBloch.nu.range.comap ε :=
  ⟨FlattenedBlochGroup.expSquare, FlattenedBlochGroup.expSquare_wedge,
    fun x => (FlattenedBlochGroup.nu_toPreBloch x).symm, FlattenedBlochGroup.expSquare_surjective,
    FlattenedBlochGroup.range_nu⟩

end FlattenedBlochSanity
