/-
Tests for the regulator on the extended pre-Bloch group.
-/
import Canon.Published3.Bloch.Regulator

/-!
# Tests for the regulator homomorphism

* It is the only homomorphism with the values of the extended Rogers dilogarithm.
* It changes by `-π i w₀` and by `π i w₁` when `2π i` is added to the second or to the first
  logarithm of a flattening.
* It is surjective.
-/

noncomputable section

open Complex ExtendedBloch

open scoped Real

namespace Published3.RegulatorSanity

/-- The value at the class of a flattening. -/
theorem regulatorHom_symbol (w : Cover) : regulatorHom (PreBlochGroup.symbol w) = regulator w := by
  change Finsupp.liftAddHom (fun w => zmultiplesHom _ (regulator w)) (Finsupp.single w 1) = _
  simp

/-- The values at the classes of the flattenings determine the homomorphism. -/
theorem eq_regulatorHom (φ : PreBlochGroup →+ ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2))
    (h : ∀ w, φ (PreBlochGroup.symbol w) = regulator w) : φ = regulatorHom := by
  refine QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext' fun w => AddMonoidHom.ext_int ?_)
  exact (h w).trans (regulatorHom_symbol w).symm

/-- The change of the value with the second logarithm. -/
theorem regulatorHom_add_snd (w w' : Cover) (h₀ : w'.1.1 = w.1.1)
    (h₁ : w'.1.2 = w.1.2 + 2 * π * I) :
    regulatorHom (PreBlochGroup.symbol w' - PreBlochGroup.symbol w) =
      QuotientAddGroup.mk (-(π * I * w.1.1)) := by
  have hp : w'.proj = w.proj := by rw [Cover.proj, Cover.proj, h₀]
  rw [map_sub, regulatorHom_symbol, regulatorHom_symbol, regulator, regulator, hp, h₀, h₁,
    ← QuotientAddGroup.mk_sub]
  congr 1
  ring

/-- The change of the value with the first logarithm. -/
theorem regulatorHom_add_fst (w w' : Cover) (h₀ : w'.1.1 = w.1.1 + 2 * π * I)
    (h₁ : w'.1.2 = w.1.2) :
    regulatorHom (PreBlochGroup.symbol w' - PreBlochGroup.symbol w) =
      QuotientAddGroup.mk (π * I * w.1.2) := by
  have hp : w'.proj = w.proj := by
    rw [Cover.proj, Cover.proj, h₀, exp_add, exp_two_pi_mul_I, mul_one]
  have hz : exp w.1.2 = 1 - w.proj := eq_sub_of_add_eq' w.2
  have hz0 : 1 - w.proj ≠ 0 := hz ▸ exp_ne_zero _
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (hz.trans (exp_log hz0).symm)
  rw [map_sub, regulatorHom_symbol, regulatorHom_symbol, regulator, regulator, hp, h₀, h₁,
    ← QuotientAddGroup.mk_sub]
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-n, ?_⟩)
  rw [hn, zsmul_eq_mul]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- Every class modulo `4π²` is a value. -/
theorem regulatorHom_surjective : Function.Surjective regulatorHom := by
  have key : ∀ e : ℂ, exp e ≠ 1 → ∃ x, regulatorHom x = QuotientAddGroup.mk (-(π * I * e)) := by
    intro e he
    have h : ∀ n : ℤ, exp e + exp (log (1 - exp e) + n * (2 * π * I)) = 1 := fun n => by
      rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_log (sub_ne_zero.2 he.symm)]
      ring
    exact ⟨_, regulatorHom_add_snd ⟨(e, _), h 0⟩ ⟨(e, _), h 1⟩ rfl (by push_cast; ring)⟩
  intro y
  induction y using QuotientAddGroup.induction_on with
  | H c =>
    have real : ∀ r : ℝ, r ≠ 0 → exp (r : ℂ) ≠ 1 := fun r hr h => hr (by
      rw [← ofReal_exp, ofReal_eq_one] at h
      exact Real.exp_eq_one_iff _ |>.1 h)
    have hc : -(π * I * (c * I / π)) = c := by
      field_simp [Real.pi_ne_zero]
      linear_combination -c * I_sq
    by_cases he : exp (c * I / π) = 1
    · obtain ⟨x₁, h₁⟩ := key (c * I / π + (1 : ℝ)) (by
        rw [exp_add, he, one_mul]
        exact real 1 one_ne_zero)
      obtain ⟨x₂, h₂⟩ := key (-1 : ℝ) (real _ (neg_ne_zero.2 one_ne_zero))
      refine ⟨x₁ + x₂, ?_⟩
      rw [map_add, h₁, h₂, ← QuotientAddGroup.mk_add]
      congr 1
      refine Eq.trans ?_ hc
      push_cast
      ring
    · exact (key _ he).imp fun x hx => hx.trans (congrArg _ hc)

end Published3.RegulatorSanity

end
