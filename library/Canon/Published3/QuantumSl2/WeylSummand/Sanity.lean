/-
Tests for the summand `V_n` of the tensor power `V^{⊗n}` of quantum `sl₂`.
-/
import Canon.Published3.QuantumSl2.WeylSummand

/-!
# Tests for the highest summand

* The inclusion takes the highest weight vector `v₀` to `w₀ ⊗ ⋯ ⊗ w₀`, and every morphism from
  `V_n` to `V^{⊗n}` is a multiple of it.
* A morphism from `V_n` to `V^{⊗m}`, or from `V^{⊗m}` to `V_n`, is zero for `m < n`.  So the
  composite `V^{⊗n} → V_n → V^{⊗n}` is an idempotent that kills every U-turn, as an internal clasp.
* The idempotent does not depend on the maps: `V_n` is a summand of `V^{⊗n}` in one way only.
-/

namespace Published3.QuantumSl2

open CategoryTheory MonoidalCategory _root_.QuantumSl2 BraidRep

open scoped Kronecker

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- The place of the basis vector `w₀ ⊗ ⋯ ⊗ w₀` in the basis of `V^{⊗n}`. -/
def highest (q : kˣ) : ∀ n : ℕ, (tensorPow (TiltingCat.fundamental q) n).obj.obj.ι
  | 0 => ()
  | n + 1 => ((0 : Fin 2), highest q n)

theorem wt_highest (n : ℕ) :
    (tensorPow (TiltingCat.fundamental q) n).obj.obj.wt (highest q n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (1 : ℤ) + (tensorPow (TiltingCat.fundamental q) n).obj.obj.wt (highest q n) = _
    rw [ih]
    push_cast
    ring

/-- Of the basis vectors of `V^{⊗n}` only `w₀ ⊗ ⋯ ⊗ w₀` has the weight `n`, and the others have a
smaller weight. -/
theorem wt_tensorPow_lt (n : ℕ) (x : (tensorPow (TiltingCat.fundamental q) n).obj.obj.ι)
    (hx : x ≠ highest q n) : (tensorPow (TiltingCat.fundamental q) n).obj.obj.wt x < n := by
  induction n with
  | zero => exact absurd (Subsingleton.elim (α := Unit) _ _) hx
  | succ n ih =>
    obtain ⟨b, y⟩ : Fin 2 × (tensorPow (TiltingCat.fundamental q) n).obj.obj.ι := x
    change (![1, -1] : Fin 2 → ℤ) b + (tensorPow (TiltingCat.fundamental q) n).obj.obj.wt y <
      ((n + 1 : ℕ) : ℤ)
    by_cases hy : y = highest q n
    · have hb : b ≠ 0 := fun hb => hx (Prod.ext hb hy)
      rw [hy, wt_highest]
      fin_cases b
      · exact absurd rfl hb
      · simp
    · have := ih y hy
      fin_cases b <;> simp <;> omega

theorem wt_tensorPow_le (n : ℕ) (x : (tensorPow (TiltingCat.fundamental q) n).obj.obj.ι) :
    (tensorPow (TiltingCat.fundamental q) n).obj.obj.wt x ≤ n := by
  by_cases hx : x = highest q n
  · rw [hx, wt_highest]
  · exact (wt_tensorPow_lt n x hx).le

/-- The inclusion of `V_n` takes the highest weight vector `v₀` to a vector with the coordinate `1`
at `w₀ ⊗ ⋯ ⊗ w₀`. -/
theorem weylSummand_i_highest (n : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt q (j : ℤ) ≠ 0) :
    (weylSummand q n h).i.hom.1.1 (highest q n) (0 : Fin (n + 1)) = 1 := by
  induction n with
  | zero => exact Matrix.one_apply_eq (α := k) ()
  | succ n ih =>
    let M : Matrix (tensorPow (TiltingCat.fundamental q) n).obj.obj.ι (Fin (n + 1)) k :=
      (weylSummand q n fun j h1 hj => h j h1 (by omega)).i.hom.1.1
    change ((1 : Matrix (Fin 2) (Fin 2) k) ⊗ₖ M * highestI q n) ((0 : Fin 2), highest q n) 0 = 1
    have hM : M (highest q n) 0 = 1 := ih _
    rw [Matrix.mul_apply, Fintype.sum_eq_single ((0 : Fin 2), (0 : Fin (n + 1)))]
    · simp [hM, highestI, leftStack, highestI0, shiftMat_apply]
    · rintro ⟨b, a⟩ hba
      fin_cases b
      · have ha : a ≠ 0 := fun ha => hba (by rw [ha]; rfl)
        simp [highestI, leftStack, highestI0, shiftMat_apply, ha]
      · simp

variable {n : ℕ} {h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt q (j : ℤ) ≠ 0}

/-- A morphism from `V_n` to a smaller tensor power is zero. -/
theorem hom_tensorPow_eq_zero {m : ℕ} (hm : m < n)
    (f : tiltingWeyl q n h ⟶ tensorPow (TiltingCat.fundamental q) m) : f = 0 := by
  refine ObjectProperty.hom_ext _ (LusztigModule.hom_ext (eq_zero_of_column_zero h f.hom.1 ?_))
  intro i
  by_contra h0
  have h1 := WeightModuleB.hom_wt f.hom.1 h0
  have h2 := wt_tensorPow_le m i
  have h3 : (weylModule q n).wt (0 : Fin (n + 1)) = n := by simp [weylModule]
  exact absurd (h1.trans h3) (by omega)

/-- A morphism from a smaller tensor power to `V_n` is zero. -/
theorem tensorPow_hom_eq_zero {m : ℕ} (hm : m < n)
    (g : tensorPow (TiltingCat.fundamental q) m ⟶ tiltingWeyl q n h) : g = 0 := by
  refine ObjectProperty.hom_ext _ (LusztigModule.hom_ext (eq_zero_of_row_zero h g.hom.1 ?_))
  intro i
  by_contra h0
  have h1 := WeightModuleB.hom_wt g.hom.1 h0
  have h2 := wt_tensorPow_le m i
  have h3 : (weylModule q n).wt (0 : Fin (n + 1)) = n := by simp [weylModule]
  exact absurd (h3.symm.trans h1) (by omega)

/-- The composite `V^{⊗n} → V_n → V^{⊗n}` satisfies the axioms of an internal clasp: it is
idempotent, and it kills every morphism from or to a smaller tensor power. -/
theorem isClasp_weylSummand :
    ((weylSummand q n h).r ≫ (weylSummand q n h).i) ≫ (weylSummand q n h).r ≫
        (weylSummand q n h).i = (weylSummand q n h).r ≫ (weylSummand q n h).i ∧
      ∀ m < n,
        (∀ f : tensorPow (TiltingCat.fundamental q) n ⟶ tensorPow (TiltingCat.fundamental q) m,
          ((weylSummand q n h).r ≫ (weylSummand q n h).i) ≫ f = 0) ∧
        ∀ g : tensorPow (TiltingCat.fundamental q) m ⟶ tensorPow (TiltingCat.fundamental q) n,
          g ≫ (weylSummand q n h).r ≫ (weylSummand q n h).i = 0 := by
  refine ⟨by simp, fun m hm => ⟨fun f => ?_, fun g => ?_⟩⟩
  · rw [Category.assoc, hom_tensorPow_eq_zero hm ((weylSummand q n h).i ≫ f), Limits.comp_zero]
  · rw [← Category.assoc, tensorPow_hom_eq_zero hm (g ≫ (weylSummand q n h).r), Limits.zero_comp]

/-- Every morphism from `V_n` to `V^{⊗n}` is a multiple of the inclusion. -/
theorem exists_eq_smul_i (f : tiltingWeyl q n h ⟶ tensorPow (TiltingCat.fundamental q) n) :
    ∃ c : k, f = c • (weylSummand q n h).i := by
  refine ⟨f.hom.1.1 (highest q n) (0 : Fin (n + 1)), sub_eq_zero.mp (ObjectProperty.hom_ext _
    (LusztigModule.hom_ext (eq_zero_of_column_zero h
      (f - f.hom.1.1 (highest q n) (0 : Fin (n + 1)) • (weylSummand q n h).i).hom.1 fun x => ?_)))⟩
  by_cases hx : x = highest q n
  · subst hx
    change f.hom.1.1 (highest q n) (0 : Fin (n + 1)) -
      f.hom.1.1 (highest q n) (0 : Fin (n + 1)) *
        (weylSummand q n h).i.hom.1.1 (highest q n) (0 : Fin (n + 1)) = 0
    rw [weylSummand_i_highest, mul_one, sub_self]
  · by_contra h0
    have h1 := WeightModuleB.hom_wt _ h0
    have h2 := wt_tensorPow_lt n x hx
    have h3 : (weylModule q n).wt (0 : Fin (n + 1)) = n := by simp [weylModule]
    exact absurd (h1.trans h3) (by omega)

/-- A morphism from `V^{⊗n}` to `V_n` is zero when it vanishes on the summand `V_n`. -/
theorem eq_zero_of_i_comp (g : tensorPow (TiltingCat.fundamental q) n ⟶ tiltingWeyl q n h)
    (hg : (weylSummand q n h).i ≫ g = 0) : g = 0 := by
  refine ObjectProperty.hom_ext _ (LusztigModule.hom_ext (eq_zero_of_row_zero h g.hom.1 ?_))
  have h0 : ∀ x, x ≠ highest q n → g.hom.1.1 (0 : Fin (n + 1)) x = 0 := fun x hx => by
    by_contra h0
    have h1 := WeightModuleB.hom_wt g.hom.1 h0
    have h2 := wt_tensorPow_lt n x hx
    have h3 : (weylModule q n).wt (0 : Fin (n + 1)) = n := by simp [weylModule]
    exact absurd (h3.symm.trans h1) (by omega)
  intro x
  by_cases hx : x = highest q n
  · subst hx
    let G : Matrix (Fin (n + 1)) (tensorPow (TiltingCat.fundamental q) n).obj.obj.ι k := g.hom.1.1
    let I : Matrix (tensorPow (TiltingCat.fundamental q) n).obj.obj.ι (Fin (n + 1)) k :=
      (weylSummand q n h).i.hom.1.1
    have h1 : (G * I) 0 0 = 0 := by
      have h2 : G * I = 0 := congrArg (fun f => f.hom.1.1) hg
      rw [h2, Matrix.zero_apply]
    have h2 : I (highest q n) 0 = 1 := weylSummand_i_highest n h
    rw [Matrix.mul_apply, Fintype.sum_eq_single (highest q n) fun y hy => by
      rw [show G 0 y = 0 from h0 y hy, zero_mul], h2, mul_one] at h1
    exact h1
  · exact h0 x hx

/-- `V_n` is a summand of `V^{⊗n}` in one way only: any two maps `V_n → V^{⊗n} → V_n` with the
composite `1` give the same idempotent. -/
theorem r_comp_i_eq (R : Retract (tiltingWeyl q n h) (tensorPow (TiltingCat.fundamental q) n)) :
    R.r ≫ R.i = (weylSummand q n h).r ≫ (weylSummand q n h).i := by
  obtain ⟨c, hc⟩ := exists_eq_smul_i R.i
  have h1 : c • R.r = (weylSummand q n h).r := by
    refine sub_eq_zero.mp (eq_zero_of_i_comp _ ?_)
    rw [Preadditive.comp_sub, Linear.comp_smul, ← Linear.smul_comp, ← hc, R.retract, Retract.retract,
      sub_self]
  rw [hc, ← h1, Linear.comp_smul, Linear.smul_comp]

end Published3.QuantumSl2
