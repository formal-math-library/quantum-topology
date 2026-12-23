import Canon.RepresentationTheory.GeometricLanglands.Oper.RegularSingularity
import Mathlib.Algebra.Module.Lattice

noncomputable section

universe u

open scoped PowerSeries LaurentSeries

namespace AlgebraicGeometry

/-- A nilpotent `PGL₂`-oper of coweight `λ̌`, `m = ⟨α, λ̌⟩`, in the gauge `φ = 1`: the operator
`∂ₜ + tᵐ p₋₁ + v(t) + v_∞/t`, `v ∈ 𝔟⟦t⟧`, `v_∞ ∈ 𝔫`, as `Q = t·(tᵐ p₋₁ + v + v_∞/t) ∈ 𝔰𝔩₂(k⟦t⟧)`.
See more: frenkel-langlands-loop-groups, Definition 9.2.1, p. 256-257.
Catalogue: rt-def-nilpotent-g-oper-coweight. -/
@[ext]
structure NilpOperForm (k : Type u) [CommRing k] (m : ℕ) where
  /-- `Q = t·(tᵐ p₋₁ + v(t) + v_∞/t)`. -/
  form : Matrix (Fin 2) (Fin 2) k⟦X⟧
  trace_form : form.trace = 0
  form_one_zero : form 1 0 = PowerSeries.X ^ (m + 1)
  /-- `Q(0) = v_∞ ∈ 𝔫`. -/
  constantCoeff_form_zero_zero : PowerSeries.constantCoeff (form 0 0) = 0

namespace NilpOperForm

variable {k : Type u} [CommRing k] {m : ℕ}

/-- The gauge action of `g = (1, a; 0, 1) ∈ N⟦t⟧`: `Q ↦ g Q g⁻¹ - t (∂ₜ g) g⁻¹`.
See more: frenkel-langlands-loop-groups, Definition 9.2.1, p. 256-257.
Catalogue: rt-def-nilpotent-g-oper-coweight. -/
instance : VAdd k⟦X⟧ (NilpOperForm k m) where
  vadd a Q :=
    { form := !![1, a; 0, 1] * Q.form * !![1, -a; 0, 1] -
        !![0, PowerSeries.X * PowerSeries.derivative k a; 0, 0]
      trace_form := by
        have h := Q.trace_form
        rw [Matrix.trace_fin_two] at h ⊢
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
          Matrix.sub_apply]
        linear_combination h
      form_one_zero := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
          Matrix.sub_apply]
        linear_combination Q.form_one_zero
      constantCoeff_form_zero_zero := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
          Matrix.sub_apply, Q.form_one_zero]
        simp only [Fin.isValue, one_mul, mul_one, mul_zero, add_zero, sub_zero, map_add,
          Q.constantCoeff_form_zero_zero, map_mul, map_pow, PowerSeries.constantCoeff_X, ne_eq,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow] }

/-- The matrix of `a +ᵥ Q`, by definition of the gauge action. -/
@[simp] theorem vadd_form (a : k⟦X⟧) (Q : NilpOperForm k m) :
    (a +ᵥ Q).form = !![1, a; 0, 1] * Q.form * !![1, -a; 0, 1] -
      !![0, PowerSeries.X * PowerSeries.derivative k a; 0, 0] := rfl

/-- `N⟦t⟧ ≅ k⟦t⟧` acts on nilpotent oper forms by gauge transformations.
See more: frenkel-langlands-loop-groups, Definition 9.2.1, p. 256-257.
Catalogue: rt-def-nilpotent-g-oper-coweight. -/
instance : AddAction k⟦X⟧ (NilpOperForm k m) where
  zero_vadd Q := NilpOperForm.ext <| Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp only [vadd_form, Fin.zero_eta, Fin.mk_one,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.sub_apply] <;>
      simp only [Fin.isValue, one_mul, zero_mul, add_zero, mul_one, mul_zero, sub_zero, neg_zero,
        zero_add, map_zero]
  add_vadd a b Q := NilpOperForm.ext <| Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp only [vadd_form, map_add, Fin.zero_eta, Fin.mk_one,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.sub_apply] <;> ring

end NilpOperForm

/-- `Op_G^{nilp,λ̌}`, `G = PGL₂`, `m = ⟨α, λ̌⟩`: `B⟦t⟧`-classes of `∂ₜ + tᵐ φ p₋₁ + v + v_∞/t`.
See more: frenkel-langlands-loop-groups, Definition 9.2.1, p. 256-257.
Catalogue: rt-def-nilpotent-g-oper-coweight. -/
def CoweightNilpOpers (k : Type u) [CommRing k] (m : ℕ) : Type u :=
  Quotient (AddAction.orbitRel k⟦X⟧ (NilpOperForm k m))

/-- `Op_G^{nilp} := Op_G^{nilp,0}`, nilpotent opers: `N⟦t⟧`-classes of `∂ₜ + p₋₁ + v + v_∞/t`.
See more: frenkel-langlands-loop-groups, §9.2.3, unnumbered, pp. 262-263, formulas (9.2-11), (9.2-12).
Catalogue: rt-def-nilpotent-oper. -/
abbrev NilpOpers (k : Type u) [CommRing k] : Type u := CoweightNilpOpers k 0

/-- `𝔫/B`, `G = PGL₂`: `B` acts on `𝔫 = k e` through `α : B ↠ 𝔾ₘ`, so `𝔫/B = k/kˣ`.
See more: frenkel-langlands-loop-groups, §9.2.3, unnumbered, pp. 262-263, formulas (9.2-11), (9.2-12).
Catalogue: rt-def-nilpotent-oper. -/
abbrev NilpQuotient (k : Type u) [CommRing k] : Type u := Quotient (MulAction.orbitRel kˣ k)

section

variable {k : Type u} [CommRing k] {m : ℕ}

/-- `Res_λ̌ : Op_G^{nilp,λ̌} → 𝔫/B`, the class of `v_∞ = Q₀₁(0) e`; `Res = Res_0` for `λ̌ = 0`.
See more: frenkel-langlands-loop-groups, §9.2.3, unnumbered, pp. 262-263, formulas (9.2-11), (9.2-12).
Catalogue: rt-def-nilpotent-oper. -/
def CoweightNilpOpers.residue : CoweightNilpOpers k m → NilpQuotient k :=
  Quotient.lift (fun Q => Quotient.mk _ (PowerSeries.constantCoeff (Q.form 0 1))) <| by
    rintro _ Q ⟨a, rfl⟩
    have h1 := congrArg PowerSeries.constantCoeff Q.trace_form
    rw [Matrix.trace_fin_two, map_add, Q.constantCoeff_form_zero_zero, zero_add, map_zero] at h1
    dsimp only
    congr 1
    simp only [NilpOperForm.vadd_form, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.sub_apply, Q.form_one_zero]
    simp only [Fin.isValue, one_mul, mul_neg, mul_one, map_sub, map_add, map_neg, map_mul,
      Q.constantCoeff_form_zero_zero, map_pow, PowerSeries.constantCoeff_X, ne_eq,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_mul, neg_zero, h1, zero_add, sub_zero]

variable (k m) in
/-- Drinfeld's `Op_G^λ̌ := Res_λ̌⁻¹(0) ⊆ Op_G^{nilp,λ̌}`, nilpotent opers with trivial residue.
See more: frenkel-langlands-loop-groups, §9.2.3, unnumbered, p. 262, formula (9.2-10).
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.9, unnumbered.
Catalogue: rt-def-drinfeld-s-space-op-g-nilpotent-opers-trivial-residue. -/
def drinfeldOpers : Set (CoweightNilpOpers k m) :=
  CoweightNilpOpers.residue ⁻¹' {Quotient.mk _ 0}

/-- `δ_λ̌ : Op_G^{nilp,λ̌} → Op^RS_G(D)_{ϖ(λ̌+ρ̌)}`: conjugation by `(λ̌+ρ̌)(t) = diag(tᵐ⁺¹, 1)`
gives `∂ₜ + t⁻¹(p₋₁ + w(t))`, `w(0) = diag(-(m+1)/2, (m+1)/2)`, carrying `N⟦t⟧` into itself.
See more: frenkel-langlands-loop-groups, §9.2.1, p. 257, unnumbered.
Catalogue: rt-con-maps-nilpotent-opers-op-g-opers-regular-singularity. -/
def CoweightNilpOpers.toRegSing [Invertible (2 : k)] :
    CoweightNilpOpers k m → PoleOrderOpers.coweightFiber (k := k) ((m + 1 : k) * ⅟2) :=
  Quotient.lift (fun Q => ⟨PoleOrderOpers.mk
    { form := !![Q.form 0 0 - PowerSeries.C ((m + 1 : k) * ⅟2),
        PowerSeries.X ^ (m + 1) * Q.form 0 1; 1, Q.form 1 1 + PowerSeries.C ((m + 1 : k) * ⅟2)]
      trace_form := by
        have h := Q.trace_form
        rw [Matrix.trace_fin_two] at h ⊢
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        linear_combination h
      form_one_zero := rfl }, by
    have h1 := congrArg PowerSeries.constantCoeff Q.trace_form
    rw [Matrix.trace_fin_two, map_add, Q.constantCoeff_form_zero_zero, zero_add, map_zero] at h1
    show -Matrix.det _ = -Matrix.det _
    simp only [Fin.isValue, map_mul, map_add, map_natCast, map_one, Matrix.det_fin_two,
      Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, map_sub, Q.constantCoeff_form_zero_zero, PowerSeries.constantCoeff_C,
      zero_sub, Matrix.cons_val_one, h1,
      zero_add, neg_mul, map_pow, PowerSeries.constantCoeff_X, ne_eq, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_mul, mul_one, sub_zero, neg_neg,
      Matrix.det_diagonal, Fin.prod_univ_two, mul_neg]⟩) <| by
    rintro _ Q ⟨a, rfl⟩
    have hS : 2 * PowerSeries.C ((m + 1 : k) * ⅟2) = ((m + 1 : ℕ) : k⟦X⟧) := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul, mul_left_comm, mul_invOf_self, mul_one]
      simp only [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
    have hd : PowerSeries.derivative k (PowerSeries.X ^ (m + 1) * a) = PowerSeries.X ^ (m + 1) *
        PowerSeries.derivative k a + ((m + 1 : ℕ) : k⟦X⟧) * PowerSeries.X ^ m * a := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, PowerSeries.derivative_X]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]; ring
    refine Subtype.ext (Quotient.sound ⟨PowerSeries.X ^ (m + 1) * a, ?_⟩)
    refine PoleOperForm.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp only [PoleOperForm.vadd_form, NilpOperForm.vadd_form,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.sub_apply, Q.form_one_zero]
    all_goals first | ring1 |
      linear_combination -(PowerSeries.X * hd) + PowerSeries.X ^ (m + 1) * a * hS

/-- `β_λ̌ : Op_G^{nilp,λ̌} → Op_G(D°)`: the class of `∂ₜ + t⁻¹Q` (the operator (9.2-1) itself)
modulo `B_ad(k⸨t⸩)`-gauge; `(t⁻¹Q)₁₀ = tᵐ` is a unit of `k⸨t⸩`, and `N⟦t⟧ ⊆ B_ad(k⸨t⸩)`.
See more: frenkel-langlands-loop-groups, §9.2.1, p. 257, unnumbered.
Catalogue: rt-con-maps-nilpotent-opers-op-g-opers-regular-singularity. -/
def CoweightNilpOpers.toLaurent :
    CoweightNilpOpers k m → Quotient (SlTwoOperForm.laurentGaugeSetoid k) :=
  Quotient.lift (fun Q => Quotient.mk _
    { form := HahnSeries.single (-1 : ℤ) (1 : k) • Q.form.map (HahnSeries.ofPowerSeries ℤ k)
      trace_form := by
        have h := congrArg (HahnSeries.ofPowerSeries ℤ k) Q.trace_form
        rw [Matrix.trace_fin_two] at h ⊢
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_add, map_zero] at h ⊢
        rw [← mul_add, h, mul_zero]
      isUnit_form := by
        rw [Matrix.smul_apply, Matrix.map_apply, Q.form_one_zero, map_pow,
          HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow, smul_eq_mul,
          HahnSeries.single_mul_single, one_mul]
        refine isUnit_iff_exists_inv.2 ⟨HahnSeries.single (-m : ℤ) 1, ?_⟩
        rw [HahnSeries.single_mul_single, mul_one, nsmul_eq_mul, mul_one,
          show -1 + ((m + 1 : ℕ) : ℤ) + -(m : ℤ) = 0 by omega, HahnSeries.single_zero_one] }) <| by
    rintro _ Q ⟨a, rfl⟩
    have hP (p : k⟦X⟧) : LaurentSeries.derivative k (HahnSeries.ofPowerSeries ℤ k p) =
        HahnSeries.ofPowerSeries ℤ k (PowerSeries.derivative k p) := by
      ext n
      rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
        Ring.choose_one_right, zsmul_eq_mul]
      rcases lt_or_ge n 0 with hn | hn
      · rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, if_pos hn]
        split_ifs with h
        · rw [mul_zero]
        · rw [show n = -1 by omega]; simp only [Int.reduceNeg, Int.reduceAdd, Int.cast_zero,
            zero_mul]
      · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
          LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
          PowerSeries.coeff_derivative]
        push_cast
        ring
    have hX : HahnSeries.single (-1 : ℤ) (1 : k) *
        HahnSeries.ofPowerSeries ℤ k PowerSeries.X = 1 := by
      rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single, mul_one, neg_add_cancel,
        HahnSeries.single_zero_one]
    have hD1 : LaurentSeries.derivative k (1 : k⸨X⸩) = 0 := by
      rw [← (HahnSeries.ofPowerSeries ℤ k).map_one, hP, Derivation.map_one_eq_zero, map_zero]
    refine Quotient.sound ⟨!![1, -HahnSeries.ofPowerSeries ℤ k a; 0, 1], 0, rfl, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]; exact isUnit_one
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp only [NilpOperForm.vadd_form, Matrix.smul_apply,
      Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.sub_apply, zero_smul, Matrix.zero_apply, sub_zero, hP, hD1, map_add, map_mul, map_sub,
      map_neg, map_one, map_zero, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    all_goals first | ring1 |
      linear_combination HahnSeries.ofPowerSeries ℤ k (PowerSeries.derivative k a) * hX

/-- The inclusion `Op^RS_G(D) ↪ Op_G(D°)`: the class of `∂ₜ + t⁻¹N` modulo `B_ad(k⸨t⸩)`-gauge.
See more: frenkel-langlands-loop-groups, §9.2.1, p. 257, unnumbered.
Catalogue: rt-con-maps-nilpotent-opers-op-g-opers-regular-singularity. -/
def PoleOrderOpers.toLaurent :
    PoleOrderOpers k 1 → Quotient (SlTwoOperForm.laurentGaugeSetoid k) :=
  Quotient.lift (fun N => Quotient.mk _
    { form := HahnSeries.single (-1 : ℤ) (1 : k) • N.form.map (HahnSeries.ofPowerSeries ℤ k)
      trace_form := by
        have h := congrArg (HahnSeries.ofPowerSeries ℤ k) N.trace_form
        rw [Matrix.trace_fin_two] at h ⊢
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_add, map_zero] at h ⊢
        rw [← mul_add, h, mul_zero]
      isUnit_form := by
        rw [Matrix.smul_apply, Matrix.map_apply, N.form_one_zero,
          (HahnSeries.ofPowerSeries ℤ k).map_one, smul_eq_mul, mul_one]
        refine isUnit_iff_exists_inv.2 ⟨HahnSeries.single 1 1, ?_⟩
        rw [HahnSeries.single_mul_single, mul_one, neg_add_cancel,
          HahnSeries.single_zero_one] }) <| by
    rintro _ N ⟨a, rfl⟩
    have hP (p : k⟦X⟧) : LaurentSeries.derivative k (HahnSeries.ofPowerSeries ℤ k p) =
        HahnSeries.ofPowerSeries ℤ k (PowerSeries.derivative k p) := by
      ext n
      rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
        Ring.choose_one_right, zsmul_eq_mul]
      rcases lt_or_ge n 0 with hn | hn
      · rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, if_pos hn]
        split_ifs with h
        · rw [mul_zero]
        · rw [show n = -1 by omega]; simp only [Int.reduceNeg, Int.reduceAdd, Int.cast_zero,
            zero_mul]
      · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
          LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
          PowerSeries.coeff_derivative]
        push_cast
        ring
    have hX : HahnSeries.single (-1 : ℤ) (1 : k) *
        HahnSeries.ofPowerSeries ℤ k PowerSeries.X = 1 := by
      rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single, mul_one, neg_add_cancel,
        HahnSeries.single_zero_one]
    have hD1 : LaurentSeries.derivative k (1 : k⸨X⸩) = 0 := by
      rw [← (HahnSeries.ofPowerSeries ℤ k).map_one, hP, Derivation.map_one_eq_zero, map_zero]
    refine Quotient.sound ⟨!![1, -HahnSeries.ofPowerSeries ℤ k a; 0, 1], 0, rfl, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]; exact isUnit_one
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp only [PoleOperForm.vadd_form, Matrix.smul_apply,
      Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.sub_apply, zero_smul, Matrix.zero_apply, sub_zero, hP, hD1, map_add, map_mul, map_sub,
      map_neg, map_one, map_zero, pow_one, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    all_goals first | ring1 |
      linear_combination HahnSeries.ofPowerSeries ℤ k (PowerSeries.derivative k a) * hX

variable (k) in
/-- `Hitch^nilp_𝔤`, `𝔤 = 𝔰𝔩₂`: the preimage of `0` under `Hitch^RS_𝔤 → V^can ≅ 𝔸¹`,
`q(t) dt² ↦` the coefficient of `t⁻²`; i.e. quadratic differentials with a pole of order `≤ 1`.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.4, unnumbered.
Catalogue: rt-def-nilpotent-hitchin-scheme-hitch-nilp-g. -/
def nilpHitchin : Submodule k k⸨X⸩ :=
  regSingHitchin k ⊓ LinearMap.ker (HahnSeries.coeff.linearMap (R := k) (V := k) (-2 : ℤ))

end

/-- The Deligne extension of `(F, ∇)` on `D°`, `F = k⸨t⸩ⁿ`, `∇ = ∂ₜ + M` (unipotent monodromy):
a `k⟦t⟧`-lattice `Λ = Γ(D, F̄)` with `t∇_{∂ₜ} Λ ⊆ Λ` (regular singularity) and nilpotent residue,
`(t∇_{∂ₜ})^N Λ ⊆ tΛ`; `k` a field of characteristic `0`, where `Λ` is unique.
See more: frenkel-langlands-loop-groups, §9.2.5, unnumbered, p. 264.
Catalogue: rt-con-deligne-extension. -/
structure DeligneExtension {k : Type u} [Field k] [CharZero k] {n : Type*} [Fintype n]
    (M : Matrix n n k⸨X⸩) where
  /-- `Λ = Γ(D, F̄) ⊆ k⸨t⸩ⁿ`. -/
  lattice : Submodule k⟦X⟧ (n → k⸨X⸩)
  /-- `Λ` is a lattice: finitely generated over `k⟦t⟧`, spanning `k⸨t⸩ⁿ`. -/
  isLattice : lattice.IsLattice k⸨X⸩
  /-- Regular singularity: `t∇_{∂ₜ} Λ ⊆ Λ`. -/
  logConn_mem (v : n → k⸨X⸩) : v ∈ lattice →
    (fun i => HahnSeries.single 1 1 * (LaurentSeries.derivative k (v i) + M.mulVec v i)) ∈ lattice
  /-- Nilpotent residue: `(t∇_{∂ₜ})^N Λ ⊆ tΛ`. -/
  residue_nilpotent : ∃ N : ℕ, ∀ v ∈ lattice, ∃ w ∈ lattice,
    (fun (u : n → k⸨X⸩) i => HahnSeries.single 1 1 *
      (LaurentSeries.derivative k (u i) + M.mulVec u i))^[N] v =
        fun i => HahnSeries.single 1 1 * w i

/-- The Deligne extension `(F̄, F̄_B, ∇)` of an `𝔰𝔩₂`-oper `∂ₜ + M` on `D°`: `F_B` is the line of
`e₀` (stable under upper-triangular `B`), extended across `0` as `F̄_B = Λ ∩ k⸨t⸩ e₀`.
See more: frenkel-langlands-loop-groups, §9.2.5, unnumbered, p. 264.
Catalogue: rt-con-deligne-extension-g-oper. -/
def DeligneExtension.borelReduction {k : Type u} [Field k] [CharZero k]
    {F : SlTwoOperForm k⸨X⸩} (E : DeligneExtension F.form) : Submodule k⟦X⟧ (Fin 2 → k⸨X⸩) :=
  E.lattice ⊓ (Submodule.span k⸨X⸩ {Pi.single 0 1}).restrictScalars k⟦X⟧

end AlgebraicGeometry
