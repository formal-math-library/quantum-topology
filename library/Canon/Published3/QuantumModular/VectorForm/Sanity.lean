/-
Tests for vector-valued quantum modular forms.
-/
import Canon.Published3.QuantumModular.VectorForm
import Canon.QuantumModular.Form.Sanity

/-!
# Tests for `Published3.QuantumModular.IsVectorQuantumModularForm`

* For complex values and a multiplier of modulus `1` these are the quantum modular forms of the
  library.
* For an integral weight the factor is the ordinary power, so that the branch does not matter.
* The weighted action composes.
* The squares of the denominators, sorted by the classes of numerator and denominator modulo `2`,
  form one vector-valued form on the whole modular group, which permutes the classes.
* The order of the products in the multiplier system matters.
-/

noncomputable section

namespace Published3.QuantumModular.VectorFormTests

open Complex Filter Matrix Topology MatrixGroups
open _root_.QuantumModular

/-- **Complex values.**  With a multiplier of modulus `1` the forms with values in `ℂ` are the
quantum modular forms. -/
theorem isVectorQuantumModularForm_iff (w : ℝ) (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle)
    (f : ℚ → ℂ) :
    IsVectorQuantumModularForm w Γ
        (fun γ => ContinuousLinearEquiv.unitsEquivAut ℂ (Circle.toUnits (v γ))) f ↔
      IsQuantumModularForm w Γ v f := by
  refine and_congr_right fun _ => and_congr ?_ ?_
  · refine forall₂_congr fun γ δ => forall₃_congr fun x _ _ => ?_
    simp only [ContinuousLinearEquiv.unitsEquivAut_apply, Circle.toUnits_apply, Units.val_mk0,
      smul_eq_mul]
    constructor
    · intro h
      linear_combination h 1
    · intro h u
      linear_combination u * h
  · refine forall_congr' fun γ => exists_congr fun h => and_congr_right fun _ =>
      forall₂_congr fun x _ => ?_
    simp only [ContinuousLinearEquiv.unitsEquivAut_apply, Circle.toUnits_apply, Units.val_mk0,
      smul_eq_mul]
    rw [← mul_assoc, mul_right_comm, mul_comm (automorphyFactor _ _ _) (v γ : ℂ)]

/-- **Integral weights.**  The factor `(cx + d)^(-n)` of an integral weight `n` is the ordinary
power; it has no other branch. -/
theorem automorphyFactor_intCast (n : ℤ) (γ : SL(2, ℤ)) (x : ℝ) :
    automorphyFactor n γ x = (((γ.1 1 0 : ℝ) * x + γ.1 1 1 : ℝ) : ℂ) ^ (-n) := by
  have h : (-((n : ℝ) : ℂ)) = ((-n : ℤ) : ℂ) := by push_cast; rfl
  rw [automorphyFactor, h, cpow_intCast, map_zpow₀, conj_ofReal, ite_self]

/-- **The weighted action composes**: the translate by `γ` of a function, translated by `δ`, is the
translate by `γ δ`. -/
theorem translate_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {w : ℝ}
    {Γ : Subgroup SL(2, ℤ)} {ρ : Γ → V ≃L[ℂ] V} {f : ℚ → V}
    (hf : IsVectorQuantumModularForm w Γ ρ f) (g : ℚ → V) (γ δ : Γ) {x : ℚ}
    (hδ : EichlerIntegral.moebDen δ.1 x ≠ 0) (hγδ : EichlerIntegral.moebDen (γ.1 * δ.1) x ≠ 0) :
    automorphyFactor w δ.1 x • ρ δ (automorphyFactor w γ.1 (EichlerIntegral.moeb δ.1 x : ℚ) •
        ρ γ (g (EichlerIntegral.moeb γ.1 (EichlerIntegral.moeb δ.1 x)))) =
      automorphyFactor w (γ * δ).1 x • ρ (γ * δ) (g (EichlerIntegral.moeb (γ.1 * δ.1) x)) := by
  have hR : ∀ σ : SL(2, ℤ), EichlerIntegral.moebDen σ x ≠ 0 →
      EichlerIntegral.moebDen σ (x : ℝ) ≠ 0 := fun σ h => by
    rw [← EichlerIntegral.moebDen_ratCast]
    exact_mod_cast h
  rw [hf.2.1 γ δ x (hR _ hδ) (hR _ hγδ), EichlerIntegral.moeb_mul _ _ _ hδ, map_smul, smul_smul,
    mul_comm, EichlerIntegral.moeb_ratCast]
  rfl

/-- The numerator and the denominator of a rational number modulo `2`. -/
def residues (x : ℚ) : Fin 2 → ZMod 2 := ![(x.num : ZMod 2), (x.den : ZMod 2)]

/-- A matrix of `SL₂(ℤ)` acts on the residues of a rational number modulo `2`. -/
theorem residues_moebius (γ : SL(2, ℤ)) (x : ℚ) (hx : (γ.1 1 0 : ℚ) * x + γ.1 1 1 ≠ 0) :
    residues (((γ.1 0 0 : ℚ) * x + γ.1 0 1) / ((γ.1 1 0 : ℚ) * x + γ.1 1 1)) =
      (γ.1.map (Int.castRingHom (ZMod 2))) *ᵥ residues x := by
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  have hq : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  set A : ℤ := γ.1 0 0 * x.num + γ.1 0 1 * x.den with hA
  set B : ℤ := γ.1 1 0 * x.num + γ.1 1 1 * x.den with hB
  have hcop : IsCoprime A B := by
    obtain ⟨u, v, huv⟩ := x.isCoprime_num_den
    exact ⟨u * γ.1 1 1 - v * γ.1 1 0, v * γ.1 0 0 - u * γ.1 0 1, by
      rw [hA, hB]; linear_combination huv + (u * x.num + v * x.den) * hdet⟩
  have hn : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have hBq : (B : ℚ) = ((γ.1 1 0 : ℚ) * x + γ.1 1 1) * x.den := by rw [hB]; push_cast [hn]; ring
  have hdiv : ((γ.1 0 0 : ℚ) * x + γ.1 0 1) / ((γ.1 1 0 : ℚ) * x + γ.1 1 1) = (A : ℚ) / B := by
    rw [hBq, show (A : ℚ) = ((γ.1 0 0 : ℚ) * x + γ.1 0 1) * x.den by rw [hA]; push_cast [hn]; ring,
      mul_div_mul_right _ _ hq]
  have hB0 : B ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero] at hBq
    exact mul_ne_zero hx hq hBq.symm
  have key : residues ((A : ℚ) / B) = ![(A : ZMod 2), (B : ZMod 2)] := by
    rcases lt_or_gt_of_ne hB0 with hneg | hpos
    · have hc := Int.isCoprime_iff_gcd_eq_one.1 hcop.neg_neg
      have h1 := Rat.num_div_eq_of_coprime (a := -A) (by omega : (0 : ℤ) < -B) hc
      have h2 := congrArg (Int.cast : ℤ → ZMod 2)
        (Rat.den_div_eq_of_coprime (a := -A) (by omega : (0 : ℤ) < -B) hc)
      push_cast [neg_div_neg_eq] at h1 h2
      rw [residues, h1, h2]
      simp
    · have hc := Int.isCoprime_iff_gcd_eq_one.1 hcop
      have h2 := congrArg (Int.cast : ℤ → ZMod 2) (Rat.den_div_eq_of_coprime hpos hc)
      push_cast at h2
      rw [residues, Rat.num_div_eq_of_coprime hpos hc, h2]
  rw [hdiv, key]
  ext i
  fin_cases i <;> simp [residues, Matrix.mulVec, dotProduct, hA, hB]

/-- A matrix of `SL₂(ℤ)` acts on the functions on the pairs of residues modulo `2`. -/
def permutation (γ : SL(2, ℤ)) :
    ((Fin 2 → ZMod 2) → ℂ) ≃L[ℂ] ((Fin 2 → ZMod 2) → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ (SpecialLinearGroup.toLin'
    (γ.map (Int.castRingHom (ZMod 2)))).toEquiv).toContinuousLinearEquiv

/-- The value of the permuted function at a pair of residues. -/
theorem permutation_apply (γ : SL(2, ℤ)) (v : (Fin 2 → ZMod 2) → ℂ) (p : Fin 2 → ZMod 2) :
    permutation γ v p = v ((γ.map (Int.castRingHom (ZMod 2))).1 *ᵥ p) :=
  congrArg v (show SpecialLinearGroup.toLin' _ p = _ from
    (SpecialLinearGroup.toLin'_apply _ _).trans (Matrix.toLin'_apply _ _))

/-- **A form on the whole modular group** that is not a scalar one on it. -/
theorem isVectorQuantumModularForm_residues :
    IsVectorQuantumModularForm 2 (⊤ : Subgroup SL(2, ℤ)) (fun γ => permutation γ)
      (fun x => Pi.single (residues x) ((x.den : ℂ) ^ 2) + 1) := by
  refine ⟨inferInstance, fun γ δ x h h' v => ?_, fun γ =>
    ⟨fun x => fun _ => ((1 - (((γ.1.1 1 0 : ℝ) * x + γ.1.1 1 1) ^ 2)⁻¹ : ℝ) : ℂ), ?_,
      fun x hx => ?_⟩⟩
  · have h1 := FormSanity.isQuantumModularForm_den_sq.2.1 γ δ x h h'
    simp only [Circle.coe_one, one_mul] at h1
    rw [h1]
    refine congrArg _ (funext fun p => ?_)
    show v (SpecialLinearGroup.toLin' (SpecialLinearGroup.map (Int.castRingHom (ZMod 2))
      (γ.1 * δ.1)) p) = v (SpecialLinearGroup.toLin' _ (SpecialLinearGroup.toLin' _ p))
    rw [map_mul, map_mul]
    rfl
  · exact analyticOnNhd_pi_iff.2 fun _ x hx => (ofRealCLM.analyticAt _).comp
      (analyticAt_const.sub ((((analyticAt_const.mul analyticAt_id).add analyticAt_const).pow
        2).inv (pow_ne_zero 2 hx)))
  · have h2 := congrArg (fun z : ℚ => (z : ℂ)) (FormSanity.den_moebius_sq γ.1 x hx)
    push_cast at h2
    have hx' : (γ.1.1 1 0 : ℂ) * x + γ.1.1 1 1 ≠ 0 := by exact_mod_cast hx
    funext p
    have hp : SpecialLinearGroup.toLin' (SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) γ.1) p =
        residues (((γ.1.1 0 0 : ℚ) * x + γ.1.1 0 1) / ((γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1)) ↔
          p = residues x := by
      rw [residues_moebius γ.1 x hx]
      exact (SpecialLinearGroup.toLin' _).injective.eq_iff
    have e : permutation γ (Pi.single (residues (((γ.1.1 0 0 : ℚ) * x + γ.1.1 0 1) /
        ((γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1))) (((((γ.1.1 0 0 : ℚ) * x + γ.1.1 0 1) /
        ((γ.1.1 1 0 : ℚ) * x + γ.1.1 1 1)).den : ℂ) ^ 2) + 1) p =
        (if p = residues x then (((γ.1.1 1 0 : ℂ) * x + γ.1.1 1 1) ^ 2 * (x.den : ℂ) ^ 2) else 0) +
          1 := by
      rw [h2]
      show (Pi.single _ _ + 1 : (Fin 2 → ZMod 2) → ℂ) (SpecialLinearGroup.toLin' _ p) = _
      rw [Pi.add_apply, Pi.one_apply, Pi.single_apply]
      simp only [hp]
    rw [Pi.sub_apply, Pi.smul_apply, e]
    beta_reduce
    rw [Pi.add_apply, Pi.one_apply, Pi.single_apply, FormSanity.automorphyFactor_two, smul_eq_mul]
    push_cast
    split_ifs
    · field_simp
      ring
    · ring

/-- **The order of the products.**  With the inverse permutations the multiplier system has the
products in the other order, and even the zero function is no form. -/
theorem not_isVectorQuantumModularForm_inv :
    ¬ IsVectorQuantumModularForm 2 (⊤ : Subgroup SL(2, ℤ)) (fun γ => permutation γ⁻¹)
      (fun _ => 0) := by
  rintro ⟨-, h, -⟩
  let g : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩
  let d : SL(2, ℤ) := ⟨!![1, 1; 0, 1], by simp [det_fin_two_of]⟩
  have hgd : (g * d).1 = !![0, -1; 1, 1] := by decide
  have h1 := congrFun (h ⟨g, Subgroup.mem_top _⟩ ⟨d, Subgroup.mem_top _⟩ 1 (by simp [d])
    (by show ((g * d).1 1 0 : ℝ) * 1 + (g * d).1 1 1 ≠ 0; simp [hgd])
    (Pi.single ![1, 1] 1)) ![1, 0]
  have e1 : ((g * d)⁻¹.map (Int.castRingHom (ZMod 2))).1 *ᵥ ![1, 0] = ![1, 1] := by decide
  have e2 : (g⁻¹.map (Int.castRingHom (ZMod 2))).1 *ᵥ
        ((d⁻¹.map (Int.castRingHom (ZMod 2))).1 *ᵥ ![1, 0]) ≠ ![1, 1] := by decide
  rw [Pi.smul_apply, Pi.smul_apply] at h1
  beta_reduce at h1
  rw [permutation_apply, permutation_apply, permutation_apply] at h1
  have h2 : automorphyFactor 2 (g * d) 1 • (Pi.single ![1, 1] 1 : (Fin 2 → ZMod 2) → ℂ)
      (((g * d)⁻¹.map (Int.castRingHom (ZMod 2))).1 *ᵥ ![1, 0]) = _ • (Pi.single ![1, 1] 1 :
        (Fin 2 → ZMod 2) → ℂ) ((g⁻¹.map (Int.castRingHom (ZMod 2))).1 *ᵥ
          ((d⁻¹.map (Int.castRingHom (ZMod 2))).1 *ᵥ ![1, 0])) := h1
  rw [e1, Pi.single_eq_same, Pi.single_eq_of_ne e2, FormSanity.automorphyFactor_two, hgd] at h2
  norm_num at h2

/-- **A failing case**: the function `|x - 1|` is no form of weight `0`, as its defects are not
real-analytic. -/
theorem not_isVectorQuantumModularForm_abs (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle) :
    ¬ IsVectorQuantumModularForm 0 Γ
      (fun γ => ContinuousLinearEquiv.unitsEquivAut ℂ (Circle.toUnits (v γ)))
      (fun x => ((|x - 1| : ℚ) : ℂ)) := by
  rw [isVectorQuantumModularForm_iff]
  exact FormSanity.not_isQuantumModularForm_abs Γ v

end Published3.QuantumModular.VectorFormTests

end
