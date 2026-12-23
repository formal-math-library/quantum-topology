/-
Tests for the h-adic quantized enveloping algebra of 𝔰𝔩₂.
-/
import Canon.QuantumGroup.UhSlTwo
import Canon.QuantumGroup.UhLift
import Canon.QuantumGroup.Uh.Sanity
import Canon.Lemmas.QuantumGroup.UhRelations
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.UhExp
import Canon.Hadic.Exp

/-!
# Tests for `U_h(𝔰𝔩₂)`

* The scalars: `v = e^{h/2}` and `v⁻¹ = e^{-h/2}` by their coefficients, `v² = e^h`, and
  `v - v⁻¹`, which is `h` times a unit and so not invertible.
* The Cartan datum of type `A₁`: Cartan matrix `(2)`, symmetrizer `1`.
* The defining relations `[H, E] = 2E`, `[H, F] = -2F`, `(v - v⁻¹) [E, F] = K - K⁻¹`, with
  `K = exp (h H / 2)` and `K⁻¹ = exp (-h H / 2)` as sums of exponential series in the `h`-adic
  topology; hence `K E = v² E K` and `K F = v⁻² F K`.
* Completeness, and the universal property of the topological presentation: homomorphisms to a
  separated algebra are determined by the images of `E`, `F`, `H`, and in a complete algebra
  without `h`-torsion every triple satisfying the three relations is the image of the
  generators under a homomorphism.
* The vector representation, in which `K` acts by `diag(v, v⁻¹)`, and the representation of
  dimension three, in which `[E, F]` is `diag(v + v⁻¹, 0, -(v + v⁻¹))`.  Hence the scalars
  `ℚ⟦h⟧` embed, the generators are not zero and do not commute, `[H, E] ≠ E`, `[E, F] ≠ H` (the
  relation of the enveloping algebra of `𝔰𝔩₂` fails), `K ≠ 1`, and `K` is not `exp (h H)`.
-/

namespace QuantumGroup

namespace UhSlTwo

open PowerSeries

section Scalars

/-- The unit `v` is the exponential series rescaled by `1/2`. -/
theorem v_eq_rescale : (v : ℚ⟦X⟧) = rescale (1 / 2 : ℚ) (exp ℚ) := by
  have h := rescale_eq_subst (1 / 2 : ℚ) (exp ℚ)
  rw [smul_eq_C_mul, mul_comm] at h
  rw [v, UhB.q_val, ← h]

/-- The inverse of `v` is the exponential series rescaled by `-1/2`. -/
theorem v_inv_eq_rescale : ((v⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) = rescale (-1 / 2 : ℚ) (exp ℚ) := by
  have h := rescale_eq_subst (-1 / 2 : ℚ) (exp ℚ)
  rw [smul_eq_C_mul] at h
  rw [v, UhB.q_inv_val, h]
  congr 1
  rw [neg_div, map_neg]
  ring

/-- `v = e^{h/2}`: the coefficient of `h^n` in `v` is `(1/2)^n / n!`. -/
theorem coeff_v (n : ℕ) : coeff n (v : ℚ⟦X⟧) = (1 / 2 : ℚ) ^ n / n.factorial := by
  rw [v_eq_rescale, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

/-- `v⁻¹ = e^{-h/2}`: the coefficient of `h^n` in `v⁻¹` is `(-1/2)^n / n!`. -/
theorem coeff_v_inv (n : ℕ) :
    coeff n ((v⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) = (-1 / 2 : ℚ) ^ n / n.factorial := by
  rw [v_inv_eq_rescale, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

/-- `q = v² = e^h`: the square of `v` is the exponential series. -/
theorem v_sq_eq_exp : ((v ^ 2 : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) = exp ℚ := by
  rw [Units.val_pow_eq_pow_val, v_eq_rescale, pow_two, exp_mul_exp_eq_exp_add]
  norm_num

/-- The denominator `v - v⁻¹ = 2 sinh(h/2)` is `h` times a unit of `ℚ⟦h⟧`. -/
theorem exists_v_sub_v_inv_eq :
    ∃ u : (ℚ⟦X⟧)ˣ, (v : ℚ⟦X⟧) - ((v⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) = X * (u : ℚ⟦X⟧) := by
  have hc : constantCoeff (X : ℚ⟦X⟧) = 0 := by simp
  have h := UhB.two_mul_sinhc_subst (A := ℚ) (c := X) (1 / 2) hc
  have hu : IsUnit ((UhB.sinhc ℚ).subst (C (1 / 2 : ℚ) * X)) := by
    rw [isUnit_iff_constantCoeff, UhB.constantCoeff_sinhc_subst (by simp)]
    exact isUnit_one
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec, v, UhB.q_val, UhB.q_inv_val, mul_comm X (C (1 / 2 : ℚ)), ← h,
    ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← map_ofNat (C (R := ℚ)) 2, ← map_mul]
  norm_num

/-- The denominator `v - v⁻¹` is not invertible in `ℚ⟦h⟧`: the quotient
`(K - K⁻¹) / (v - v⁻¹)` is not a multiple of `K - K⁻¹` by a scalar. -/
theorem not_isUnit_v_sub_v_inv : ¬IsUnit ((v : ℚ⟦X⟧) - ((v⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_v,
    coeff_v_inv]
  simp

/-- The linear coefficient of `v - v⁻¹` is `1`: the denominator is `h + O(h³)`, not zero. -/
theorem coeff_one_v_sub_v_inv :
    coeff 1 ((v : ℚ⟦X⟧) - ((v⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) = 1 := by
  rw [map_sub, coeff_v, coeff_v_inv]
  norm_num

end Scalars

section Datum

/-- The symmetrizer of the Cartan datum of type `A₁` is `1`. -/
theorem d_typeA_one : (CartanDatum.typeA 1).d 0 = 1 :=
  rfl

/-- The Cartan matrix of the Cartan datum of type `A₁` is `(2)`. -/
theorem cartan_typeA_one : (CartanDatum.typeA 1).cartan 0 0 = 2 :=
  rfl

end Datum

section Relations

/-- The first defining relation: `H E - E H = 2 E`. -/
theorem H_mul_E_sub : H * E - E * H = 2 • E :=
  UhB.H_mul_E_sub ℚ (CartanDatum.typeA 1) _ 0 0

/-- The second defining relation: `H F - F H = -2 F`. -/
theorem H_mul_F_sub : H * F - F * H = -(2 • F) :=
  UhB.H_mul_F_sub ℚ (CartanDatum.typeA 1) _ 0 0

/-- The third defining relation, cleared of its denominator:
`(v - v⁻¹) (E F - F E) = K - K⁻¹`. -/
theorem smul_E_mul_F_sub :
    ((v : ℚ⟦X⟧) - ((v⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) • (E * F - F * E) =
      (K : UhSlTwo) - ((K⁻¹ : UhSlTwoˣ) : UhSlTwo) := by
  have h := UhB.smul_E_mul_F_sub ℚ (CartanDatum.typeA 1) (PowerSeries.C (1 / 2 : ℚ)) 0
  rw [d_typeA_one, pow_one] at h
  exact h

/-- `K = exp (h H / 2)`, the sum of the exponential series in the `h`-adic topology. -/
theorem K_eq_exp :
    (K : UhSlTwo) = Hadic.exp ℚ ((X * PowerSeries.C (1 / 2 : ℚ) : ℚ⟦X⟧) • H) := by
  have h := UhB.K_eq_exp ℚ (CartanDatum.typeA 1) (PowerSeries.C (1 / 2 : ℚ)) 0
  rw [d_typeA_one, one_smul] at h
  exact h

/-- `K⁻¹ = exp (-h H / 2)`. -/
theorem K_inv_eq_exp :
    ((K⁻¹ : UhSlTwoˣ) : UhSlTwo) =
      Hadic.exp ℚ ((X * PowerSeries.C (-1 / 2 : ℚ) : ℚ⟦X⟧) • H) := by
  have h := UhB.K_inv_eq_exp ℚ (CartanDatum.typeA 1) (PowerSeries.C (1 / 2 : ℚ)) 0
  rw [d_typeA_one, one_smul, ← map_neg] at h
  rw [neg_div]
  exact h

/-- `K E = v² E K`: conjugation by `K` multiplies `E` by `q = v²`. -/
theorem K_mul_E : (K : UhSlTwo) * E = ((v ^ 2 : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) • (E * K) := by
  have h := UhB.K_mul_E ℚ (CartanDatum.typeA 1) (PowerSeries.C (1 / 2 : ℚ)) 0 0
  rw [d_typeA_one, pow_one, cartan_typeA_one] at h
  exact h

/-- `K F = v⁻² F K`: conjugation by `K` multiplies `F` by `q⁻¹ = v⁻²`. -/
theorem K_mul_F : (K : UhSlTwo) * F = (((v ^ 2)⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) • (F * K) := by
  have h := UhB.K_mul_F ℚ (CartanDatum.typeA 1) (PowerSeries.C (1 / 2 : ℚ)) 0 0
  rw [d_typeA_one, pow_one, cartan_typeA_one] at h
  exact h

/-- The algebra `U_h(𝔰𝔩₂)` is separated and complete for the `h`-adic topology. -/
theorem isAdicComplete : IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) UhSlTwo :=
  UhB.instIsAdicComplete ℚ (CartanDatum.typeA 1) _

/-- The elements `E`, `F`, `H` generate `U_h(𝔰𝔩₂)` topologically: two homomorphisms to a
separated `ℚ⟦h⟧`-algebra that agree on them are equal. -/
theorem algHom_ext {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B]
    [IsHausdorff (Ideal.span {(X : ℚ⟦X⟧)}) B] {φ ψ : UhSlTwo →ₐ[ℚ⟦X⟧] B}
    (hE : φ E = ψ E) (hF : φ F = ψ F) (hH : φ H = ψ H) : φ = ψ :=
  UhB.hom_ext (fun i => by rw [Subsingleton.elim i 0]; exact hE)
    (fun i => by rw [Subsingleton.elim i 0]; exact hF)
    (fun i => by rw [Subsingleton.elim i 0]; exact hH)

/-- In a complete algebra, `v - v⁻¹` times the value at `b` of the series
`sinh(h T / 2) / sinh(h / 2)` is `exp (h b / 2) - exp (-h b / 2)`. -/
theorem smul_cartanEval_cartanSeries {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B] (b : B) :
    ((v : ℚ⟦X⟧) - ((v⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) •
        UhB.cartanEval ℚ b (UhB.cartanSeries ℚ (PowerSeries.C (1 / 2 : ℚ))) =
      Hadic.exp ℚ ((X * PowerSeries.C (1 / 2 : ℚ) : ℚ⟦X⟧) • b) -
        Hadic.exp ℚ ((X * PowerSeries.C (-1 / 2 : ℚ) : ℚ⟦X⟧) • b) := by
  have e : -UhB.cartanArg ℚ (PowerSeries.C (1 / 2 : ℚ)) =
      UhB.cartanArg ℚ (PowerSeries.C (-1 / 2 : ℚ)) := by
    rw [neg_div, map_neg]
    simp [UhB.cartanArg]
  rw [v, UhB.q_val, UhB.q_inv_val, UhB.smul_cartanEval_cartanSeries, e,
    UhB.cartanEval_exp_eq_exp, UhB.cartanEval_exp_eq_exp]

/-- The universal property of the presentation: in a separated complete `ℚ⟦h⟧`-algebra without
`h`-torsion, elements `e`, `f`, `h` with `h e - e h = 2 e`, `h f - f h = -2 f` and
`(v - v⁻¹) (e f - f e) = exp (h h / 2) - exp (-h h / 2)` are the images of `E`, `F`, `H` under
a unique homomorphism of `ℚ⟦h⟧`-algebras. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B] (hB : ∀ b : B, (X : ℚ⟦X⟧) • b = 0 → b = 0)
    (e f h : B) (hhe : h * e - e * h = 2 • e) (hhf : h * f - f * h = -(2 • f))
    (hef : ((v : ℚ⟦X⟧) - ((v⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) • (e * f - f * e) =
      Hadic.exp ℚ ((X * PowerSeries.C (1 / 2 : ℚ) : ℚ⟦X⟧) • h) -
        Hadic.exp ℚ ((X * PowerSeries.C (-1 / 2 : ℚ) : ℚ⟦X⟧) • h)) :
    ∃! φ : UhSlTwo →ₐ[ℚ⟦X⟧] B, φ E = e ∧ φ F = f ∧ φ H = h := by
  obtain ⟨u, hu⟩ := exists_v_sub_v_inv_eq
  have h0 := hef.trans (smul_cartanEval_cartanSeries h).symm
  rw [← sub_eq_zero, ← smul_sub, hu, mul_smul] at h0
  have h1 := congrArg (fun y => ((u⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) • y) (hB _ h0)
  simp only [smul_zero] at h1
  rw [← mul_smul, Units.inv_mul, one_smul] at h1
  have hrel := UhB.preEval_eq_zero_of_relations (k := ℚ) (C := CartanDatum.typeA 1)
    (t := PowerSeries.C (1 / 2 : ℚ)) (fun _ => e) (fun _ => f) (fun _ => h) (fun _ _ => rfl)
    (fun i j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, cartan_typeA_one, ofNat_zsmul]
      exact hhe)
    (fun i j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, cartan_typeA_one, ofNat_zsmul]
      exact hhf)
    (fun i => by
      rw [Subsingleton.elim i 0, d_typeA_one, one_smul]
      exact sub_eq_zero.1 h1)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  refine ⟨UhB.lift ℚ _ _ _ _ _ hrel, ⟨UhB.lift_E _ _ _ hrel 0, UhB.lift_F _ _ _ hrel 0,
    UhB.lift_H _ _ _ hrel 0⟩, fun ψ hψ => algHom_ext ?_ ?_ ?_⟩
  · rw [hψ.1]
    exact (UhB.lift_E _ _ _ hrel 0).symm
  · rw [hψ.2.1]
    exact (UhB.lift_F _ _ _ hrel 0).symm
  · rw [hψ.2.2]
    exact (UhB.lift_H _ _ _ hrel 0).symm

end Relations

section Representations

/-- The vector representation of `U_h(𝔰𝔩₂)`: there is a homomorphism of `ℚ⟦h⟧`-algebras to the
`2 × 2` matrices over `ℚ⟦h⟧` sending `E`, `F`, `H` to `e₁₂`, `e₂₁`, `diag(1, -1)`, and it sends
`K` to `diag(v, v⁻¹)`. -/
theorem exists_algHom_matrix :
    ∃ ρ : UhSlTwo →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧,
      ρ E = !![0, 1; 0, 0] ∧ ρ F = !![0, 0; 1, 0] ∧ ρ H = !![1, 0; 0, -1] ∧
        ρ K = !![(v : ℚ⟦X⟧), 0; 0, ((v⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)] := by
  have hK := UhB.rankOneRep_K ℚ (CartanDatum.typeA 1) (PowerSeries.C (1 / 2 : ℚ)) 0
  rw [d_typeA_one, pow_one] at hK
  exact ⟨UhB.rankOneRep ℚ _ _, UhB.rankOneRep_E ℚ _ _ 0, UhB.rankOneRep_F ℚ _ _ 0,
    UhB.rankOneRep_H ℚ _ _ 0, hK⟩

/-- In every representation on `ℚ⟦h⟧²` in which `H` acts by `diag(1, -1)`, the element `K`
acts by `diag(v, v⁻¹)`: it is `v^H`. -/
theorem algHom_K_of_H (ρ : UhSlTwo →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (hH : ρ H = !![1, 0; 0, -1]) :
    ρ K = !![(v : ℚ⟦X⟧), 0; 0, ((v⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)] := by
  have hK := UhB.map_K_of_map_H ℚ (CartanDatum.typeA 1) (PowerSeries.C (1 / 2 : ℚ)) ρ 0 hH
  rw [d_typeA_one, pow_one] at hK
  exact hK

/-- The representation of dimension three: there is a homomorphism of `ℚ⟦h⟧`-algebras to the
`3 × 3` matrices sending `H` to `diag(2, 0, -2)`, `E` to `e₁₂ + [2] e₂₃` and `F` to
`[2] e₂₁ + e₃₂`, where `[2] = v + v⁻¹`. -/
theorem exists_algHom_matrix_three :
    ∃ ρ : UhSlTwo →ₐ[ℚ⟦X⟧] Matrix (Fin 3) (Fin 3) ℚ⟦X⟧,
      ρ E = !![0, 1, 0; 0, 0, (v : ℚ⟦X⟧) + ((v⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧); 0, 0, 0] ∧
      ρ F = !![0, 0, 0; (v : ℚ⟦X⟧) + ((v⁻¹ : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧), 0, 0; 0, 1, 0] ∧
      ρ H = !![2, 0, 0; 0, 0, 0; 0, 0, -2] := by
  have h := UhB.exists_algHom_matrix_three ℚ (CartanDatum.typeA 1) (PowerSeries.C (1 / 2 : ℚ))
  rw [d_typeA_one, pow_one] at h
  exact h

/-- The scalars `ℚ⟦h⟧` embed in `U_h(𝔰𝔩₂)`: the algebra is not zero, and `h` is not
nilpotent in it. -/
theorem algebraMap_injective : Function.Injective (algebraMap ℚ⟦X⟧ UhSlTwo) :=
  UhB.algebraMap_injective ℚ (CartanDatum.typeA 1) _

/-- The generators of `U_h(𝔰𝔩₂)` are not zero. -/
theorem generators_ne_zero : E ≠ 0 ∧ F ≠ 0 ∧ H ≠ 0 :=
  UhB.generators_ne_zero ℚ (CartanDatum.typeA 1) _

/-- The algebra `U_h(𝔰𝔩₂)` is not commutative. -/
theorem E_mul_F_ne : E * F ≠ F * E :=
  UhB.E_mul_F_ne ℚ (CartanDatum.typeA 1) _

/-- The constant in the first relation is `2`: `H E - E H` is not `E`. -/
theorem H_mul_E_sub_ne : H * E - E * H ≠ E := by
  obtain ⟨ρ, hE, -, hH, -⟩ := exists_algHom_matrix
  intro h
  have h1 := congrArg ρ h
  rw [map_sub, map_mul, map_mul, hE, hH] at h1
  have h2 := congrArg (coeff 0) (congrFun (congrFun h1 0) 1)
  simp at h2

/-- The relation of the enveloping algebra of `𝔰𝔩₂` fails in `U_h(𝔰𝔩₂)`: `E F - F E` is not
`H`.  In the representation of dimension three its first diagonal entry is `v + v⁻¹`, whose
coefficient of `h²` is `1/4`, against the entry `2` of `H`. -/
theorem E_mul_F_sub_ne : E * F - F * E ≠ H := by
  obtain ⟨ρ, hE, hF, hH⟩ := exists_algHom_matrix_three
  intro h
  have h1 := congrArg ρ h
  rw [map_sub, map_mul, map_mul, hE, hF, hH] at h1
  have h2 := congrArg (coeff 2) (congrFun (congrFun h1 0) 0)
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h2
  have e2 : coeff 2 (2 : ℚ⟦X⟧) = 0 := by
    rw [← map_ofNat (C (R := ℚ)) 2, coeff_C]
    simp
  simp [coeff_v, coeff_v_inv, e2] at h2
  norm_num at h2

/-- The element `K` is not `1`. -/
theorem K_ne_one : (K : UhSlTwo) ≠ 1 := by
  obtain ⟨ρ, -, -, -, hK⟩ := exists_algHom_matrix
  intro h
  rw [h, map_one] at hK
  have h2 := congrArg (coeff 1) (congrFun (congrFun hK 0) 0)
  rw [Matrix.one_apply_eq, coeff_one] at h2
  simp [coeff_v] at h2

/-- The normalisation of `h`: the element `K` is `exp (h H / 2)` and not `exp (h H)`.  In the
vector representation the linear coefficients of their first diagonal entries are `1/2` and
`1`. -/
theorem K_ne_exp_X_smul_H : (K : UhSlTwo) ≠ Hadic.exp ℚ ((X : ℚ⟦X⟧) • H) := by
  intro h
  have h1 := UhB.coeff_one_rankOneRep_exp_smul_H ℚ (CartanDatum.typeA 1)
    (PowerSeries.C (1 / 2 : ℚ)) 0 1 1
  rw [one_smul, UhB.cartanEval_exp_eq_exp, mul_one] at h1
  have hK := UhB.rankOneRep_K ℚ (CartanDatum.typeA 1) (PowerSeries.C (1 / 2 : ℚ)) 0
  rw [d_typeA_one, pow_one] at hK
  have h2 := congrArg (coeff 1) (congrFun (congrFun hK 0) 0)
  rw [show (UhB.K ℚ (CartanDatum.typeA 1) (PowerSeries.C (1 / 2 : ℚ)) 0 :
      UhB ℚ (CartanDatum.typeA 1) (PowerSeries.C (1 / 2 : ℚ))) =
    Hadic.exp ℚ ((X : ℚ⟦X⟧) • UhB.H ℚ (CartanDatum.typeA 1) (PowerSeries.C (1 / 2 : ℚ)) 0)
    from h, h1] at h2
  simp [UhB.q_coeff_one] at h2

end Representations

end UhSlTwo

end QuantumGroup
