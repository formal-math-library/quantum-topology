import Canon.RepresentationTheory.QuantumGroup.SlTwo.Unrolled.RootOfUnity
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Complex

namespace QuantumSl2.UqHsl2

section Regime

variable {r : ℕ} [r.AtLeastTwo]

/-- For `r ≥ 2`, `q = e^{π√−1/r}` has `q² ≠ 1` (it is a primitive `2r`-th root of unity).
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
theorem q_sq_ne_one : ((qRootUnit r : ℂˣ) : ℂ) ^ 2 ≠ 1 := by
  have hr : 2 ≤ r := Nat.AtLeastTwo.prop
  intro h
  have hd := ((isPrimitiveRoot_qRootUnit (r := r) (by omega)).pow_eq_one_iff_dvd 2).mp h
  have := Nat.le_of_dvd (by norm_num) hd
  omega

/-- For `r ≥ 2`, `q − q⁻¹ ≠ 0` at `q = e^{π√−1/r}`.
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
theorem sub_inv_ne_zero : ((qRootUnit r : ℂˣ) : ℂ) - (((qRootUnit r)⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
  intro h
  apply q_sq_ne_one (r := r)
  have h' : ((qRootUnit r : ℂˣ) : ℂ) = (((qRootUnit r)⁻¹ : ℂˣ) : ℂ) := sub_eq_zero.mp h
  calc ((qRootUnit r : ℂˣ) : ℂ) ^ 2
      = ((qRootUnit r : ℂˣ) : ℂ) * (((qRootUnit r)⁻¹ : ℂˣ) : ℂ) := by rw [sq, ← h']
    _ = 1 := Units.mul_inv _

/-- The printed relation `KEK⁻¹ = q²E` in `U_q^H sl(2)`.
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
theorem K_E_Kinv :
    (Unrolled.gen .K * Unrolled.gen .E * Unrolled.gen .Kinv : UqHsl2 r) =
      ((qRootUnit r : ℂˣ) : ℂ) ^ 2 • Unrolled.gen .E := by
  have h := RingQuot.mkAlgHom_rel ℂ (UnrolledRel.kE (k := ℂ) (q := qRootUnit r))
  simp only [map_mul, map_smul] at h; exact h

/-- The printed relation `[E, F] = (K − K⁻¹)/(q − q⁻¹)` holds in `U_q^H sl(2)` with a true
inverse: `(q − q⁻¹)(EF − FE) = K − K⁻¹`, since `q − q⁻¹ ≠ 0` for `r ≥ 2`.
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
theorem sub_inv_smul_E_comm_F :
    (((qRootUnit r : ℂˣ) : ℂ) - (((qRootUnit r)⁻¹ : ℂˣ) : ℂ)) •
        (Unrolled.gen .E * Unrolled.gen .F - Unrolled.gen .F * Unrolled.gen .E : UqHsl2 r) =
      Unrolled.gen .K - Unrolled.gen .Kinv := by
  have h := RingQuot.mkAlgHom_rel ℂ (UnrolledRel.eF (k := ℂ) (q := qRootUnit r))
  simp only [map_mul, map_sub, map_smul] at h
  change (Unrolled.gen .E * Unrolled.gen .F - Unrolled.gen .F * Unrolled.gen .E : UqHsl2 r) =
    _ at h
  rw [h, smul_smul, mul_inv_cancel₀ sub_inv_ne_zero, one_smul]
  rfl

end Regime

/-- The generators of `U_q^H sl(2)` on `ℂ²`: `E ↦ E₁₂`, `F ↦ E₂₁`,
`K^{±1} ↦ diag(q^{±1}, q^{∓1})`, `H ↦ diag(1, −1)`, at `q = e^{π√−1/r}`.
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
noncomputable def twoDimAction (r : ℕ) : GeneratorH → Matrix (Fin 2) (Fin 2) ℂ
  | .E => !![0, 1; 0, 0]
  | .F => !![0, 0; 1, 0]
  | .K => !![((qRootUnit r : ℂˣ) : ℂ), 0; 0, ((qRootUnit r : ℂˣ) : ℂ)⁻¹]
  | .Kinv => !![((qRootUnit r : ℂˣ) : ℂ)⁻¹, 0; 0, ((qRootUnit r : ℂˣ) : ℂ)]
  | .H => !![1, 0; 0, -1]

/-- The two-dimensional module of `U_q^H sl(2)` for `r ≥ 2`: the matrices `twoDimAction r`
satisfy the nine printed relations.
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
noncomputable def twoDimRep (r : ℕ) [r.AtLeastTwo] :
    UqHsl2 r →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (twoDimAction r), fun a b h => by
    have hq0 : ((qRootUnit r : ℂˣ) : ℂ) ≠ 0 := (qRootUnit r).ne_zero
    have h1 : ((qRootUnit r : ℂˣ) : ℂ) - ((qRootUnit r : ℂˣ) : ℂ)⁻¹ ≠ 0 := by
      simpa only [Units.val_inv_eq_inv_val] using sub_inv_ne_zero (r := r)
    have h2 : (((qRootUnit r : ℂˣ) : ℂ) - ((qRootUnit r : ℂˣ) : ℂ)⁻¹)⁻¹ *
        (((qRootUnit r : ℂˣ) : ℂ)⁻¹ - ((qRootUnit r : ℂˣ) : ℂ)) = -1 := by
      rw [show ((qRootUnit r : ℂˣ) : ℂ)⁻¹ - ((qRootUnit r : ℂˣ) : ℂ) =
        -(((qRootUnit r : ℂˣ) : ℂ) - ((qRootUnit r : ℂˣ) : ℂ)⁻¹) by ring, mul_neg,
        inv_mul_cancel₀ h1]
    cases h <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [twoDimAction, hq0, inv_mul_cancel₀ h1, h2] <;> ring1⟩

/-- The two-dimensional module sends each generator `g` to `twoDimAction r g`.
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
theorem twoDimRep_gen (r : ℕ) [r.AtLeastTwo] (g : GeneratorH) :
    twoDimRep r (Unrolled.gen g) = twoDimAction r g := by
  rw [twoDimRep, Unrolled.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The example, at `r = 3` (`q = e^{π√−1/3}`): on the two-dimensional module `[E, F]` acts as
`H` does, `diag(1, −1)`, and `K − K⁻¹` acts by `diag(q − q⁻¹, q⁻¹ − q) ≠ 0`; so in `UqHsl2 3`
`K ≠ K⁻¹` and `(q − q⁻¹)[E, F] = K − K⁻¹` is no identity `0 = 0`.
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
theorem twoDim_three :
    twoDimRep 3 (Unrolled.gen .E * Unrolled.gen .F - Unrolled.gen .F * Unrolled.gen .E) =
        twoDimRep 3 (Unrolled.gen .H) ∧
      (Unrolled.gen .K - Unrolled.gen .Kinv : UqHsl2 3) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [map_sub, map_mul, twoDimRep_gen]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoDimAction]
  · have h1 := sub_inv_ne_zero (r := 3)
    have e := congrArg (fun x => twoDimRep 3 x 0 0) h
    simp only [map_sub, twoDimRep_gen, map_zero] at e
    apply h1
    simpa [twoDimAction, Units.val_inv_eq_inv_val] using e

/-- The classical `sl(2)` assignment on `ℂ²` with `K = K⁻¹ = 1` and `E ↦ E₁₂` is no module of
`UqHsl2 3`: `KEK⁻¹ = q²E` with `q² ≠ 1` forces `E ↦ 0` where `K` acts by `1`.
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
theorem not_classical_twoDim :
    ¬ ∃ f : UqHsl2 3 →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      f (Unrolled.gen .K) = 1 ∧ f (Unrolled.gen .Kinv) = 1 ∧
        f (Unrolled.gen .E) = !![0, 1; 0, 0] := by
  rintro ⟨f, hK, hKi, hE⟩
  have h := congrArg (fun x => f x 0 1) (K_E_Kinv (r := 3))
  simp only [map_mul, map_smul, hK, hKi, hE, one_mul, mul_one] at h
  apply q_sq_ne_one (r := 3)
  simpa using h.symm

/-- The generators on `ℂ`: `E, F ↦ 0`, `K, K⁻¹ ↦ ε`, `H ↦ a`.
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
def charAction (ε a : ℂ) : GeneratorH → ℂ
  | .E => 0
  | .F => 0
  | .K => ε
  | .Kinv => ε
  | .H => a

/-- The one-dimensional module of `U_q^H sl(2)` with `E = F = 0`, `K = K⁻¹ = ε` (`ε² = 1`) and
`H = a`.
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
noncomputable def character (r : ℕ) [r.AtLeastTwo] {ε : ℂ} (hε : ε * ε = 1) (a : ℂ) :
    UqHsl2 r →ₐ[ℂ] ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (charAction ε a), fun x y h => by
    cases h <;> simp [charAction, hε, mul_comm]⟩

/-- The one-dimensional module sends each generator `g` to `charAction ε a g`.
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
theorem character_gen (r : ℕ) [r.AtLeastTwo] {ε : ℂ} (hε : ε * ε = 1) (a : ℂ)
    (g : GeneratorH) : character r hε a (Unrolled.gen g) = charAction ε a g := by
  rw [character, Unrolled.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `K = q^H` is no relation of `U_q^H sl(2)` (it is the condition on weight modules): at
`r = 3` the one-dimensional module with `H = 0` and `K = −1` has `K ≠ q^0 = 1`.
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
theorem K_ne_qPow_H :
    ∃ χ : UqHsl2 3 →ₐ[ℂ] ℂ, χ (Unrolled.gen .K) ≠ qPow 3 (χ (Unrolled.gen .H)) := by
  refine ⟨character 3 (by norm_num : (-1 : ℂ) * -1 = 1) 0, ?_⟩
  rw [character_gen, character_gen]
  simp only [charAction, qPow, mul_zero, zero_div, Complex.exp_zero]
  norm_num

/-- `UqHsl2 r` is taken at `q = e^{π√−1/r}`, as printed, and not at `e^{π√−1/r′}`: at `r = 6`
(`r′ = 3`) the first has `q⁶ = −1 ≠ 1`, the second has sixth power `1`.
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
theorem q_six_ne_rPrime :
    ((qRootUnit 6 : ℂˣ) : ℂ) ^ 6 ≠ 1 ∧ qPow (rPrime 6) 1 ^ 6 = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · have hd := ((isPrimitiveRoot_qRootUnit (r := 6) (by norm_num)).pow_eq_one_iff_dvd 6).mp h
    norm_num at hd
  · have e : rPrime 6 = 3 := by decide
    rw [e]
    exact (isPrimitiveRoot_qRootUnit (r := 3) (by norm_num)).pow_eq_one

open PowerSeries in
/-- In Habiro's `U_h = QuantumSl2.Uh`, `K = exp(hH/2)` is `1` modulo `h`: every `ℚ[[h]]`-algebra
map `χ : U_h → ℚ[[h]]` gives `χ(K)` constant term `1`.
Contrast with […]
 Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
theorem constantCoeff_map_K_uh (χ : Uh →ₐ[ℚ⟦X⟧] ℚ⟦X⟧) : constantCoeff (χ (K 0)) = 1 := by
  set φ := wordExpH (0 : Fin 1) (1 / 2) with hφ
  have hc : constantCoeff φ = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hφ, wordExpH, coeff_mk]
    simp
  have hX : algebraMap ℚ⟦X⟧ (Words 1)⟦X⟧ X = X := map_X _
  have e : φ = (X : ℚ⟦X⟧) • (mk fun p => coeff (p + 1) φ) + 1 := by
    conv_lhs => rw [eq_X_mul_shift_add_const φ]
    rw [hc, map_one, Algebra.smul_def, hX]
  have hK : K 0 = (X : ℚ⟦X⟧) • RingQuot.mkAlgHom ℚ⟦X⟧ _ (mk fun p => coeff (p + 1) φ) + 1 := by
    rw [K, ← hφ]
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_one]
  rw [hK, map_add, map_smul, map_one, smul_eq_mul, map_add, map_mul, constantCoeff_X, zero_mul,
    zero_add, map_one]

open PowerSeries in
/-- `UqHsl2 3` against Habiro's `U_h`: it has a character sending `K` to `−1`, while no
`ℚ[[h]]`-algebra map `U_h → ℚ[[h]]` sends `K` to `−1`. In `U_q^H sl(2)` the generator `K` is
independent of `H`; in `U_h` it is the series `exp(hH/2)`.
See more: Blanchet, Costantino, Geer, Patureau-Mirand, Non semi-simple TQFTs, Reidemeister torsion
and Kashaev's invariants, §2.1, pdf p. 6.
Catalogue: qt-def-quantum-enveloping-algebra-of-sl-2. -/
theorem not_uh :
    (∃ χ : UqHsl2 3 →ₐ[ℂ] ℂ, χ (Unrolled.gen .K) = -1) ∧
      ∀ χ : Uh →ₐ[ℚ⟦X⟧] ℚ⟦X⟧, χ (K 0) ≠ -1 := by
  refine ⟨⟨character 3 (by norm_num : (-1 : ℂ) * -1 = 1) 0, ?_⟩, fun χ h => ?_⟩
  · rw [character_gen]; rfl
  · have e := constantCoeff_map_K_uh χ
    rw [h, map_neg, map_one] at e
    norm_num at e

end QuantumSl2.UqHsl2
