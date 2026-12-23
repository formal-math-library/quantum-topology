import Canon.RingTheory.ClusterAlgebra.CompatiblePair
import Canon.Skein.QuantumTorus.Based
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

open Matrix ClusterAlgebra LinearMap.BilinForm

namespace ClusterAlgebra.CompatiblePairSanity

/-- Labels `[1, 3]` as `{⋆} ⊕ {2, 3}`. -/
def idx : Unit ⊕ Fin 2 → Fin 3 := Sum.elim (fun _ => 0) Fin.succ

/-- `Λ₀ = [[0, −1, 0], [1, 0, 0], [0, 0, 0]]`. -/
def Λ₀ : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℤ :=
  of fun i j => ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] (idx i) (idx j)

/-- `B̃₀ = (0, 1, −1)ᵀ`. -/
def B₀ : Matrix (Unit ⊕ Fin 2) Unit ℤ := of fun i _ => ![0, 1, -1] (idx i)

/-- Characterisation: `(Λ₀, B̃₀)` is compatible, with `d = 1`. -/
theorem isCompatiblePair_Λ₀_B₀ : IsCompatiblePair Λ₀ B₀ :=
  ⟨by decide, fun _ => 1, fun _ => one_pos, by decide⟩

/-- Non-instance: with `Λ` replaced by `−Λ₀` the diagonal entry is `d = −1 < 0`. -/
theorem not_isCompatiblePair_neg_Λ₀_B₀ : ¬ IsCompatiblePair (-Λ₀) B₀ := by
  rintro ⟨-, d, hd, h⟩
  have h1 := h () (.inl ())
  have h2 : (B₀ᵀ * -Λ₀) () (.inl ()) = -1 := by decide
  rw [h2, if_pos rfl] at h1
  have := hd ()
  omega

/-- Non-instance: `Λ₁ = Λ₀ + 7 E₁₁` still has `B̃₀ᵀ Λ₁ = (1, 0, 0)`, but it is not
skew-symmetric. -/
theorem not_isCompatiblePair_of_not_skew :
    ¬ IsCompatiblePair (of fun i j => ![![7, -1, 0], ![1, 0, 0], ![0, 0, 0]] (idx i) (idx j))
      B₀ :=
  fun h => absurd h.transpose_eq_neg (by decide)

/-- Degenerate non-instance: `(0, 0)` is not compatible when `ex ≠ ∅`, since `d_j > 0`. -/
theorem not_isCompatiblePair_zero :
    ¬ IsCompatiblePair (0 : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℤ) (0 : Matrix _ Unit ℤ) := by
  rintro ⟨-, d, hd, h⟩
  have h1 := h () (.inl ())
  have h2 : ((0 : Matrix (Unit ⊕ Fin 2) Unit ℤ)ᵀ *
      (0 : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℤ)) () (Sum.inl ()) = 0 := by decide
  rw [h2, if_pos rfl] at h1
  have := hd ()
  omega

/-- The multipliers are determined by the pair: whatever witness `d` compatibility supplies,
`d_j` is the `(j, j)` entry of `B̃ᵀ Λ`, for every pair and every `j ∈ ex`. -/
theorem exists_diagonal_choose_eq {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I]
    [DecidableEq I'] {Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ} {B : Matrix (I ⊕ I') I ℤ}
    (h : IsCompatiblePair Λ B) (j : I) :
    h.exists_diagonal.choose j = (Bᵀ * Λ) j (.inl j) := by
  rw [h.exists_diagonal.choose_spec.2 j (.inl j), if_pos rfl]

/-- The off-diagonal part vanishes for every compatible pair: the `(j, i)` entry of `B̃ᵀ Λ` is
zero whenever the column `i ∈ [1, m]` is not the label of `j ∈ ex`. -/
theorem transpose_mul_apply_eq_zero {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I]
    [DecidableEq I'] {Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ} {B : Matrix (I ⊕ I') I ℤ}
    (h : IsCompatiblePair Λ B) (j : I) (i : I ⊕ I') (hi : i ≠ .inl j) :
    (Bᵀ * Λ) j i = 0 := by
  obtain ⟨d, -, hd⟩ := h.exists_diagonal
  rw [hd j i, if_neg hi]

/-- `B̃₁`: the `A₂` exchange matrix `[[0, 1], [−1, 0]]` with the row `(1, −1)`. -/
def B₁ : Matrix (Fin 2 ⊕ Unit) (Fin 2) ℤ :=
  of fun i j => ![![0, 1], ![-1, 0], ![1, -1]] (Sum.elim Fin.castSucc (fun _ => 2) i) j

/-- `E_+` for `B̃₁`, `k = 1` is `[[−1, 0, 0], [1, 1, 0], [0, 0, 1]]`, since
`e₂₁ = max(0, −b₂₁) = 1`. -/
theorem mutationMatrixE_B₁ : B₁.mutationMatrixE 0 1 =
    of fun i j => ![![-1, 0, 0], ![1, 1, 0], ![0, 0, 1]]
      (Sum.elim Fin.castSucc (fun _ => 2) i) (Sum.elim Fin.castSucc (fun _ => 2) j) := by
  decide

/-- Characterisation (BZ (3.1)): `E_ε B̃₁ F_ε = μ₁(B̃₁)` for both signs `ε`. -/
theorem mutationMatrixE_mul_mul_mutationMatrixF_B₁ (ε : ℤˣ) :
    B₁.mutationMatrixE 0 ε * B₁ * B₁.mutationMatrixF 0 ε = B₁.mutate 0 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> decide

/-- Characterisation (BZ Prop. 3.4): for the compatible pair `(Λ₀, B̃₀)`, `E_εᵀ Λ₀ E_ε` is the
same for `ε = +1` and `ε = −1`, although `E_+ ≠ E_−`. -/
theorem mutationMatrixE_conj_Λ₀_sign :
    (B₀.mutationMatrixE () (-1))ᵀ * Λ₀ * B₀.mutationMatrixE () (-1) =
      (B₀.mutationMatrixE () 1)ᵀ * Λ₀ * B₀.mutationMatrixE () 1 ∧
    B₀.mutationMatrixE () (-1) ≠ B₀.mutationMatrixE () 1 := by
  decide

/-- `μ(Λ₀, B̃₀) = ([[0, 1, 0], [−1, 0, 0], [0, 0, 0]], (0, −1, 1)ᵀ)`. -/
theorem mutatePair_Λ₀_B₀ : Λ₀.mutatePair B₀ () =
    (of fun i j => ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]] (idx i) (idx j),
      of fun i _ => ![0, -1, 1] (idx i)) := by
  decide

/-- Characterisation (BZ Prop. 3.4, instance): `μ(Λ₀, B̃₀)` is again compatible, with `d = 1`. -/
theorem isCompatiblePair_mutatePair_Λ₀_B₀ :
    IsCompatiblePair (Λ₀.mutatePair B₀ ()).1 (Λ₀.mutatePair B₀ ()).2 :=
  ⟨by decide, fun _ => 1, fun _ => one_pos, by decide⟩

/-- Characterisation (BZ Prop. 3.6, instance): mutation of `(Λ₀, B̃₀)` is involutive. -/
theorem mutatePair_mutatePair_Λ₀_B₀ :
    (Λ₀.mutatePair B₀ ()).1.mutatePair (Λ₀.mutatePair B₀ ()).2 () = (Λ₀, B₀) := by
  decide

/-- Mathlib agreement (BZ Definition 4.1): the based quantum torus `T(Λ)` is
`QuantumTorus R ω B`. It has the distinguished `R`-basis `{X^e : e ∈ L}` given by the monomials,
and `X^e X^f = ω^{B(e, f)} X^{e+f}`. With `R = ℤ[q^{±1/2}]`, `ω = q^{1/2}` and `B = Λ`, this is
BZ's law `X^e X^f = q^{Λ(e,f)/2} X^{e+f}`.
Catalogue: qt-def-quantum-torus-of-a-lattice-with-skew-symmetric-form. -/
theorem quantumTorus_agreement {R L : Type*} [CommRing R] [AddCommGroup L] (ω : Rˣ)
    (B : LinearMap.BilinForm ℤ L) :
    (∃ b : Module.Basis L R (QuantumTorus R ω B), ∀ e, b e = QuantumTorus.monomial R ω B e) ∧
    ∀ e f, QuantumTorus.monomial R ω B e * QuantumTorus.monomial R ω B f =
      ((ω ^ B e f : Rˣ) : R) • QuantumTorus.monomial R ω B (e + f) := by
  refine ⟨⟨QuantumTorus.basis ω B, fun e => ?_⟩, fun e f => ?_⟩
  · rw [QuantumTorus.basis, Module.Basis.coe_mk]
  · rw [Algebra.smul_def]
    simp only [QuantumTorus.monomial]
    rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
    exact RingQuot.mkAlgHom_rel R (Or.inl ⟨_, _, rfl, rfl⟩)

/-- Value of `F_ε` for `B̃₁`, `k = 1`: `F_+ = [[−1, 1], [0, 1]]` (since `f₁₂ = max(0, b₁₂) = 1`)
and `F_− = [[−1, 0], [0, 1]]`; neither is the zero matrix nor the identity, and they differ.
Catalogue: qt-con-mutation-matrices-e-and-f. -/
theorem mutationMatrixF_B₁ :
    mutationMatrixF B₁ 0 1 = !![-1, 1; 0, 1] ∧ mutationMatrixF B₁ 0 (-1) = !![-1, 0; 0, 1] := by
  decide

/-- `isCompatiblePair_Λ₀_B₀` with `Λ₀`, `B̃₀` written out: `B̃₀ᵀ Λ₀ = (1, 0, 0)`, so `d = 1`. It
fails if `Λᵀ` replaces `Λ` (then `B̃₀ᵀ Λ₀ᵀ = (−1, 0, 0)`, so `d = −1 < 0`).
Catalogue: qt-def-compatible-pair-b. -/
theorem isCompatiblePair_Λ₀_B₀_explicit :
    IsCompatiblePair
      (of fun i j => ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]
        (Sum.elim (fun _ => 0) Fin.succ i) (Sum.elim (fun _ => 0) Fin.succ j) :
        Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℤ)
      (of fun i _ => ![0, 1, -1] (Sum.elim (fun _ => 0) Fin.succ i) :
        Matrix (Unit ⊕ Fin 2) Unit ℤ) :=
  ⟨by decide, fun _ => 1, fun _ => one_pos, by decide⟩

/-- `not_isCompatiblePair_of_not_skew` with its matrices written out: `Λ₀ + 7 E₁₁` satisfies
`B̃₀ᵀ Λ = (1, 0, 0)` but is not skew-symmetric. It fails if skew-symmetry is dropped.
Catalogue: qt-def-compatible-pair-b. -/
theorem not_isCompatiblePair_of_not_skew_explicit :
    ¬ IsCompatiblePair
      (of fun i j => ![![7, -1, 0], ![1, 0, 0], ![0, 0, 0]]
        (Sum.elim (fun _ => 0) Fin.succ i) (Sum.elim (fun _ => 0) Fin.succ j) :
        Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℤ)
      (of fun i _ => ![0, 1, -1] (Sum.elim (fun _ => 0) Fin.succ i) :
        Matrix (Unit ⊕ Fin 2) Unit ℤ) :=
  fun h => absurd h.transpose_eq_neg (by decide)

/-- `mutationMatrixE_B₁` with `B̃₁` written out: `E_+ = [[−1, 0, 0], [1, 1, 0], [0, 0, 1]]`. It
fails under the sign flip `e_ik = max(0, ε b_ik)`, which gives `e₂₁ = 0`, `e₃₁ = 1`.
Catalogue: qt-con-mutation-matrices-e-and-f. -/
theorem mutationMatrixE_B₁_explicit :
    (of fun i j => ![![0, 1], ![-1, 0], ![1, -1]] (Sum.elim Fin.castSucc (fun _ => 2) i) j :
        Matrix (Fin 2 ⊕ Unit) (Fin 2) ℤ).mutationMatrixE 0 1 =
      of fun i j => ![![-1, 0, 0], ![1, 1, 0], ![0, 0, 1]]
        (Sum.elim Fin.castSucc (fun _ => 2) i) (Sum.elim Fin.castSucc (fun _ => 2) j) := by
  decide

/-- `mutationMatrixF_B₁` (first half) with `B̃₁` written out: `F_+ = [[−1, 1], [0, 1]]`. It fails
under the sign flip `f_kj = max(0, −ε b_kj)`, which gives `f₁₂ = 0`.
Catalogue: qt-con-mutation-matrices-e-and-f. -/
theorem mutationMatrixF_B₁_explicit :
    (of fun i j => ![![0, 1], ![-1, 0], ![1, -1]] (Sum.elim Fin.castSucc (fun _ => 2) i) j :
        Matrix (Fin 2 ⊕ Unit) (Fin 2) ℤ).mutationMatrixF 0 1 = !![-1, 1; 0, 1] := by
  decide

/-- `mutatePair_Λ₀_B₀` with `Λ₀`, `B̃₀` written out: `μ(Λ₀, B̃₀) = (−Λ₀, −B̃₀)`. It fails for the
opposite conjugation `E Λ Eᵀ`, which gives `[[0, 1, 0], [−1, 0, 1], [0, −1, 0]]`.
Catalogue: qt-def-mutation-of-a-compatible-pair. -/
theorem mutatePair_Λ₀_B₀_explicit :
    (of fun i j => ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]
        (Sum.elim (fun _ => 0) Fin.succ i) (Sum.elim (fun _ => 0) Fin.succ j) :
        Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℤ).mutatePair
      (of fun i _ => ![0, 1, -1] (Sum.elim (fun _ => 0) Fin.succ i) :
        Matrix (Unit ⊕ Fin 2) Unit ℤ) () =
    (of fun i j => ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]
        (Sum.elim (fun _ => 0) Fin.succ i) (Sum.elim (fun _ => 0) Fin.succ j),
      of fun i _ => ![0, -1, 1] (Sum.elim (fun _ => 0) Fin.succ i)) := by
  decide

end ClusterAlgebra.CompatiblePairSanity

namespace Matrix

/-- The sign dictionary to Muller's compatibility: for a skew-symmetric `Λ`, BZ's compatibility
of `(−Λ, B̃)`, that is `B̃ᵀ(−Λ) = (D | 0)`, holds exactly when `Λ B̃ = D ι`, that is
`(Λ B̃)_{ij} = δ_{ij} d_j` with every `d_j > 0` and the rows zero. Entrywise
`(B̃ᵀ(−Λ))_{ji} = ((−Λ)ᵀ B̃)_{ij} = (Λ B̃)_{ij}`. So Muller's compatibility matrix `Λ` for `B̃` is
`IsCompatiblePair (-Λ) B`.
Catalogue: qt-def-compatible-pair-b. -/
theorem isCompatiblePair_neg_iff_mul {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I]
    [DecidableEq I'] (Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ) (B : Matrix (I ⊕ I') I ℤ)
    (hΛ : Λᵀ = -Λ) :
    IsCompatiblePair (-Λ) B ↔
      ∃ d : I → ℤ, (∀ j, 0 < d j) ∧ ∀ i j, (Λ * B) i j = if i = .inl j then d j else 0 := by
  have key : ∀ j i, (Bᵀ * -Λ) j i = (Λ * B) i j := fun j i => by
    rw [← transpose_apply (Bᵀ * -Λ) i j, transpose_mul, transpose_transpose, transpose_neg, hΛ,
      neg_neg]
  constructor
  · rintro ⟨-, d, hd, h⟩
    exact ⟨d, hd, fun i j => by rw [← key, h]⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨by rw [transpose_neg, hΛ], d, hd, fun j i => by rw [key, h]⟩

end Matrix

namespace ClusterAlgebra.CompatiblePairSanity

/-- The two signs apart at `(Λ₀, B̃₀)`: `(−Λ₀) B̃₀ = (1, 0, 0)ᵀ` has Muller's form `D ι` with
`d = 1`, while `Λ₀ B̃₀ = (−1, 0, 0)ᵀ` has not. Through `isCompatiblePair_neg_iff_mul` the first
half is `isCompatiblePair_Λ₀_B₀` and the second is `not_isCompatiblePair_neg_Λ₀_B₀`.
Catalogue: qt-def-compatible-pair-b. -/
theorem mullerForm_sign_Λ₀_B₀ :
    (∃ d : Unit → ℤ, (∀ j, 0 < d j) ∧
      ∀ i j, ((-Λ₀) * B₀) i j = if i = .inl j then d j else 0) ∧
    ¬ ∃ d : Unit → ℤ, (∀ j, 0 < d j) ∧
      ∀ i j, (Λ₀ * B₀) i j = if i = .inl j then d j else 0 := by
  refine ⟨(Matrix.isCompatiblePair_neg_iff_mul (-Λ₀) B₀ (by decide)).1 ?_, fun h =>
    not_isCompatiblePair_neg_Λ₀_B₀
      ((Matrix.isCompatiblePair_neg_iff_mul Λ₀ B₀ (by decide)).2 h)⟩
  rw [neg_neg]
  exact isCompatiblePair_Λ₀_B₀

/-- The quantum torus of `L = ℤ²` with the skew form `B(e, f) = e₁f₂ − e₂f₁`, over `ℚ` with
`ω = 2`: the generators `X^{e₁}`, `X^{e₂}` of the standard basis vectors `e₁`, `e₂` satisfy
`X^{e₁} X^{e₂} = 4 X^{e₂} X^{e₁}`, since `X^{e₁} X^{e₂} = ω^{B(e₁, e₂)} X^{e₁+e₂} = 2 X^{e₁+e₂}`
and `X^{e₂} X^{e₁} = ω^{B(e₂, e₁)} X^{e₁+e₂} = 2⁻¹ X^{e₁+e₂}`. It fails if the product is read
with the form transposed, `ω^{B(f, e)}` (the factor becomes `4⁻¹`), with a doubled exponent
`ω^{2B(e, f)}` (the factor becomes `16`), or as the commutative product `X^e X^f = X^{e+f}`
(the factor becomes `1`).
Catalogue: qt-def-quantum-torus-of-a-lattice-with-skew-symmetric-form. -/
theorem quantumTorus_monomial_mul_comm_rank_two :
    QuantumTorus.monomial ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
        (Matrix.toBilin' !![(0 : ℤ), 1; -1, 0]) (Pi.single 0 1) *
      QuantumTorus.monomial ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
        (Matrix.toBilin' !![(0 : ℤ), 1; -1, 0]) (Pi.single 1 1) =
    (4 : ℚ) • (QuantumTorus.monomial ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
        (Matrix.toBilin' !![(0 : ℤ), 1; -1, 0]) (Pi.single 1 1) *
      QuantumTorus.monomial ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
        (Matrix.toBilin' !![(0 : ℤ), 1; -1, 0]) (Pi.single 0 1)) := by
  have hmul : ∀ a b : Fin 2 → ℤ,
      QuantumTorus.monomial ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
          (Matrix.toBilin' !![(0 : ℤ), 1; -1, 0]) a *
        QuantumTorus.monomial ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
          (Matrix.toBilin' !![(0 : ℤ), 1; -1, 0]) b =
      ((Units.mk0 (2 : ℚ) two_ne_zero ^ Matrix.toBilin' !![(0 : ℤ), 1; -1, 0] a b : ℚˣ) : ℚ) •
        QuantumTorus.monomial ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
          (Matrix.toBilin' !![(0 : ℤ), 1; -1, 0]) (a + b) := fun a b => by
    rw [Algebra.smul_def]
    simp only [QuantumTorus.monomial]
    rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom ℚ _), ← map_mul]
    exact RingQuot.mkAlgHom_rel ℚ (Or.inl ⟨_, _, rfl, rfl⟩)
  rw [hmul, hmul, smul_smul, add_comm (Pi.single 1 1), Matrix.toBilin'_single,
    Matrix.toBilin'_single]
  congr 1
  norm_num [Units.val_zpow_eq_zpow_val]

/-- In the same quantum torus (`L = ℤ²`, `B(e, f) = e₁f₂ − e₂f₁`, `ℚ`, `ω = 2`) the generators do
not commute: `X^{e₁} X^{e₂} ≠ X^{e₂} X^{e₁}`. It fails if the torus is read as the commutative
group algebra `ℚ[L]`, and if the relations are read so that they collapse the algebra to `0`. Catalogue: qt-def-quantum-torus-of-a-lattice-with-skew-symmetric-form. -/
theorem quantumTorus_monomial_mul_ne_mul_comm_rank_two :
    QuantumTorus.monomial ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
        (Matrix.toBilin' !![(0 : ℤ), 1; -1, 0]) (Pi.single 0 1) *
      QuantumTorus.monomial ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
        (Matrix.toBilin' !![(0 : ℤ), 1; -1, 0]) (Pi.single 1 1) ≠
    QuantumTorus.monomial ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
        (Matrix.toBilin' !![(0 : ℤ), 1; -1, 0]) (Pi.single 1 1) *
      QuantumTorus.monomial ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
        (Matrix.toBilin' !![(0 : ℤ), 1; -1, 0]) (Pi.single 0 1) := by
  intro h
  have h4 := quantumTorus_monomial_mul_comm_rank_two
  rw [h] at h4
  have hmul : QuantumTorus.monomial ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
        (Matrix.toBilin' !![(0 : ℤ), 1; -1, 0]) (Pi.single 1 1) *
      QuantumTorus.monomial ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
        (Matrix.toBilin' !![(0 : ℤ), 1; -1, 0]) (Pi.single 0 1) =
      ((Units.mk0 (2 : ℚ) two_ne_zero ^
          Matrix.toBilin' !![(0 : ℤ), 1; -1, 0] (Pi.single 1 1) (Pi.single 0 1) : ℚˣ) : ℚ) •
        QuantumTorus.basis (Units.mk0 (2 : ℚ) two_ne_zero)
          (Matrix.toBilin' !![(0 : ℤ), 1; -1, 0]) (Pi.single 1 1 + Pi.single 0 1) := by
    rw [QuantumTorus.basis, Module.Basis.coe_mk, Algebra.smul_def]
    simp only [QuantumTorus.monomial]
    rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom ℚ _), ← map_mul]
    exact RingQuot.mkAlgHom_rel ℚ (Or.inl ⟨_, _, rfl, rfl⟩)
  rw [hmul, smul_smul] at h4
  have hc := congrArg (fun z => (QuantumTorus.basis (Units.mk0 (2 : ℚ) two_ne_zero)
    (Matrix.toBilin' !![(0 : ℤ), 1; -1, 0])).repr z (Pi.single 1 1 + Pi.single 0 1)) h4
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at hc
  exact Units.ne_zero (Units.mk0 (2 : ℚ) two_ne_zero ^
    Matrix.toBilin' !![(0 : ℤ), 1; -1, 0] (Pi.single 1 1) (Pi.single 0 1)) (by linarith)

end ClusterAlgebra.CompatiblePairSanity

namespace ClusterAlgebra.CompatiblePairSanity

section Proposition34

/-- The `k`-th column of `E_ε − 1`: `−2` at `k` and `max(0, −ε b_ik)` elsewhere. -/
def colE {I I' : Type*} [DecidableEq I] [DecidableEq I'] (B : Matrix (I ⊕ I') I ℤ) (k : I)
    (ε : ℤˣ) : I ⊕ I' → ℤ :=
  fun i => if i = .inl k then -2 else max (-(ε : ℤ) * B i k) 0

/-- The `k`-th row of `F_ε − 1`: `−2` at `k` and `max(0, ε b_kj)` elsewhere. -/
def rowF {I I' : Type*} [DecidableEq I] (B : Matrix (I ⊕ I') I ℤ) (k : I) (ε : ℤˣ) : I → ℤ :=
  fun j => if j = k then -2 else max ((ε : ℤ) * B (.inl k) j) 0

/-- `E_ε` differs from the identity only in column `k`. -/
theorem mutationMatrixE_eq_one_add {I I' : Type*} [DecidableEq I] [DecidableEq I']
    (B : Matrix (I ⊕ I') I ℤ) (k : I) (ε : ℤˣ) :
    B.mutationMatrixE k ε = 1 + vecMulVec (colE B k ε) (Pi.single (Sum.inl k) 1) := by
  ext i j
  simp only [mutationMatrixE, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, colE,
    Pi.single_apply]
  by_cases hj : j = .inl k
  · by_cases hi : i = .inl k
    · subst hj hi; simp
    · subst hj; simp [hi]
  · simp [hj]

/-- `F_ε` differs from the identity only in row `k`. -/
theorem mutationMatrixF_eq_one_add {I I' : Type*} [DecidableEq I]
    (B : Matrix (I ⊕ I') I ℤ) (k : I) (ε : ℤˣ) :
    B.mutationMatrixF k ε = 1 + vecMulVec (Pi.single k 1) (rowF B k ε) := by
  ext i j
  simp only [mutationMatrixF, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, rowF,
    Pi.single_apply]
  by_cases hi : i = k
  · by_cases hj : j = k
    · subst hj hi; simp
    · subst hi
      have : ¬ i = j := fun h => hj h.symm
      simp [hj, this]
  · simp [hi]

/-- BZ (3.2): `E_ε² = 1`, for every matrix `B̃`, direction `k` and sign `ε`. -/
theorem mutationMatrixE_mul_self {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I]
    [DecidableEq I'] (B : Matrix (I ⊕ I') I ℤ) (k : I) (ε : ℤˣ) :
    B.mutationMatrixE k ε * B.mutationMatrixE k ε = 1 := by
  have h : vecMulVec (colE B k ε) (Pi.single (Sum.inl k : I ⊕ I') 1) *
      vecMulVec (colE B k ε) (Pi.single (Sum.inl k : I ⊕ I') 1) =
      -(vecMulVec (colE B k ε) (Pi.single (Sum.inl k : I ⊕ I') 1) +
        vecMulVec (colE B k ε) (Pi.single (Sum.inl k : I ⊕ I') 1)) := by
    rw [vecMulVec_mul_vecMulVec, single_one_dotProduct]
    ext i j
    simp only [vecMulVec_apply, colE, if_true, Pi.smul_apply, smul_eq_mul, Matrix.neg_apply, Matrix.add_apply]
    ring
  rw [mutationMatrixE_eq_one_add, add_mul, mul_add, mul_add, one_mul, mul_one, Matrix.one_mul, h]
  abel

/-- BZ (3.3): `F_ε² = 1`, for every matrix `B̃`, direction `k` and sign `ε`. -/
theorem mutationMatrixF_mul_self {I I' : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix (I ⊕ I') I ℤ) (k : I) (ε : ℤˣ) :
    B.mutationMatrixF k ε * B.mutationMatrixF k ε = 1 := by
  have h : vecMulVec (Pi.single k 1) (rowF B k ε) * vecMulVec (Pi.single k 1) (rowF B k ε) =
      -(vecMulVec (Pi.single k 1) (rowF B k ε) + vecMulVec (Pi.single k 1) (rowF B k ε)) := by
    rw [vecMulVec_mul_vecMulVec, dotProduct_single_one]
    ext i j
    simp only [vecMulVec_apply, rowF, if_true, Pi.smul_apply, smul_eq_mul, Matrix.neg_apply, Matrix.add_apply]
    ring
  rw [mutationMatrixF_eq_one_add, add_mul, mul_add, mul_add, one_mul, mul_one, Matrix.one_mul, h]
  abel

end Proposition34

section Proposition34b

/-- Arithmetic behind BZ (3.1): for either sign `ε`,
`[x]₊[y]₊ − [−x]₊[−y]₊ = [−εx]₊ y + x [εy]₊`. -/
theorem max_mul_max_sub_eq (ε : ℤˣ) (x y : ℤ) :
    max x 0 * max y 0 - max (-x) 0 * max (-y) 0 =
      max (-(ε : ℤ) * x) 0 * y + x * max ((ε : ℤ) * y) 0 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy <;>
      simp only [Units.val_one, Units.val_neg, neg_mul, one_mul, neg_neg, max_eq_left,
        max_eq_right, hx, hy, neg_nonneg, neg_nonpos] <;> ring

/-- The entries of `E_ε B̃ F_ε`, for every `B̃`. -/
theorem mutationMatrixE_mul_mul_mutationMatrixF_apply {I I' : Type*} [Fintype I] [Fintype I']
    [DecidableEq I] [DecidableEq I'] (B : Matrix (I ⊕ I') I ℤ) (k : I) (ε : ℤˣ) (i : I ⊕ I')
    (j : I) :
    (B.mutationMatrixE k ε * B * B.mutationMatrixF k ε) i j =
      B i j + colE B k ε i * B (.inl k) j + B i k * rowF B k ε j +
        colE B k ε i * (B (.inl k) k * rowF B k ε j) := by
  rw [mutationMatrixE_eq_one_add, mutationMatrixF_eq_one_add, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, vecMulVec_mul, single_one_vecMul,
    mul_vecMulVec, mulVec_single_one, vecMulVec_mul_vecMulVec, dotProduct_single_one]
  simp only [Matrix.add_apply, vecMulVec_apply, Matrix.row, Matrix.col, Pi.smul_apply, smul_eq_mul,
    Matrix.transpose_apply]
  ring

/-- BZ (3.1): `E_ε B̃ F_ε` is the matrix mutation `μ_k(B̃)`, for either sign `ε`, whenever
`b_kk = 0`. -/
theorem mutationMatrixE_mul_mul_mutationMatrixF {I I' : Type*} [Fintype I] [Fintype I']
    [DecidableEq I] [DecidableEq I'] (B : Matrix (I ⊕ I') I ℤ) (k : I) (ε : ℤˣ)
    (hk : B (.inl k) k = 0) :
    B.mutationMatrixE k ε * B * B.mutationMatrixF k ε = B.mutate k := by
  ext i j
  rw [mutationMatrixE_mul_mul_mutationMatrixF_apply, hk, zero_mul, mul_zero, add_zero]
  simp only [mutate, Matrix.of_apply, colE, rowF]
  by_cases hi : i = .inl k
  · subst hi
    rw [if_pos (Or.inl rfl), if_pos rfl, hk]
    ring
  · by_cases hj : j = k
    · subst hj
      rw [if_pos (Or.inr rfl), if_neg hi, if_pos rfl, hk]
      ring
    · rw [if_neg (not_or.2 ⟨hi, hj⟩), if_neg hi, if_neg hj,
        add_sub_assoc, max_mul_max_sub_eq ε (B i k) (B (.inl k) j)]
      ring

end Proposition34b

section Proposition34c

/-- For a pair with `B̃ᵀ Λ = (D | 0)`: `B̃ᵀ Λ B̃ = D B`, with `B` the principal part. -/
theorem transpose_mul_mul_apply {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I]
    [DecidableEq I'] {Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ} {B : Matrix (I ⊕ I') I ℤ} {d : I → ℤ}
    (hd : ∀ j i, (Bᵀ * Λ) j i = if i = .inl j then d j else 0) (j l : I) :
    (Bᵀ * Λ * B) j l = d j * B (.inl j) l := by
  rw [Matrix.mul_apply]
  simp only [hd, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- BZ Proposition 3.3: the principal part of a compatible pair is skew-symmetrizable,
`d_j b_jl = −d_l b_lj`, for any multipliers `d` with `B̃ᵀ Λ = (D | 0)`. -/
theorem mul_principal_eq_neg_of_isCompatiblePair {I I' : Type*} [Fintype I] [Fintype I']
    [DecidableEq I] [DecidableEq I'] {Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ} {B : Matrix (I ⊕ I') I ℤ}
    (h : IsCompatiblePair Λ B) {d : I → ℤ}
    (hd : ∀ j i, (Bᵀ * Λ) j i = if i = .inl j then d j else 0) (j l : I) :
    d j * B (.inl j) l = -(d l * B (.inl l) j) := by
  have h3 : (Bᵀ * Λ * B)ᵀ = -(Bᵀ * Λ * B) := by
    rw [transpose_mul, transpose_mul, transpose_transpose, h.transpose_eq_neg, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
  have h4 := congrFun (congrFun h3 l) j
  rw [Matrix.transpose_apply, Matrix.neg_apply, transpose_mul_mul_apply hd, transpose_mul_mul_apply hd] at h4
  exact h4

/-- In a compatible pair the diagonal of the principal part vanishes: `b_kk = 0`. -/
theorem principal_diag_eq_zero_of_isCompatiblePair {I I' : Type*} [Fintype I] [Fintype I']
    [DecidableEq I] [DecidableEq I'] {Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ} {B : Matrix (I ⊕ I') I ℤ}
    (h : IsCompatiblePair Λ B) (k : I) : B (.inl k) k = 0 := by
  obtain ⟨d, hpos, hd⟩ := h.exists_diagonal
  have h1 := mul_principal_eq_neg_of_isCompatiblePair h hd k k
  have h2 : d k * B (.inl k) k = 0 := by linarith
  exact (mul_eq_zero.1 h2).resolve_left (hpos k).ne'

/-- The heart of BZ Proposition 3.4: for a compatible pair, `(B̃ᵀ Λ) E_ε = F_εᵀ (B̃ᵀ Λ)`. -/
theorem transpose_mul_mul_mutationMatrixE_of_isCompatiblePair {I I' : Type*} [Fintype I]
    [Fintype I'] [DecidableEq I] [DecidableEq I'] {Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ}
    {B : Matrix (I ⊕ I') I ℤ} (h : IsCompatiblePair Λ B) (k : I) (ε : ℤˣ) :
    Bᵀ * Λ * B.mutationMatrixE k ε = (B.mutationMatrixF k ε)ᵀ * (Bᵀ * Λ) := by
  obtain ⟨d, hpos, hd⟩ := h.exists_diagonal
  have hl : ∀ j i, (Bᵀ * Λ * B.mutationMatrixE k ε) j i = d j * B.mutationMatrixE k ε (.inl j) i :=
    fun j i => by
      rw [Matrix.mul_apply]
      simp only [hd, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hr : ∀ j (a : I), ((B.mutationMatrixF k ε)ᵀ * (Bᵀ * Λ)) j (.inl a) =
      B.mutationMatrixF k ε a j * d a := fun j a => by
    rw [Matrix.mul_apply]
    simp only [hd, Matrix.transpose_apply, Sum.inl.injEq, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have hr' : ∀ j (b : I'), ((B.mutationMatrixF k ε)ᵀ * (Bᵀ * Λ)) j (.inr b) = 0 := fun j b => by
    rw [Matrix.mul_apply]
    simp only [hd, reduceCtorEq, if_false, mul_zero, Finset.sum_const_zero]
  ext j (a | b)
  · rw [hl, hr]
    simp only [mutationMatrixE, mutationMatrixF, Matrix.of_apply, Sum.inl.injEq]
    by_cases ha : a = k
    · subst ha
      by_cases hj : j = a
      · subst hj; simp
      · have hs := mul_principal_eq_neg_of_isCompatiblePair h hd j a
        rw [if_pos rfl, if_neg hj, if_pos rfl, if_neg hj, mul_max_of_nonneg _ _ (hpos j).le,
          max_mul_of_nonneg _ _ (hpos a).le, mul_zero, zero_mul]
        congr 1
        rw [mul_left_comm, hs, mul_assoc, mul_comm (B _ _)]
        ring
    · rw [if_neg ha, if_neg ha]
      by_cases hj : j = a
      · subst hj; simp
      · have : ¬ a = j := fun h' => hj h'.symm
        simp [hj, this]
  · rw [hl, hr']
    simp [mutationMatrixE]

end Proposition34c

section Proposition34d

/-- BZ Proposition 3.4 (1), in its sharp form: mutation does not change `B̃ᵀ Λ`. For a compatible
pair `(Λ, B̃)` with mutation `(Λ', B̃')` in any direction `k`, `B̃'ᵀ Λ' = B̃ᵀ Λ`. -/
theorem transpose_mul_mutatePair_of_isCompatiblePair {I I' : Type*} [Fintype I] [Fintype I']
    [DecidableEq I] [DecidableEq I'] {Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ} {B : Matrix (I ⊕ I') I ℤ}
    (h : IsCompatiblePair Λ B) (k : I) :
    (Λ.mutatePair B k).2ᵀ * (Λ.mutatePair B k).1 = Bᵀ * Λ := by
  have hE : (B.mutationMatrixE k 1)ᵀ * (B.mutationMatrixE k 1)ᵀ = 1 := by
    rw [← transpose_mul, mutationMatrixE_mul_self, transpose_one]
  have hF : (B.mutationMatrixF k 1)ᵀ * (B.mutationMatrixF k 1)ᵀ = 1 := by
    rw [← transpose_mul, mutationMatrixF_mul_self, transpose_one]
  show (B.mutate k)ᵀ * ((B.mutationMatrixE k 1)ᵀ * Λ * B.mutationMatrixE k 1) = Bᵀ * Λ
  rw [← mutationMatrixE_mul_mul_mutationMatrixF B k 1
    (principal_diag_eq_zero_of_isCompatiblePair h k), transpose_mul, transpose_mul]
  calc (B.mutationMatrixF k 1)ᵀ * (Bᵀ * (B.mutationMatrixE k 1)ᵀ) *
        ((B.mutationMatrixE k 1)ᵀ * Λ * B.mutationMatrixE k 1)
      = (B.mutationMatrixF k 1)ᵀ * (Bᵀ * ((B.mutationMatrixE k 1)ᵀ *
          (B.mutationMatrixE k 1)ᵀ) * Λ * B.mutationMatrixE k 1) := by
        simp only [Matrix.mul_assoc]
    _ = (B.mutationMatrixF k 1)ᵀ * (Bᵀ * Λ * B.mutationMatrixE k 1) := by
        rw [hE, Matrix.mul_one]
    _ = (B.mutationMatrixF k 1)ᵀ * ((B.mutationMatrixF k 1)ᵀ * (Bᵀ * Λ)) := by
        rw [transpose_mul_mul_mutationMatrixE_of_isCompatiblePair h]
    _ = Bᵀ * Λ := by rw [← Matrix.mul_assoc, hF, Matrix.one_mul]

/-- BZ Proposition 3.4 (1), the first fact the definition relies on: the mutation of a compatible
pair, in any direction, is again a compatible pair. -/
theorem isCompatiblePair_mutatePair {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I]
    [DecidableEq I'] {Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ} {B : Matrix (I ⊕ I') I ℤ}
    (h : IsCompatiblePair Λ B) (k : I) :
    IsCompatiblePair (Λ.mutatePair B k).1 (Λ.mutatePair B k).2 := by
  refine ⟨?_, ?_⟩
  · show ((B.mutationMatrixE k 1)ᵀ * Λ * B.mutationMatrixE k 1)ᵀ =
      -((B.mutationMatrixE k 1)ᵀ * Λ * B.mutationMatrixE k 1)
    rw [transpose_mul, transpose_mul, transpose_transpose, h.transpose_eq_neg, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
  · obtain ⟨d, hpos, hd⟩ := h.exists_diagonal
    exact ⟨d, hpos, fun j i => by rw [transpose_mul_mutatePair_of_isCompatiblePair h k, hd]⟩

/-- For `b_kk = 0` the two matrices `E_+` and `E_−` differ by a transvection along the `k`-th
column `b` of `B̃`: `E_+ E_− = 1 + b e_kᵀ`. -/
theorem mutationMatrixE_one_mul_neg_one {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I]
    [DecidableEq I'] (B : Matrix (I ⊕ I') I ℤ) (k : I) (hk : B (.inl k) k = 0) :
    B.mutationMatrixE k 1 * B.mutationMatrixE k (-1) =
      1 + vecMulVec (fun i => B i k) (Pi.single (Sum.inl k : I ⊕ I') 1) := by
  have h2 : colE B k (-1) (Sum.inl k) = -2 := if_pos rfl
  have hc : ∀ i, colE B k (-1) i - colE B k 1 i = B i k := fun i => by
    unfold colE
    by_cases hi : i = .inl k
    · subst hi
      rw [if_pos rfl, if_pos rfl, hk, sub_self]
    · rw [if_neg hi, if_neg hi]
      simp only [Units.val_one, Units.val_neg, neg_mul, one_mul, neg_neg]
      rcases le_total (B i k) 0 with hx | hx
      · rw [max_eq_right hx, max_eq_left (neg_nonneg.2 hx)]
        ring
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx)]
        ring
  rw [mutationMatrixE_eq_one_add, mutationMatrixE_eq_one_add, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_one, vecMulVec_mul_vecMulVec, single_one_dotProduct, add_assoc]
  congr 1
  ext i j
  simp only [Matrix.add_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, h2]
  rw [← hc i]
  ring

/-- A compatible `Λ` is preserved by the transvection along the `k`-th column `b` of `B̃`:
`(1 + b e_kᵀ)ᵀ Λ (1 + b e_kᵀ) = Λ`, since `bᵀ Λ = d_k e_kᵀ` and `b_kk = 0`. -/
theorem transvection_conj_of_isCompatiblePair {I I' : Type*} [Fintype I] [Fintype I']
    [DecidableEq I] [DecidableEq I'] {Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ} {B : Matrix (I ⊕ I') I ℤ}
    (h : IsCompatiblePair Λ B) (k : I) :
    (1 + vecMulVec (fun i => B i k) (Pi.single (Sum.inl k : I ⊕ I') 1))ᵀ * Λ *
      (1 + vecMulVec (fun i => B i k) (Pi.single (Sum.inl k : I ⊕ I') 1)) = Λ := by
  obtain ⟨d, -, hd⟩ := h.exists_diagonal
  have hk := principal_diag_eq_zero_of_isCompatiblePair h k
  have h1 : (fun i => B i k) ᵥ* Λ = fun i => if i = .inl k then d k else 0 :=
    funext fun i => hd k i
  have h2 : Λ *ᵥ (fun i => B i k) = -fun i => if i = .inl k then d k else 0 := by
    rw [← h1, ← mulVec_transpose, h.transpose_eq_neg, neg_mulVec, neg_neg]
  rw [transpose_add, transpose_one, transpose_vecMulVec, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, vecMulVec_mul, mul_vecMulVec,
    vecMulVec_mul_vecMulVec, h1, h2]
  ext i j
  simp only [Matrix.add_apply, vecMulVec_apply, Pi.single_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, dotProduct, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hk]
  by_cases hi : i = .inl k <;> by_cases hj : j = .inl k <;> simp [hi, hj]

/-- BZ Proposition 3.4 (2), the second fact the definition relies on: for a compatible pair the
matrix `E_εᵀ Λ E_ε` does not depend on the sign `ε`, so it is the first component of the
mutation, which is written with `ε = +1`. -/
theorem mutationMatrixE_conj_eq_mutatePair_fst {I I' : Type*} [Fintype I] [Fintype I']
    [DecidableEq I] [DecidableEq I'] {Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ} {B : Matrix (I ⊕ I') I ℤ}
    (h : IsCompatiblePair Λ B) (k : I) (ε : ℤˣ) :
    (B.mutationMatrixE k ε)ᵀ * Λ * B.mutationMatrixE k ε = (Λ.mutatePair B k).1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rfl
  · have hk := principal_diag_eq_zero_of_isCompatiblePair h k
    have hG : B.mutationMatrixE k 1 =
        (1 + vecMulVec (fun i => B i k) (Pi.single (Sum.inl k : I ⊕ I') 1)) *
          B.mutationMatrixE k (-1) := by
      rw [← mutationMatrixE_one_mul_neg_one B k hk, Matrix.mul_assoc, mutationMatrixE_mul_self,
        Matrix.mul_one]
    show _ = (B.mutationMatrixE k 1)ᵀ * Λ * B.mutationMatrixE k 1
    conv_rhs => rw [hG, transpose_mul]
    calc (B.mutationMatrixE k (-1))ᵀ * Λ * B.mutationMatrixE k (-1)
        = (B.mutationMatrixE k (-1))ᵀ *
            ((1 + vecMulVec (fun i => B i k) (Pi.single (Sum.inl k : I ⊕ I') 1))ᵀ * Λ *
              (1 + vecMulVec (fun i => B i k) (Pi.single (Sum.inl k : I ⊕ I') 1))) *
            B.mutationMatrixE k (-1) := by
          rw [transvection_conj_of_isCompatiblePair h k]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- `E_ε` of the mutated matrix is `E_{−ε}` of the original one, as `b'_ik = −b_ik`. -/
theorem mutationMatrixE_mutate {I I' : Type*} [DecidableEq I] [DecidableEq I']
    (B : Matrix (I ⊕ I') I ℤ) (k : I) (ε : ℤˣ) :
    (B.mutate k).mutationMatrixE k ε = B.mutationMatrixE k (-ε) := by
  ext i j
  simp only [mutationMatrixE, mutate, Matrix.of_apply, or_true, if_true, Units.val_neg, neg_mul,
    mul_neg, neg_neg]

/-- `F_ε` of the mutated matrix is `F_{−ε}` of the original one, as `b'_kj = −b_kj`. -/
theorem mutationMatrixF_mutate {I I' : Type*} [DecidableEq I] [DecidableEq I']
    (B : Matrix (I ⊕ I') I ℤ) (k : I) (ε : ℤˣ) :
    (B.mutate k).mutationMatrixF k ε = B.mutationMatrixF k (-ε) := by
  ext i j
  simp only [mutationMatrixF, mutate, Matrix.of_apply, true_or, if_true, Units.val_neg, neg_mul,
    mul_neg]

/-- BZ Proposition 3.6: mutation of compatible pairs is involutive, `μ_k(μ_k(Λ, B̃)) = (Λ, B̃)`. -/
theorem mutatePair_mutatePair_of_isCompatiblePair {I I' : Type*} [Fintype I] [Fintype I']
    [DecidableEq I] [DecidableEq I'] {Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ} {B : Matrix (I ⊕ I') I ℤ}
    (h : IsCompatiblePair Λ B) (k : I) :
    (Λ.mutatePair B k).1.mutatePair (Λ.mutatePair B k).2 k = (Λ, B) := by
  have hk := principal_diag_eq_zero_of_isCompatiblePair h k
  have hk' : (B.mutate k) (.inl k) k = 0 :=
    principal_diag_eq_zero_of_isCompatiblePair (isCompatiblePair_mutatePair h k) k
  refine Prod.ext ?_ ?_
  · show ((B.mutate k).mutationMatrixE k 1)ᵀ * ((B.mutationMatrixE k 1)ᵀ * Λ *
      B.mutationMatrixE k 1) * (B.mutate k).mutationMatrixE k 1 = Λ
    have hs := mutationMatrixE_conj_eq_mutatePair_fst h k (-1)
    change _ = (B.mutationMatrixE k 1)ᵀ * Λ * B.mutationMatrixE k 1 at hs
    rw [mutationMatrixE_mutate, ← hs]
    calc (B.mutationMatrixE k (-1))ᵀ * ((B.mutationMatrixE k (-1))ᵀ * Λ *
          B.mutationMatrixE k (-1)) * B.mutationMatrixE k (-1)
        = (B.mutationMatrixE k (-1) * B.mutationMatrixE k (-1))ᵀ * Λ *
            (B.mutationMatrixE k (-1) * B.mutationMatrixE k (-1)) := by
          rw [transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = Λ := by rw [mutationMatrixE_mul_self, transpose_one, Matrix.one_mul, Matrix.mul_one]
  · show (B.mutate k).mutate k = B
    rw [← mutationMatrixE_mul_mul_mutationMatrixF (B.mutate k) k (-1) hk', mutationMatrixE_mutate,
      mutationMatrixF_mutate, neg_neg, ← mutationMatrixE_mul_mul_mutationMatrixF B k 1 hk]
    calc B.mutationMatrixE k 1 * (B.mutationMatrixE k 1 * B * B.mutationMatrixF k 1) *
          B.mutationMatrixF k 1
        = (B.mutationMatrixE k 1 * B.mutationMatrixE k 1) * B *
            (B.mutationMatrixF k 1 * B.mutationMatrixF k 1) := by
          simp only [Matrix.mul_assoc]
      _ = B := by rw [mutationMatrixE_mul_self, mutationMatrixF_mul_self, Matrix.one_mul,
        Matrix.mul_one]

end Proposition34d

section RankTwo

/-- Labels `[1, 4]` as `ex ⊕ ([1, 4] − ex)` with `ex = {1, 2}`. -/
def idx₂ : Fin 2 ⊕ Fin 2 → Fin 4 := Sum.elim (Fin.castAdd 2) (Fin.natAdd 2)

/-- `B̃₂`: the `A₂` exchange matrix `[[0, 1], [−1, 0]]` on top of the identity matrix
(principal coefficients), a `4 × 2` matrix. -/
def B₂ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℤ :=
  of fun i j => ![![0, 1], ![-1, 0], ![1, 0], ![0, 1]] (idx₂ i) j

/-- `Λ₂`: a skew-symmetric `4 × 4` matrix with `B̃₂ᵀ Λ₂ = (1₂ | 0)`. -/
def Λ₂ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  of fun i j => ![![0, 2, 1, 0], ![-2, 0, 0, 1], ![-1, 0, 0, 1], ![0, -1, -1, 0]]
    (idx₂ i) (idx₂ j)

/-- Instance with `n = 2`, `m = 4`: `(Λ₂, B̃₂)` is a compatible pair, with `d = (1, 1)`. -/
theorem isCompatiblePair_Λ₂_B₂ : IsCompatiblePair Λ₂ B₂ :=
  ⟨by decide, fun _ => 1, fun _ => one_pos, by decide⟩

/-- Value with `n = 2`: the mutation of `(Λ₂, B̃₂)` in direction `1`. Here `μ₁(B̃₂)` is not
`−B̃₂` (the entry `b'₃₂ = 1` is new, and the fourth row is unchanged), and `Λ'` is neither `Λ₂`
nor `−Λ₂`. -/
theorem mutatePair_Λ₂_B₂ : Λ₂.mutatePair B₂ 0 =
    (of fun i j => ![![0, -2, -1, 1], ![2, 0, 0, 1], ![1, 0, 0, 1], ![-1, -1, -1, 0]]
        (idx₂ i) (idx₂ j),
      of fun i j => ![![0, -1], ![1, 0], ![-1, 1], ![0, 1]] (idx₂ i) j) := by
  decide

/-- In this example the two signs give different matrices `E_+ ≠ E_−`, although by
`mutationMatrixE_conj_eq_mutatePair_fst` they give the same `Λ'`. -/
theorem mutationMatrixE_B₂_ne : B₂.mutationMatrixE 0 1 ≠ B₂.mutationMatrixE 0 (-1) := by
  decide

/-- The second direction: the mutation of `(Λ₂, B̃₂)` in direction `2`. -/
theorem mutatePair_Λ₂_B₂_one : Λ₂.mutatePair B₂ 1 =
    (of fun i j => ![![0, -2, 1, 0], ![2, 0, 0, -1], ![-1, 0, 0, 1], ![0, 1, -1, 0]]
        (idx₂ i) (idx₂ j),
      of fun i j => ![![0, -1], ![1, 0], ![1, 0], ![0, -1]] (idx₂ i) j) := by
  decide

end RankTwo

end ClusterAlgebra.CompatiblePairSanity
