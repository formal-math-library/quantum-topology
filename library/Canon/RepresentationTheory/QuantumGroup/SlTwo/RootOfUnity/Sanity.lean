import Canon.RepresentationTheory.QuantumGroup.SlTwo.RootOfUnity
import Canon.Lemmas.QuantumGroup.SlTwoDouble.Presentation
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

noncomputable section

open QuantumSl2 QuantumSl2.HalfLetter

namespace SlTwoRootOfUnity.Presentation

open QuantumGroup.SlTwoDouble (quantumSlTwo)

variable {R : Type*} [CommRing R]

/-- Value: `Ũ_q sl₂` is presented on exactly four letters, `E`, `F`, `K^{1/2}` and `K^{-1/2}`:
the generators `L^{±1/2}` of the Drinfeld double have none. -/
theorem natCard_halfGenerator : Nat.card HalfLetter = 4 := by
  let e : HalfLetter ≃ Fin 4 :=
    { toFun := fun g => match g with
        | E => 0 | F => 1 | kHalf => 2 | kHalfInv => 3
      invFun := fun i => match i with
        | 0 => E | 1 => F | 2 => kHalf | 3 => kHalfInv
      left_inv := by intro g; cases g <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Characterisation (universal property of `Ũ_q sl₂` over a commutative ring): elements `e`,
`f`, `s`, `s'` of an algebra are the images of `E`, `F`, `K^{1/2}`, `K^{-1/2}` under an algebra
map exactly when `s s' = 1 = s' s`, `e s = q⁻¹ s e`, `f s = q s f` and
`(q - q⁻¹) (e f - f e) = s² - s'²`. -/
theorem exists_algHom_iff (q : Rˣ) {B : Type*} [Ring B] [Algebra R B] (e f s s' : B) :
    (∃ φ : UqTilde q →ₐ[R] B, φ (UqTilde.gen q E) = e ∧ φ (UqTilde.gen q F) = f ∧
      φ (UqTilde.gen q kHalf) = s ∧ φ (UqTilde.gen q kHalfInv) = s') ↔
    (s * s' = 1 ∧ s' * s = 1 ∧ e * s = ((q⁻¹ : Rˣ) : R) • (s * e) ∧ f * s = (q : R) • (s * f) ∧
      ((q : R) - ((q⁻¹ : Rˣ) : R)) • (e * f - f * e) = s ^ 2 - s' ^ 2) := by
  constructor
  · rintro ⟨φ, rfl, rfl, rfl, rfl⟩
    have rel {a b} (h : HalfRel q a b) := congrArg φ (RingQuot.mkAlgHom_rel R h)
    have h1 := rel .kHalf_mul_inv
    have h2 := rel .inv_mul_kHalf
    have hE := rel .E_kHalf
    have hF := rel .F_kHalf
    have hEF := rel .E_F
    simp only [map_mul, map_one, map_smul, map_sub, map_pow] at h1 h2 hE hF hEF
    exact ⟨h1, h2, hE, hF, hEF⟩
  · rintro ⟨h1, h2, hE, hF, hEF⟩
    let g : HalfLetter → B := fun x => match x with
      | E => e | F => f | kHalf => s | kHalfInv => s'
    have hφ : ∀ ⦃x y⦄, HalfRel q x y → FreeAlgebra.lift R g x = FreeAlgebra.lift R g y := by
      intro x y r
      cases r <;> simp only [map_mul, map_sub, map_pow, map_smul, map_one,
        FreeAlgebra.lift_ι_apply, g] <;> assumption
    refine ⟨RingQuot.liftAlgHom R ⟨_, hφ⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [UqTilde.gen, g]

/-- Two algebra maps out of `Ũ_q sl₂` that agree on the four generators are equal. -/
theorem algHom_ext (q : Rˣ) {B : Type*} [Ring B] [Algebra R B] {φ ψ : UqTilde q →ₐ[R] B}
    (h : ∀ g : HalfLetter, φ (UqTilde.gen q g) = ψ (UqTilde.gen q g)) : φ = ψ := by
  apply RingQuot.ringQuot_ext' R (s := HalfRel q)
  apply FreeAlgebra.hom_ext
  funext g
  exact h g

/-- Characterisation: the classes of the four letters generate `Ũ_q sl₂`. -/
theorem adjoin_gen_eq_top (q : Rˣ) :
    Algebra.adjoin R {UqTilde.gen q E, UqTilde.gen q F, UqTilde.gen q kHalf,
      UqTilde.gen q kHalfInv} = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (HalfRel q) x
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | grade1 g =>
    apply Algebra.subset_adjoin
    cases g
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  | mul a b ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb

/-- Model (the source's kind): the fundamental representation of `Ũ_q sl₂` on `R²`, for
`q = A²`: `E ↦ e₁₂`, `F ↦ e₂₁`, `K^{1/2} ↦ diag(A, A⁻¹)`, `K^{-1/2} ↦ diag(A⁻¹, A)`. -/
theorem exists_algHom_fundamental (A : Rˣ) :
    ∃ ρ : UqTilde (A ^ 2) →ₐ[R] Matrix (Fin 2) (Fin 2) R,
      ρ (UqTilde.gen (A ^ 2) E) = !![0, 1; 0, 0] ∧ ρ (UqTilde.gen (A ^ 2) F) = !![0, 0; 1, 0] ∧
      ρ (UqTilde.gen (A ^ 2) kHalf) = !![(A : R), 0; 0, ((A⁻¹ : Rˣ) : R)] ∧
      ρ (UqTilde.gen (A ^ 2) kHalfInv) = !![((A⁻¹ : Rˣ) : R), 0; 0, (A : R)] := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
  have hA' : ((A⁻¹ : Rˣ) : R) * (A : R) = 1 := Units.inv_mul A
  refine (exists_algHom_iff (A ^ 2) _ _ _ _).2 ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hA']
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hA']
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-((A⁻¹ : Rˣ) : R)) * hA'
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(A : R)) * hA
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_two]

/-- Non-instance: with the same `E` but `K^{1/2} ↦ diag(A⁻¹, A)`, the inverse of the source's
weight convention, there is no representation unless `A⁴ = 1`: `E K^{1/2} = q⁻¹ K^{1/2} E` fixes
the direction of the `q`-commutation. -/
theorem not_exists_algHom_swapped (A : Rˣ) (hA : (A : R) ^ 4 ≠ 1) :
    ¬ ∃ ρ : UqTilde (A ^ 2) →ₐ[R] Matrix (Fin 2) (Fin 2) R,
      ρ (UqTilde.gen (A ^ 2) E) = !![0, 1; 0, 0] ∧
      ρ (UqTilde.gen (A ^ 2) kHalf) = !![((A⁻¹ : Rˣ) : R), 0; 0, (A : R)] := by
  rintro ⟨ρ, hE, hK⟩
  obtain ⟨-, -, h, -, -⟩ := (exists_algHom_iff (A ^ 2) _ _ _ _).1 ⟨ρ, rfl, rfl, rfl, rfl⟩
  rw [hE, hK] at h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  apply hA
  have hA' : ((A⁻¹ : Rˣ) : R) * (A : R) = 1 := Units.inv_mul A
  linear_combination (A : R) ^ 3 * h01 +
    (((A⁻¹ : Rˣ) : R) ^ 2 * (A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) * (A : R) + 1) * hA'

/-- Non-instance: `K^{1/2}` does not lie in `U_q sl₂` when `2 ≠ 0` in the ground ring (only its
square `K` is adjoined): the characters `K^{1/2} ↦ 1` and `K^{1/2} ↦ -1`, both killing `E` and
`F`, agree on `U_q sl₂`. -/
theorem gen_kHalf_notMem_Uq (q : Rˣ) (h : (2 : R) ≠ 0) :
    UqTilde.gen q kHalf ∉ UqTilde.Uq q := by
  obtain ⟨χ, hE, hF, hK, hK'⟩ := (exists_algHom_iff q (0 : R) 0 1 1).2
    ⟨by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨χ', hE', hF', hL, hL'⟩ := (exists_algHom_iff q (0 : R) 0 (-1) (-1)).2
    ⟨by simp, by simp, by simp, by simp, by simp⟩
  intro hmem
  have hle : UqTilde.Uq q ≤ AlgHom.equalizer χ χ' := by
    apply Algebra.adjoin_le
    rintro x (rfl | rfl | rfl | rfl)
    · change χ _ = χ' _
      rw [map_pow, map_pow, hK, hL]; ring
    · change χ _ = χ' _
      rw [map_pow, map_pow, hK', hL']; ring
    · change χ _ = χ' _
      rw [hE, hE']
    · change χ _ = χ' _
      rw [hF, hF']
  have h1 : χ (UqTilde.gen q kHalf) = χ' (UqTilde.gen q kHalf) := hle hmem
  rw [hK, hL] at h1
  exact h (by linear_combination h1)

/-- Characterisation: when `q - q⁻¹ = 0` (as for `q = ±1`, outside the source's standing
assumption) the last relation says `K = K⁻¹` in `Ũ_q sl₂`. -/
theorem gen_kHalf_sq_eq_of_sub_eq_zero (q : Rˣ) (hq : (q : R) - ((q⁻¹ : Rˣ) : R) = 0) :
    UqTilde.gen q kHalf ^ 2 = UqTilde.gen q kHalfInv ^ 2 := by
  obtain ⟨-, -, -, -, h⟩ := (exists_algHom_iff q _ _ _ _).1 ⟨AlgHom.id R (UqTilde q), rfl, rfl,
    rfl, rfl⟩
  simp only [AlgHom.coe_id, id_eq] at h
  rw [hq, zero_smul] at h
  exact (sub_eq_zero.1 h.symm)

/-- Characterisation: when `q - q⁻¹` is invertible, the source's standing assumption, the last
relation of `Ũ_q sl₂` is the source's `E F - F E = (q - q⁻¹)⁻¹ (K - K⁻¹)`. -/
theorem gen_E_mul_F_sub (q : Rˣ) (hq : IsUnit ((q : R) - ((q⁻¹ : Rˣ) : R))) :
    UqTilde.gen q E * UqTilde.gen q F - UqTilde.gen q F * UqTilde.gen q E =
      Ring.inverse ((q : R) - ((q⁻¹ : Rˣ) : R)) •
        (UqTilde.gen q kHalf ^ 2 - UqTilde.gen q kHalfInv ^ 2) := by
  obtain ⟨-, -, -, -, h⟩ := (exists_algHom_iff q _ _ _ _).1 ⟨AlgHom.id R (UqTilde q), rfl, rfl,
    rfl, rfl⟩
  simp only [AlgHom.coe_id, id_eq] at h
  rw [← h, smul_smul, Ring.inverse_mul_cancel _ hq, one_smul]

/-- Giving the source's notion back: when `q - q⁻¹` is invertible, the algebra presented by
`HalfRel q` on the four letters of `HalfLetter` is the source's `Ũ_q sl₂`, the quotient of the
six-generator Drinfeld double `D_qB` by `H_∂ = 1`
(`QuantumGroup.SlTwoDouble.quantumSlTwo.Reduced q`): an isomorphism matches the classes of `E`,
`F`, `K^{±1/2}`, and carries the classes of `L^{1/2}` and `L^{-1/2}` to those of `K^{-1/2}` and
`K^{1/2}`, so that leaving out the letters `L^{±1/2}` loses nothing. -/
theorem exists_algEquiv_reduced (q : Rˣ) [Invertible ((q : R) - ((q⁻¹ : Rˣ) : R))] :
    ∃ e : UqTilde q ≃ₐ[R] quantumSlTwo.Reduced q,
      e (UqTilde.gen q E) = quantumSlTwo.Reduced.E q ∧
      e (UqTilde.gen q F) = quantumSlTwo.Reduced.F q ∧
      e (UqTilde.gen q kHalf) = quantumSlTwo.Reduced.Khalf q ∧
      e (UqTilde.gen q kHalfInv) = quantumSlTwo.Reduced.KhalfInv q ∧
      e.symm (quantumSlTwo.Reduced.mk q (quantumSlTwo.Lhalf q)) = UqTilde.gen q kHalfInv ∧
      e.symm (quantumSlTwo.Reduced.mk q (quantumSlTwo.LhalfInv q)) = UqTilde.gen q kHalf := by
  have hq : IsUnit ((q : R) - ((q⁻¹ : Rˣ) : R)) := isUnit_of_invertible _
  obtain ⟨φ, hφE, hφF, hφK, hφK'⟩ := (exists_algHom_iff q (quantumSlTwo.Reduced.E q)
    (quantumSlTwo.Reduced.F q) (quantumSlTwo.Reduced.Khalf q) (quantumSlTwo.Reduced.KhalfInv q)).2
    ⟨quantumSlTwo.Reduced.Khalf_mul_KhalfInv q, quantumSlTwo.Reduced.KhalfInv_mul_Khalf q,
      quantumSlTwo.Reduced.E_mul_Khalf q, quantumSlTwo.Reduced.F_mul_Khalf q, by
        rw [quantumSlTwo.Reduced.E_mul_F_sub_F_mul_E, smul_smul, mul_invOf_self, one_smul]⟩
  obtain ⟨h1, h2, hE, hF, -⟩ := (exists_algHom_iff q _ _ _ _).1
    ⟨AlgHom.id R (UqTilde q), rfl, rfl, rfl, rfl⟩
  simp only [AlgHom.coe_id, id_eq] at h1 h2 hE hF
  let ψ : quantumSlTwo.Reduced q →ₐ[R] UqTilde q :=
    quantumSlTwo.Reduced.lift q (UqTilde.gen q E) (UqTilde.gen q F) (UqTilde.gen q kHalf)
      (UqTilde.gen q kHalfInv) h1 h2 hE hF
      (by rw [gen_E_mul_F_sub q hq, Ring.inverse_invertible])
  have hψE : ψ (quantumSlTwo.Reduced.E q) = UqTilde.gen q E := quantumSlTwo.Reduced.lift_E ..
  have hψF : ψ (quantumSlTwo.Reduced.F q) = UqTilde.gen q F := quantumSlTwo.Reduced.lift_F ..
  have hψK : ψ (quantumSlTwo.Reduced.Khalf q) = UqTilde.gen q kHalf :=
    quantumSlTwo.Reduced.lift_Khalf ..
  have hψK' : ψ (quantumSlTwo.Reduced.KhalfInv q) = UqTilde.gen q kHalfInv :=
    quantumSlTwo.Reduced.lift_KhalfInv ..
  have h₁ : φ.comp ψ = AlgHom.id R _ := by
    apply quantumSlTwo.Reduced.algHom_ext
    · rw [AlgHom.comp_apply, hψE, hφE, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, hψF, hφF, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, hψK, hφK, AlgHom.id_apply]
  have h₂ : ψ.comp φ = AlgHom.id R _ := by
    apply algHom_ext
    intro g
    cases g
    · rw [AlgHom.comp_apply, hφE, hψE, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, hφF, hψF, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, hφK, hψK, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, hφK', hψK', AlgHom.id_apply]
  refine ⟨AlgEquiv.ofAlgHom φ ψ h₁ h₂, hφE, hφF, hφK, hφK', ?_, ?_⟩
  · change ψ _ = _
    rw [quantumSlTwo.Reduced.mk_Lhalf, hψK']
  · change ψ _ = _
    rw [quantumSlTwo.Reduced.mk_LhalfInv, hψK]

/-- Link with the quantum group `U_q sl₂` inside the reduced Drinfeld double
(`QuantumGroup.SlTwoDouble.quantumSlTwo`): for `q = A²` with `q - q⁻¹` invertible, the
isomorphism of `Ũ_q sl₂` with `QuantumGroup.SlTwoDouble.quantumSlTwo.Reduced q` that matches the
generators carries the subalgebra `UqTilde.Uq q` onto it. -/
theorem exists_algEquiv_map_Uq (A : Rˣ)
    [Invertible (((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R))] :
    ∃ e : UqTilde (A ^ 2) ≃ₐ[R] quantumSlTwo.Reduced (A ^ 2),
      e (UqTilde.gen (A ^ 2) E) = quantumSlTwo.Reduced.E (A ^ 2) ∧
      e (UqTilde.gen (A ^ 2) F) = quantumSlTwo.Reduced.F (A ^ 2) ∧
      e (UqTilde.gen (A ^ 2) kHalf) = quantumSlTwo.Reduced.Khalf (A ^ 2) ∧
      (UqTilde.Uq (A ^ 2)).map (e : UqTilde (A ^ 2) →ₐ[R] quantumSlTwo.Reduced (A ^ 2)) =
        quantumSlTwo A := by
  obtain ⟨e, hE, hF, hK, hK', -, -⟩ := exists_algEquiv_reduced (A ^ 2)
  refine ⟨e, hE, hF, hK, ?_⟩
  rw [UqTilde.Uq, quantumSlTwo, AlgHom.map_adjoin]
  congr 1
  ext x
  simp only [Set.image_insert_eq, Set.image_singleton, AlgEquiv.coe_toAlgHom, map_pow, hE, hF, hK,
    hK', Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

end SlTwoRootOfUnity.Presentation

namespace SlTwoRootOfUnity.Sanity

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The test field `𝔽₇`, carrying only its field structure. -/
def F7 : Type := ZMod 7

instance : Field F7 := inferInstanceAs (Field (ZMod 7))

instance : DecidableEq F7 := inferInstanceAs (DecidableEq (ZMod 7))

/-- The test value `A = 4` in `F7` (inverse `2`); `q = A² = 2` has order `3`. -/
def A7 : F7ˣ := ⟨4, 2, by decide +kernel, by decide +kernel⟩

/-- The quantum parameter `q = A² = 2`. -/
abbrev q7 : F7ˣ := A7 ^ 2

/-- `E ↦ e₀₁` on `V₁`. -/
def e2 : Matrix (Fin 2) (Fin 2) F7 := !![0, 1; 0, 0]

/-- `F ↦ e₁₀` on `V₁`. -/
def f2 : Matrix (Fin 2) (Fin 2) F7 := !![0, 0; 1, 0]

/-- `k^{1/2} ↦ diag(A, A⁻¹) = diag(4, 2)` on `V₁`. -/
def h2 : Matrix (Fin 2) (Fin 2) F7 := !![4, 0; 0, 2]

/-- `k^{-1/2} ↦ diag(2, 4)` on `V₁`. -/
def hi2 : Matrix (Fin 2) (Fin 2) F7 := !![2, 0; 0, 4]

/-- The images of the four generators, as a function on `HalfLetter`. -/
def genImage {B : Type*} (e f h hi : B) : HalfLetter → B
  | E => e | F => f | kHalf => h | kHalfInv => hi

/-- Matrices satisfying the relations of `u_q sl₂` define a `MatrixRep`. -/
theorem MatrixRep.nonempty_of {k : Type*} [Field k] {q : kˣ} {N : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {e f h : Matrix ι ι k} (hi : Matrix ι ι k) (h₁ : h * hi = 1)
    (h₂ : hi * h = 1) (h₃ : e * h = ((q⁻¹ : kˣ) : k) • (h * e)) (h₄ : f * h = (q : k) • (h * f))
    (h₅ : ((q : k) - ((q⁻¹ : kˣ) : k)) • (e * f - f * e) = h ^ 2 - hi ^ 2) (h₆ : e ^ N = 0)
    (h₇ : f ^ N = 0) (h₈ : h ^ N = 1) : Nonempty (MatrixRep q N ι e f h) := by
  have hφ : ∀ ⦃x y⦄, SmallRel q N x y →
      FreeAlgebra.lift k (genImage e f h hi) x = FreeAlgebra.lift k (genImage e f h hi) y := by
    intro x y r
    cases r with
    | half r => cases r <;> simp only [map_mul, map_sub, map_pow, map_smul, map_one,
        FreeAlgebra.lift_ι_apply, genImage] <;> assumption
    | _ =>
      simp only [map_pow, map_zero, map_one, FreeAlgebra.lift_ι_apply, genImage]
      assumption
  exact ⟨{ toAlgHom := RingQuot.liftAlgHom k ⟨_, hφ⟩
           map_E := by simp [SmallUq.gen, genImage]
           map_F := by simp [SmallUq.gen, genImage]
           map_kHalf := by simp [SmallUq.gen, genImage] }⟩

/-- The two-dimensional representation `V₁` of `Ũ_q sl₂` at `q = 2`: `k^{1/2} = diag(A, A⁻¹)`,
`E = e₀₁`, `F = e₁₀`. -/
def rep2 : UqTilde q7 →ₐ[F7] Matrix (Fin 2) (Fin 2) F7 :=
  RingQuot.liftAlgHom F7 ⟨FreeAlgebra.lift F7
    (genImage e2 f2 h2 hi2), by
      intro x y r
      cases r <;> simp only [map_mul, map_sub, map_pow, map_smul, map_one,
        FreeAlgebra.lift_ι_apply, genImage, e2, f2, h2, hi2] <;> decide +kernel⟩

/-- `Ũ_q sl₂` has the two-dimensional representation with `k^{1/2} ↦ diag(A, A⁻¹)`,
`E ↦ e₀₁`, `F ↦ e₁₀`. Catalogue: qt-def-quantum-group-u-q-sl2. -/
theorem exists_rep_two_dim : ∃ ρ : UqTilde q7 →ₐ[F7] Matrix (Fin 2) (Fin 2) F7,
    ρ (UqTilde.gen q7 E) = e2 ∧ ρ (UqTilde.gen q7 F) = f2 ∧ ρ (UqTilde.gen q7 kHalf) = h2 :=
  ⟨rep2, by simp [rep2, UqTilde.gen, genImage]⟩

/-- The twist of `rep2` by `k^{±1/2} ↦ -k^{±1/2}`: `k^{1/2} ↦ diag(3, 5)`,
`k^{-1/2} ↦ diag(5, 3)`. -/
def rep2neg : UqTilde q7 →ₐ[F7] Matrix (Fin 2) (Fin 2) F7 :=
  RingQuot.liftAlgHom F7 ⟨FreeAlgebra.lift F7 (genImage e2 f2 (-h2) (-hi2)), by
      intro x y r
      cases r <;> simp only [map_mul, map_sub, map_pow, map_smul, map_one,
        FreeAlgebra.lift_ι_apply, genImage, e2, f2, h2, hi2] <;> decide +kernel⟩

/-- Non-instance: `k^{1/2} ∉ U_q sl₂` (only its square `K` is adjoined): `rep2` and `rep2neg`
agree on `K^{±1}, E, F` but not on `k^{1/2}`. Catalogue: qt-def-quantum-group-u-q-sl2. -/
theorem kHalf_not_mem_Uq : UqTilde.gen q7 kHalf ∉ UqTilde.Uq q7 := by
  intro hm
  have hle : UqTilde.Uq q7 ≤ AlgHom.equalizer rep2 rep2neg := by
    refine Algebra.adjoin_le ?_
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      AlgHom.mem_equalizer, map_pow, rep2, rep2neg, UqTilde.gen,
      RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, genImage]
    decide +kernel
  have := hle hm
  simp only [AlgHom.mem_equalizer, rep2, rep2neg, UqTilde.gen,
    RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, genImage] at this
  revert this
  decide +kernel

/-- Characterisation: the Casimir lies in `U_q sl₂`.
Catalogue: qt-def-quantum-group-u-q-sl2. -/
theorem casimir_mem_Uq {k : Type*} [Field k] (q : kˣ) : UqTilde.casimir q ∈ UqTilde.Uq q := by
  have hs : ∀ x ∈ ({UqTilde.gen q kHalf ^ 2, UqTilde.gen q kHalfInv ^ 2, UqTilde.gen q E,
      UqTilde.gen q F} : Set (UqTilde q)), x ∈ UqTilde.Uq q := fun x hx => Algebra.subset_adjoin hx
  exact add_mem (mul_mem (hs _ (by simp)) (hs _ (by simp))) (Subalgebra.smul_mem _
    (add_mem (Subalgebra.smul_mem _ (hs _ (by simp)) _)
      (Subalgebra.smul_mem _ (hs _ (by simp)) _)) _)

/-- `((q - q⁻¹)²)⁻¹ = 2` at `q = 2` in `F7`. -/
theorem inv_sq_sub : ((((q7 : F7ˣ) : F7) - ((q7⁻¹ : F7ˣ) : F7)) ^ 2)⁻¹
    = 2 :=
  (eq_inv_of_mul_eq_one_left (by decide +kernel)).symm

/-- Characterisation: `C` acts on the two-dimensional representation by the scalar
`c₁ = (q² + q⁻²)/(q - q⁻¹)²`.
Catalogue: qt-con-bilateral-ideal-decomposition-of-u-q-sl2-into-blocks-b-n. -/
theorem rep2_casimir : rep2 (UqTilde.casimir q7) = casimirEigenvalue q7 1 • 1 := by
  simp only [UqTilde.casimir, casimirEigenvalue, map_add, map_mul, map_smul, map_pow, rep2,
    UqTilde.gen, e2, f2, h2, hi2, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    genImage, div_eq_mul_inv, inv_sq_sub]
  decide +kernel

/-- The trivial character of `u_q sl₂` at `q = 2`, `N = 3`: `k^{±1/2} ↦ 1`, `E, F ↦ 0`. -/
def counit : SmallUq q7 3 →ₐ[F7] F7 :=
  RingQuot.liftAlgHom F7 ⟨FreeAlgebra.lift F7 (genImage 0 0 1 1), by
    intro x y r
    cases r with
    | half r => cases r <;> simp only [map_mul, map_sub, map_pow, map_smul, map_one,
        FreeAlgebra.lift_ι_apply, genImage] <;> decide +kernel
    | _ =>
      simp only [map_pow, map_zero, map_one, FreeAlgebra.lift_ι_apply, genImage]
      decide +kernel⟩

/-- Degenerate: `u_q sl₂` is not the zero ring (it has the trivial character).
Catalogue: qt-def-small-quantum-group-u-q-sl2. -/
theorem smallUq_nontrivial : Nontrivial (SmallUq q7 3) :=
  ⟨⟨1, 0, fun h => by simpa using congrArg counit h⟩⟩

/-- Non-instance: no character of `u_q sl₂` (`N = 3`) sends `k^{1/2}` to `-1`, since
`(k^{1/2})³ = 1`, although `k^{1/2} ↦ -1`, `E, F ↦ 0` satisfies `k³ = 1` and the other relations.
Catalogue: qt-def-small-quantum-group-u-q-sl2. -/
theorem no_character_kHalf_neg_one (χ : SmallUq q7 3 →ₐ[F7] F7) :
    χ (SmallUq.gen q7 3 kHalf) ≠ -1 := by
  intro h1
  have h := congrArg χ (RingQuot.mkAlgHom_rel F7 (SmallRel.kHalf_pow (q := q7) (N := 3)))
  simp only [map_pow, map_one] at h
  rw [show (RingQuot.mkAlgHom F7 (SmallRel q7 3)) (FreeAlgebra.ι F7 kHalf) =
    SmallUq.gen q7 3 kHalf from rfl, h1] at h
  revert h
  decide +kernel

/-- Characterisation: `B_n = B_n̄` (`n̄ = N - n - 2`); at `N = 3`, `B₀ = B₁`.
Catalogue: qt-con-bilateral-ideal-decomposition-of-u-q-sl2-into-blocks-b-n. -/
theorem block_zero_eq_block_one : block q7 3 0 = block q7 3 1 := by
  have h : casimirEigenvalue q7 0 = casimirEigenvalue q7 1 := by
    simp only [casimirEigenvalue, div_eq_mul_inv, inv_sq_sub]; decide +kernel
  unfold block
  rw [h]

/-- Characterisation: the Steinberg block `B₂ = B_{N-1}` acts by zero on the trivial module `S₀`
(which lies in `B₀`). Catalogue: qt-con-bilateral-ideal-decomposition-of-u-q-sl2-into-blocks-b-n. -/
theorem counit_block_two (a : SmallUq q7 3) (ha : a ∈ block q7 3 2) : counit a = 0 := by
  set c := UqTilde.toSmall q7 3 (UqTilde.casimir q7)
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 ha
  have hsub : LinearMap.mulLeft F7 c - casimirEigenvalue q7 2 • 1 =
      LinearMap.mulLeft F7 (c - algebraMap F7 _ (casimirEigenvalue q7 2)) := by
    ext x; simp [sub_mul, Algebra.smul_def]
  rw [hsub, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply] at hm
  have h := congrArg counit hm
  have hc : counit c = casimirEigenvalue q7 0 := by
    simp only [c, UqTilde.casimir, casimirEigenvalue, map_add, map_mul, map_smul, map_pow,
      UqTilde.toSmall, UqTilde.gen, RingQuot.liftAlgHom_mkAlgHom_apply, counit,
      FreeAlgebra.lift_ι_apply, genImage, div_eq_mul_inv, inv_sq_sub]
    decide +kernel
  have hd : casimirEigenvalue q7 0 - casimirEigenvalue q7 2 ≠ 0 := by
    simp only [casimirEigenvalue, div_eq_mul_inv, inv_sq_sub]; decide +kernel
  simp only [map_mul, map_pow, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    hc, map_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hd)

/-- Degenerate: at `N = 1`, `u_q sl₂ = k` (`E = F = 0`, `k^{±1/2} = 1`) and `C` acts by
`casimirEigenvalue q 0`, so `B₀ = B_{N-1}` is all of `u_q sl₂` (`≅ Mat₁(k)`); in particular
`block` is not `⊥`. Catalogue: qt-con-bilateral-ideal-decomposition-of-u-q-sl2-into-blocks-b-n. -/
theorem block_one_zero_eq_top {k : Type*} [Field k] (q : kˣ) : block q 1 0 = ⊤ := by
  have hrel {a b} (h : SmallRel q 1 a b) := RingQuot.mkAlgHom_rel k h
  have hE : SmallUq.gen q 1 E = 0 := by
    simpa only [pow_one, map_zero, SmallUq.gen] using hrel .E_pow
  have hK : SmallUq.gen q 1 kHalf = 1 := by
    simpa only [pow_one, map_one, SmallUq.gen] using hrel .kHalf_pow
  have hKi : SmallUq.gen q 1 kHalfInv = 1 := by
    have h := hrel (.half .inv_mul_kHalf)
    simp only [map_mul, map_one] at h
    change SmallUq.gen q 1 kHalfInv * SmallUq.gen q 1 kHalf = 1 at h
    rwa [hK, mul_one] at h
  have hC : UqTilde.toSmall q 1 (UqTilde.casimir q) =
      algebraMap k _ (casimirEigenvalue q 0) := by
    simp only [UqTilde.casimir, casimirEigenvalue, map_add, map_mul, map_smul, map_pow,
      UqTilde.toSmall, UqTilde.gen, RingQuot.liftAlgHom_mkAlgHom_apply]
    change SmallUq.gen q 1 E * _ + _ • (_ • SmallUq.gen q 1 kHalf ^ 2 +
      _ • SmallUq.gen q 1 kHalfInv ^ 2) = _
    rw [hE, hK, hKi, zero_mul, zero_add, one_pow, ← add_smul, smul_smul,
      Algebra.algebraMap_eq_smul_one, zero_add, pow_one, pow_one, div_eq_inv_mul, add_comm]
  refine eq_top_iff.2 fun x _ => (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LinearMap.mulLeft_apply, hC, LinearMap.smul_apply,
    Module.End.one_apply, Algebra.smul_def, sub_self]

/-- `S₁` (dimension 2) is a `u_q sl₂`-module at `N = 3`.
Catalogue: qt-not-u-q-sl2-module-names-s-n-p-n-k-n-m-k-n. -/
theorem nonempty_simpleRep_one : Nonempty (SimpleRep A7 3 1) :=
  MatrixRep.nonempty_of (weightKHalf A7⁻¹ 1 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The Steinberg module `S₂ = S_{N-1}` (dimension `N = 3`) is a `u_q sl₂`-module.
Catalogue: qt-not-u-q-sl2-module-names-s-n-p-n-k-n-m-k-n. -/
theorem nonempty_simpleRep_two : Nonempty (SimpleRep A7 3 2) :=
  MatrixRep.nonempty_of (weightKHalf A7⁻¹ 2 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `P₀` (dimension `2N = 6`) is a `u_q sl₂`-module at `N = 3`; this fails if the
`x`-term of `E yᵢ` stops at `i ≤ n`.
Catalogue: qt-not-u-q-sl2-module-names-s-n-p-n-k-n-m-k-n. -/
theorem nonempty_projectiveRep_zero : Nonempty (ProjectiveRep A7 3 0) :=
  MatrixRep.nonempty_of
    (Matrix.fromBlocks (weightKHalf A7⁻¹ (-0 - 2) 3) 0 0 (weightKHalf A7⁻¹ 0 3))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `k^{-1/2}` on the strings of `SmallUq.ExceptionalRep A7 3 0`. -/
def excKHalfInv (J J' : Type) [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] :
    Matrix (Fin (0 + 1) × J ⊕ Fin (3 - 2 - 0 + 1) × J')
      (Fin (0 + 1) × J ⊕ Fin (3 - 2 - 0 + 1) × J') F7 :=
  Matrix.fromBlocks (Matrix.blockDiagonal fun _ : J => weightKHalf A7⁻¹ (0 : ℕ) (0 + 1)) 0 0
    (Matrix.blockDiagonal fun _ : J' => weightKHalf A7⁻¹ (3 - 2 - 0 : ℕ) (3 - 2 - 0 + 1))

/-- `Ω^{-1}_0` (dimension 5) is a `u_q sl₂`-module at `N = 3`.
Catalogue: qt-not-u-q-sl2-module-names-s-n-p-n-k-n-m-k-n. -/
theorem nonempty_omegaNegRep : Nonempty (SmallUq.OmegaNegRep A7 3 0 1) :=
  MatrixRep.nonempty_of (excKHalfInv (Fin 1) (Fin 2)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `Ω^1_0` (dimension 4) is a `u_q sl₂`-module at `N = 3`.
Catalogue: qt-not-u-q-sl2-module-names-s-n-p-n-k-n-m-k-n. -/
theorem nonempty_omegaRep : Nonempty (SmallUq.OmegaRep A7 3 0 1) :=
  MatrixRep.nonempty_of (excKHalfInv (Fin 2) (Fin 1)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `M^1_0(Λ)` (dimension 3) is a `u_q sl₂`-module at `N = 3`, for `Λ = 1`.
Catalogue: qt-not-u-q-sl2-module-names-s-n-p-n-k-n-m-k-n. -/
theorem nonempty_mRep_one : Nonempty (SmallUq.MRep A7 3 0 1 (.some 1)) :=
  MatrixRep.nonempty_of (excKHalfInv (Fin 1) (Fin 1)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `M^1_0(∞)` (dimension 3) is a `u_q sl₂`-module at `N = 3`.
Catalogue: qt-not-u-q-sl2-module-names-s-n-p-n-k-n-m-k-n. -/
theorem nonempty_mRep_infty : Nonempty (SmallUq.MRep A7 3 0 1 .infty) :=
  MatrixRep.nonempty_of (excKHalfInv (Fin 1) (Fin 1)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Guard for the finite branch `Λ = some l` of `SmallUq.MRep`: for EVERY `Λ ∈ 𝔽₇`, not only `Λ = 1`,
the branch's matrices (`F e₀ = Λ ē₀`, `E e₀ = ē_{n̄}`) satisfy all relations of `u_q sl₂` at
`N = 3`, so `M^1_0(Λ)` (dimension 3) is a `u_q sl₂`-module along the whole affine line of `kP¹`.
Catalogue: qt-not-u-q-sl2-module-names-s-n-p-n-k-n-m-k-n. -/
theorem nonempty_mRep_some (l : F7) : Nonempty (SmallUq.MRep A7 3 0 1 (.some l)) := by
  change ZMod 7 at l
  fin_cases l <;>
  exact MatrixRep.nonempty_of (excKHalfInv (Fin 1) (Fin 1)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `M₀(1, 1)` (dimension `N = 3`) is a `u_q sl₂`-module.
Catalogue: qt-def-extension-module-m-n-z1-z2-of-s-n-by-s-n. -/
theorem nonempty_extensionRep : Nonempty (ExtensionRep A7 3 0 1 1) :=
  MatrixRep.nonempty_of (weightKHalf A7⁻¹ 0 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `M₀(0, 0) = S₀ ⊕ S₁`: `E` and `F` preserve `span(v₀)` and `span(v₁, v₂)`, while in
`M₀(1, 1)` the entry `E v₀ = z₁ v₂` joins them.
Catalogue: qt-def-extension-module-m-n-z1-z2-of-s-n-by-s-n. -/
theorem extensionRep_zero_split :
    (∀ i j : Fin 3, ((i : ℕ) ≤ 0 ↔ (j : ℕ) ≤ 0) ∨
      (extensionE q7 3 0 0 i j = 0 ∧ extensionF 3 0 (0 : F7) i j = 0)) ∧
    extensionE q7 3 0 1 2 0 ≠ 0 := by
  refine ⟨fun i j => ?_, by decide +kernel⟩
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Model: the Steinberg module `S₂ = S_{N-1}` of `u_q sl₂` at `N = 3`, `q = A² = 2` over `𝔽₇`
(basis `e₀, e₁, e₂`; `k^{1/2} eᵢ = A^{2-2i} eᵢ`, `F eᵢ = e_{i+1}`, `E eᵢ = [i][3-i] e_{i-1}`), as a
`MatrixRep` on the carrier `Fin 3`; it is simple and projective (Proposition 4.18 (2), (3)).
See more: karuo-korinman-semi-weight, Notations 4.17, p. 29.
Catalogue: qt-not-u-q-sl2-module-names-s-n-p-n-k-n-m-k-n. -/
theorem matrixRep_steinberg :
    Nonempty (MatrixRep q7 3 (Fin 3) (weightE q7 2 3) (weightF 3) (weightKHalf A7 2 3)) :=
  MatrixRep.nonempty_of (weightKHalf A7⁻¹ 2 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The two-dimensional simple module `S₁` of `u_q sl₂` at `N = 3`, `q = 2` over `𝔽₇`
(`k^{1/2} = diag(A, A⁻¹)`, `F = e₁₀`, `E = [1][1] e₀₁`), as a `MatrixRep` on the carrier `Fin 2`.
See more: karuo-korinman-semi-weight, Notations 4.17, p. 29.
Catalogue: qt-not-u-q-sl2-module-names-s-n-p-n-k-n-m-k-n. -/
theorem matrixRep_simple_one :
    Nonempty (MatrixRep q7 3 (Fin 2) (weightE q7 1 2) (weightF 2) (weightKHalf A7 1 2)) :=
  MatrixRep.nonempty_of (weightKHalf A7⁻¹ 1 2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end SlTwoRootOfUnity.Sanity

namespace SlTwoRootOfUnity.PrintedRangeRefused

/-- If `h'` is a right inverse of a diagonal matrix `diagonal d` with nonzero diagonal entries, then
`h'` is diagonal too, so `diagonal d ^ 2 - h' ^ 2` vanishes off the diagonal. -/
theorem diagonal_sq_sub_sq_apply_ne {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [Field k]
    (d : ι → k) (hd : ∀ i, d i ≠ 0) (h' : Matrix ι ι k)
    (hh : Matrix.diagonal d * h' = 1) (i j : ι) (hij : i ≠ j) :
    (Matrix.diagonal d ^ 2 - h' ^ 2) i j = 0 := by
  have h0 : Matrix.diagonal (fun i => (d i)⁻¹) * (Matrix.diagonal d * h') =
      Matrix.diagonal (fun i => (d i)⁻¹) := by
    rw [hh, mul_one]
  have h1 : (Matrix.diagonal fun i => (d i)⁻¹ * d i) = (1 : Matrix ι ι k) := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hd i)
  rw [← mul_assoc, Matrix.diagonal_mul_diagonal, h1, one_mul] at h0
  rw [h0, Matrix.diagonal_pow, Matrix.diagonal_pow, Matrix.sub_apply,
    Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, sub_zero]

/-- With the printed range `j ≤ n` of the `x`-term in the upper right block of `E`, the three
matrices give no `MatrixRep` of the small quantum group at `N = 3`, `n = 0`, `q = A²`, for every
field and every primitive cube root of unity `A`. One corner, one entry, one relation; the
library's own range `j ≤ n + 1` (`projE`) is not touched by this statement. -/
theorem not_nonempty_matrixRep_printedRange :
    ∀ (k : Type) [Field k] (A : kˣ) (N n : ℕ), IsPrimitiveRoot (A : k) 3 → N = 3 → n = 0 →
    ¬ Nonempty (MatrixRep (A ^ 2) N (Fin N ⊕ Fin N)
      (Matrix.fromBlocks (weightE (A ^ 2) (-n - 2) N)
        (Matrix.of fun i j => if (j : ℕ) ≤ n ∧ (i : ℕ) + n + 2 = N + j then 1 else 0) 0
        (weightE (A ^ 2) n N))
      (Matrix.fromBlocks (weightF N) 0 0 (weightF N))
      (Matrix.fromBlocks (weightKHalf A (-n - 2) N) 0 0 (weightKHalf A n N))) := by
  intro k _ A N n hA hN hn
  subst hN hn
  rintro ⟨ρ⟩
  have rel {a b} (h : HalfRel (A ^ 2) a b) :=
    RingQuot.mkAlgHom_rel k (SmallRel.half (N := 3) h)
  have h1 : SmallUq.gen (A ^ 2) 3 kHalf * SmallUq.gen (A ^ 2) 3 kHalfInv = 1 := by
    simpa only [SmallUq.gen, map_mul, map_one] using rel .kHalf_mul_inv
  have hEF : (((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k)) •
      (SmallUq.gen (A ^ 2) 3 E * SmallUq.gen (A ^ 2) 3 F -
        SmallUq.gen (A ^ 2) 3 F * SmallUq.gen (A ^ 2) 3 E) =
      SmallUq.gen (A ^ 2) 3 kHalf ^ 2 - SmallUq.gen (A ^ 2) 3 kHalfInv ^ 2 := by
    simpa only [SmallUq.gen, map_smul, map_sub, map_mul, map_pow] using rel .E_F
  have h1' := congrArg ρ.toAlgHom h1
  have hEF' := congrArg ρ.toAlgHom hEF
  simp only [map_smul, map_sub, map_mul, map_pow, map_one, ρ.map_E, ρ.map_F, ρ.map_kHalf,
    weightKHalf, Matrix.fromBlocks_diagonal] at h1' hEF'
  have key := diagonal_sq_sub_sq_apply_ne _
    (fun i => by cases i <;> exact Units.ne_zero _) _ h1' (Sum.inl 2) (Sum.inr 0) Sum.inl_ne_inr
  rw [← hEF', Matrix.smul_apply, Matrix.sub_apply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₂] at key
  have hc : ((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k) = 0 := by
    rw [smul_eq_mul, mul_eq_zero] at key
    rcases key with hc | hM
    · exact hc
    · simp [Matrix.mul_apply, Fin.sum_univ_three, weightF] at hM
  have hu : A ^ 2 * A ^ 2 = 1 := eq_inv_iff_mul_eq_one.mp (Units.ext (sub_eq_zero.mp hc))
  have hA3 : A ^ 3 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact hA.pow_eq_one)
  have hA1 : A = 1 := by
    have h4 : A ^ 3 * A = 1 := by
      rw [← pow_succ]
      rw [← pow_add] at hu
      exact hu
    rwa [hA3, one_mul] at h4
  exact hA.ne_one (by norm_num) (by rw [hA1, Units.val_one])

end SlTwoRootOfUnity.PrintedRangeRefused

namespace SlTwoRootOfUnity.ProjectiveRepAtFive

open Matrix

section General

variable {k : Type*} [Field k]

lemma sum_key (q : kˣ) (n : ℕ) :
    ((q : k) - ((q⁻¹ : kˣ) : k)) * ∑ j ∈ Finset.range n, ((q ^ ((n : ℤ) - 1 - 2 * j) : kˣ) : k)
      = ((q ^ (n : ℤ) : kˣ) : k) - ((q ^ (-(n : ℤ)) : kˣ) : k) := by
  rw [Finset.mul_sum]
  have key : ∀ j ∈ Finset.range n,
      ((q : k) - ((q⁻¹ : kˣ) : k)) * ((q ^ ((n : ℤ) - 1 - 2 * j) : kˣ) : k)
      = (fun j : ℕ => ((q ^ ((n : ℤ) - 2 * j) : kˣ) : k)) j
        - (fun j : ℕ => ((q ^ ((n : ℤ) - 2 * j) : kˣ) : k)) (j + 1) := by
    intro j _
    have h1 : q * q ^ ((n : ℤ) - 1 - 2 * j) = q ^ ((n : ℤ) - 2 * j) := by
      rw [← zpow_one_add]; congr 1; ring
    have h2 : q⁻¹ * q ^ ((n : ℤ) - 1 - 2 * j) = q ^ ((n : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add]; congr 1; push_cast; ring
    simp only
    rw [sub_mul, ← Units.val_mul, ← Units.val_mul, h1, h2]
  rw [Finset.sum_congr rfl key, Finset.sum_range_sub']
  have e1 : (n : ℤ) - 2 * ((0 : ℕ) : ℤ) = n := by simp
  have e2 : (n : ℤ) - 2 * (n : ℤ) = -n := by ring
  simp only [e1, e2]

lemma balancedInt_key (q : kˣ) (i : ℤ) :
    ((q : k) - ((q⁻¹ : kˣ) : k)) * balancedInt q i
      = ((q ^ i : kˣ) : k) - ((q ^ (-i) : kˣ) : k) := by
  unfold balancedInt
  rw [mul_left_comm, sum_key, Int.natCast_natAbs]
  rcases lt_trichotomy i 0 with h | rfl | h
  · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg h, neg_neg]
    push_cast
    ring
  · simp
  · rw [Int.sign_eq_one_of_pos h, abs_of_pos h]
    simp

lemma balancedInt_zero (q : kˣ) : balancedInt q 0 = (0 : k) := by
  simp [balancedInt]

lemma balancedInt_eq_zero (q : kˣ) (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) (i : ℤ)
    (h : q ^ i = 1) : balancedInt q i = (0 : k) := by
  have h1 := balancedInt_key q i
  rw [zpow_neg, h, inv_one, sub_self] at h1
  exact (mul_eq_zero.mp h1).resolve_left hq

lemma balancedInt_rec (q : kˣ) (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) (m j : ℤ) :
    ((q : k) - ((q⁻¹ : kˣ) : k)) *
        (balancedInt q (j + 1) * balancedInt q (m - (j + 1) + 1)
          - balancedInt q j * balancedInt q (m - j + 1))
      = ((q ^ (m - 2 * j) : kˣ) : k) - ((q ^ (-(m - 2 * j)) : kˣ) : k) := by
  apply mul_left_cancel₀ hq
  have e : ((q : k) - ((q⁻¹ : kˣ) : k)) * (((q : k) - ((q⁻¹ : kˣ) : k)) *
        (balancedInt q (j + 1) * balancedInt q (m - (j + 1) + 1)
          - balancedInt q j * balancedInt q (m - j + 1)))
      = (((q : k) - ((q⁻¹ : kˣ) : k)) * balancedInt q (j + 1))
          * (((q : k) - ((q⁻¹ : kˣ) : k)) * balancedInt q (m - (j + 1) + 1))
        - (((q : k) - ((q⁻¹ : kˣ) : k)) * balancedInt q j)
          * (((q : k) - ((q⁻¹ : kˣ) : k)) * balancedInt q (m - j + 1)) := by ring
  rw [e, balancedInt_key, balancedInt_key, balancedInt_key, balancedInt_key]
  have hx : (q : k) ≠ 0 := q.ne_zero
  simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, neg_add_rev, neg_sub,
    two_mul, zpow_add₀ hx, zpow_sub₀ hx, zpow_neg, zpow_one]
  field_simp
  ring

lemma u_sq_zpow (A : kˣ) (x : ℤ) : (A ^ 2) ^ x = A ^ (2 * x) := by
  rw [← zpow_natCast A 2, ← zpow_mul]; rfl

lemma u_zpow_sq (A : kˣ) (x : ℤ) : (A ^ x) ^ 2 = A ^ (2 * x) := by
  rw [← zpow_natCast (A ^ x) 2, ← zpow_mul, mul_comm]; rfl

lemma u_sq_inv_mul (A : kˣ) (x : ℤ) : (A ^ 2)⁻¹ * A ^ x = A ^ (x - 2) := by
  rw [← zpow_natCast A 2, ← zpow_neg, ← zpow_add]; congr 1; push_cast; ring

lemma u_sq_mul (A : kˣ) (x : ℤ) : A ^ 2 * A ^ x = A ^ (x + 2) := by
  rw [← zpow_natCast A 2, ← zpow_add]; congr 1; push_cast; ring

lemma u_zpow_eq (A : kˣ) (N : ℕ) (hA : A ^ N = 1) (a b c : ℤ) (h : a = b + N * c) :
    A ^ a = A ^ b := by
  rw [h, zpow_add, zpow_mul, zpow_natCast, hA, one_zpow, mul_one]

lemma weightE_apply (q : kˣ) (m : ℤ) (N : ℕ) (i j : Fin N) :
    weightE q m N i j = if (j : ℕ) = i + 1 then
      balancedInt q ((j : ℕ) : ℤ) * balancedInt q (m - ((j : ℕ) : ℤ) + 1) else 0 := rfl

lemma weightF_apply (N : ℕ) (i j : Fin N) :
    weightF (k := k) N i j = if (i : ℕ) = j + 1 then 1 else 0 := rfl

/-- The block of `projE` sending the `y`-string to the `x`-string. -/
def blockB (N n : ℕ) : Matrix (Fin N) (Fin N) k :=
  Matrix.of fun i j => if (j : ℕ) ≤ n + 1 ∧ (i : ℕ) + n + 2 = N + j then 1 else 0

lemma blockB_apply (N n : ℕ) (i j : Fin N) :
    blockB (k := k) N n i j = if (j : ℕ) ≤ n + 1 ∧ (i : ℕ) + n + 2 = N + j then 1 else 0 := rfl

lemma projE_eq (q : kˣ) (N n : ℕ) :
    projE q N n = fromBlocks (weightE q (-(n : ℤ) - 2) N) (blockB N n) 0 (weightE q n N) := rfl

lemma mul_weightF_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) k) (i j : Fin N) :
    (M * weightF (k := k) N) i j = if h : (j : ℕ) + 1 < N then M i ⟨j + 1, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j + 1, h⟩]
    · simp [weightF]
    · intro b _ hb
      have : (b : ℕ) ≠ j + 1 := fun hh => hb (Fin.ext hh)
      simp [weightF, this]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have : (b : ℕ) ≠ j + 1 := by have := b.2; omega
    simp [weightF, this]

lemma weightF_mul_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) k) (i j : Fin N) :
    (weightF (k := k) N * M) i j = if h : 0 < (i : ℕ) then M ⟨i - 1, by omega⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i - 1, by omega⟩]
    · have : (i : ℕ) = i - 1 + 1 := by omega
      simp [weightF, ← this]
    · intro b _ hb
      have : (i : ℕ) ≠ b + 1 := fun hh => hb (Fin.ext (by simp only; omega))
      simp [weightF, this]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have : (i : ℕ) ≠ b + 1 := by omega
    simp [weightF, this]

lemma pow_apply_rank {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι k) (r : ι → ℕ)
    (h : ∀ i j, M i j ≠ 0 → r i < r j) :
    ∀ (n : ℕ) (i j : ι), (M ^ n) i j ≠ 0 → r i + n ≤ r j := by
  intro n
  induction n with
  | zero =>
    intro i j hij
    rw [pow_zero, Matrix.one_apply] at hij
    split_ifs at hij with h'
    · subst h'; simp
    · exact absurd rfl hij
  | succ n ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply] at hij
    obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    have h1 := ih i l (left_ne_zero_of_mul hl)
    have h2 := h l j (right_ne_zero_of_mul hl)
    omega

lemma pow_eq_zero_of_rank {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι k)
    (r : ι → ℕ) (N : ℕ) (hr : ∀ i, r i < N) (h : ∀ i j, M i j ≠ 0 → r i < r j) :
    M ^ N = 0 := by
  ext i j
  by_contra hne
  have h1 := pow_apply_rank M r h N i j hne
  have h2 := hr j
  omega

/-- relation `E k^{1/2} = q⁻¹ k^{1/2} E` on a weight block -/
lemma weightE_mul_weightKHalf (A : kˣ) (m : ℤ) (N : ℕ) :
    weightE (A ^ 2) m N * weightKHalf A m N
      = ((((A ^ 2)⁻¹ : kˣ)) : k) • (weightKHalf A m N * weightE (A ^ 2) m N) := by
  ext i j
  simp only [weightKHalf, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    smul_eq_mul]
  by_cases h : (j : ℕ) = i + 1
  · have e : (A ^ (m - 2 * ((j : ℕ) : ℤ)) : kˣ) = (A ^ 2)⁻¹ * A ^ (m - 2 * ((i : ℕ) : ℤ)) := by
      rw [u_sq_inv_mul, h]; congr 1; push_cast; ring
    rw [e, Units.val_mul]; ring
  · have e : weightE (A ^ 2) m N i j = 0 := by rw [weightE_apply, if_neg h]
    rw [e]; simp

/-- relation `F k^{1/2} = q k^{1/2} F` on a weight block -/
lemma weightF_mul_weightKHalf (A : kˣ) (m : ℤ) (N : ℕ) :
    weightF N * weightKHalf A m N
      = (((A ^ 2 : kˣ)) : k) • (weightKHalf A m N * weightF N) := by
  ext i j
  simp only [weightKHalf, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    smul_eq_mul]
  by_cases h : (i : ℕ) = j + 1
  · have e : (A ^ (m - 2 * ((j : ℕ) : ℤ)) : kˣ) = A ^ 2 * A ^ (m - 2 * ((i : ℕ) : ℤ)) := by
      rw [u_sq_mul, h]; congr 1; push_cast; ring
    rw [e, Units.val_mul]; ring
  · have e : weightF (k := k) N i j = 0 := by rw [weightF_apply, if_neg h]
    rw [e]; simp

/-- relation `(q - q⁻¹)(EF - FE) = K - K⁻¹` on a weight block -/
lemma weightE_weightF_comm (A : kˣ) (m : ℤ) (N : ℕ)
    (hq : ((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k) ≠ 0)
    (hN : balancedInt (A ^ 2) (N : ℤ) = (0 : k)) :
    (((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k)) •
        (weightE (A ^ 2) m N * weightF N - weightF N * weightE (A ^ 2) m N)
      = weightKHalf A m N ^ 2 - weightKHalf A⁻¹ m N ^ 2 := by
  ext i j
  rw [Matrix.smul_apply, Matrix.sub_apply, mul_weightF_apply, weightF_mul_apply, smul_eq_mul]
  simp only [weightKHalf, Matrix.diagonal_pow, Matrix.sub_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl]
    have t1 : (if h : (i : ℕ) + 1 < N then weightE (A ^ 2) m N i ⟨i + 1, h⟩ else 0)
        = balancedInt (A ^ 2) (((i : ℕ) : ℤ) + 1)
          * balancedInt (A ^ 2) (m - (((i : ℕ) : ℤ) + 1) + 1) := by
      split_ifs with h
      · simp [weightE]
      · have : ((i : ℕ) : ℤ) + 1 = N := by have := i.2; omega
        rw [this, hN, zero_mul]
    have t2 : (if h : 0 < (i : ℕ) then weightE (A ^ 2) m N ⟨i - 1, by omega⟩ i else 0)
        = balancedInt (A ^ 2) ((i : ℕ) : ℤ) * balancedInt (A ^ 2) (m - ((i : ℕ) : ℤ) + 1) := by
      split_ifs with h
      · have : (i : ℕ) = i - 1 + 1 := by omega
        simp [weightE, ← this]
      · have : (i : ℕ) = 0 := by omega
        rw [this]; simp [balancedInt_zero]
    rw [t1, t2, balancedInt_rec _ hq]
    simp only [Pi.pow_apply, ← Units.val_pow_eq_pow_val, u_sq_zpow, u_zpow_sq, inv_zpow', mul_neg]
  · rw [if_neg hij, if_neg hij, sub_zero]
    have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    have t1 : (if h : (j : ℕ) + 1 < N then weightE (A ^ 2) m N i ⟨j + 1, h⟩ else 0) = 0 := by
      split_ifs with h
      · rw [weightE_apply, if_neg (by simp only; omega)]
      · rfl
    have t2 : (if h : 0 < (i : ℕ) then weightE (A ^ 2) m N ⟨i - 1, by omega⟩ j else 0) = 0 := by
      split_ifs with h
      · rw [weightE_apply, if_neg (by simp only; omega)]
      · rfl
    rw [t1, t2]; simp

lemma blockB_mul_weightKHalf (A : kˣ) (N n : ℕ) (hA : A ^ N = 1) :
    blockB N n * weightKHalf A n N
      = (((A ^ 2)⁻¹ : kˣ) : k) • (weightKHalf A (-(n : ℤ) - 2) N * blockB N n) := by
  ext i j
  simp only [weightKHalf, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    smul_eq_mul, blockB_apply]
  split_ifs with h
  · have e : (A ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) : kˣ)
        = (A ^ 2)⁻¹ * A ^ (-(n : ℤ) - 2 - 2 * ((i : ℕ) : ℤ)) := by
      rw [u_sq_inv_mul]
      apply u_zpow_eq A N hA _ _ 2
      omega
    rw [e, Units.val_mul]; ring
  · simp

lemma blockB_weightF_comm (N n : ℕ) (hn : n + 2 ≤ N) :
    blockB (k := k) N n * weightF N = weightF N * blockB N n := by
  ext i j
  rw [mul_weightF_apply, weightF_mul_apply]
  simp only [blockB_apply]
  have hi := i.2
  have hj := j.2
  split_ifs <;> first | rfl | (exfalso; omega)

lemma weightKHalf_mul_inv (A : kˣ) (m : ℤ) (N : ℕ) :
    weightKHalf A m N * weightKHalf A⁻¹ m N = 1 := by
  simp only [weightKHalf, Matrix.diagonal_mul_diagonal, ← Units.val_mul, inv_zpow,
    mul_inv_cancel, Units.val_one]
  exact Matrix.diagonal_one

lemma weightKHalf_inv_mul (A : kˣ) (m : ℤ) (N : ℕ) :
    weightKHalf A⁻¹ m N * weightKHalf A m N = 1 := by
  simp only [weightKHalf, Matrix.diagonal_mul_diagonal, ← Units.val_mul, inv_zpow,
    inv_mul_cancel, Units.val_one]
  exact Matrix.diagonal_one

lemma weightKHalf_pow (A : kˣ) (m : ℤ) (N : ℕ) (hA : A ^ N = 1) :
    weightKHalf A m N ^ N = 1 := by
  have e : ∀ x : ℤ, ((A ^ x : kˣ) : k) ^ N = 1 := by
    intro x
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hA, one_zpow, Units.val_one]
  rw [weightKHalf, Matrix.diagonal_pow]
  have : ((fun i : Fin N => ((A ^ (m - 2 * ((i : ℕ) : ℤ)) : kˣ) : k)) ^ N) = fun _ => 1 := by
    funext i
    exact e _
  rw [this]
  exact Matrix.diagonal_one

lemma fromBlocks_diag_pow {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : Matrix α α k) (Q : Matrix β β k) (n : ℕ) :
    fromBlocks P 0 0 Q ^ n = fromBlocks (P ^ n) 0 0 (Q ^ n) := by
  induction n with
  | zero => simp only [pow_zero, fromBlocks_one]
  | succ n ih =>
    rw [pow_succ, ih, fromBlocks_multiply, pow_succ, pow_succ]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

lemma fromBlocks_sub' {α β : Type*} (P P' : Matrix α α k) (Q Q' : Matrix α β k)
    (R R' : Matrix β α k) (S S' : Matrix β β k) :
    fromBlocks P Q R S - fromBlocks P' Q' R' S' = fromBlocks (P - P') (Q - Q') (R - R') (S - S') := by
  ext (i | i) (j | j) <;> rfl

/-- The images of the four generators. -/
def genMap {ι : Type*} (e f h h' : Matrix ι ι k) : HalfLetter → Matrix ι ι k
  | .E => e
  | .F => f
  | .kHalf => h
  | .kHalfInv => h'

lemma genMap_rel {ι : Type*} [Fintype ι] [DecidableEq ι] (q : kˣ) (N : ℕ)
    (e f h h' : Matrix ι ι k)
    (h1 : h * h' = 1) (h2 : h' * h = 1)
    (h3 : e * h = ((q⁻¹ : kˣ) : k) • (h * e))
    (h4 : f * h = (q : k) • (h * f))
    (h5 : ((q : k) - ((q⁻¹ : kˣ) : k)) • (e * f - f * e) = h ^ 2 - h' ^ 2)
    (h6 : e ^ N = 0) (h7 : f ^ N = 0) (h8 : h ^ N = 1) :
    ∀ ⦃x y : FreeAlgebra k HalfLetter⦄, SmallRel q N x y →
      FreeAlgebra.lift k (genMap e f h h') x = FreeAlgebra.lift k (genMap e f h h') y := by
  intro x y r
  cases r with
  | half hr =>
    cases hr <;>
      simp only [map_mul, map_one, map_sub, map_smul, map_pow, FreeAlgebra.lift_ι_apply, genMap]
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  | E_pow => simpa only [map_pow, map_zero, FreeAlgebra.lift_ι_apply, genMap] using h6
  | F_pow => simpa only [map_pow, map_zero, FreeAlgebra.lift_ι_apply, genMap] using h7
  | kHalf_pow => simpa only [map_pow, map_one, FreeAlgebra.lift_ι_apply, genMap] using h8

theorem matrixRep_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] (q : kˣ) (N : ℕ)
    (e f h h' : Matrix ι ι k)
    (h1 : h * h' = 1) (h2 : h' * h = 1)
    (h3 : e * h = ((q⁻¹ : kˣ) : k) • (h * e))
    (h4 : f * h = (q : k) • (h * f))
    (h5 : ((q : k) - ((q⁻¹ : kˣ) : k)) • (e * f - f * e) = h ^ 2 - h' ^ 2)
    (h6 : e ^ N = 0) (h7 : f ^ N = 0) (h8 : h ^ N = 1) :
    Nonempty (MatrixRep q N ι e f h) :=
  ⟨⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (genMap e f h h'),
      genMap_rel q N e f h h' h1 h2 h3 h4 h5 h6 h7 h8⟩,
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _),
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩⟩

lemma weightF_pow (N : ℕ) : weightF (k := k) N ^ N = 0 := by
  apply pow_eq_zero_of_rank _ (fun i : Fin N => N - 1 - (i : ℕ)) N
  · intro i
    have := i.2
    omega
  · intro i j hij
    rw [weightF_apply] at hij
    split_ifs at hij with h
    · have := i.2
      show N - 1 - (i : ℕ) < N - 1 - (j : ℕ)
      omega
    · exact absurd rfl hij

/-- The rank function for `projE`: `E` strictly lowers it, and it takes values below `N`. -/
def rankE (N n : ℕ) : Fin N ⊕ Fin N → ℕ
  | .inl i => if (i : ℕ) + n + 2 ≤ N then i else i + n + 1 - N
  | .inr j => if (j : ℕ) ≤ n then N - n - 1 + j else j

lemma projE_pow (A : kˣ) (N n : ℕ) (hA : A ^ N = 1)
    (hq : ((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k) ≠ 0) (hn : n + 2 ≤ N) :
    projE (A ^ 2) N n ^ N = 0 := by
  have hN : balancedInt (A ^ 2) (-(N : ℤ)) = (0 : k) :=
    balancedInt_eq_zero _ hq _
      (by rw [zpow_neg, zpow_natCast, ← pow_mul, mul_comm, pow_mul, hA, one_pow, inv_one])
  apply pow_eq_zero_of_rank _ (rankE N n) N
  · rintro (i | j)
    · have := i.2
      simp only [rankE]
      split_ifs <;> omega
    · have := j.2
      simp only [rankE]
      split_ifs <;> omega
  · rintro (a | a) (b | b) hab
    · rw [projE_eq, fromBlocks_apply₁₁, weightE_apply] at hab
      split_ifs at hab with h
      · simp only [rankE]
        by_cases hb : (b : ℕ) + n + 1 = N
        · exfalso
          apply hab
          have e : -(n : ℤ) - 2 - ((b : ℕ) : ℤ) + 1 = -(N : ℤ) := by omega
          rw [e, hN, mul_zero]
        · split_ifs <;> omega
      · exact absurd rfl hab
    · rw [projE_eq, fromBlocks_apply₁₂, blockB_apply] at hab
      split_ifs at hab with h
      · simp only [rankE]
        split_ifs <;> omega
      · exact absurd rfl hab
    · rw [projE_eq, fromBlocks_apply₂₁] at hab
      exact absurd rfl hab
    · rw [projE_eq, fromBlocks_apply₂₂, weightE_apply] at hab
      split_ifs at hab with h
      · simp only [rankE]
        by_cases hb : (b : ℕ) = n + 1
        · exfalso
          apply hab
          have e : (n : ℤ) - ((b : ℕ) : ℤ) + 1 = 0 := by omega
          rw [e, balancedInt_zero, mul_zero]
        · split_ifs <;> omega
      · exact absurd rfl hab

theorem projectiveRep_nonempty (A : kˣ) (N n : ℕ) (hA : A ^ N = 1)
    (hq : ((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k) ≠ 0) (hn : n + 2 ≤ N) :
    Nonempty (ProjectiveRep A N n) := by
  have hN : balancedInt (A ^ 2) (N : ℤ) = (0 : k) :=
    balancedInt_eq_zero _ hq _ (by rw [zpow_natCast, ← pow_mul, mul_comm, pow_mul, hA, one_pow])
  refine matrixRep_nonempty (A ^ 2) N _ _ _
    (fromBlocks (weightKHalf A⁻¹ (-(n : ℤ) - 2) N) 0 0 (weightKHalf A⁻¹ n N))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, weightKHalf_mul_inv,
      fromBlocks_one]
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, weightKHalf_inv_mul,
      fromBlocks_one]
  · rw [projE_eq, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero]
    rw [weightE_mul_weightKHalf, weightE_mul_weightKHalf, blockB_mul_weightKHalf A N n hA]
  · rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero]
    rw [weightF_mul_weightKHalf, weightF_mul_weightKHalf]
  · rw [projE_eq, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_sub', fromBlocks_smul,
      fromBlocks_diag_pow, fromBlocks_diag_pow, fromBlocks_sub']
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero, sub_self]
    rw [weightE_weightF_comm A _ N hq hN, weightE_weightF_comm A _ N hq hN,
      blockB_weightF_comm N n hn, sub_self, smul_zero]
  · exact projE_pow A N n hA hq hn
  · rw [fromBlocks_diag_pow, weightF_pow, fromBlocks_zero]
  · rw [fromBlocks_diag_pow, weightKHalf_pow A _ N hA, weightKHalf_pow A _ N hA, fromBlocks_one]

end General

section Cplx

lemma exists_sqrt (a : ℝ) (ha : 0 ≤ a) : ∃ s : ℝ, 0 ≤ s ∧ s * s = a := by
  have h0 : (0 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ x * x ≤ a} := ⟨le_refl 0, by simpa using ha⟩
  have hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ x * x ≤ a} := ⟨a + 1, fun x hx => by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [hx.1, hx.2]⟩
  have hlub := Real.isLUB_sSup ⟨0, h0⟩ hbdd
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = sSup {x : ℝ | 0 ≤ x ∧ x * x ≤ a} := ⟨_, rfl⟩
  rw [← hs] at hlub
  have hs0 : 0 ≤ s := hlub.1 h0
  refine ⟨s, hs0, ?_⟩
  rcases lt_trichotomy (s * s) a with hlt | heq | hgt
  · exfalso
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (a - s * s) / (2 * s + 1) := ⟨_, rfl⟩
    have hd0 : 0 < d := by
      rw [hd]
      exact div_pos (by linarith) (by linarith)
    have hdm : d * (2 * s + 1) = a - s * s := by
      rw [hd]
      exact div_mul_cancel₀ _ (by linarith)
    have hε0 : 0 < min 1 d := lt_min one_pos hd0
    have hε1 : min 1 d ≤ 1 := min_le_left _ _
    have hεd : min 1 d ≤ d := min_le_right _ _
    have hmem : s + min 1 d ∈ {x : ℝ | 0 ≤ x ∧ x * x ≤ a} := by
      refine ⟨by linarith, ?_⟩
      have h1 : min 1 d * (2 * s + 1) ≤ d * (2 * s + 1) :=
        mul_le_mul_of_nonneg_right hεd (by linarith)
      nlinarith
    have := hlub.1 hmem
    linarith
  · exact heq
  · exfalso
    have hspos : 0 < s := by
      rcases hs0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hgt
        simp only [mul_zero] at hgt
        linarith
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (s * s - a) / (2 * s) := ⟨_, rfl⟩
    have hε0 : 0 < ε := by
      rw [hε]
      exact div_pos (by linarith) (by linarith)
    have hεs : ε * (2 * s) = s * s - a := by
      rw [hε]
      exact div_mul_cancel₀ _ (by linarith)
    have hεle : ε ≤ s := by
      by_contra h
      rw [not_le] at h
      nlinarith
    have hub : s - ε ∈ upperBounds {x : ℝ | 0 ≤ x ∧ x * x ≤ a} := by
      intro x hx
      by_contra hlt
      rw [not_le] at hlt
      have h3 := mul_pos (sub_pos.mpr hlt) (by linarith [hx.1] : 0 < x + (s - ε))
      nlinarith [hx.1, hx.2, sq_nonneg ε]
    have := hlub.2 hub
    linarith

theorem exists_root_cyclotomic_five : ∃ z : ℂ, z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
  obtain ⟨s, hs0, hs⟩ := exists_sqrt 5 (by norm_num)
  obtain ⟨t, _, ht⟩ := exists_sqrt ((5 + s) / 2) (by linarith)
  have hs' : (s : ℂ) * s = 5 := by exact_mod_cast hs
  have ht' : (t : ℂ) * t = (5 + s) / 2 := by exact_mod_cast ht
  have h1 : (((s : ℂ) - 1) / 4 + (t : ℂ) / 2 * Complex.I) ^ 2
      - (((s : ℂ) - 1) / 2) * (((s : ℂ) - 1) / 4 + (t : ℂ) / 2 * Complex.I) + 1 = 0 := by
    linear_combination ((t : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4) * ht' - (1 / 16) * hs'
  have h2 : (((s : ℂ) - 1) / 2) ^ 2 + (((s : ℂ) - 1) / 2) - 1 = 0 := by
    linear_combination (1 / 4) * hs'
  refine ⟨((s : ℂ) - 1) / 4 + (t : ℂ) / 2 * Complex.I, ?_⟩
  linear_combination ((((s : ℂ) - 1) / 4 + (t : ℂ) / 2 * Complex.I) ^ 2
    + (1 + ((s : ℂ) - 1) / 2) * (((s : ℂ) - 1) / 4 + (t : ℂ) / 2 * Complex.I) + 1) * h1
    + (((s : ℂ) - 1) / 4 + (t : ℂ) / 2 * Complex.I) ^ 2 * h2

theorem exists_primitiveRoot_five : ∃ z : ℂ, IsPrimitiveRoot z 5 := by
  obtain ⟨z, hz⟩ := exists_root_cyclotomic_five
  have h5 : z ^ 5 = 1 := by linear_combination (z - 1) * hz
  have hne : z ≠ 1 := by
    rintro rfl
    norm_num at hz
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact ⟨z, (orderOf_eq_prime h5 hne) ▸ IsPrimitiveRoot.orderOf z⟩

end Cplx

/-- `ProjectiveRep` has a term with `n ≥ 1`: over `ℂ`, at a primitive fifth root of unity `A`,
`N = 5`, `n = 1`. Which primitive fifth root is not pinned. Oddness, primitivity, `5 ≤ N` and
`1 ≤ n` are met by the witness and not used by the definition; nothing is said on projectivity,
indecomposability or uniqueness. -/
theorem exists_projectiveRep_five_one :
    ∃ (A : ℂˣ) (N n : ℕ), IsPrimitiveRoot (A : ℂ) N ∧ Odd N ∧ 5 ≤ N ∧ 1 ≤ n ∧ n + 2 ≤ N ∧
      Nonempty (QuantumSl2.ProjectiveRep A N n) := by
  obtain ⟨z, hz⟩ := exists_primitiveRoot_five
  have hz0 : z ≠ 0 := hz.ne_zero (by norm_num)
  have hA : (Units.mk0 z hz0) ^ 5 = 1 := Units.ext (by simpa using hz.pow_eq_one)
  refine ⟨Units.mk0 z hz0, 5, 1, hz, ⟨2, by norm_num⟩, le_refl 5, le_refl 1, by norm_num, ?_⟩
  apply projectiveRep_nonempty _ 5 1 hA _ (by norm_num)
  intro h
  have h' : z ^ 2 - (z ^ 2)⁻¹ = 0 := by simpa using h
  have h4 : z ^ 4 = 1 := by
    field_simp at h'
    linear_combination h'
  have h5 := (hz.pow_eq_one_iff_dvd 4).mp h4
  omega

end SlTwoRootOfUnity.ProjectiveRepAtFive

end
