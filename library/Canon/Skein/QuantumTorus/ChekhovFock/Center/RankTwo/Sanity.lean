import Canon.Skein.QuantumTorus.ChekhovFock.Center.RankTwo
import Canon.Skein.QuantumTorus.ChekhovFock.Center.RankTwo.Widening.Agreement
import Canon.RingTheory.QuantumTorus.Domain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel

noncomputable section

open Set LinearMap.BilinForm

namespace ChekhovFockCenterSanity

variable {R : Type*} [CommRing R]

section Helpers

variable {E : Type*} [AddCommGroup E]

/-- `Z_a Z_b = ω^{(a,b)} Z_{a+b}`. -/
theorem monomial_mul (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (a b : E) :
    QuantumTorus.monomial R ω B a * QuantumTorus.monomial R ω B b =
      ((ω ^ B a b : Rˣ) : R) • QuantumTorus.monomial R ω B (a + b) := by
  have h := RingQuot.mkAlgHom_rel R (s := fun x y : FreeAlgebra R E =>
    (∃ a b, x = .ι R a * .ι R b ∧ y = algebraMap R _ ↑(ω ^ B a b) * .ι R (a + b)) ∨
      (x = .ι R 0 ∧ y = 1)) (Or.inl ⟨a, b, rfl, rfl⟩)
  rw [map_mul, map_mul, AlgHom.commutes] at h
  rw [Algebra.smul_def]
  exact h

/-- `Z_0 = 1`. -/
theorem monomial_zero (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) :
    QuantumTorus.monomial R ω B 0 = 1 :=
  (RingQuot.mkAlgHom_rel R (s := fun x y : FreeAlgebra R E =>
    (∃ a b, x = .ι R a * .ι R b ∧ y = algebraMap R _ ↑(ω ^ B a b) * .ι R (a + b)) ∨
      (x = .ι R 0 ∧ y = 1)) (Or.inr ⟨rfl, rfl⟩)).trans (map_one _)

/-- `map f (Z_a) = Z_{f a}`. -/
theorem map_monomial {F : Type*} [AddCommGroup F] {ω ω' : Rˣ} {B : LinearMap.BilinForm ℤ E}
    {B' : LinearMap.BilinForm ℤ F} (f : E →+ F) (hf : ∀ a b, ω' ^ B' (f a) (f b) = ω ^ B a b)
    (a : E) : QuantumTorus.map f hf (QuantumTorus.monomial R ω B a) =
      QuantumTorus.monomial R ω' B' (f a) := by
  simp only [QuantumTorus.map, QuantumTorus.monomial, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

end Helpers

section RankTwo

open QuantumTorus

/-- Test (Korinman): `XY = qYX` in `W_q`, `X = Z_{(1,0)}`, `Y = Z_{(0,1)}`.
Catalogue: qt-con-the-quantum-torus-wq-its-involution-and-eigenspace-decomposi. -/
theorem rankTwo_rel (q : Rˣ) :
    (monomial R q rankTwoForm ![1, 0] * monomial R q rankTwoForm ![0, 1] : RankTwo R q) =
      (q : R) • (monomial R q rankTwoForm ![0, 1] * monomial R q rankTwoForm ![1, 0]) := by
  rw [monomial_mul, monomial_mul, smul_smul, add_comm (![0, 1] : Fin 2 → ℤ)]
  congr 1
  simp [rankTwoForm]

/-- Characterisation: `Θ(X) = X^{-1}`, i.e. `Θ(X) X = 1`.
Catalogue: qt-con-the-quantum-torus-wq-its-involution-and-eigenspace-decomposi. -/
theorem rankTwoInvolution_mul_self (q : Rˣ) :
    rankTwoInvolution R q (monomial R q rankTwoForm ![1, 0]) * monomial R q rankTwoForm ![1, 0] =
      1 := by
  rw [rankTwoInvolution, map_monomial, monomial_mul, AddMonoidHom.neg_apply,
    AddMonoidHom.id_apply, neg_add_cancel, monomial_zero,
    show rankTwoForm (-![1, 0]) ![1, 0] = 0 by simp [rankTwoForm], zpow_zero, Units.val_one,
    one_smul]

/-- Degenerate: `1 ∈ W_q^+`.
Catalogue: qt-con-the-quantum-torus-wq-its-involution-and-eigenspace-decomposi. -/
theorem one_mem_rankTwoEven (q : Rˣ) : (1 : RankTwo R q) ∈ rankTwoEven R q := by
  simp [rankTwoEven]

/-- Characterisation: `X - Θ(X) = X - X^{-1} ∈ W_q^-`.
Catalogue: qt-con-the-quantum-torus-wq-its-involution-and-eigenspace-decomposi. -/
theorem sub_mem_rankTwoOdd (q : Rˣ) :
    monomial R q rankTwoForm ![1, 0] - rankTwoInvolution R q (monomial R q rankTwoForm ![1, 0]) ∈
      rankTwoOdd R q := by
  simp only [rankTwoOdd, LinearMap.mem_ker, LinearMap.add_apply, AlgHom.toLinearMap_apply,
    LinearMap.id_apply, map_sub, rankTwoInvolution, map_monomial, AddMonoidHom.neg_apply,
    AddMonoidHom.id_apply, neg_neg]
  abel

/-- `Θ ∘ Θ = id`. -/
theorem rankTwoInvolution_involutive (q : Rˣ) :
    Function.Involutive (rankTwoInvolution R q) :=
  QuantumTorus.rankTwoInvolution_involutive R q

/-- `Θ(Y) = Y^{-1}`, i.e. `Θ(Y) Y = 1`. -/
theorem rankTwoInvolution_mul_self_snd (q : Rˣ) :
    rankTwoInvolution R q (monomial R q rankTwoForm ![0, 1]) * monomial R q rankTwoForm ![0, 1] =
      1 := by
  rw [rankTwoInvolution_monomial, rankTwo_monomial_mul, neg_add_cancel, rankTwo_monomial_zero,
    show rankTwoForm (-![0, 1]) ![0, 1] = 0 by simp [rankTwoForm], zpow_zero, Units.val_one,
    one_smul]

/-- `X + Θ(X) = X + X^{-1} ∈ W_q^+`. -/
theorem add_mem_rankTwoEven (q : Rˣ) :
    monomial R q rankTwoForm ![1, 0] + rankTwoInvolution R q (monomial R q rankTwoForm ![1, 0]) ∈
      rankTwoEven R q := by
  rw [mem_rankTwoEven_iff, map_add, QuantumTorus.rankTwoInvolution_involutive R q, add_comm]

/-- The eigenspace decomposition `W_q = W_q^+ ⊕ W_q^-` when `2` is invertible in `R`. -/
theorem isCompl_rankTwoEven_rankTwoOdd (q : Rˣ) (h2 : IsUnit (2 : R)) :
    IsCompl (rankTwoEven R q) (rankTwoOdd R q) :=
  QuantumTorus.isCompl_rankTwoEven_rankTwoOdd R q h2

/-- Degenerate case: when `2 = 0` in `R` the two eigenspaces coincide, so the decomposition needs
`2` invertible. -/
theorem rankTwoEven_eq_rankTwoOdd_of_two_eq_zero (q : Rˣ) (h2 : (2 : R) = 0) :
    rankTwoEven R q = rankTwoOdd R q :=
  QuantumTorus.rankTwoEven_eq_rankTwoOdd_of_two_eq_zero R q h2

/-- The coefficient of `Z_b` in `Z_a` over the rationals. -/
theorem repr_monomial (q : ℚˣ) (a b : Fin 2 → ℤ) :
    (basis (R := ℚ) q rankTwoForm).repr (monomial ℚ q rankTwoForm a) b =
      Finsupp.single a (1 : ℚ) b := by
  have hb : monomial ℚ q rankTwoForm a = basis (R := ℚ) q rankTwoForm a := by
    rw [basis, Module.Basis.coe_mk]
  rw [hb, Module.Basis.repr_self]

/-- Non-example: over the rationals `X` is not fixed by `Θ`: `X ∉ W_q^+`. -/
theorem monomial_not_mem_rankTwoEven (q : ℚˣ) :
    monomial ℚ q rankTwoForm ![1, 0] ∉ rankTwoEven ℚ q := by
  rw [mem_rankTwoEven_iff, rankTwoInvolution_monomial]
  intro h
  have h3 := congrArg (fun z => (basis (R := ℚ) q rankTwoForm).repr z ![1, 0]) h
  simp only [repr_monomial] at h3
  norm_num [Finsupp.single_apply] at h3

/-- Non-example: over the rationals `X` is not negated by `Θ`: `X ∉ W_q^-`. -/
theorem monomial_not_mem_rankTwoOdd (q : ℚˣ) :
    monomial ℚ q rankTwoForm ![1, 0] ∉ rankTwoOdd ℚ q := by
  rw [mem_rankTwoOdd_iff, rankTwoInvolution_monomial]
  intro h
  have h3 := congrArg (fun z => (basis (R := ℚ) q rankTwoForm).repr z ![1, 0]) h
  simp only [repr_monomial, map_neg, Finsupp.neg_apply] at h3
  norm_num [Finsupp.single_apply] at h3

/-- Non-example: over the rationals the unit is not in `W_q^-`. -/
theorem one_not_mem_rankTwoOdd (q : ℚˣ) : (1 : RankTwo ℚ q) ∉ rankTwoOdd ℚ q := by
  rw [mem_rankTwoOdd_iff, map_one]
  intro h
  have : Nontrivial (RankTwo ℚ q) := nontrivial_of_nontrivial
  have h3 : (2 : ℚ) • (1 : RankTwo ℚ q) = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel 1
  have h4 := congrArg (fun z => (2 : ℚ)⁻¹ • z) h3
  simp [smul_smul] at h4

/-- `X + X⁻¹ ∈ W_q^+`, with the inverse `X⁻¹ = Z_{(-1,0)}` written out. -/
theorem monomial_add_inv_mem_rankTwoEven (q : Rˣ) :
    monomial R q rankTwoForm ![1, 0] + monomial R q rankTwoForm ![-1, 0] ∈ rankTwoEven R q := by
  rw [mem_rankTwoEven_iff, map_add, rankTwoInvolution_monomial, rankTwoInvolution_monomial,
    show (-![1, 0] : Fin 2 → ℤ) = ![-1, 0] by simp,
    show (-![-1, 0] : Fin 2 → ℤ) = ![1, 0] by simp, add_comm]

/-- `X - X⁻¹ ∈ W_q^-`, with the inverse `X⁻¹ = Z_{(-1,0)}` written out. -/
theorem monomial_sub_inv_mem_rankTwoOdd (q : Rˣ) :
    monomial R q rankTwoForm ![1, 0] - monomial R q rankTwoForm ![-1, 0] ∈ rankTwoOdd R q := by
  rw [mem_rankTwoOdd_iff, map_sub, rankTwoInvolution_monomial, rankTwoInvolution_monomial,
    show (-![1, 0] : Fin 2 → ℤ) = ![-1, 0] by simp,
    show (-![-1, 0] : Fin 2 → ℤ) = ![1, 0] by simp, neg_sub]

/-- `XY + X⁻¹Y⁻¹ ∈ W_q^+`, where `X⁻¹Y⁻¹ = q Z_{(-1,-1)}` by the relation `XY = qYX`. -/
theorem mul_add_smul_mem_rankTwoEven (q : Rˣ) :
    monomial R q rankTwoForm ![1, 0] * monomial R q rankTwoForm ![0, 1] +
      (q : R) • monomial R q rankTwoForm ![-1, -1] ∈ rankTwoEven R q := by
  rw [mem_rankTwoEven_iff, rankTwo_monomial_mul, map_add, map_smul, map_smul,
    rankTwoInvolution_monomial, rankTwoInvolution_monomial,
    show (![1, 0] + ![0, 1] : Fin 2 → ℤ) = ![1, 1] by simp,
    show (-![1, 1] : Fin 2 → ℤ) = ![-1, -1] by simp,
    show (-![-1, -1] : Fin 2 → ℤ) = ![1, 1] by simp,
    show rankTwoForm ![1, 0] ![0, 1] = 1 by simp [rankTwoForm], zpow_one, add_comm]

/-- `XY - X⁻¹Y⁻¹ ∈ W_q^-`, where `X⁻¹Y⁻¹ = q Z_{(-1,-1)}` by the relation `XY = qYX`. -/
theorem mul_sub_smul_mem_rankTwoOdd (q : Rˣ) :
    monomial R q rankTwoForm ![1, 0] * monomial R q rankTwoForm ![0, 1] -
      (q : R) • monomial R q rankTwoForm ![-1, -1] ∈ rankTwoOdd R q := by
  rw [mem_rankTwoOdd_iff, rankTwo_monomial_mul, map_sub, map_smul, map_smul,
    rankTwoInvolution_monomial, rankTwoInvolution_monomial,
    show (![1, 0] + ![0, 1] : Fin 2 → ℤ) = ![1, 1] by simp,
    show (-![1, 1] : Fin 2 → ℤ) = ![-1, -1] by simp,
    show (-![-1, -1] : Fin 2 → ℤ) = ![1, 1] by simp,
    show rankTwoForm ![1, 0] ![0, 1] = 1 by simp [rankTwoForm], zpow_one, neg_sub]

end RankTwo

end ChekhovFockCenterSanity
