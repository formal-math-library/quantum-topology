import Canon.Lemmas.QuantumGroup.Sl2BraidingThree
import Canon.Published3.QuantumGroup.RMatrixTerm
import Canon.QuantumGroup.RMatrixBraiding

/-!
# Tests of the terms of the braiding along a simple root

The braiding of two modules given by the universal R-matrix is the sum of the terms on the vectors
for which only one simple root contributes. The first terms are written out, the terms vanish when
the power of `E_i` or of `F_i` does, and the terms of the tensors of weight vectors of the modules
of quantum `sl₂` of the dimensions two and three are computed.
-/

namespace Published3

open scoped TensorProduct
open _root_.QuantumGroup

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : CartanDatum ι} {k : Type*} [Field k] {s : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V] [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W] {x y : ι → ℤ}

/-- Property. Let `c` be the braiding of `V` and `W` given by the universal R-matrix, and let the
other `E_j` kill all the vectors `E_i ^ n v`, as always for quantum `sl₂`. Then `c (v ⊗ w)` is the
sum of the terms for `n < N`, for any `N` with `E_i ^ N v = 0`. -/
theorem sum_rMatrixTerm {c : V ⊗[k] W →ₗ[k] W ⊗[k] V} (hc : IsRMatrixBraiding C s c) (i : ι)
    (v : weightSpace (s ^ C.index) (RootDatum.rootLattice C) V (C.weight x))
    (w : weightSpace (s ^ C.index) (RootDatum.rootLattice C) W (C.weight y))
    (hv : ∀ j, j ≠ i → ∀ n : ℕ, Uq.E k (s ^ C.index) (RootDatum.rootLattice C) j •
      Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ n • (v : V) = 0) (N : ℕ)
    (hN : Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ N • (v : V) = 0) :
    ∑ n ∈ Finset.range N, rMatrixTerm C s i v w n = c ((v : V) ⊗ₜ[k] (w : W)) := by
  rw [hc.2.2.2.2.2.2 i x y v w N v.2 hv hN w.2, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, TensorProduct.comm_tmul]
  rfl

/-- Property. The term for `n = 0` is the flip after the factor `R₀`: `q ^ (x, y)` times `w ⊗ v`. -/
theorem rMatrixTerm_zero (i : ι)
    (v : weightSpace (s ^ C.index) (RootDatum.rootLattice C) V (C.weight x))
    (w : weightSpace (s ^ C.index) (RootDatum.rootLattice C) W (C.weight y)) :
    rMatrixTerm C s i v w 0 =
      ((s ^ C.scaledWeightForm x y : kˣ) : k) • (w : W) ⊗ₜ[k] (v : V) := by
  simp [rMatrixTerm, qFactorial]

/-- Property. The term for `n = 1` is `(q_i - q_i⁻¹) q ^ (x + α_i, y - α_i)` times
`F_i w ⊗ E_i v`. -/
theorem rMatrixTerm_one (i : ι)
    (v : weightSpace (s ^ C.index) (RootDatum.rootLattice C) V (C.weight x))
    (w : weightSpace (s ^ C.index) (RootDatum.rootLattice C) W (C.weight y)) :
    rMatrixTerm C s i v w 1 =
      (((((s ^ C.index) ^ C.d i : kˣ) : k) - (((s ^ C.index) ^ C.d i)⁻¹ : kˣ)) *
          ((s ^ C.scaledWeightForm (x + C.simpleRoot i) (y - C.simpleRoot i) : kˣ) : k)) •
        (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i • (w : W)) ⊗ₜ[k]
          (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i • (v : V)) := by
  simp [rMatrixTerm, qFactorial, qInt_one]

/-- Degenerate case. The term vanishes as soon as `E_i ^ n v` does: the series is a finite sum. -/
theorem rMatrixTerm_eq_zero (i : ι)
    (v : weightSpace (s ^ C.index) (RootDatum.rootLattice C) V (C.weight x))
    (w : weightSpace (s ^ C.index) (RootDatum.rootLattice C) W (C.weight y)) {n : ℕ}
    (h : Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ n • (v : V) = 0) :
    rMatrixTerm C s i v w n = 0 := by
  simp [rMatrixTerm, h]

end General

section SlTwo

variable {k : Type*} [Field k] (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)

/-- For quantum `sl₂` at `q = s ^ 2` the parameter of the simple root is `q` itself. -/
theorem slTwo_parameter : (s ^ Sl2Braiding.datum.index) ^ Sl2Braiding.datum.d () = s ^ 2 := by
  rw [Sl2Braiding.index_datum]
  exact pow_one _

/-- Value. For quantum `sl₂` at `q = s ^ 2` and its module with the basis `e₀`, `e₁`, where
`E e₁ = e₀` and `F e₀ = e₁`, the term for `n = 1` at `e₁ ⊗ e₀` is `s⁻¹ (q - q⁻¹)` times
`e₁ ⊗ e₀`. -/
theorem rMatrixTerm_doublet :
    rMatrixTerm Sl2Braiding.datum s ()
        ⟨Sl2Braiding.e s hs 1, Sl2Braiding.e_one_mem_weightSpace s hs⟩
        ⟨Sl2Braiding.e s hs 0, Sl2Braiding.e_zero_mem_weightSpace s hs⟩ 1 =
      ((s : k)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹)) •
        Sl2Braiding.e s hs 1 ⊗ₜ[k] Sl2Braiding.e s hs 0 := by
  rw [rMatrixTerm_one, Sl2Braiding.scaledWeightForm_datum, Sl2Braiding.E_smul_e_one,
    Sl2Braiding.F_smul_e_zero]
  refine congrArg (· • _) ?_
  rw [slTwo_parameter, mul_comm]
  simp [CartanDatum.simpleRoot, CartanDatum.rankOne]

/-- Non-example. The order of the vectors matters: with the same module, the term for `n = 1` at
`e₀ ⊗ e₁` is zero, while the one at `e₁ ⊗ e₀` is not. -/
theorem rMatrixTerm_doublet_ne :
    rMatrixTerm Sl2Braiding.datum s ()
        ⟨Sl2Braiding.e s hs 0, Sl2Braiding.e_zero_mem_weightSpace s hs⟩
        ⟨Sl2Braiding.e s hs 1, Sl2Braiding.e_one_mem_weightSpace s hs⟩ 1 = 0 ∧
      rMatrixTerm Sl2Braiding.datum s ()
        ⟨Sl2Braiding.e s hs 1, Sl2Braiding.e_one_mem_weightSpace s hs⟩
        ⟨Sl2Braiding.e s hs 0, Sl2Braiding.e_zero_mem_weightSpace s hs⟩ 1 ≠ 0 := by
  refine ⟨rMatrixTerm_eq_zero _ _ _ ?_, ?_⟩
  · rw [pow_one]
    exact Sl2Braiding.E_smul_e_zero
  · have h := val_pow_sub_inv_ne_zero hs two_pos
    rw [rMatrixTerm_doublet]
    refine smul_ne_zero (mul_ne_zero (inv_ne_zero s.ne_zero) ?_)
      (Sl2Braiding.e_tmul_e_ne_zero s hs 1 0)
    simpa using h

/-- Value. For the module of quantum `sl₂` with the basis `e₀`, `e₁`, `e₂`, where `E e₂ = e₁`,
`E e₁ = [2] e₀`, `F e₀ = e₁` and `F e₁ = [2] e₂`, the term for `n = 2` at `e₂ ⊗ e₀` is
`q⁻¹ (q - q⁻¹)² [2]` times `e₂ ⊗ e₀`. -/
theorem rMatrixTerm_triplet :
    rMatrixTerm Sl2Braiding.datum s ()
        ⟨Sl2BraidingThree.e s hs 2, Sl2BraidingThree.e_two_mem_weightSpace s hs⟩
        ⟨Sl2BraidingThree.e s hs 0, Sl2BraidingThree.e_zero_mem_weightSpace s hs⟩ 2 =
      (((s : k) ^ 2)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) ^ 2 * ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹)) •
        Sl2BraidingThree.e s hs 2 ⊗ₜ[k] Sl2BraidingThree.e s hs 0 := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  have h2 : (s : k) ^ 2 + ((s : k) ^ 2)⁻¹ ≠ 0 := Sl2BraidingThree.two_ne_zero s hs
  have hE : Uq.E k (s ^ Sl2Braiding.datum.index) (RootDatum.rootLattice Sl2Braiding.datum) () ^ 2 •
      Sl2BraidingThree.e s hs 2 = ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) • Sl2BraidingThree.e s hs 0 := by
    rw [pow_two, mul_smul, Sl2BraidingThree.E_smul_e_two, Sl2BraidingThree.E_smul_e_one]
  have hF : Uq.F k (s ^ Sl2Braiding.datum.index) (RootDatum.rootLattice Sl2Braiding.datum) () ^ 2 •
      Sl2BraidingThree.e s hs 0 = ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) • Sl2BraidingThree.e s hs 2 := by
    rw [pow_two, mul_smul, Sl2BraidingThree.F_smul_e_zero, Sl2BraidingThree.F_smul_e_one]
  have hq : qFactorial (s ^ 2) 2 = (s : k) ^ 2 + ((s : k) ^ 2)⁻¹ := by
    simp [qFactorial, Finset.prod_range_succ, qInt_one, one_add_one_eq_two, qInt_two]
  rw [rMatrixTerm]
  dsimp only
  rw [hE, hF, Sl2Braiding.scaledWeightForm_datum, slTwo_parameter, hq, TensorProduct.smul_tmul_smul,
    smul_smul]
  refine congrArg (· • _) ?_
  simp [CartanDatum.simpleRoot, CartanDatum.rankOne]
  field_simp

/-- Value. In the same module the vector `e₁` has the weight `0`, and the term for `n = 1` at
`e₁ ⊗ e₁` is `q⁻² (q - q⁻¹) [2]²` times `e₂ ⊗ e₀`: the factor `R₀` acts after `E ⊗ F`, on a tensor
of vectors of the weights `2` and `-2`. -/
theorem rMatrixTerm_triplet_one :
    rMatrixTerm Sl2Braiding.datum s ()
        ⟨Sl2BraidingThree.e s hs 1, Sl2BraidingThree.e_one_mem_weightSpace s hs⟩
        ⟨Sl2BraidingThree.e s hs 1, Sl2BraidingThree.e_one_mem_weightSpace s hs⟩ 1 =
      (((s : k) ^ 4)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) * ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) ^ 2) •
        Sl2BraidingThree.e s hs 2 ⊗ₜ[k] Sl2BraidingThree.e s hs 0 := by
  have h : (s ^ Sl2Braiding.datum.scaledWeightForm
      ((fun _ => 0) + Sl2Braiding.datum.simpleRoot ())
      ((fun _ => 0) - Sl2Braiding.datum.simpleRoot ()) : kˣ) = (s ^ 4)⁻¹ := by
    rw [Sl2Braiding.scaledWeightForm_datum]
    exact zpow_neg s 4
  rw [rMatrixTerm_one, h, Sl2BraidingThree.E_smul_e_one, Sl2BraidingThree.F_smul_e_one,
    TensorProduct.smul_tmul_smul, smul_smul, slTwo_parameter]
  refine congrArg (· • _) ?_
  push_cast
  ring

end SlTwo

end Published3
