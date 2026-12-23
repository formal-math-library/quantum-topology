import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanElements
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.HighestVector.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootRepresentation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Trace

/-!
# Quantum traces on the extension to series in a square root

The quantum trace `x ↦ tr (ρ (K_{-2ρ} x))` of a representation of `U_ℏ` extends to `U_√ℏ`. In a
lattice representation its value at `K γ` is the sum over the weights `μ` of the basis of
`v ^ (μ | γ - 2ρ)`, with `v = exp (t ^ 2 / 2)`.

## Main definitions

* `Canon.FormalQuantumGroup.MatrixRep.rootTrace`: the quantum trace on `U_√ℏ`.
* `Canon.FormalQuantumGroup.rootHalfParameter`: the parameter `v`.

## Main statements

* `Canon.FormalQuantumGroup.MatrixRep.rootTrace_rootLeg`: it extends the trace on `U_ℏ`.
* `Canon.FormalQuantumGroup.LatticeRep.rootTrace_K`: the values at the `K γ`.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] {k : Type*} [Field k] [Algebra ℚ k] {D : CartanDatum I}
  {d : I → kˣ} {w : List I} {n : ℕ}

variable (k) in
/-- The parameter `v = exp (ℏ / 2)` in series in `t = √ℏ`. -/
def rootHalfParameter : (PowerSeries k)ˣ :=
  Units.map (HAdic.squareParameter (k := k) (A := k)).toRingHom.toMonoidHom
    (QuantumGroup.formalExp (algebraMap ℚ k (1 / 2)))

/-- A power of the parameter is the exponential of half the integer times `t ^ 2`. -/
theorem rootHalfParameter_zpow (m : ℤ) :
    ((rootHalfParameter k ^ m : (PowerSeries k)ˣ) : PowerSeries k) = HAdic.squareParameter (k := k)
      (QuantumGroup.formalExp ((m : k) * algebraMap ℚ k (1 / 2)) : PowerSeries k) := by
  rw [rootHalfParameter, ← map_zpow, ← QuantumGroup.formalExp_intCast_mul]
  rfl

variable (D d w) in
/-- The balanced series gives `K_{-2ρ}`. -/
theorem mk_balancedSeries_one :
    FormalQuantumGroup.mk D.a d (balancedSeries D d w 1) = K D.a d (-∑ r, D.wordRoot w r) := by
  rw [K_eq_mk, balancedSeries, cartanSymbol]
  refine congrArg (fun z : Free I k ↦ FormalQuantumGroup.mk D.a d (expSeries (k := k) z))
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  congr 2
  simp [Finsupp.finsetSum_apply]

namespace MatrixRep

variable (φ : MatrixRep D.a d n)

variable (w) in
/-- The quantum trace of a representation on `U_√ℏ`, with pivot the balanced element. -/
def rootTrace : RootPower D.a d 1 →ₗ[PowerSeries k] PowerSeries k :=
  (∑ a, φ.rootEntry a a) ∘ₗ LinearMap.mulLeft (PowerSeries k)
    (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d (balancedSeries D d w 1)))

/-- The trace as a sum of entries. -/
theorem rootTrace_apply (x : RootPower D.a d 1) :
    φ.rootTrace w x = ∑ a, φ.rootEntry a a
      (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d (balancedSeries D d w 1)) * x) := by
  simp [rootTrace]

/-- The trace extends the quantum trace on `U_ℏ`. -/
theorem rootTrace_rootLeg (u : FormalQuantumGroup D.a d) :
    φ.rootTrace w (rootLeg D.a d 0 u) =
      HAdic.squareParameter (k := k) (φ.balancedTrace w u) := by
  rw [rootTrace_apply, balancedTrace_apply, map_sum, ← map_mul]
  exact Finset.sum_congr rfl fun a _ ↦ φ.rootEntry_rootLeg a a _

omit [Fintype I] in
/-- The sum of the diagonal entries is invariant under exchanging two factors. -/
theorem sum_rootEntry_mul_comm (x y : RootPower D.a d 1) :
    ∑ a, φ.rootEntry a a (x * y) = ∑ a, φ.rootEntry a a (y * x) := by
  simp only [rootEntry_apply, map_mul]
  exact sum_matrixEntry_mul_comm _ _

end MatrixRep

namespace LatticeRep

variable {c : k} (Λ : LatticeRep D c d n)

/-- `K γ` acts on a basis vector of weight `μ` by `exp (ℏ (μ | γ) / 2)`. -/
theorem toHom_K (hd : ∀ i, (d i : k) = D.d i) (γ : I →₀ ℤ) (a b : Fin n) :
    matrixEntry a b (Λ.toMatrixRep.toHom (K D.a d γ)) = if a = b then
      (QuantumGroup.formalExp ((D.weightPairing (Λ.weight a) γ : k) * algebraMap ℚ k (1 / 2)) :
        PowerSeries k) else 0 := by
  classical
  have hL : Λ.action (cartanSymbol d γ) = C (Matrix.diagonal fun e ↦
      (D.weightPairing (Λ.weight e) γ : k) * algebraMap ℚ k (1 / 2)) := by
    simp only [cartanSymbol, map_sum, map_smul, Λ.action_H, smul_constant, ← Matrix.diagonal_smul]
    rw [← map_sum]
    refine congrArg C (Matrix.ext fun e f ↦ ?_)
    rw [Matrix.sum_apply]
    rcases eq_or_ne e f with rfl | hef
    · simp only [Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul, CartanDatum.weightPairing,
        Finsupp.linearCombination_apply]
      rw [Finsupp.sum_fintype _ _ fun i ↦ by simp, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [half, hd]
      push_cast
      ring
    · simp [Matrix.diagonal_apply_ne _ hef]
  have hpow : ∀ m : ℕ, Λ.action (cartanSymbol d γ ^ m) = C (Matrix.diagonal fun e ↦
      ((D.weightPairing (Λ.weight e) γ : k) * algebraMap ℚ k (1 / 2)) ^ m) := fun m ↦ by
    rw [map_pow, hL, ← map_pow, Matrix.diagonal_pow]
    rfl
  have hexp : ∀ (x : k) (m : ℕ), coeff m (QuantumGroup.formalExp x : PowerSeries k) =
      algebraMap ℚ k ((m.factorial : ℚ)⁻¹) * x ^ m := fun x m ↦ by
    simp [QuantumGroup.formalExp, coeff_rescale, mul_comm]
  rw [K_eq_mk, MatrixRep.toHom_mk]
  refine PowerSeries.ext fun p ↦ ?_
  rw [coeff_matrixEntry, HAdic.coeff_extend, Matrix.sum_apply, Finset.sum_eq_single (p, 0)]
  · rw [expSeries, coeff_mk, map_smul, hpow, PowerSeries.coeff_smul, coeff_zero_C,
      Matrix.smul_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    split_ifs
    · rw [hexp]
    · simp
  · intro q hq hne
    have : q.2 ≠ 0 := fun h ↦ hne (Prod.ext (by
      simpa [h] using Finset.HasAntidiagonal.mem_antidiagonal.1 hq) h)
    rw [expSeries, coeff_mk, map_smul, hpow, PowerSeries.coeff_smul, coeff_C, if_neg this,
      smul_zero,
      Matrix.zero_apply]
  · simp

/-- The quantum trace of `K γ`. -/
theorem rootTrace_K (hd : ∀ i, (d i : k) = D.d i) (γ : I →₀ ℤ) :
    Λ.toMatrixRep.rootTrace w (rootLeg D.a d 0 (K D.a d γ)) =
      ∑ a, ((rootHalfParameter k ^ D.weightPairing (Λ.weight a) (γ - ∑ r, D.wordRoot w r) :
        (PowerSeries k)ˣ) : PowerSeries k) := by
  rw [MatrixRep.rootTrace_apply, ← map_mul, mk_balancedSeries_one, K_mul_K, neg_add_eq_sub]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MatrixRep.rootEntry_rootLeg, Λ.toHom_K hd, if_pos rfl, rootHalfParameter_zpow]

end LatticeRep

end Canon.FormalQuantumGroup

end
