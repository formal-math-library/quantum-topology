import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CorePowers
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Coordinates
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.StandardData

/-!
# Stability of the core subalgebra from stability of the rescaled lattice

If `ℏ ^ v y` lies in the rescaled lattice then `(√ℏ) ^ v y` lies in the core subalgebra: a
coefficient at a monomial of degree `m` gains `2 v - m ≥ v` powers of `√ℏ` from the first
condition, so tends to zero. Hence a linear map of the completed tensor powers of `U_√ℏ` that
extends one of those of `U_ℏ` preserving the rescaled lattices preserves the powers of the core
subalgebra.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.X_pow_smul_tensorToRoot_mem_coreTensorPower`: the
  criterion.
* `Canon.FormalQuantumGroup.IsStandardData.coreTensorPower_eq_of_rescaledLattice_eq`: the word
  does not matter once it does not for the lattice.
* `Canon.FormalQuantumGroup.IsStandardData.mul_mem_coreTensorPower_of_rescaledLattice`: products.
-/

open PowerSeries

noncomputable section

namespace Canon

namespace FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w w' : List I} (h : IsStandardData D d w) {m n : ℕ}

include h in
/-- The tensor products of the monomials of standard data are a topological basis. -/
theorem isTopologicalBasis_pbwTensor :
    IsTopologicalBasis (k := k) fun J : Fin n → PBWIndex w ↦ pbwTensor D d w J :=
  FormalQuantumGroup.isTopologicalBasis_pbwTensor h.isTopologicalBasis

/-- If `ℏ ^ v y` lies in the rescaled lattice then `(√ℏ) ^ v y` lies in the power of the core
subalgebra. -/
theorem X_pow_smul_tensorToRoot_mem_coreTensorPower {v : ℕ} {y : TensorPower D.a d n}
    (hy : (X : PowerSeries k) ^ v • y ∈ rescaledLattice D d w h n) :
    (X : PowerSeries k) ^ v • tensorToRoot D.a d n y ∈ coreTensorPower D d w h n := by
  obtain ⟨b, -, hb⟩ := exists_hasAdicSum_pbwTensor h.isTopologicalBasis y
  have hv : HasAdicSum (X : PowerSeries k) (fun K ↦ (X ^ v * b K) • pbwTensor D d w K)
      ((X : PowerSeries k) ^ v • y) := by
    simpa [Pi.smul_def, smul_smul] using hb.smul ((X : PowerSeries k) ^ v)
  choose c hc using (mem_rescaledLattice_iff_coeff h.isTopologicalBasis h hv).1 hy
  set deg : (Fin n → PBWIndex w) → ℕ := fun K ↦ ∑ i, (K i).degree
  let g : (Fin n → PBWIndex w) → PowerSeries k := fun K ↦
    if deg K ≤ v then X ^ (v - deg K) * HAdic.squareParameter (k := k) (b K)
    else X ^ (deg K - v) * HAdic.squareParameter (k := k) (c K)
  have hsq : ∀ K, X ^ (2 * v) * HAdic.squareParameter (k := k) (b K) =
      X ^ (2 * deg K) * HAdic.squareParameter (k := k) (c K) := fun K ↦ by
    have := congrArg (HAdic.squareParameter (k := k)) (hc K)
    rwa [map_mul, map_mul, HAdic.squareParameter_X_pow, HAdic.squareParameter_X_pow] at this
  have hg : ∀ K, g K * X ^ deg K = X ^ v * HAdic.squareParameter (k := k) (b K) := fun K ↦ by
    by_cases hK : deg K ≤ v
    · simp only [g, if_pos hK]
      rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hK]
    · simp only [g, if_neg hK]
      refine mul_left_cancel₀ (pow_ne_zero v X_ne_zero) ?_
      rw [← mul_assoc (X ^ v), ← mul_assoc (X ^ v), ← mul_assoc (X ^ v), ← pow_add, ← pow_add,
        mul_right_comm, ← pow_add, ← two_mul, hsq,
        show v + (deg K - v) + deg K = 2 * deg K by omega]
  refine ⟨g, fun N ↦ ?_, ?_⟩
  · refine (finite_degree_lt (w := w) (v + N + 1)).subset fun K hK ↦ ?_
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_lt] at hlt
    change v + N + 1 ≤ deg K at hlt
    refine hK ⟨X ^ (deg K - v - N) * HAdic.squareParameter (k := k) (c K), ?_⟩
    simp only [g, if_neg (show ¬deg K ≤ v by omega), smul_eq_mul, ← mul_assoc, ← pow_add,
      show N + (deg K - v - N) = deg K - v by omega]
  · have hs := (hasAdicSum_tensorToRoot hb).smul ((X : PowerSeries k) ^ v)
    convert hs using 1
    funext K
    simp only [coreTensorBasis, Pi.smul_apply, tensorToRoot_smul, tensorToRoot_pbwTensor,
      smul_smul]
    rw [← hg K]

/-- The rescaled lattice of one word inside that of another puts the power of the core subalgebra
of the one inside that of the other. -/
theorem coreTensorPower_le_of_rescaledLattice_le (h' : IsStandardData D d w')
    (hV : rescaledLattice D d w' h' n ≤ rescaledLattice D d w h n) :
    coreTensorPower D d w' h' n ≤ coreTensorPower D d w h n := by
  rintro x ⟨c, hc, hx⟩
  refine h.mem_coreTensorPower_of_hasAdicSum hc (fun J ↦ ?_) hx
  rw [coreTensorBasis, ← tensorToRoot_pbwTensor]
  exact h.X_pow_smul_tensorToRoot_mem_coreTensorPower (hV (X_pow_smul_pbwTensor_mem h' J))

/-- The power of the core subalgebra does not depend on the word once the rescaled lattice does
not. -/
theorem coreTensorPower_eq_of_rescaledLattice_eq (h' : IsStandardData D d w')
    (hV : rescaledLattice D d w' h' n = rescaledLattice D d w h n) :
    coreTensorPower D d w' h' n = coreTensorPower D d w h n :=
  le_antisymm (h.coreTensorPower_le_of_rescaledLattice_le h' hV.le)
    (h'.coreTensorPower_le_of_rescaledLattice_le h hV.ge)

/-- If the rescaled lattice of `U_ℏ` is closed under products, so is every power of the core
subalgebra. -/
theorem mul_mem_coreTensorPower_of_rescaledLattice
    (h1 : ∀ x ∈ rescaledLattice D d w h 1, ∀ y ∈ rescaledLattice D d w h 1,
      x * y ∈ rescaledLattice D d w h 1)
    {x y : RootPower D.a d n} (hx : x ∈ coreTensorPower D d w h n)
    (hy : y ∈ coreTensorPower D d w h n) : x * y ∈ coreTensorPower D d w h n := by
  refine h.mul_mem_coreTensorPower (fun x hx y hy ↦ ?_) hx hy
  refine h.map_mem_coreTensorPower (LinearMap.mulRight (PowerSeries k) y) (fun J ↦ ?_) hx
  refine h.map_mem_coreTensorPower (LinearMap.mulLeft (PowerSeries k) (coreTensorBasis D d w h J))
    (fun K ↦ ?_) hy
  rw [LinearMap.mulLeft_apply, coreTensorBasis, coreTensorBasis, smul_mul_smul_comm, ← pow_add,
    ← tensorToRoot_pbwTensor, ← tensorToRoot_pbwTensor, ← map_mul]
  refine h.X_pow_smul_tensorToRoot_mem_coreTensorPower ?_
  rw [pow_add, ← smul_mul_smul_comm]
  exact h1 _ (X_pow_smul_pbwTensor_mem h J) _ (X_pow_smul_pbwTensor_mem h K)

end FormalQuantumGroup.IsStandardData

end Canon

end
