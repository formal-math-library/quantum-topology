import Canon.Subfactor.Witnesses.TwistedModel
import Canon.VonNeumann.Witnesses.FinitaryPermutations

/-!
# A twisted diagonal subfactor of the hyperfinite factor, of index four and infinite depth

The finitary permutations of `ℕ` are a normal subgroup of the group of all permutations, and the
shift of `ℤ`, transported to `ℕ`, is a permutation none of whose nontrivial powers is finitary.
So conjugation by its left translation `U` is an automorphism of the hyperfinite factor
`L(S_∞)` of the finitary permutations, no nontrivial power of which is inner. The inclusion
`twistedSmall ⊆ twistedLarge` is the diagonal copy of `L(S_∞)` in the `2 × 2` matrices over
`L(S_∞)` in the coordinates twisted by `1` and `U⋆`; in twisted coordinates it is
`{diag (x, U⋆ x U)} ⊆ M_2(L(S_∞))`.
-/

open scoped TensorProduct
open TensorTower MatrixAmplification GroupVonNeumann

namespace GroupVonNeumann

/-- The shift `k ↦ k + 1` of `ℤ`, transported to a permutation of `ℕ`. -/
noncomputable def shiftPerm : Equiv.Perm ℕ :=
  Equiv.intEquivNat.permCongr (Equiv.addRight (1 : ℤ))

/-- The powers of the transported shift are the transported translations of `ℤ`. -/
theorem shiftPerm_zpow_apply (m : ℤ) (x : ℕ) :
    (shiftPerm ^ m) x = Equiv.intEquivNat (Equiv.intEquivNat.symm x + m) := by
  have h1 : shiftPerm ^ m = Equiv.intEquivNat.permCongr (Equiv.addRight (1 : ℤ) ^ m) :=
    (map_zpow Equiv.intEquivNat.permCongrHom (Equiv.addRight (1 : ℤ)) m).symm
  rw [h1, Equiv.zsmul_addRight, Equiv.permCongr_apply, Equiv.coe_addRight, smul_eq_mul, mul_one]

/-- No nontrivial power of the transported shift is a finitary permutation. -/
theorem shiftPerm_zpow_notMem_finitaryPerm {m : ℤ} (hm : m ≠ 0) :
    shiftPerm ^ m ∉ finitaryPerm := by
  rintro ⟨n, hn⟩
  have h1 := hn n le_rfl
  rw [shiftPerm_zpow_apply] at h1
  have h2 := Equiv.intEquivNat.injective (h1.trans (Equiv.apply_symm_apply _ n).symm)
  exact hm (by linarith)

/-- The finitary permutations are a normal subgroup of the group of all permutations. -/
instance finitaryPerm_normal : finitaryPerm.Normal := by
  refine ⟨fun σ hσ g => ?_⟩
  rw [mem_finitaryPerm_iff_finite] at hσ ⊢
  refine (hσ.preimage (g⁻¹ : Equiv.Perm ℕ).injective.injOn).subset fun x hx h => hx ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h]
  exact Equiv.Perm.eq_inv_iff_eq.1 rfl

end GroupVonNeumann

namespace Subfactor

namespace TwistedTower

/-- The Hilbert space of the twisted inclusion: two copies of `ℓ²` of the permutations of `ℕ`. -/
abbrev PermSpace : Type := PiLp 2 (fun _ : Fin 2 => GroupL2 (Equiv.Perm ℕ))

/-- The diagonal copy of the von Neumann algebra of the finitary permutations of `ℕ`. -/
noncomputable def twistedSmall : VonNeumannAlgebra PermSpace :=
  diagonalAlgebra (Fin 2) (groupVN finitaryPerm)

/-- The `2 × 2` matrices over the von Neumann algebra of the finitary permutations of `ℕ`, in
the coordinates twisted by `1` and the adjoint of the left translation by the shift. -/
noncomputable def twistedLarge : VonNeumannAlgebra PermSpace :=
  matrices (twist (summand (Fin 2) (GroupL2 (Equiv.Perm ℕ)))
    (star (leftRegular (Equiv.Perm ℕ) shiftPerm)) (fun i => (i : ℕ))) (groupVN finitaryPerm)

/-- The coefficient algebra of the twisted tower: the elements of the von Neumann algebra of all
permutations of `ℕ`. -/
abbrev PermCoeff : Type := (groupVN (⊤ : Subgroup (Equiv.Perm ℕ))).toStarSubalgebra

/-- The elements of the von Neumann algebra of the finitary permutations, inside the
coefficient algebra. -/
noncomputable def permAlg : StarSubalgebra ℂ PermCoeff :=
  coeffAlg (groupVN ⊤) (groupVN finitaryPerm)

/-- The left translation by the shift, a unitary of the coefficient algebra. -/
noncomputable def permUnitary : unitary PermCoeff :=
  coeffUnitary (groupVN ⊤) (leftRegular_mem_groupVN (Subgroup.mem_top shiftPerm))
    (star_leftRegular_mul_self shiftPerm) (leftRegular_mul_star_self shiftPerm)

/-- The trace of the coefficient algebra. -/
noncomputable def permTr : PermCoeff →ₗ[ℂ] ℂ :=
  JonesAmplification.traceFunctional (isTrace_groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))

/-- The trace of the coefficient algebra is normalised. -/
theorem permTr_one : permTr 1 = 1 :=
  JonesAmplification.traceFunctional_one _

/-- The trace of the coefficient algebra is positive and faithful. -/
theorem permTr_pos (a : PermCoeff) (ha : a ≠ 0) : ∃ r : ℝ, 0 < r ∧ permTr (star a * a) = r :=
  JonesAmplification.exists_pos_traceFunctional _ a ha

/-- Conjugation by the left translation by the shift preserves the von Neumann algebra of the
finitary permutations. -/
theorem permUnitary_mul_mul_star_mem (a : PermCoeff) (ha : a ∈ permAlg) :
    (permUnitary : PermCoeff) * a * star (permUnitary : PermCoeff) ∈ permAlg :=
  (leftRegular_mul_mul_star_mem finitaryPerm shiftPerm (mem_coeffAlg.1 ha)).1

/-- Conjugation by the adjoint of the left translation by the shift preserves the von Neumann
algebra of the finitary permutations. -/
theorem star_permUnitary_mul_mul_mem (a : PermCoeff) (ha : a ∈ permAlg) :
    star (permUnitary : PermCoeff) * a * (permUnitary : PermCoeff) ∈ permAlg :=
  (leftRegular_mul_mul_star_mem finitaryPerm shiftPerm (mem_coeffAlg.1 ha)).2

/-- The powers of the unitary of the shift are the left translations by the powers of the
shift. -/
theorem coe_permUnitary_zpow (m : ℤ) :
    (((permUnitary ^ m : unitary PermCoeff) : PermCoeff) :
        GroupL2 (Equiv.Perm ℕ) →L[ℂ] GroupL2 (Equiv.Perm ℕ)) =
      leftRegular (Equiv.Perm ℕ) (shiftPerm ^ m) := by
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, zpow_zero, leftRegular_one]; rfl
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, leftRegular_mul, ← ih]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, leftRegular_mul, ← ih, ← star_leftRegular]
    rfl

/-- The von Neumann algebra of the finitary permutations has trivial centre. -/
theorem permAlg_center (a : PermCoeff) (ha : a ∈ permAlg)
    (h : ∀ b ∈ permAlg, b * a = a * b) : ∃ c : ℂ, a = c • (1 : PermCoeff) := by
  obtain ⟨c, hc⟩ := isIIOneFactor_groupVN_finitaryPerm.1 (a : GroupL2 (Equiv.Perm ℕ) →L[ℂ] _)
    (mem_coeffAlg.1 ha) (VonNeumannAlgebra.mem_commutant_iff.2 fun b hb =>
      congrArg Subtype.val (h ⟨b, groupVN_mono le_top hb⟩ hb))
  exact ⟨c, Subtype.ext hc⟩

/-- No nontrivial power of the conjugation by the left translation by the shift is inner on the
von Neumann algebra of the finitary permutations. -/
theorem permAlg_outer (m : ℤ) (hm : m ≠ 0) (y : PermCoeff) (hy : y ∈ permAlg)
    (h : ∀ x ∈ permAlg, x * y =
      y * (((permUnitary ^ m : unitary PermCoeff) : PermCoeff) * x *
        star ((permUnitary ^ m : unitary PermCoeff) : PermCoeff))) : y = 0 := by
  refine Subtype.ext (eq_zero_of_forall_mul_eq_mul_conj finitaryPerm
    (fun g hg => finitaryPerm_conjClass_infinite g hg) (shiftPerm_zpow_notMem_finitaryPerm hm)
    (mem_coeffAlg.1 hy) fun x hx => ?_)
  have h1 := congrArg Subtype.val (h ⟨x, groupVN_mono le_top hx⟩ hx)
  rw [← coe_permUnitary_zpow m]
  exact h1

/-- The twisted tower over the permutations of `ℕ` is the Jones tower of the twisted diagonal
inclusion. -/
theorem isJonesTower_twistedSmall_twistedLarge :
    IsJonesTower twistedSmall twistedLarge (twistedLevel permAlg permUnitary)
      (fun k => jones 2 k ⊗ₜ[ℂ] (1 : PermCoeff))
      (JonesAmplification.ampTr TensorTower.tr permTr) :=
  isJonesTower_twisted (isIsometryFamily_summand (Fin 2) (GroupL2 (Equiv.Perm ℕ)))
    (groupVN_mono le_top) isIIOneFactor_groupVN_finitaryPerm
    (isTrace_groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
    (leftRegular_mem_groupVN (Subgroup.mem_top shiftPerm))
    (star_leftRegular_mul_self shiftPerm) (leftRegular_mul_star_self shiftPerm)
    (fun _ hx => (leftRegular_mul_mul_star_mem finitaryPerm shiftPerm hx).1)
    (fun _ hx => (leftRegular_mul_mul_star_mem finitaryPerm shiftPerm hx).2)

end TwistedTower

end Subfactor
