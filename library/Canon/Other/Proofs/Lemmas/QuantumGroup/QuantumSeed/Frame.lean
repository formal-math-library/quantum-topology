import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.ExchangeMatrix
import Canon.Other.Proofs.QuantumGroup.Cluster.UpperAlgebra
import Canon.Other.Proofs.Lemmas.QuantumGroup.ToricFrame
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Frames of quantum seeds

The bilinear form of a seed, its values on the columns of the exchange matrix, and the
quasi-commutation rules of monomials.
-/

namespace Canon.QuantumSeed

open Matrix

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  (S : QuantumSeed v F ex)

/-- The frame of a seed as a toric frame. -/
abbrev toricFrame : ToricFrame v F ι where
  Λ := S.Λ
  M := S.M
  Λ_skew := S.Λ_skew
  M_mul := S.M_mul
  linearIndependent_M := S.linearIndependent_M
  exists_fraction := S.exists_fraction

/-- The form `α, β ↦ αᵀ Λ β` of a seed. -/
def pairing (α β : ι → ℤ) : ℤ :=
  α ⬝ᵥ (S.Λ *ᵥ β)

lemma pairing_add_left (α β γ : ι → ℤ) :
    S.pairing (α + β) γ = S.pairing α γ + S.pairing β γ :=
  S.toricFrame.pairing_add_left α β γ

lemma pairing_add_right (α β γ : ι → ℤ) :
    S.pairing α (β + γ) = S.pairing α β + S.pairing α γ :=
  S.toricFrame.pairing_add_right α β γ

lemma pairing_smul_right (n : ℤ) (α β : ι → ℤ) :
    S.pairing α (n • β) = n * S.pairing α β :=
  S.toricFrame.pairing_smul_right n α β

lemma pairing_neg_right (α β : ι → ℤ) : S.pairing α (-β) = -S.pairing α β :=
  S.toricFrame.pairing_neg_right α β

lemma pairing_sub_left (α β γ : ι → ℤ) :
    S.pairing (α - β) γ = S.pairing α γ - S.pairing β γ :=
  S.toricFrame.pairing_sub_left α β γ

lemma pairing_sub_right (α β γ : ι → ℤ) :
    S.pairing α (β - γ) = S.pairing α β - S.pairing α γ :=
  S.toricFrame.pairing_sub_right α β γ

@[simp] lemma pairing_zero_right (α : ι → ℤ) : S.pairing α 0 = 0 :=
  S.toricFrame.pairing_zero_right α

lemma pairing_comm (α β : ι → ℤ) : S.pairing α β = -S.pairing β α :=
  S.toricFrame.pairing_comm α β

@[simp] lemma pairing_self (α : ι → ℤ) : S.pairing α α = 0 :=
  S.toricFrame.pairing_self α

lemma pairing_single_left (j : ι) (β : ι → ℤ) :
    S.pairing (Pi.single j 1) β = (S.Λ *ᵥ β) j :=
  S.toricFrame.pairing_single_left j β

lemma pairing_single_single (j l : ι) :
    S.pairing (Pi.single j 1) (Pi.single l 1) = S.Λ j l :=
  S.toricFrame.pairing_single_single j l

/-- A chosen diagonal matrix of the compatibility condition; only the identities that it satisfies
are used. -/
noncomputable def compatDiag : ι → ℤ :=
  S.compatible.choose

lemma compatDiag_pos (i : ι) : 0 < S.compatDiag i :=
  S.compatible.choose_spec.1 i

lemma pairing_col (α : ι → ℤ) (l : ex) :
    S.pairing α (fun j => S.B j l) = α l * S.compatDiag l := by
  have : S.Λ *ᵥ (fun j => S.B j l) = Pi.single (l : ι) (S.compatDiag l) := by
    ext j
    change (S.Λ * S.B) j l = _
    rw [S.compatible.choose_spec.2 j l, Pi.single_apply]
    split_ifs with h
    · rw [h]; rfl
    · rfl
  rw [pairing, this, dotProduct_single]

lemma exchangePos_sub_exchangeNeg (i : ex) :
    S.exchangePos i - S.exchangeNeg i = fun j => S.B j i := by
  ext j
  simp only [exchangePos, exchangeNeg, Pi.sub_apply, Pi.add_apply, add_sub_add_left_eq_sub]
  omega

@[simp] lemma B_self (i : ex) : S.B i i = 0 := by
  have := S.B_skew i i; omega

@[simp] lemma exchangePos_apply_self (i : ex) : S.exchangePos i i = -1 := by
  simp [exchangePos]

@[simp] lemma exchangeNeg_apply_self (i : ex) : S.exchangeNeg i i = -1 := by
  simp [exchangeNeg]

lemma pairing_exchangePos (α : ι → ℤ) (i : ex) :
    S.pairing α (S.exchangePos i) = S.pairing α (S.exchangeNeg i) + α i * S.compatDiag i := by
  rw [← S.pairing_col, ← exchangePos_sub_exchangeNeg, pairing_sub_right]
  ring

lemma exchangePos_ne_exchangeNeg (i : ex) : S.exchangePos i ≠ S.exchangeNeg i := by
  intro h
  have := S.pairing_exchangePos (Pi.single (i : ι) 1) i
  rw [h, Pi.single_eq_same, one_mul] at this
  have := S.compatDiag_pos i
  omega

lemma units_zpow_smul_smul (m n : ℤ) (x : F) :
    ((v ^ m : kˣ) : k) • ((v ^ n : kˣ) : k) • x = ((v ^ (m + n) : kˣ) : k) • x :=
  ToricFrame.units_zpow_smul_smul m n x

lemma units_zpow_zero_smul (x : F) : ((v ^ (0 : ℤ) : kˣ) : k) • x = x :=
  ToricFrame.units_zpow_zero_smul x

lemma M_mul_M (α β : ι → ℤ) :
    S.M α * S.M β = ((v ^ S.pairing α β : kˣ) : k) • S.M (α + β) :=
  S.toricFrame.M_mul_M α β

lemma M_add (α β : ι → ℤ) :
    S.M (α + β) = ((v ^ (-S.pairing α β) : kˣ) : k) • (S.M α * S.M β) :=
  S.toricFrame.M_add α β

lemma M_mul_comm (α β : ι → ℤ) :
    S.M α * S.M β = ((v ^ (2 * S.pairing α β) : kˣ) : k) • (S.M β * S.M α) :=
  S.toricFrame.M_mul_comm α β

lemma M_zsmul (n : ℤ) (α : ι → ℤ) : S.M (n • α) = S.M α ^ n :=
  S.toricFrame.M_zsmul n α

lemma M_eq_smul_mul_zpow (i : ι) (γ : ι → ℤ) :
    S.M γ = ((v ^ (-(γ i * S.pairing γ (Pi.single i 1))) : kˣ) : k) •
      (S.M (γ - γ i • Pi.single i 1) * S.M (Pi.single i 1) ^ γ i) :=
  S.toricFrame.M_eq_smul_mul_zpow i γ

lemma M_mem_quantumClusterAlgebra (α : ι → ℤ) (h : ∀ i ∈ ex, 0 ≤ α i) :
    S.M α ∈ S.quantumClusterAlgebra :=
  Algebra.subset_adjoin ⟨S, α, Relation.EqvGen.refl S, h, rfl⟩

lemma quantumUpperClusterAlgebra_le_laurentTorus :
    S.quantumUpperClusterAlgebra ≤ S.laurentTorus :=
  iInf₂_le S (Relation.EqvGen.refl S)

lemma quantumClusterAlgebra_eq_of_equivalent {S T : QuantumSeed v F ex}
    (h : MutationEquivalent S T) : S.quantumClusterAlgebra = T.quantumClusterAlgebra := by
  unfold quantumClusterAlgebra
  congr 1
  ext x
  exact exists_congr fun S' => exists_congr fun α => and_congr_left fun _ =>
    ⟨(h.symm _ _).trans _ _ _, h.trans _ _ _⟩

lemma quantumUpperClusterAlgebra_eq_of_equivalent {S T : QuantumSeed v F ex}
    (h : MutationEquivalent S T) :
    S.quantumUpperClusterAlgebra = T.quantumUpperClusterAlgebra :=
  iInf_congr fun _ => iInf_congr_Prop
    ⟨(h.symm _ _).trans _ _ _, h.trans _ _ _⟩ fun _ => rfl

end Canon.QuantumSeed
