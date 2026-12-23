import Canon.Other.Proofs.Lemmas.QuantumGroup.AntipodeBinomial
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.BraidingMap
import Canon.Other.Proofs.Lemmas.QuantumGroup.SpecialisationWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightShift
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightString
import Canon.Other.Proofs.QuantumGroup.WeylCharacter

/-!
# The Weyl group symmetry of weight multiplicities

At every parameter the weight multiplicities of a finite-dimensional module over the specialised
Lusztig form are invariant under the Weyl group: along the line through a weight in the direction
of a simple root the divided powers of `E i` and `F i` form a string system.

## Main statements

* `Canon.LusztigSpecialisation.finrank_weightSpace_reflection`
* `Canon.LusztigSpecialisation.finrank_weightSpace_weylGroup`
-/

noncomputable section

open Finsupp Module

namespace Canon.LusztigSpecialisation

open lusztigForm

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

variable (D ζ V) in
/-- The weight space on the line `μ + ℤ α_i` of value `m` on the simple coroot of `i`. -/
def lineWeightSpace (i : I) (μ : I → ℤ) (m : ℤ) : Submodule k V :=
  ⨆ (a : ℤ) (_ : μ i + 2 * a = m), weightSpace D ζ V (μ + a • D.weightLattice.root i)

lemma lineWeightSpace_eq (i : I) (μ : I → ℤ) (a : ℤ) :
    lineWeightSpace D ζ V i μ (μ i + 2 * a) =
      weightSpace D ζ V (μ + a • D.weightLattice.root i) :=
  le_antisymm (iSup₂_le fun b hb => by rw [show b = a by omega])
    (le_iSup₂_of_le a rfl le_rfl)

/-- The coordinates of a simple root in the weight lattice. -/
lemma weightLattice_root_apply (i j : I) : D.weightLattice.root i j = D.a j i := rfl

lemma iSupIndep_lineWeightSpace (i : I) (μ : I → ℤ) :
    iSupIndep (lineWeightSpace D ζ V i μ) := by
  intro m
  refine disjoint_iff_inf_le.2 ?_
  by_cases h : ∃ a, μ i + 2 * a = m
  · obtain ⟨a, rfl⟩ := h
    rw [lineWeightSpace_eq]
    refine disjoint_iff_inf_le.1 (((iSupIndep_weightSpace (D := D) (ζ := ζ) (V := V)) _).mono_right
      (iSup₂_le fun m hm => iSup₂_le fun b hb => ?_))
    exact le_iSup₂_of_le (μ + b • D.weightLattice.root i) (fun e => hm (by
      have := congrFun e i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, weightLattice_root_apply,
        D.a_self] at this
      omega)) le_rfl
  · simp only [not_exists] at h
    rw [show lineWeightSpace D ζ V i μ m = ⊥ from
      le_bot_iff.1 (iSup₂_le fun a ha => absurd ha (h a)), bot_inf_eq]

lemma exists_of_mem_lineWeightSpace {i : I} {μ : I → ℤ} {m : ℤ} {v : V}
    (hv : v ∈ lineWeightSpace D ζ V i μ m) :
    v = 0 ∨ ∃ a, μ i + 2 * a = m ∧ v ∈ weightSpace D ζ V (μ + a • D.weightLattice.root i) := by
  by_cases h : ∃ a, μ i + 2 * a = m
  · obtain ⟨a, rfl⟩ := h
    exact Or.inr ⟨a, rfl, by rwa [lineWeightSpace_eq] at hv⟩
  · simp only [not_exists] at h
    exact Or.inl ((Submodule.mem_bot k).1 ((iSup₂_le fun a ha => absurd ha (h a) :
      lineWeightSpace D ζ V i μ m ≤ ⊥) hv))

/-- A vector of a line weight space lies in a weight space of that value on the coroot. -/
lemma exists_weight_of_mem_lineWeightSpace {i : I} {μ : I → ℤ} {m : ℤ} {v : V}
    (hv : v ∈ lineWeightSpace D ζ V i μ m) :
    ∃ ν : I → ℤ, ν i = m ∧ v ∈ weightSpace D ζ V ν := by
  rcases exists_of_mem_lineWeightSpace hv with rfl | ⟨a, ha, h⟩
  · exact ⟨fun _ => m, rfl, zero_mem _⟩
  · exact ⟨_, by simp [weightLattice_root_apply, D.a_self]; linarith, h⟩

lemma dividedE_smul_mem_lineWeightSpace (i : I) (μ : I → ℤ) (r : ℕ) {m : ℤ} {v : V}
    (hv : v ∈ lineWeightSpace D ζ V i μ m) :
    ofForm D ζ (dividedE D i r) • v ∈ lineWeightSpace D ζ V i μ (m + 2 * r) := by
  rcases exists_of_mem_lineWeightSpace hv with rfl | ⟨a, rfl, h⟩
  · simp
  · rw [show μ i + 2 * a + 2 * r = μ i + 2 * (a + r) by ring, lineWeightSpace_eq]
    convert dividedE_smul_mem_weightSpace_add i h r using 2
    funext j
    simp [weightLattice_root_apply]
    ring

lemma dividedF_smul_mem_lineWeightSpace (i : I) (μ : I → ℤ) (r : ℕ) {m : ℤ} {v : V}
    (hv : v ∈ lineWeightSpace D ζ V i μ m) :
    ofForm D ζ (dividedF D i r) • v ∈ lineWeightSpace D ζ V i μ (m - 2 * r) := by
  rcases exists_of_mem_lineWeightSpace hv with rfl | ⟨a, rfl, h⟩
  · simp
  · rw [show μ i + 2 * a - 2 * r = μ i + 2 * (a - r) by ring, lineWeightSpace_eq]
    convert dividedF_smul_mem_weightSpace_sub i h r using 2
    funext j
    simp [weightLattice_root_apply]
    ring

/-- `E^(r) F^(s)` on a weight vector. -/
lemma dividedE_dividedF_smul_of_mem {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D ζ V μ) (i : I)
    (r s : ℕ) :
    ofForm D ζ (dividedE D i r) • ofForm D ζ (dividedF D i s) • v =
      ∑ j ∈ Finset.range (min r s + 1), qChoose (ζ ^ D.d i) (μ i + r - s) j •
        ofForm D ζ (dividedF D i (s - j)) • ofForm D ζ (dividedE D i (r - j)) • v := by
  rw [← mul_smul, ← map_mul, lusztigForm.dividedE_mul_dividedF, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_mul, map_mul, mul_smul, mul_smul,
    kBinom_smul_of_mem (dividedE_smul_mem_weightSpace_add i hv (r - j)), smul_comm]
  congr 2
  have := Finset.mem_range.1 hj
  rw [D.a_self, Nat.cast_sub (by omega)]
  ring

/-- `F^(r) E^(s)` on a weight vector. -/
lemma dividedF_dividedE_smul_of_mem {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D ζ V μ) (i : I)
    (r s : ℕ) :
    ofForm D ζ (dividedF D i r) • ofForm D ζ (dividedE D i s) • v =
      ∑ j ∈ Finset.range (min r s + 1), qChoose (ζ ^ D.d i) (-μ i + r - s) j •
        ofForm D ζ (dividedE D i (s - j)) • ofForm D ζ (dividedF D i (r - j)) • v := by
  rw [← mul_smul, ← map_mul, lusztigForm.dividedF_mul_dividedE, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ofForm_smul, smul_assoc, map_mul, map_mul, mul_smul, mul_smul,
    kBinom_smul_of_mem (dividedF_smul_mem_weightSpace_sub i hv (r - j)),
    smul_comm (ofForm D ζ (dividedE D i (s - j))), smul_smul, map_pow, map_neg, map_one]
  congr 1
  rw [show -μ i + (r : ℤ) - s = -(μ i - r + s) by ring, ← neg_one_pow_mul_qChoose]
  congr 2
  have := Finset.mem_range.1 hj
  rw [D.a_self, Nat.cast_sub (by omega)]
  ring

variable (D ζ V) in
/-- The divided powers of `E i` and `F i` on the line of weights `μ + ℤ α_i`. -/
def lineSystem (i : I) (μ : I → ℤ) : StringSystem (ζ ^ D.d i) V where
  W := lineWeightSpace D ζ V i μ
  e r := Algebra.lsmul k k V (ofForm D ζ (dividedE D i r))
  f r := Algebra.lsmul k k V (ofForm D ζ (dividedF D i r))
  indep := iSupIndep_lineWeightSpace i μ
  e_zero _ v _ := by simp
  f_zero _ v _ := by simp
  e_mem r _ _ hv := dividedE_smul_mem_lineWeightSpace i μ r hv
  f_mem r _ _ hv := dividedF_smul_mem_lineWeightSpace i μ r hv
  e_e r s _ v _ := by
    simp only [Algebra.lsmul_coe]
    rw [← mul_smul, ← map_mul, lusztigForm.dividedE_mul_dividedE, ofForm_smul, smul_assoc,
      map_qBinom, map_pow, evalLaurent_map_laurentQ]
  f_f r s _ v _ := by
    simp only [Algebra.lsmul_coe]
    rw [← mul_smul, ← map_mul, lusztigForm.dividedF_mul_dividedF, ofForm_smul, smul_assoc,
      map_qBinom, map_pow, evalLaurent_map_laurentQ]
  e_f r s m v hv := by
    obtain ⟨ν, rfl, h⟩ := exists_weight_of_mem_lineWeightSpace hv
    exact dividedE_dividedF_smul_of_mem h i r s
  f_e r s m v hv := by
    obtain ⟨ν, rfl, h⟩ := exists_weight_of_mem_lineWeightSpace hv
    exact dividedF_dividedE_smul_of_mem h i r s

variable [FiniteDimensional k V]

/-- A simple reflection preserves the weight multiplicities. -/
theorem finrank_weightSpace_reflection (μ : I → ℤ) (i : I) :
    finrank k (weightSpace D ζ V (D.weightLattice.reflection i μ)) =
      finrank k (weightSpace D ζ V μ) := by
  have h := (lineSystem D ζ V i μ).finrank_neg (μ i)
  change finrank k (lineWeightSpace D ζ V i μ (-μ i)) =
    finrank k (lineWeightSpace D ζ V i μ (μ i)) at h
  have h₁ := lineWeightSpace_eq (D := D) (ζ := ζ) (V := V) i μ (-μ i)
  have h₂ := lineWeightSpace_eq (D := D) (ζ := ζ) (V := V) i μ 0
  rw [show μ i + 2 * -μ i = -μ i by ring] at h₁
  rw [mul_zero, add_zero, zero_smul, add_zero] at h₂
  rwa [h₁, h₂, neg_smul, ← sub_eq_add_neg] at h

/-- The Weyl group preserves the weight multiplicities. -/
theorem finrank_weightSpace_weylGroup {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ D.weightLattice.weylGroup) (μ : I → ℤ) :
    finrank k (weightSpace D ζ V (w μ)) = finrank k (weightSpace D ζ V μ) := by
  induction hw using Subgroup.closure_induction generalizing μ with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    exact finrank_weightSpace_reflection μ i
  | one => rfl
  | mul a b _ _ ha hb => exact (ha (b μ)).trans (hb μ)
  | inv a _ ha =>
    have := ha (a⁻¹ μ)
    rw [← LinearEquiv.mul_apply, mul_inv_cancel] at this
    exact this.symm

/-- The Weyl group permutes the weights. -/
theorem weightSpace_weylGroup_ne_bot {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ D.weightLattice.weylGroup) {μ : I → ℤ} (hμ : weightSpace D ζ V μ ≠ ⊥) :
    weightSpace D ζ V (w μ) ≠ ⊥ := fun h => hμ <| Submodule.finrank_eq_zero.1 <| by
  rw [← finrank_weightSpace_weylGroup hw, h, finrank_bot]

end Canon.LusztigSpecialisation
