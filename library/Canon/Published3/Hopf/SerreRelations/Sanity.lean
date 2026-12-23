/-
Tests of the quantum Serre relations of a datum of finite Cartan type.
-/
import Canon.Published3.Hopf.SerreRelations
import Canon.Published3.Nichols.SerreAlgebra
import Canon.Lemmas.Links3.Hopf.CartanTypeExamples
import Canon.Lemmas.Links3.Nichols.SerreElement
import Canon.Lemmas.QuantumGroup.SerreLadder
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Canon.QuantumGroup.Basic

/-!
# Tests of the quantum Serre relations

The quantum Serre relations hold in the Nichols algebra of the datum.  For the datum of a quantum
group they are the quantum Serre relations of the generators `E i`.  There are none when no two
vertices of the Dynkin diagram are joined.
-/

namespace Published3.SerreRelationsSanity

open FreeAlgebra _root_.QuantumGroup Links.SerreElement Links.CartanType

variable {k Γ I : Type*} [Field k] [CommGroup Γ] [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The quantum Serre relations hold in the Nichols algebra. -/
theorem serreRelations_subset_nicholsIdeal (D : CartanTypeDatum k Γ C) :
    D.serreRelations ⊆ nicholsIdeal D.braiding := by
  rintro _ ⟨i, j, hij, -, rfl⟩
  have h0 := C.cartan_nonpos i j hij
  refine (serreElement_mem_nicholsIdeal_iff hij).2 ⟨(-C.cartan i j).toNat, ?_, .inl ?_⟩
  · rw [CartanDatum.serreExp]
    omega
  · rw [D.cartan i j, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add, neg_add_cancel,
      zpow_zero]

omit [DecidableEq I] in
/-- For a connected Dynkin diagram they are the relations of the algebra that is presented by the
quantum Serre relations of the braiding. -/
theorem mem_serreRelations_iff (D : CartanTypeDatum k Γ C)
    (hC : ∀ i j, C.component i = C.component j) (r : FreeAlgebra k I) :
    r ∈ D.serreRelations ↔ Nichols.SerreRelation D.braiding C.cartan r 0 :=
  exists₂_congr fun i j => and_congr_right fun _ =>
    ⟨fun h => ⟨h.2, rfl⟩, fun h => ⟨hC i j, h.1⟩⟩

/-- For the datum of a quantum group they are the quantum Serre relations of the generators
`E i`. -/
theorem serreRelations_quantumGroupDatum (hC : C.IsFiniteType) (v : kˣ)
    (hv : ∀ i, v ^ C.pairing i i ≠ 1) :
    (quantumGroupDatum hC v hv).serreRelations = {r | ∃ i j, i ≠ j ∧ C.component i = C.component j ∧
      r = qSerre k (v ^ C.d i) (C.serreExp i j) (ι k i) (ι k j)} := by
  ext r
  refine exists₂_congr fun i j => and_congr_right fun hij => and_congr_right fun _ => ?_
  have h0 := C.cartan_nonpos i j hij
  have h1 : ((v ^ C.d i) ^ (2 : ℤ) : kˣ) = v ^ C.pairing i i := by
    rw [← zpow_natCast, ← zpow_mul, CartanDatum.pairing, C.cartan_diag]
  have h2 : ((v ^ C.d i) ^ (1 - (C.serreExp i j : ℤ)) : kˣ) = v ^ C.pairing i j := by
    rw [← zpow_natCast, ← zpow_mul, CartanDatum.pairing, CartanDatum.serreExp,
      Int.toNat_of_nonneg (by omega), sub_sub_cancel]
  rw [qSerre_eq_twAd, h1, h2, quantumGroupDatum, braiding_ofBraiding]
  rfl

omit [DecidableEq I] in
/-- There are no quantum Serre relations when no two vertices of the Dynkin diagram are joined. -/
theorem serreRelations_eq_empty (D : CartanTypeDatum k Γ C)
    (h : ∀ i j, i ≠ j → C.cartan i j = 0) : D.serreRelations = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨i, j, hij, hc, -⟩
  exact hij (congrArg (Quot.lift id fun i j h' => by_contra fun hij => h' (h i j hij)) hc)

/-- The quantum Serre relations of type `B₂` hold in the Nichols algebra. -/
theorem serreRelations_typeB2
    (D : CartanTypeDatum ℚ (Multiplicative (Fin 2 → ℤ)) CartanDatum.typeB2) :
    D.serreRelations ⊆ nicholsIdeal D.braiding :=
  serreRelations_subset_nicholsIdeal D

/-- There are no quantum Serre relations in type `A₁ × A₁`. -/
theorem serreRelations_typeA1A1 (C : CartanDatum (Fin 2)) (h : C.cartan 0 1 = 0)
    (D : CartanTypeDatum ℚ (Multiplicative (Fin 2 → ℤ)) C) : D.serreRelations = ∅ :=
  serreRelations_eq_empty D fun i j hij => by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h, (C.cartan_eq_zero_iff 0 1).1 h, absurd rfl hij]

end Published3.SerreRelationsSanity
