import Canon.Lemmas.LMOV.Assembly.FreeEnergy
import Canon.Published2.Plethystic.AdamsOperation
import Canon.RootSystem.AdamsOperation

/-!
# Tests for the Adams operations on series in power sums

* The power sum `p_m` becomes `p_(d m)`, and `a` and `q` become `a ^ d` and `q ^ d`.
* `ψ_1` is the identity, and `ψ_d ψ_e = ψ_(d e)`.
* Written out in finitely many variables, the variables are raised to the power `d`.
* With the weights of representations for the variables, the operation is the Adams operation on
  characters.
* In the free energy of a link, `∑ f_A(q, t) s_A(x)` becomes `∑ f_A(q ^ d, t ^ d) s_A(x ^ d)`.
-/

namespace Published2.Plethystic.Sanity

open Homfly LMOV

variable {ι : Type} (d : ℕ+)

/-- The power sum `p_m` becomes `p_(d m)`. -/
theorem adamsOperation_powerSum (i : ι) {m : ℕ} (hm : 0 < m) :
    adamsOperation d (MvPowerSeries.X (i, m - 1)) = MvPowerSeries.X (i, d * m - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [adamsOperation, RingHom.comp_apply, MvPowerSeries.map_X]
  exact MvPowerSeries.rename_X _ _

/-- On constants the operation is `a ↦ a ^ d`, `q ↦ q ^ d`. -/
theorem adamsOperation_C (c : AQField) :
    adamsOperation d (MvPowerSeries.C c : MvPowerSeries (ι × ℕ) AQField) =
      MvPowerSeries.C (AQField.adams d c) := by
  rw [adamsOperation, RingHom.comp_apply, MvPowerSeries.map_C]
  exact MvPowerSeries.rename_C _ _

/-- The variables `a` and `q` of the coefficients are raised to the power `d`. -/
theorem adamsOperation_a_q :
    adamsOperation (ι := ι) d (MvPowerSeries.C (AQField.a : AQField)) =
        MvPowerSeries.C (AQField.a : AQField) ^ (d : ℕ) ∧
      adamsOperation (ι := ι) d (MvPowerSeries.C (AQField.q : AQField)) =
        MvPowerSeries.C (AQField.q : AQField) ^ (d : ℕ) := by
  rw [adamsOperation_C, adamsOperation_C, ← map_pow, ← map_pow]
  exact ⟨congrArg _ (QuiverSeries.adams_var d.ne_zero 0),
    congrArg _ (QuiverSeries.adams_var d.ne_zero 1)⟩

/-- The first operation is the identity. -/
theorem adamsOperation_one (F : MvPowerSeries (ι × ℕ) AQField) : adamsOperation 1 F = F := by
  have h : AQField.adams (1 : ℕ+) = RingHom.id AQField := RingHom.ext QuiverSeries.adams_one
  have h' : ⇑(powerSumIndex (ι := ι) 1) = id :=
    funext fun p => Prod.ext rfl (by simp [powerSumIndex])
  rw [adamsOperation, h, MvPowerSeries.map_id]
  change MvPowerSeries.rename (powerSumIndex 1) F = F
  simp only [h', MvPowerSeries.rename_id_apply]

/-- Two operations, one after the other. -/
theorem adamsOperation_adamsOperation (e : ℕ+) (F : MvPowerSeries (ι × ℕ) AQField) :
    adamsOperation d (adamsOperation e F) = adamsOperation (d * e) F := by
  have h : (powerSumIndex d : ι × ℕ → ι × ℕ) ∘ powerSumIndex e = powerSumIndex (d * e) := by
    funext p
    refine Prod.ext rfl ?_
    change (d : ℕ) * (e * (p.2 + 1) - 1 + 1) - 1 = (d * e : ℕ+) * (p.2 + 1) - 1
    rw [Nat.sub_add_cancel (Nat.mul_pos e.pos p.2.succ_pos), PNat.mul_coe, mul_assoc]
  have h' (G : MvPowerSeries (ι × ℕ) AQField) :
      MvPowerSeries.rename (powerSumIndex d) (MvPowerSeries.rename (powerSumIndex e) G) =
        MvPowerSeries.rename (powerSumIndex (d * e)) G := by
    rw [MvPowerSeries.rename_rename]
    congr 1
    congr 1
  have hc : (AQField.adams d).comp (AQField.adams e) = AQField.adams (d * e : ℕ+) :=
    RingHom.ext fun c => Assembly.adams_adams d.pos e.pos c
  change MvPowerSeries.rename _ (MvPowerSeries.map (AQField.adams d)
    (MvPowerSeries.rename _ (MvPowerSeries.map (AQField.adams e) F))) = _
  rw [← MvPowerSeries.rename_map, h', adamsOperation, ← hc, MvPowerSeries.map_comp]
  rfl

/-- The operation on polynomials. -/
theorem adamsOperation_coe (P : MvPolynomial (ι × ℕ) AQField) :
    adamsOperation d (P : MvPowerSeries (ι × ℕ) AQField) =
      ((P.map (AQField.adams d)).rename (powerSumIndex d) : MvPolynomial (ι × ℕ) AQField) := by
  rw [← MvPowerSeries.rename_coe, adamsOperation, RingHom.comp_apply]
  congr 1

/-- A polynomial in the power sums, written out in `N` variables for each family. -/
noncomputable def toVariables (N : ℕ) :
    MvPolynomial (ι × ℕ) AQField →ₐ[AQField] MvPolynomial (ι × Fin N) AQField :=
  MvPolynomial.aeval fun p => ∑ j, MvPolynomial.X (p.1, j) ^ (p.2 + 1)

/-- **The variables are raised to the power `d`**, those of the coefficients too. -/
theorem toVariables_adamsOperation (P : MvPolynomial (ι × ℕ) AQField) :
    ∃ Q : MvPolynomial (ι × ℕ) AQField,
      adamsOperation d (P : MvPowerSeries (ι × ℕ) AQField) =
        (Q : MvPowerSeries (ι × ℕ) AQField) ∧
      ∀ N, toVariables N Q =
        MvPolynomial.expand d (MvPolynomial.map (AQField.adams d) (toVariables N P)) := by
  refine ⟨_, adamsOperation_coe d P, fun N => ?_⟩
  induction P using MvPolynomial.induction_on with
  | C r => simp [toVariables]
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | mul_X p m hp =>
    simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.rename_X]
    congr 1
    rw [toVariables, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, map_pow, MvPolynomial.map_X, MvPolynomial.expand_X, ← pow_mul]
    exact congrArg _ (Nat.sub_add_cancel (Nat.mul_pos d.pos m.2.succ_pos))

/-- **Characters.** Let the variables of the family `i` be the exponentials of the weights `ν i j`
of a representation.  Then on polynomials in the power sums with integer coefficients the operation
is the Adams operation on the characters. -/
theorem adamsOperation_character {P : Type} [AddCommMonoid P] {N : ℕ} (ν : ι → Fin N → P)
    (F : MvPolynomial (ι × ℕ) ℤ) :
    ∃ Q : MvPolynomial (ι × ℕ) ℤ,
      adamsOperation d ↑(F.map (Int.castRingHom AQField)) =
        (↑(Q.map (Int.castRingHom AQField)) : MvPowerSeries (ι × ℕ) AQField) ∧
      Q.aeval (fun p => ∑ j, AddMonoidAlgebra.single ((p.2 + 1) • ν p.1 j) (1 : ℤ)) =
        AddMonoidAlgebra.adamsOperation d
          (F.aeval fun p => ∑ j, AddMonoidAlgebra.single ((p.2 + 1) • ν p.1 j) (1 : ℤ)) := by
  refine ⟨F.rename (powerSumIndex d), ?_, ?_⟩
  · rw [adamsOperation_coe, MvPolynomial.map_map, MvPolynomial.map_rename]
    congr 4
    exact RingHom.ext_int _ _
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | mul_X p m hp =>
    simp only [map_mul, hp, MvPolynomial.rename_X, MvPolynomial.aeval_X, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : (powerSumIndex d m).2 + 1 = d * (m.2 + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos d.pos m.2.succ_pos)
    rw [h, mul_nsmul']
    exact (AddMonoidAlgebra.mapDomain_single ..).symm

/-- **The terms of the free energy.** The operation takes `∑ f_A(q, t) s_A(x)` to
`∑ f_A(q ^ d, t ^ d) s_A(x ^ d)`. -/
theorem adamsOperation_partitionFunction {k : ℕ} (f : (Fin k → YoungDiagram) → AQField)
    (n : Fin k × ℕ →₀ ℕ) :
    MvPowerSeries.coeff n (adamsOperation d (partitionFunction f)) =
      ∑ᶠ A, AQField.adams d (f A) * (schurProduct d A).coeff n := by
  have hs (A : Fin k → YoungDiagram) :
      schurProduct d A = MvPolynomial.rename (powerSumIndex d) (schurProduct 1 A) :=
    schurProduct_eq_rename A
  by_cases hn : ∃ m, Finsupp.mapDomain (powerSumIndex d) m = n
  · obtain ⟨m, rfl⟩ := hn
    have h : AQField.adams d (partitionFunction f m) =
        partitionFunction (fun A => AQField.adams d (f A)) m := by
      simp only [partitionFunction_apply, map_sum, map_mul]
      refine Finset.sum_congr rfl fun A _ => congrArg _ ?_
      exact DFunLike.congr_fun (RingHom.ext_rat ((AQField.adams d).comp (algebraMap ℚ AQField))
        (algebraMap ℚ AQField)) _
    have h' := MvPowerSeries.coeff_embDomain_rename (e := powerSumIndex d)
      (MvPowerSeries.map (AQField.adams d) (partitionFunction f)) m
    rw [Finsupp.embDomain_eq_mapDomain] at h'
    refine h'.trans (h.trans (finsum_congr fun A => congrArg _ ?_))
    rw [hs]
    exact (MvPolynomial.coeff_rename_mapDomain _ (powerSumIndex d).injective _ _).symm
  · refine (MvPowerSeries.coeff_rename_eq_zero _ _ fun ⟨m, hm⟩ => hn ⟨m, hm⟩).trans
      (finsum_eq_zero_of_forall_eq_zero fun A => ?_).symm
    rw [hs, MvPolynomial.coeff_rename_eq_zero _ _ _ fun m hm => absurd ⟨m, hm⟩ hn, mul_zero]

end Published2.Plethystic.Sanity
