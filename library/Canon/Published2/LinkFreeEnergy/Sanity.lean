import Canon.LMOV.Basic.Sanity
import Canon.Lemmas.Checks.LMOV
import Canon.Lemmas.Links2.LinkFreeEnergy
import Canon.Published2.Cumulant
import Canon.Published2.LinkFreeEnergy

/-!
# Tests for the free energy of a link

* its exponential is the generating series with the constant term `1`, and every series without
  constant term is the free energy of a family;
* its expansion has the functions `f_A` of Labastida, Mariño, Ooguri and Vafa;
* its coefficients are the connected parts (joint cumulants) of those of the generating series;
* for a split link it has no terms with variables of both parts;
* the coefficients of a knot in the degrees one and two, and the value for the unknot.
-/

namespace Published2.LinkFreeEnergy.Tests

open Homfly LMOV LMOV.Sanity

variable {k : ℕ} {W : (Fin k → YoungDiagram) → AQField}

/-- The free energy has no constant term. -/
theorem constantCoeff_freeEnergy (W : (Fin k → YoungDiagram) → AQField) :
    MvPowerSeries.constantCoeff (freeEnergy W) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (by simp [constantCoeff_partitionFunction]) _
    PowerSeries.constantCoeff_log

/-- The exponential of the free energy is `1 + ∑_{A ≠ 0} W_A s_A(x)`. -/
theorem exp_freeEnergy (W : (Fin k → YoungDiagram) → AQField) :
    (PowerSeries.exp AQField).subst (freeEnergy W) =
      1 + (partitionFunction W - .C (W fun _ => ⊥)) := by
  have h := Checks.LMOV.exp_subst_log_subst
    (Z := 1 + (partitionFunction W - .C (W fun _ => ⊥))) (by simp [constantCoeff_partitionFunction])
  rwa [add_sub_cancel_left] at h

/-- Every series in the power sums without constant term is the free energy of a family. -/
theorem exists_freeEnergy_eq {F : MvPowerSeries (Fin k × ℕ) AQField}
    (hF : MvPowerSeries.constantCoeff F = 0) :
    ∃ W : (Fin k → YoungDiagram) → AQField, W (fun _ => ⊥) = 1 ∧ freeEnergy W = F := by
  obtain ⟨W, hW⟩ := exists_partitionFunction_eq ((PowerSeries.exp AQField).subst F)
  have h1 : W (fun _ => ⊥) = 1 := by
    rw [← constantCoeff_partitionFunction W, hW, QuiverSeries.constantCoeff_exp_subst hF]
  refine ⟨W, h1, QuiverSeries.exp_subst_injective (constantCoeff_freeEnergy W) hF ?_⟩
  rw [exp_freeEnergy, hW, h1, map_one, add_sub_cancel]

/-- The functions `f_A` are those with `F = ∑_d ∑_A (1/d) f_A(q^d, t^d) s_A(x^d)`. -/
theorem isFreeEnergyFamily_iff (hW : W (fun _ => ⊥) = 1) (f : (Fin k → YoungDiagram) → AQField) :
    IsFreeEnergyFamily W f ↔ f (fun _ => ⊥) = 0 ∧ freeEnergy W = plethysticSum f := by
  rw [freeEnergy, hW, map_one]
  exact Checks.LMOV.isFreeEnergyFamily_iff_log hW

/-- **The connected part**: the coefficients of `F`, times the factorials of the exponents, are the
joint cumulants of those of `Z`. -/
theorem jointCumulant_partitionFunction {ι : Type*} [DecidableEq ι] (v : ι → Fin k × ℕ)
    {S : Finset ι} (hS : S.Nonempty) :
    Cumulant.jointCumulant (fun B => LMOV.Cumulant.moment v B (partitionFunction W)) S =
      LMOV.Cumulant.moment v S (freeEnergy W) := by
  refine Eq.trans ?_ (LMOV.Cumulant.cumulant_moment_exp v (constantCoeff_freeEnergy W) hS)
  refine LMOV.Cumulant.cumulant_congr fun B _ ⟨b, hb⟩ => ?_
  rw [exp_freeEnergy, ← Finset.insert_erase hb,
    LMOV.Cumulant.moment_insert v (Finset.notMem_erase b B),
    LMOV.Cumulant.moment_insert v (Finset.notMem_erase b B)]
  simp

/-- **Split links**: where the invariants multiply over two sets of components, the free energy has
no monomial with variables of both. -/
theorem freeEnergy_split (hW : W (fun _ => ⊥) = 1) (s : Finset (Fin k))
    (h : ∀ A, W A = W (fun i => if i ∈ s then A i else ⊥) * W fun i => if i ∈ s then ⊥ else A i)
    {n : Fin k × ℕ →₀ ℕ} (hi : ∃ x ∈ n.support, x.1 ∈ s) (hj : ∃ x ∈ n.support, x.1 ∉ s) :
    freeEnergy W n = 0 := by
  obtain ⟨f, hf, -⟩ := existsUnique_isFreeEnergyFamily hW
  rw [((isFreeEnergyFamily_iff hW f).1 hf).2]
  exact plethysticSum_split hf s h hi hj

/-- The coefficient of the power `p_(m+1)^e` in the generating series of a knot. -/
theorem partitionFunction_single (W : (Fin 1 → YoungDiagram) → AQField) (m e : ℕ) :
    partitionFunction W (Finsupp.single (0, m) e) = ∑ B ∈ diagramsOfSize (e * (m + 1)),
      W (fun _ => B) * algebraMap ℚ AQField (schurCoeff B (Finsupp.single m e)) := by
  rw [partitionFunction_apply, sum_tuples_one, familyDegree_single, if_pos rfl]
  exact Finset.sum_congr rfl fun B _ => by
    rw [tupleCoeff_one, Finsupp.curry_single, Finsupp.single_eq_same]

/-- The generating series of a knot in terms of the free energy, in low degree. -/
theorem partitionFunction_eq (W : (Fin 1 → YoungDiagram) → AQField) {m e : ℕ} (he : e < 3)
    (h0 : e ≠ 0) : partitionFunction W (Finsupp.single (0, m) e) =
      freeEnergy W (Finsupp.single (0, m) e) + (2 : AQField)⁻¹ *
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal e,
          freeEnergy W (Finsupp.single (0, m) a.1) * freeEnergy W (Finsupp.single (0, m) a.2) := by
  have hn : (Finsupp.single ((0 : Fin 1), m) e) ≠ 0 := by simpa
  have h := exp_subst_apply (constantCoeff_freeEnergy W) (n := Finsupp.single (0, m) e)
    (by simpa) hn
  rw [exp_freeEnergy] at h
  have h1 : (1 + (partitionFunction W - .C (W fun _ => ⊥))) (Finsupp.single (0, m) e) =
      partitionFunction W (Finsupp.single (0, m) e) := by
    change MvPowerSeries.coeff (Finsupp.single (0, m) e) (1 + (partitionFunction W - .C _)) =
      MvPowerSeries.coeff (Finsupp.single (0, m) e) (partitionFunction W)
    rw [map_add, map_sub, MvPowerSeries.coeff_one, MvPowerSeries.coeff_C, if_neg hn, if_neg hn,
      sub_zero, zero_add]
  rw [← h1, h]
  congr 2
  change MvPowerSeries.coeff (Finsupp.single (0, m) e) (freeEnergy W * freeEnergy W) = _
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rfl

/-- A knot in the degrees one and two: `F_(1) = W_□`, twice the coefficient of `p₂` is the
difference of the invariants coloured by the row and by the column, and twice that of `p₁²` is their
sum less `W_□²`. -/
theorem freeEnergy_low_degree (W : (Fin 1 → YoungDiagram) → AQField) :
    freeEnergy W pOne = W (fun _ => box) ∧
      2 * freeEnergy W pTwo = W (fun _ => row) - W (fun _ => col) ∧
      2 * freeEnergy W pOneSq = W (fun _ => row) + W (fun _ => col) - W (fun _ => box) ^ 2 := by
  classical
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := schurCoeff_values
  have h0 : freeEnergy W 0 = 0 := constantCoeff_freeEnergy W
  have e1 := partitionFunction_eq W (m := 0) (e := 1) (by decide) one_ne_zero
  have e2 := partitionFunction_eq W (m := 1) (e := 1) (by decide) one_ne_zero
  have e11 := partitionFunction_eq W (m := 0) (e := 2) (by decide) two_ne_zero
  rw [partitionFunction_single, diagramsOfSize_one] at e1
  rw [partitionFunction_single, show 1 * (1 + 1) = 2 from rfl, diagramsOfSize_two,
    Finset.sum_pair row_ne_col, s3, s5] at e2
  rw [partitionFunction_single, show 2 * (0 + 1) = 2 from rfl, diagramsOfSize_two,
    Finset.sum_pair row_ne_col, s2, s4] at e11
  simp [Finset.Nat.sum_antidiagonal_succ, h0, s1] at e1 e2 e11
  rw [← e1] at e11
  refine ⟨e1.symm, ?_, ?_⟩
  · change 2 * freeEnergy W (Finsupp.single (0, 1) 1) = _
    linear_combination (norm := (field_simp; ring)) -2 * e2
  · change 2 * freeEnergy W (Finsupp.single (0, 0) 2) = _
    linear_combination (norm := (field_simp; ring)) -2 * e11

/-- The unknot: `F_(1) = (a - a⁻¹) / (q - q⁻¹)`. -/
theorem freeEnergy_unknot {W : (Fin 1 → YoungDiagram) → AQField}
    (hW : IsColouredHomfly Knot.unknot W) :
    freeEnergy W pOne = ((AQField.a : AQField) - ((AQField.a⁻¹ : AQFieldˣ) : AQField)) /
      ((AQField.q : AQField) - ((AQField.q⁻¹ : AQFieldˣ) : AQField)) :=
  (freeEnergy_low_degree W).1.trans (ColouredSanity.isColouredHomfly_unknot_box hW)

end Published2.LinkFreeEnergy.Tests
