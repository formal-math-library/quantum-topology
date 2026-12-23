/-
Tests for Witten's zeta function of a compact group.
-/
import Canon.RepresentationTheory.WittenZeta
import Canon.RepresentationTheory.Lie.GKModule.Sanity
import Canon.Lemmas.RepresentationTheory.TriangleGroupDual
import Canon.Lemmas.WittenVolume.SU2Irreps
import Canon.Lemmas.WittenVolume.WittenZetaSum
import Mathlib.NumberTheory.ZetaValues

/-!
# Tests for `Representation.wittenZeta`

* Values: `1` at every `m` for the trivial group, `2 + 2 ^ (-m)` for the group of the symmetries
  of a triangle (dimensions 1, 1, 2); at `m = 0` the number of classes.
* A connected group: for `SU(2)` the continuous classes give the series `∑ n ^ (-m)`, so `π ^ 2 / 6`
  at two and infinity at one.
* Bounds: the class of every irreducible `σ` contributes `(dim σ) ^ (-m)`; the function is
  antitone in `m`, every dimension being at least one; for `{±1}` it is at least `2`.
-/

namespace Representation

namespace WittenZetaSanity

open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

omit [CompactSpace G] in
/-- Two irreducible representations of one class have the same dimension. -/
theorem n_eq_of_mk_eq {σ τ : ContinuousIrrep G}
    (h : (Quotient.mk _ σ : UnitaryDual G) = Quotient.mk _ τ) : σ.n = τ.n := by
  obtain ⟨e⟩ := Quotient.exact h
  simpa [Module.finrank_fin_fun] using e.toLinearEquiv.finrank_eq

omit [CompactSpace G] in
/-- The dimension of an irreducible representation is at least one. -/
theorem one_le_n (σ : ContinuousIrrep G) : 1 ≤ σ.n := by
  by_contra h
  have h0 : σ.n = 0 := by omega
  have hS : Subsingleton (Fin σ.n → ℂ) := by rw [h0]; infer_instance
  obtain ⟨a, b, hab⟩ := σ.isIrreducible.exists_pair_ne
  exact hab (Subrepresentation.ext (Subsingleton.elim _ _))

/-- The class of `σ` contributes `(dim σ) ^ (-m)`, whichever member is taken for it. -/
theorem inv_pow_le_wittenZeta (σ : ContinuousIrrep G) (m : ℕ) :
    (σ.n : ℝ≥0∞)⁻¹ ^ m ≤ wittenZeta G m := by
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (Quotient.mk _ σ : UnitaryDual G))
  rw [n_eq_of_mk_eq (G := G) (σ := Quotient.out (s := ContinuousIrrep.setoid G) _)
    (Quotient.out_eq _)]

/-- At `m = 0` every class counts once. -/
theorem wittenZeta_zero : wittenZeta G 0 = ∑' _ : UnitaryDual G, 1 := by
  simp [wittenZeta]

/-- The function is antitone: the terms `(dim V) ^ (-m)` decrease. -/
theorem wittenZeta_anti {m m' : ℕ} (h : m ≤ m') : wittenZeta G m' ≤ wittenZeta G m :=
  ENNReal.tsum_le_tsum fun V => pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 (by
    exact_mod_cast one_le_n (Quotient.out (s := ContinuousIrrep.setoid G) V))) h

/-- Value. For the trivial group the sum is `1` at every `m`. -/
theorem wittenZeta_unit (m : ℕ) : wittenZeta Unit m = 1 := by
  obtain ⟨hs, ⟨V⟩⟩ := UnitaryDual.subsingleton_unit_and_nonempty
  have hV : ∀ W, W = V := fun W => Subsingleton.elim _ _
  rw [wittenZeta, tsum_eq_single V fun W hW => absurd (hV W) hW]
  have h1 : (Quotient.out (s := ContinuousIrrep.setoid Unit) V).n = 1 :=
    n_eq_of_mk_eq (τ := trivialIrrep Unit) ((Quotient.out_eq _).trans (hV _).symm)
  simp [h1]

/-- The trivial representation and the sign of `{±1}` are two classes of dimension one. -/
theorem two_le_wittenZeta_intUnits (m : ℕ) : 2 ≤ wittenZeta ℤˣ m := by
  classical
  have h : ∀ (σ : ContinuousIrrep ℤˣ), σ.n = 1 →
      (Quotient.out (s := ContinuousIrrep.setoid ℤˣ) (Quotient.mk _ σ)).n = 1 := fun σ hσ =>
    (n_eq_of_mk_eq (Quotient.out_eq _)).trans hσ
  let a : UnitaryDual ℤˣ := trivialClass ℤˣ
  let b : UnitaryDual ℤˣ := Quotient.mk _ signIrrep
  refine le_trans ?_ (ENNReal.sum_le_tsum ({a, b} : Finset (UnitaryDual ℤˣ)))
  rw [Finset.sum_pair (trivialClass_ne_sign : a ≠ b)]
  refine le_of_eq ?_
  rw [show (Quotient.out (s := ContinuousIrrep.setoid ℤˣ) a).n = 1 from h (trivialIrrep ℤˣ) rfl,
    show (Quotient.out (s := ContinuousIrrep.setoid ℤˣ) b).n = 1 from h signIrrep rfl]
  norm_num

/-- Value. The group of the symmetries of a triangle has three classes, of dimensions 1, 1, 2. -/
theorem wittenZeta_dihedralGroup_three [TopologicalSpace (DihedralGroup 3)]
    [DiscreteTopology (DihedralGroup 3)] (m : ℕ) :
    wittenZeta (DihedralGroup 3) m = 2 + 2⁻¹ ^ m := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hall, ha, hb, hc⟩ := TriangleGroup.exists_unitaryDual_three
  rw [wittenZeta, tsum_eq_sum (s := {a, b, c}) fun V hV => absurd (by simpa using hall V) hV,
    Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ha, hb, hc]
  norm_num [← add_assoc]

section SU2

open MeasureTheory

attribute [local instance] SU2Rep.compactSpace_su2

/-- Value. The continuous irreducible representations of `SU(2)` have one class of each
dimension, so its zeta function is Riemann's series. -/
theorem wittenZeta_SU2 (m : ℕ) :
    wittenZeta (Matrix.specialUnitaryGroup (Fin 2) ℂ) m = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ m := by
  have : IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    { continuous_inv := SU2Rep.continuous_inv_su2 }
  let _ : MeasurableSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    borel (Matrix.specialUnitaryGroup (Fin 2) ℂ)
  have : BorelSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) := ⟨rfl⟩
  have : IsProbabilityMeasure (Measure.haarMeasure (G := Matrix.specialUnitaryGroup (Fin 2) ℂ) ⊤) :=
    ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ :
      TopologicalSpace.PositiveCompacts (Matrix.specialUnitaryGroup (Fin 2) ℂ)))⟩
  exact (WittenVolume.isIrrepSystem_binaryForms (Measure.haarMeasure ⊤)).wittenZeta_eq_tsum m

/-- Value. For `SU(2)` the zeta function at two is `π ^ 2 / 6`. -/
theorem wittenZeta_SU2_two :
    wittenZeta (Matrix.specialUnitaryGroup (Fin 2) ℂ) 2 = ENNReal.ofReal (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero] at h
  rw [wittenZeta_SU2, ← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable]
  refine tsum_congr fun n => ?_
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.inv_pow,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]

/-- At one the series of `SU(2)` diverges. -/
theorem wittenZeta_SU2_one :
    wittenZeta (Matrix.specialUnitaryGroup (Fin 2) ℂ) 1 = ⊤ := by
  rw [wittenZeta_SU2]
  by_contra h
  refine Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 ?_)
  refine (ENNReal.summable_toReal h).congr fun n => ?_
  rw [pow_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]

end SU2

end WittenZetaSanity

end Representation
