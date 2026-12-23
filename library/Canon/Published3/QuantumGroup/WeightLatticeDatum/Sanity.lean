/-
Tests for the lattice data of the weight lattice.
-/
import Canon.Published3.QuantumGroup.WeightLatticeDatum
import Canon.QuantumGroup.InvariantForm
import Canon.QuantumGroup.RootLattice
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# Tests for the lattice data of the weight lattice

* The pairing with a simple root is the value of every invariant form of the realization, so that
  the relation between `K γ` and `E i` in the quantum group is the published one.
* The fundamental weights exist, and they are dual to the simple roots up to the symmetrizers: for
  `B₂` the pairing of the second one with the second root is `2`.
* On the root lattice the pairing is that of `RootDatum.rootLattice`.  The weight lattice is larger:
  for `𝔰𝔩₂` the pairing takes the value `1`, but only even values on the root lattice.
-/

namespace Published3.WeightLatticeDatumSanity

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]
  (Rz : Realization C h)

/-- The pairing of a weight with a simple root is the symmetrizer times the value on the coroot. -/
theorem pairing_apply (i : I) (γ : Rz.weightLattice) :
    ((weightLatticeDatum Rz).pairing i γ : ℂ) =
      C.d i * (γ : Module.Dual ℂ h) (Rz.coroot i) := by
  simp [weightLatticeDatum, coe_corootValue]

/-- The pairing is the value `(α i | γ)` of every invariant bilinear form of the realization. -/
theorem pairing_eq_form (F : Rz.InvariantForm) (i : I) (γ : Rz.weightLattice) :
    ((weightLatticeDatum Rz).pairing i γ : ℂ) = F.form (Rz.root i) γ := by
  rw [pairing_apply, F.form_root]

/-- **The relation of the quantized enveloping algebra** between `K γ` and `E i`: if `m` is the
integer `(α i | γ)`, then `K γ E i = q ^ m E i K γ`. -/
theorem K_mul_E {k : Type*} [Field k] (q : kˣ) (F : Rz.InvariantForm) (i : I)
    (γ : Rz.weightLattice) {m : ℤ} (hm : (m : ℂ) = F.form (Rz.root i) γ) :
    Uq.K k q (weightLatticeDatum Rz) γ * Uq.E k q _ i =
      ((q ^ m : kˣ) : k) • (Uq.E k q _ i * Uq.K k q _ γ) := by
  rw [Uq.K_mul_E, Int.cast_injective ((pairing_eq_form Rz F i γ).trans hm.symm)]

/-- The distinguished elements are the simple roots. -/
theorem coe_root (i : I) : ((weightLatticeDatum Rz).root i : Module.Dual ℂ h) = Rz.root i :=
  rfl

/-- The fundamental weights exist: there is a weight with the value `1` on the `i`-th simple coroot
and `0` on the others. -/
theorem exists_fundamental [DecidableEq I] (i : I) : ∃ ω : Rz.weightLattice,
    ∀ j, (ω : Module.Dual ℂ h) (Rz.coroot j) = if j = i then 1 else 0 := by
  have hli := Rz.linearIndependent_coroot
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.Basis.span hli).coord i)
  have hv : ∀ j, g (Rz.coroot j) = if j = i then 1 else 0 := fun j => by
    have h1 := LinearMap.congr_fun hg (Module.Basis.span hli j)
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at h1
    rw [← h1]
    exact congrArg g (congrArg Subtype.val (Module.Basis.span_apply hli j)).symm
  exact ⟨⟨g, fun j => ⟨if j = i then 1 else 0, by rw [hv]; split_ifs <;> simp⟩⟩, hv⟩

/-- The pairing of a fundamental weight with the simple roots is given by the symmetrizers. -/
theorem pairing_fundamental [DecidableEq I] {i : I} {ω : Rz.weightLattice}
    (hω : ∀ j, (ω : Module.Dual ℂ h) (Rz.coroot j) = if j = i then 1 else 0) (j : I) :
    (weightLatticeDatum Rz).pairing j ω = if j = i then (C.d i : ℤ) else 0 := by
  have h := pairing_apply Rz j ω
  rw [hω] at h
  split_ifs at h ⊢ with hj
  · subst hj
    exact_mod_cast h.trans (mul_one _)
  · exact_mod_cast h.trans (mul_zero _)

/-- On integer combinations of the simple roots the pairing is that of the root lattice. -/
theorem pairing_sum_root (m : I →₀ ℤ) (j : I) :
    (weightLatticeDatum Rz).pairing j (m.sum fun i n => n • (weightLatticeDatum Rz).root i) =
      (RootDatum.rootLattice C).pairing j m := by
  simp only [map_finsuppSum, map_zsmul, LatticeDatum.pairing_root]
  exact Finsupp.sum_congr fun i _ => by simp

/-- For `𝔰𝔩₂` the pairing with the simple root takes the value `1` on the weight lattice, but only
even values on the root lattice. -/
theorem sl2_values (Rz : Realization (CartanDatum.typeA 1) h) :
    (∃ ω, (weightLatticeDatum Rz).pairing 0 ω = 1) ∧
      ∀ m, Even ((RootDatum.rootLattice (CartanDatum.typeA 1)).pairing 0 m) := by
  constructor
  · obtain ⟨ω, hω⟩ := exists_fundamental Rz 0
    exact ⟨ω, pairing_fundamental Rz hω 0⟩
  · intro m
    refine ⟨m 0, ?_⟩
    rw [← two_mul, mul_comm]
    exact (Finsupp.sum_fintype m _ fun _ => map_zero _).trans (Fin.sum_univ_one _)

/-- For `B₂` the pairing of the second fundamental weight with the second simple root, which is
long, is `2`. -/
theorem typeB2_value (Rz : Realization CartanDatum.typeB2 h) {ω : Rz.weightLattice}
    (hω : ∀ j, (ω : Module.Dual ℂ h) (Rz.coroot j) = if j = 1 then 1 else 0) :
    (weightLatticeDatum Rz).pairing 1 ω = 2 ∧ (weightLatticeDatum Rz).pairing 0 ω = 0 :=
  ⟨pairing_fundamental Rz hω 1, pairing_fundamental Rz hω 0⟩

end Published3.WeightLatticeDatumSanity
