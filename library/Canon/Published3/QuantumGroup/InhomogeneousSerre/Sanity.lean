/-
Tests for the inhomogeneous quantum Serre relation.
-/
import Canon.Published3.QuantumGroup.InhomogeneousSerre
import Canon.Lemmas.Links3.QuantumGroup.SplitPair
import Canon.Lemmas.Skein.TorusPresentation
import Canon.Lemmas.Skein.TorusThreadedBasis
import Canon.Skein.Torus.CyclicCommutator

/-!
# Tests for `Published3.InhomogeneousSerre`

Examples: the generators `F_i`, `F_j` of a quantum group, with `c = 0`; the elements
`F_i - c_i E_i K_i⁻¹` of the split quantum symmetric pair; two curves of the torus that meet once,
and every triple with the cyclic commutator relations. Scalars fix the constants, and the relation
of Dolan and Grady follows.
-/

namespace Published3

open QuantumGroup

section General

variable {k B : Type*} [CommRing k] [Ring B] [Algebra k B] {q : kˣ} {c : k} {x y : B}

/-- The left side is the quantum Serre element with the exponent `2 = 1 - a_ij`. -/
theorem inhomogeneousSerre_iff_qSerre : InhomogeneousSerre q c x y ↔ qSerre k q 2 x y = c • y := by
  rw [qSerre_exp_two]
  rfl

/-- For commuting `x` and `y` the relation is `(2 - q - q⁻¹) x² y = c y`. -/
theorem inhomogeneousSerre_of_commute (h : Commute x y) :
    InhomogeneousSerre q c x y ↔ (2 - q - ((q⁻¹ : kˣ) : k)) • (x ^ 2 * y) = c • y := by
  have h1 : x * y * x = x ^ 2 * y := by rw [mul_assoc, ← h.eq, ← mul_assoc, sq]
  have h2 : y * x ^ 2 = x ^ 2 * y := (h.pow_left 2).eq.symm
  rw [InhomogeneousSerre, h1, h2]
  refine Eq.congr_left ?_
  module

/-- **The relation of Dolan and Grady**, the tridiagonal relation of Terwilliger: `x` commutes with
`x² y - (q + q⁻¹) x y x + y x² - c y`. -/
theorem InhomogeneousSerre.dolanGrady (h : InhomogeneousSerre q c x y) :
    x ^ 3 * y - ((q : k) + 1 + ((q⁻¹ : kˣ) : k)) • (x ^ 2 * y * x) +
        ((q : k) + 1 + ((q⁻¹ : kˣ) : k)) • (x * y * x ^ 2) - y * x ^ 3 =
      c • (x * y - y * x) := by
  have h1 := congrArg (x * ·) h
  have h2 := congrArg (· * x) h
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, pow_succ, pow_zero,
    one_mul, ← mul_assoc] at h1 h2 ⊢
  linear_combination (norm := module) h1 - h2

end General

section QuantumGroups

variable (k : Type*) [Field k] (q : kˣ) {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  (R : LatticeDatum C Λ) {i j : I}

/-- The generators `F_i` and `F_j` of a quantum group with `a_ij = -1` satisfy the relation with
`c = 0`. -/
theorem inhomogeneousSerre_F (h : C.cartan i j = -1) :
    InhomogeneousSerre (q ^ C.d i) (0 : k) (Uq.F k q R i) (Uq.F k q R j) := by
  have hij : i ≠ j := by
    rintro rfl
    rw [C.cartan_diag] at h
    norm_num at h
  have hF := Uq.qSerre_F (k := k) (q := q) (R := R) hij
  rwa [show C.serreExp i j = 2 by simp [CartanDatum.serreExp, h], ← zero_smul k (Uq.F k q R j),
    ← inhomogeneousSerre_iff_qSerre] at hF

/-- **The split quantum symmetric pair.** The elements `B_i = F_i - c_i E_i K_i⁻¹` of a quantum
group satisfy the relation with the scalar `-q_i c_i` when `a_ij = -1`. -/
theorem inhomogeneousSerre_splitPair (h : C.cartan i j = -1)
    (hq : ((q ^ C.d i : kˣ) : k) ^ 2 ≠ 1) (c : I → k) :
    InhomogeneousSerre (q ^ C.d i) (-(((q ^ C.d i : kˣ) : k) * c i))
      (Uq.F k q R i - c i • (Uq.E k q R i * Uq.K k q R (-R.root i)))
      (Uq.F k q R j - c j • (Uq.E k q R j * Uq.K k q R (-R.root j))) :=
  splitPair_serre k q R h hq c

end QuantumGroups

section Curves

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {A : Rˣ}

/-- The cyclic commutator relations of three elements, written out. -/
theorem cyclicCommutatorRelators_subset_iff (a b c : B) :
    Skein.cyclicCommutatorRelators A ![a, b, c] ⊆ {0} ↔
      (A : R) • (a * b) - ((A⁻¹ : Rˣ) : R) • (b * a) = ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • c ∧
      (A : R) • (b * c) - ((A⁻¹ : Rˣ) : R) • (c * b) = ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • a ∧
      (A : R) • (c * a) - ((A⁻¹ : Rˣ) : R) • (a * c) = ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • b := by
  rw [Skein.cyclicCommutatorRelators, Set.range_subset_iff]
  refine ⟨fun h => ⟨sub_eq_zero.1 (h 0), sub_eq_zero.1 (h 1), sub_eq_zero.1 (h 2)⟩, fun h i => ?_⟩
  fin_cases i
  · exact sub_eq_zero.2 h.1
  · exact sub_eq_zero.2 h.2.1
  · exact sub_eq_zero.2 h.2.2

/-- The relation with `q = A²` and `c = -δ²` in terms of the commutator `[x, y]_A`, where
`δ = A² - A⁻²`. -/
theorem inhomogeneousSerre_iff_commutator {x y z : B}
    (hz : (A : R) • (x * y) - ((A⁻¹ : Rˣ) : R) • (y * x) = z) :
    InhomogeneousSerre (A ^ 2) (-((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2) x y ↔
      (A : R) • (z * x) - ((A⁻¹ : Rˣ) : R) • (x * z) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 • y := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  have hq : (((A ^ 2 : Rˣ)⁻¹ : Rˣ) : R) = ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have h : (A : R) • (z * x) - ((A⁻¹ : Rˣ) : R) • (x * z) =
      -(x ^ 2 * y - ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • (x * y * x) + y * x ^ 2) := by
    simp only [← hz, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, pow_two x, ← mul_assoc]
    linear_combination (norm := module) -hA • (y * x * x + x * x * y)
  rw [h, InhomogeneousSerre, hq, Units.val_pow_eq_pow_val, neg_smul, neg_eq_iff_eq_neg]

/-- The relation of `y` and `x` in terms of the commutator `[x, y]_A`. -/
theorem inhomogeneousSerre_symm_iff_commutator {x y z : B}
    (hz : (A : R) • (x * y) - ((A⁻¹ : Rˣ) : R) • (y * x) = z) :
    InhomogeneousSerre (A ^ 2) (-((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2) y x ↔
      (A : R) • (y * z) - ((A⁻¹ : Rˣ) : R) • (z * y) =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 • x := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  have hq : (((A ^ 2 : Rˣ)⁻¹ : Rˣ) : R) = ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have h : (A : R) • (y * z) - ((A⁻¹ : Rˣ) : R) • (z * y) =
      -(y ^ 2 * x - ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • (y * x * y) + x * y ^ 2) := by
    simp only [← hz, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, pow_two y, ← mul_assoc]
    linear_combination (norm := module) -hA • (x * y * y + y * y * x)
  rw [h, InhomogeneousSerre, hq, Units.val_pow_eq_pow_val, neg_smul, neg_eq_iff_eq_neg]

/-- **Curves that meet once.** Where `δ` is invertible, the relations of `x`, `y` and of `y`, `x`
hold exactly when a third element completes the two to a triple with the cyclic commutator relations
`[x, y]_A = δ z`, `[y, z]_A = δ x`, `[z, x]_A = δ y`. -/
theorem inhomogeneousSerre_and_symm_iff {x y : B} {d : R}
    (hd : d * ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) = 1) :
    InhomogeneousSerre (A ^ 2) (-((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2) x y ∧
        InhomogeneousSerre (A ^ 2) (-((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2) y x ↔
      ∃ z, Skein.cyclicCommutatorRelators A ![x, y, z] ⊆ {0} := by
  set e := (A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2
  have he : ∀ u v : B, e • u = e ^ 2 • v ↔ u = e • v := fun u v => by
    refine ⟨fun h => ?_, fun h => by rw [h, smul_smul, sq]⟩
    have h1 := congrArg (d • ·) h
    simpa only [smul_smul, hd, one_smul, sq, ← mul_assoc, one_mul] using h1
  have hc : ∀ u v : B, (A : R) • (e • u * v) - ((A⁻¹ : Rˣ) : R) • (v * e • u) =
      e • ((A : R) • (u * v) - ((A⁻¹ : Rˣ) : R) • (v * u)) := fun u v => by
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  have hc' : ∀ u v : B, (A : R) • (v * e • u) - ((A⁻¹ : Rˣ) : R) • (e • u * v) =
      e • ((A : R) • (v * u) - ((A⁻¹ : Rˣ) : R) • (u * v)) := fun u v => by
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  simp only [cyclicCommutatorRelators_subset_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hz : (A : R) • (x * y) - ((A⁻¹ : Rˣ) : R) • (y * x) =
        e • d • ((A : R) • (x * y) - ((A⁻¹ : Rˣ) : R) • (y * x)) := by
      rw [smul_smul, mul_comm, hd, one_smul]
    refine ⟨_, hz, ?_, ?_⟩
    · rwa [inhomogeneousSerre_symm_iff_commutator hz, hc', he] at h2
    · rwa [inhomogeneousSerre_iff_commutator hz, hc, he] at h1
  · rintro ⟨z, hz, h1, h2⟩
    rw [inhomogeneousSerre_iff_commutator hz, inhomogeneousSerre_symm_iff_commutator hz, hc, hc',
      he, he]
    exact ⟨h2, h1⟩

/-- **Two curves of the torus that meet once**, of the slopes `(1, 0)` and `(0, 1)`. -/
theorem inhomogeneousSerre_torus (R : Type*) [CommRing R] (A : Rˣ) :
    InhomogeneousSerre (A ^ 2) (-((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2)
      (Skein.torusThreaded R A (1, 0)) (Skein.torusThreaded R A (0, 1)) := by
  have h := (Skein.torusThreaded_isThreadedFamily R A).torusRelations
  have h1 : Skein.TorusProductToSum.zp A 1 = (A : R) := Skein.TorusProductToSum.zp_one A
  have h2 : Skein.TorusProductToSum.zp A (-1) = ((A⁻¹ : Rˣ) : R) :=
    Skein.TorusProductToSum.zp_neg_one A
  have h3 : Skein.TorusProductToSum.zp A 2 = (A : R) ^ 2 := by
    simp [Skein.TorusProductToSum.zp, zpow_ofNat]
  have h4 : Skein.TorusProductToSum.zp A (-2) = ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [Skein.TorusProductToSum.zp, zpow_neg, ← inv_zpow, zpow_ofNat, Units.val_pow_eq_pow_val]
  have e0 := h.comm₀
  have e2 := h.comm₂
  rw [h1, h2, h3, h4] at e0 e2
  rw [inhomogeneousSerre_iff_commutator e0, smul_mul_assoc, mul_smul_comm, smul_comm _ (_ - _),
    smul_comm _ (_ - _), ← smul_sub, e2, smul_smul, ← sq]

end Curves

end Published3
