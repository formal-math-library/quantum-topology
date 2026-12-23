/-
Tests for the quantum matrix algebra.
-/
import Canon.Hopf.FRT.Algebra.Sanity
import Canon.Lemmas.Links2.QuantumMatrix.RTT
import Canon.Lemmas.QuantumMatrix.DetCentral
import Canon.Published2.QuantumMatrix.Algebra
import Canon.Published2.QuantumMatrix.Basic.Sanity
import Mathlib.RingTheory.Bialgebra.GroupLike

/-!
# Tests for the quantum matrix algebra

For `O_q(M_n)`: the relations of the generators, the universal property, the comultiplication and
the counit, the classical case, and a case that is not commutative.  For the quantum determinant:
its values for `n = 1` and `n = 2`, and that it is central and grouplike.  For the ideal of
`det_q - 1`: the homomorphisms that vanish on it.
-/

namespace Published2.QuantumMatrix.AlgebraSanity

open QuantumGroup
open scoped TensorProduct

universe u v

variable {R : Type u} [CommRing R] {q : Rˣ} {n : ℕ} {B : Type v} [Ring B] [Algebra R B]

/-- Property. The universal property: a matrix over an algebra is a quantum matrix exactly when it is
the image of the matrix of generators under a homomorphism, which is then unique. -/
theorem isQuantumMatrix_iff_existsUnique (X : Matrix (Fin n) (Fin n) B) :
    IsQuantumMatrix q X ↔
      ∃! f : OqM R q n →ₐ[R] B, ∀ i j, f (FRTBialgebra.gen _ i j) = X i j := by
  constructor
  · exact fun h => ⟨FRTBialgebra.lift X (isRTT_iff_isQuantumMatrix.2 h), FRTBialgebra.lift_gen X _,
      fun f hf => FRTBialgebra.hom_ext fun i j => (hf i j).trans (FRTBialgebra.lift_gen X _ i j).symm⟩
  · rintro ⟨f, hf, -⟩
    have h := (FRTBialgebra.isRTT_gen (glRMatrix q⁻¹ n)).map f
    rwa [show (FRTBialgebra.gen (glRMatrix q⁻¹ n)).map f = X from Matrix.ext hf,
      isRTT_iff_isQuantumMatrix] at h

/-- Value. The relations of the generators of `O_q(M_n)`. -/
theorem gen_relations (R : Type u) [CommRing R] (q : Rˣ) (n : ℕ) :
    ∀ x : Matrix (Fin n) (Fin n) (OqM R q n), x = FRTBialgebra.gen _ →
    (∀ i k l, k < l → x i l * x i k = (q : R) • (x i k * x i l)) ∧
      (∀ i j k, i < j → x j k * x i k = (q : R) • (x i k * x j k)) ∧
      (∀ i j k l, i < j → k < l → x i l * x j k = x j k * x i l) ∧
      ∀ i j k l, i < j → k < l →
        x j l * x i k - x i k * x j l = ((q : R) - ↑q⁻¹) • (x i l * x j k) := by
  rintro _ rfl
  have h := (isQuantumMatrix_iff_existsUnique (q := q) (FRTBialgebra.gen (glRMatrix q⁻¹ n))).2
    ⟨AlgHom.id R _, fun _ _ => rfl, fun f hf => FRTBialgebra.hom_ext hf⟩
  exact ⟨fun i _ _ => h.row i, fun _ _ k => h.column k, fun _ _ _ _ => h.antidiagonal,
    fun _ _ _ _ => h.diagonal⟩

/-- Value. The comultiplication and the counit on the generators of `O_q(M_n)`. -/
theorem comul_counit_gen (i j : Fin n) :
    Coalgebra.comul (R := R) (FRTBialgebra.gen _ i j : OqM R q n) =
        ∑ k, (FRTBialgebra.gen _ i k : OqM R q n) ⊗ₜ[R] (FRTBialgebra.gen _ k j : OqM R q n) ∧
      Coalgebra.counit (R := R) (FRTBialgebra.gen _ i j : OqM R q n) = if i = j then 1 else 0 :=
  ⟨FRTBialgebra.comul_gen _ i j, FRTBialgebra.counit_gen _ i j⟩

/-- Value. For `q = 1` the quantum matrix algebra is the polynomial ring in the entries of a
matrix. -/
theorem exists_algEquiv_mvPolynomial (R : Type) [CommRing R] (n : ℕ) :
    ∃ e : OqM R 1 n ≃ₐ[R] MvPolynomial (Fin n × Fin n) R,
      ∀ i j, e (FRTBialgebra.gen _ i j) = MvPolynomial.X (i, j) := by
  have h : glRMatrix (1 : Rˣ)⁻¹ n = 1 := by
    ext x y
    simp [glRMatrix, Matrix.one_apply, eq_comm]
  unfold OqM rMatrix
  rw [h]
  exact FRTBialgebra.AlgebraSanity.exists_algEquiv_polynomial

/-- Non-example. For `q = 2` the algebra of quantum `2 × 2` matrices over the rationals is not
commutative. -/
theorem oqM_not_commutative :
    ∃ x y : OqM ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 2, x * y ≠ y * x := by
  obtain ⟨f, hf, -⟩ :=
    (isQuantumMatrix_iff_existsUnique _).1 BasicSanity.isQuantumMatrix_example
  refine ⟨FRTBialgebra.gen _ 0 1, FRTBialgebra.gen _ 0 0, fun e => absurd (congrArg f e) ?_⟩
  rw [map_mul, map_mul, hf, hf]
  decide +kernel

/-- Value. The quantum determinants of `O_q(M_1)` and `O_q(M_2)`. -/
theorem det_values (R : Type u) [CommRing R] (q : Rˣ) :
    det R q 1 = FRTBialgebra.gen _ 0 0 ∧
      ∀ x : Matrix (Fin 2) (Fin 2) (OqM R q 2), x = FRTBialgebra.gen _ →
        det R q 2 = x 0 0 * x 1 1 - (↑q⁻¹ : R) • (x 0 1 * x 1 0) ∧
        det R q 2 = x 1 1 * x 0 0 - (q : R) • (x 0 1 * x 1 0) := by
  constructor
  · have hi : inversions (id : Fin 1 → Fin 1) = 0 := by decide
    simp [det, qdet, hi]
  rintro x rfl
  have h01 : (0 : Fin 2) < 1 := Fin.zero_lt_one
  obtain ⟨-, -, h, h'⟩ := gen_relations R q 2 _ rfl
  have h1 : det R q 2 = FRTBialgebra.gen _ 0 0 * FRTBialgebra.gen _ 1 1 -
      (↑q⁻¹ : R) • (FRTBialgebra.gen _ 0 1 * FRTBialgebra.gen _ 1 0) := by
    have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    have hi : inversions ((1 : Equiv.Perm (Fin 2)) : Fin 2 → Fin 2) = 0 := by decide
    have hs : inversions (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) = 1 := by decide
    rw [det, qdet, hu, Finset.sum_insert (by decide), Finset.sum_singleton, hi, hs, h 0 1 0 1 h01 h01]
    simp [sub_eq_add_neg]
  refine ⟨h1, ?_⟩
  rw [h1]
  linear_combination (norm := module) -h' 0 1 0 1 h01 h01

/-- Property. The quantum determinant is central. -/
theorem det_commute (a : OqM R q n) : Commute (det R q n) a := by
  have h : a ∈ Algebra.adjoin R (Set.range fun p : Fin n × Fin n =>
      FRTBialgebra.gen (glRMatrix q⁻¹ n) p.1 p.2) := by
    rw [FRTBialgebra.adjoin_range_gen]
    trivial
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact (isQuantumMatrix_iff_isQMatrix.1 (isRTT_iff_isQuantumMatrix.1
      (FRTBialgebra.isRTT_gen _))).qdet_commute p.1 p.2
  | algebraMap r => exact Algebra.commute_algebraMap_right r _
  | add a b _ _ ha hb => exact ha.add_right hb
  | mul a b _ _ ha hb => exact ha.mul_right hb

/-- Property. The quantum determinant is grouplike. -/
theorem isGroupLikeElem_det : IsGroupLikeElem R (det R q n) where
  counit_eq_one := by
    refine (map_qdet (Bialgebra.counitAlgHom R (OqM R q n)) q _).trans ?_
    have h : (fun i j => Bialgebra.counitAlgHom R (OqM R q n)
        (FRTBialgebra.gen (glRMatrix q⁻¹ n) i j)) = fun i j => if i = j then (1 : R) else 0 :=
      funext₂ (FRTBialgebra.counit_gen _)
    rw [h, qdet_diagonal q fun _ => (1 : R)]
    simp
  comul_eq_tmul_self := by
    refine (map_qdet (Bialgebra.comulAlgHom R (OqM R q n)) q _).trans ?_
    exact (congrArg (qdet q) (funext₂ (FRTBialgebra.comul_gen _))).trans
      ((isQuantumMatrix_iff_isQMatrix.1 (isRTT_iff_isQuantumMatrix.1
        (FRTBialgebra.isRTT_gen _))).qdet_tmul _)

/-- Property. A homomorphism out of `O_q(M_n)` vanishes on the ideal of `det_q - 1` exactly when the
image of the matrix of generators has quantum determinant `1`. -/
theorem detIdeal_le_ker_iff (f : OqM R q n →ₐ[R] B) :
    (∀ a ∈ detIdeal R q n, f a = 0) ↔ qdet q (fun i j => f (FRTBialgebra.gen _ i j)) = 1 := by
  have h : f (det R q n - 1) = qdet q (fun i j => f (FRTBialgebra.gen _ i j)) - 1 := by
    rw [map_sub, map_one]
    exact congrArg (· - 1) (map_qdet f q _)
  rw [← sub_eq_zero, ← h]
  refine ⟨fun H => H _ (TwoSidedIdeal.subset_span rfl), fun H a ha => ?_⟩
  have h' : detIdeal R q n ≤ TwoSidedIdeal.ker f :=
    TwoSidedIdeal.span_le.2 (Set.singleton_subset_iff.2 ((TwoSidedIdeal.mem_ker f).2 H))
  exact (TwoSidedIdeal.mem_ker f).1 (h' ha)

/-- Value. For `n = 0` the quantum determinant is `1`, and the ideal of `det_q - 1` is zero. -/
theorem detIdeal_zero : det R q 0 = 1 ∧ detIdeal R q 0 = ⊥ := by
  have h : det R q 0 = 1 := by simp [det, qdet, inversions]
  refine ⟨h, le_bot_iff.1 (TwoSidedIdeal.span_le.2 ?_)⟩
  rw [h, sub_self]
  exact Set.singleton_subset_iff.2 (TwoSidedIdeal.zero_mem _)

/-- Non-example. Over a non-trivial ring the ideal of `det_q - 1` is not the whole algebra. -/
theorem one_notMem_detIdeal [Nontrivial R] : (1 : OqM R q n) ∉ detIdeal R q n := by
  intro h
  have h' := (detIdeal_le_ker_iff (Bialgebra.counitAlgHom R (OqM R q n))).2
    ((map_qdet (Bialgebra.counitAlgHom R (OqM R q n)) q _).symm.trans
      isGroupLikeElem_det.counit_eq_one) 1 h
  exact one_ne_zero ((map_one _).symm.trans h')

end Published2.QuantumMatrix.AlgebraSanity
