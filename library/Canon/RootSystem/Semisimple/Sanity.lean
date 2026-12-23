/-
Tests of the Cartan data of semisimple Lie algebras.
-/
import Canon.RootSystem.Semisimple
import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Canon.RootSystem.Basic.Sanity
import Canon.RootSystem.Datum.Sanity
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.PositiveRoots
import Canon.Lemmas.RootSystem.RankOne

/-!
# Tests of `Canon.RootSystem.Semisimple`

The Cartan data of every type of the classification, `A_n`, `B_n`, `C_n`, `D_n`, `E₆`, `E₇`,
`E₈`, `F₄` and `G₂`, are those of semisimple Lie algebras, and so are their orthogonal sums, such
as the datum of type `A₁ × A₁`, which is not that of a simple Lie algebra: some datum of rank
two with `a₀₁ = 0` is semisimple.  The affine datum `A₁⁽¹⁾` is not, as it is not of finite
type, although its symmetrizers are `1`.  A datum of rank one with symmetrizer `2`, the datum
of `sl₂` with the invariant form scaled by `2`, is not, although it is of finite type; and the
datum of type `A₁ × A₁` with symmetrizers `(1, 2)` is not, as the second factor is not
normalised, although some symmetrizer is `1`.  Neither are the affine datum `A₂⁽¹⁾`, in which
every pair of indices spans a datum of finite type, and a hyperbolic datum, whose Cartan matrix
is not singular.  The Cartan matrix determines the datum of a semisimple Lie algebra.

The data of simple Lie algebras are the indecomposable data of semisimple Lie algebras.  A
datum of a semisimple Lie algebra has finitely many roots, and some symmetrizer is `1` when the
index type is not empty.
-/

namespace QuantumGroup

namespace CartanDatum

namespace SemisimpleSanity

open RootSanity

/-- The type `A_n` is the datum of a semisimple Lie algebra. -/
theorem isSemisimple_typeA (n : ℕ) : (typeA n).IsSemisimple :=
  ⟨isFiniteType_typeA n, isNormalized_typeA n⟩

/-- The type `B₂`, with symmetrizers `(1, 2)`, is the datum of a semisimple Lie algebra. -/
theorem isSemisimple_typeB2 : typeB2.IsSemisimple :=
  ⟨isFiniteType_small.2.1, isNormalized_typeB2⟩

/-- The type `G₂`, with symmetrizers `(1, 3)`, is the datum of a semisimple Lie algebra. -/
theorem isSemisimple_typeG2 : typeG2.IsSemisimple :=
  ⟨isFiniteType_small.2.2, isNormalized_typeG2⟩

/-- The type `A₁ × A₁` is the datum of a semisimple Lie algebra, and it is not indecomposable:
the Lie algebra is not simple. -/
theorem isSemisimple_typeA1A1 : typeA1A1.IsSemisimple ∧ ¬ typeA1A1.IsIndecomposable :=
  ⟨⟨typeA1A1_isFiniteType_and_not_isIndecomposable.1,
    isNormalized_of_forall_d_eq_one _ fun _ => rfl⟩,
    typeA1A1_isFiniteType_and_not_isIndecomposable.2⟩

/-- The types `B_n`, with symmetrizers `(2, …, 2, 1)`, are data of semisimple Lie algebras. -/
theorem isSemisimple_typeB (n : ℕ) : (FiniteTypes.typeB n).IsSemisimple := by
  refine ⟨FiniteTypes.isFiniteType_typeB n, fun S hS hc => ?_⟩
  -- the component of any index contains the last index, which is short
  suffices h : ∀ (k : ℕ) (i : Fin n), i.val + 1 + k = n → i ∈ S → ∃ j ∈ S, j.val + 1 = n by
    obtain ⟨i, hi⟩ := hS
    obtain ⟨j, hj, hjn⟩ := h (n - (i.val + 1)) i (by omega) hi
    exact ⟨j, hj, by simp [FiniteTypes.typeB, hjn]⟩
  intro k
  induction k with
  | zero => exact fun i h hi => ⟨i, hi, by omega⟩
  | succ k ih =>
    intro i h hi
    by_contra hne
    have hlink : (FiniteTypes.typeB n).IsLinked i ⟨i.val + 1, by omega⟩ := by
      simp only [IsLinked, FiniteTypes.typeB, Matrix.transpose_apply, CartanMatrix.B,
        Matrix.of_apply, Fin.ext_iff]
      split_ifs <;> omega
    exact hc i hi _ (fun hmem => hne (ih _ (by simp; omega) hmem)) hlink

/-- The types `C_n`, `n ≥ 2`, with symmetrizers `(1, …, 1, 2)`, are data of semisimple Lie
algebras: the short simple roots have square length `2` and the long one `4`. -/
theorem isSemisimple_typeC (m : ℕ) : (FiniteTypes.typeC (m + 2)).IsSemisimple := by
  refine ⟨FiniteTypes.isFiniteType_typeC _, fun S hS hc => ?_⟩
  obtain ⟨i, hi⟩ := hS
  by_cases hlast : i.val + 1 = m + 2
  · let j : Fin (m + 2) := ⟨m, by omega⟩
    have hlink : (FiniteTypes.typeC (m + 2)).IsLinked i j := by
      simp only [IsLinked, FiniteTypes.typeC, Matrix.transpose_apply, CartanMatrix.C,
        Matrix.of_apply, Fin.ext_iff, j]
      split_ifs <;> omega
    exact ⟨j, by_contra fun hj => hc i hi j hj hlink, by simp [FiniteTypes.typeC, j]⟩
  · exact ⟨i, hi, by simp only [FiniteTypes.typeC, if_neg hlast]⟩

/-- The types `D_n`, `n ≥ 2`, with all symmetrizers `1`, are data of semisimple Lie algebras. -/
theorem isSemisimple_typeD (m : ℕ) : (FiniteTypes.typeD (m + 2)).IsSemisimple :=
  ⟨FiniteTypes.isFiniteType_typeD m, isNormalized_of_forall_d_eq_one _ fun _ => rfl⟩

/-- The exceptional types `E₆`, `E₇` and `E₈` are data of semisimple Lie algebras. -/
theorem isSemisimple_typeE :
    FiniteTypes.typeE6.IsSemisimple ∧ FiniteTypes.typeE7.IsSemisimple ∧
      FiniteTypes.typeE8.IsSemisimple :=
  ⟨⟨FiniteTypes.isFiniteType_typeE6, isNormalized_of_forall_d_eq_one _ fun _ => rfl⟩,
    ⟨FiniteTypes.isFiniteType_typeE7, isNormalized_of_forall_d_eq_one _ fun _ => rfl⟩,
    ⟨FiniteTypes.isFiniteType_typeE8, isNormalized_of_forall_d_eq_one _ fun _ => rfl⟩⟩

/-- The type `F₄`, with symmetrizers `(1, 1, 2, 2)`, is the datum of a semisimple Lie algebra. -/
theorem isSemisimple_typeF4 : FiniteTypes.typeF4.IsSemisimple :=
  ⟨FiniteTypes.isFiniteType_typeF4, by decide⟩

/-- An orthogonal sum of two data is that of a semisimple Lie algebra exactly when both are: a
direct product of Lie algebras is semisimple exactly when both factors are. -/
theorem isSemisimple_sum_iff {I J : Type*} [Fintype I] [Fintype J] (C : CartanDatum I)
    (C' : CartanDatum J) :
    (FiniteTypes.sum C C').IsSemisimple ↔ C.IsSemisimple ∧ C'.IsSemisimple := by
  simp only [IsSemisimple, FiniteTypes.isFiniteType_sum_iff, FiniteTypes.isNormalized_sum_iff]
  tauto

/-- The affine type `A₂⁽¹⁾` is not the datum of a semisimple Lie algebra, although all its
symmetrizers are `1` and any two of its indices span a datum of finite type: the square length
of `(1, 1, 1)` is `0`. -/
theorem not_isSemisimple_affineA2 :
    ¬ FiniteTypes.affineA2.IsSemisimple ∧
      ∀ i j, i ≠ j → FiniteTypes.affineA2.cartan i j * FiniteTypes.affineA2.cartan j i < 4 := by
  refine ⟨fun h => absurd (h.1 ![1, 1, 1] (by decide)) (by decide), fun i j h => ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

/-- A hyperbolic datum of rank two is not the datum of a semisimple Lie algebra, although its
symmetrizers are `1` and its Cartan matrix has determinant `-5`. -/
theorem not_isSemisimple_hyperbolicRankTwo :
    ¬ FiniteTypes.hyperbolicRankTwo.IsSemisimple ∧ FiniteTypes.hyperbolicRankTwo.cartan.det = -5 :=
  ⟨fun h => absurd (h.1 ![1, 1] (by decide)) (by decide), by decide⟩

/-- The Cartan matrix of a semisimple Lie algebra determines the datum: there is one choice of
symmetrizers. -/
theorem IsSemisimple.d_eq {I : Type*} [Fintype I] {C C' : CartanDatum I} (h : C.IsSemisimple)
    (h' : C'.IsSemisimple) (hc : C.cartan = C'.cartan) : C.d = C'.d :=
  h.2.d_eq h'.2 hc

/-- The affine type `A₁⁽¹⁾` is not the datum of a semisimple Lie algebra, although both of its
symmetrizers are `1`. -/
theorem not_isSemisimple_affineA1 : ¬ affineA1.IsSemisimple ∧ ∀ i, affineA1.d i = 1 :=
  ⟨fun h => not_isFiniteType_affineA1 h.1, by decide⟩

/-- The type `A₁ × A₁` with symmetrizers `(1, 2)` is not the datum of a semisimple Lie algebra,
although it is of finite type and its first symmetrizer is `1`: the form is not normalised on
the second factor. -/
theorem not_isSemisimple_typeA1A1Scaled :
    ¬ typeA1A1Scaled.IsSemisimple ∧ typeA1A1Scaled.IsFiniteType ∧ typeA1A1Scaled.d 0 = 1 :=
  ⟨fun h => not_isNormalized_typeA1A1Scaled h.2, (isFiniteType_fin_two_iff _).mpr (by decide),
    by decide⟩

/-- A datum of type `A₁ × A₁` whose second symmetrizer is `2` is not that of a semisimple Lie
algebra, whatever the first one is: the second simple factor is not normalised. -/
theorem not_isSemisimple_of_cartan_eq_zero (C : CartanDatum (Fin 2)) (h : C.cartan 0 1 = 0)
    (h1 : C.d 1 = 2) : ¬ C.IsSemisimple := by
  intro hs
  obtain ⟨j, hj, hd⟩ := hs.2 {1} (Finset.singleton_nonempty 1) (fun i hi k hk hl => by
    obtain rfl : i = 1 := Finset.mem_singleton.1 hi
    have hk0 : k = 0 := by
      clear hl; revert hk; revert k; decide
    subst hk0
    rw [IsLinked, (RootSanity.cartan_eq_zero_comm C 0 1).1 h] at hl
    exact lt_irrefl _ hl)
  rw [Finset.mem_singleton.1 hj, h1] at hd
  exact absurd hd (by decide)

/-- Some datum of rank two whose two simple roots are orthogonal, a datum of type `A₁ × A₁`, is
the datum of a semisimple Lie algebra. -/
theorem exists_isSemisimple_cartan_eq_zero :
    ∃ C : CartanDatum (Fin 2), C.cartan 0 1 = 0 ∧ C.IsSemisimple :=
  ⟨typeA1A1, by decide, isSemisimple_typeA1A1.1⟩

/-- A datum of rank one with symmetrizer `2`, the datum of `sl₂` with the invariant form scaled
by `2`, is not the datum of a semisimple Lie algebra, although it is of finite type. -/
theorem not_isSemisimple_of_d_eq_two (C : CartanDatum (Fin 1)) (h : C.d 0 = 2) :
    ¬ C.IsSemisimple ∧ C.IsFiniteType := by
  refine ⟨fun hs => ?_, isFiniteType_fin_one C⟩
  obtain ⟨i, hi⟩ := hs.2.exists_d_eq_one
  rw [Subsingleton.elim i 0, h] at hi
  exact absurd hi (by decide)

/-- The data of simple Lie algebras are the indecomposable data of semisimple Lie algebras. -/
theorem isSimple_iff_isSemisimple_and_isIndecomposable {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) : C.IsSimple ↔ C.IsSemisimple ∧ C.IsIndecomposable := by
  constructor
  · rintro ⟨hf, hi, hd⟩
    exact ⟨⟨hf, (isNormalized_iff_exists_of_isIndecomposable C hi).2 hd⟩, hi⟩
  · rintro ⟨⟨hf, hn⟩, hi⟩
    exact ⟨hf, hi, (isNormalized_iff_exists_of_isIndecomposable C hi).1 hn⟩

/-- The datum of a semisimple Lie algebra has finitely many roots. -/
theorem IsSemisimple.finite_roots {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (h : C.IsSemisimple) : C.roots.Finite :=
  h.1.finite_roots

/-- In the datum of a semisimple Lie algebra on a nonempty index type some symmetrizer is
`1`. -/
theorem IsSemisimple.exists_d_eq_one {I : Type*} [Fintype I] [Nonempty I] {C : CartanDatum I}
    (h : C.IsSemisimple) : ∃ i, C.d i = 1 :=
  h.2.exists_d_eq_one

end SemisimpleSanity

end CartanDatum

end QuantumGroup
