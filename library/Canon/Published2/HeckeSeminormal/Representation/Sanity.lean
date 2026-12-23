import Canon.Lemmas.Hecke.Seminormal.Bridge
import Canon.Lemmas.Hecke.Seminormal.PathEigen
import Canon.Lemmas.Hecke.Seminormal.RevTrace
import Canon.Published.Hecke.SeminormalRepresentation
import Canon.Published2.HeckeSeminormal.Representation
import Canon.Published2.HeckeSeminormal.StandardTableau.Sanity
import Canon.Published3.Hecke.JucysMurphy.Sanity
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the seminormal representations

The matrices of the generators have the entries of the source, the Jucys–Murphy elements act by
diagonal matrices of powers of the parameter, a row and a column give the two characters, and
together the representations identify the Hecke algebra with a product of matrix algebras.  Over a
field they are the representations `Published.Hecke.seminormalRepresentation`.
-/

namespace Published2.HeckeSeminormal.RepresentationSanity

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram Published3
open Published3.HeckeJucysMurphySanity

variable {R : Type*} [CommRing R] {t : Rˣ} (ht : Admissible t) {n : ℕ} {μ : YoungDiagram}

/-- The matrix of a generator. -/
theorem representation_T (i : Fin (n - 1)) :
    representation ht n μ (T _ _ i) = generatorMatrix t i := by
  rw [representation, HeckeTower.lift, HeckeAlgebraB.lift_T]

include ht in
/-- Multiplication with a difference of powers of the parameter. -/
theorem zpow_sub_mul {c c' : ℤ} (h : c' ≠ c) (x : R) :
    ((t ^ c' : Rˣ) - (t ^ c : Rˣ) : R) * (x * Ring.inverse (qnum t (c' - c))) =
      (t - 1) * (t ^ c : Rˣ) * x := by
  have h1 : ((t ^ c' : Rˣ) : R) - (t ^ c : Rˣ) = (t ^ c : Rˣ) * ((t - 1) * qnum t (c' - c)) := by
    rw [sub_one_mul_qnum, mul_sub, mul_one, zp, ← Units.val_mul, ← zpow_add, add_sub_cancel]
  have h2 := Ring.mul_inverse_cancel _ (ht.isUnit_qnum (sub_ne_zero.2 h))
  rw [h1]
  linear_combination ((t : R) - 1) * (t ^ c : Rˣ) * x * h2

/-- The diagonal entry of the matrix of `T i` at a tableau in which the entries `i` and `i + 1` have
the contents `c` and `c'` is `(t - 1) t ^ c' / (t ^ c' - t ^ c)`. -/
theorem representation_T_apply_self (i : Fin (n - 1)) (V : StandardTableau n μ) :
    let c := V.1.content ⟨i, by omega⟩
    let c' := V.1.content ⟨i + 1, by omega⟩
    ((t ^ c' : Rˣ) - (t ^ c : Rˣ) : R) * representation ht n μ (T _ _ i) V V =
      (t - 1) * (t ^ c' : Rˣ) := by
  intro c c'
  have h : c' ≠ c := V.1.content_succ_ne ⟨i, by omega⟩ (by simp only; omega)
  rw [representation_T, generatorMatrix, if_pos rfl]
  refine (zpow_sub_mul ht h _).trans ?_
  rw [mul_assoc, ← Units.val_mul, ← zpow_add, add_sub_cancel]

/-- The entry of the matrix of `T i` in the column of a tableau `V` and the row of the tableau with
the entries `i` and `i + 1` exchanged is `(t ^ (c' + 1) - t ^ c) / (t ^ c' - t ^ c)`, if these
entries have the contents `c` and `c'` in `V`. -/
theorem representation_T_apply_swap (i : Fin (n - 1)) (U V : StandardTableau n μ)
    (h : U.1.box = V.1.box ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) :
    let c := V.1.content ⟨i, by omega⟩
    let c' := V.1.content ⟨i + 1, by omega⟩
    ((t ^ c' : Rˣ) - (t ^ c : Rˣ) : R) * representation ht n μ (T _ _ i) U V =
      t * (t ^ c' : Rˣ) - (t ^ c : Rˣ) := by
  intro c c'
  have hc : c' ≠ c := V.1.content_succ_ne ⟨i, by omega⟩ (by simp only; omega)
  have hUV : U ≠ V := by
    rintro rfl
    have h1 := U.1.isStdSeq.1 (congrFun h ⟨i, by omega⟩)
    rw [Equiv.swap_apply_left] at h1
    exact absurd (congrArg Fin.val h1) (by simp)
  rw [representation_T, generatorMatrix, if_neg hUV, if_pos h]
  refine (zpow_sub_mul ht hc _).trans ?_
  have h1 := sub_one_mul_qnum t (c' - c + 1)
  have h2 : zp t (c' - c + 1) * ((t ^ c : Rˣ) : R) = t * (t ^ c' : Rˣ) := by
    rw [zp, ← Units.val_mul, ← zpow_add, ← Units.val_mul, ← zpow_one_add]
    congr 2
    ring
  linear_combination ((t ^ c : Rˣ) : R) * h1 + h2

/-- All other entries of the matrix of a generator are zero. -/
theorem representation_T_apply_eq_zero (i : Fin (n - 1)) (U V : StandardTableau n μ) (hUV : U ≠ V)
    (h : U.1.box ≠ V.1.box ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) :
    representation ht n μ (T _ _ i) U V = 0 := by
  rw [representation_T, generatorMatrix, if_neg hUV, if_neg h]

/-- The representation as a block of the seminormal matrices of the library. -/
theorem representation_apply (x : HeckeAlgebraB R ((t : R) - 1) t n) (U V : StandardTableau n μ) :
    representation ht n μ x U V = seminormalRep ht n (rev _ _ x) V.1 U.1 := by
  induction x using HeckeAlgebraB.induction_on generalizing U V with
  | scalar r =>
    rw [AlgHom.commutes, rev_algebraMap, AlgHom.commutes, Matrix.algebraMap_matrix_apply,
      Matrix.algebraMap_matrix_apply]
    simp only [Subtype.ext_iff, eq_comm]
  | gen i => rw [representation_T, generatorMatrix_apply ht, rev_T]
  | mul x y hx hy =>
    rw [map_mul, rev_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun W hW => ?_)
      fun W => ?_
    · rw [seminormalRep_apply_of_shape_ne ht _ _ _ fun h => hW ⟨⟨W, h.symm.trans V.2⟩, rfl⟩,
        zero_mul]
    · rw [hx, hy, mul_comm]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, Matrix.add_apply, Matrix.add_apply, hx, hy]

/-- An element that acts by zero in all the representations is zero. -/
theorem eq_zero_of_representation_eq_zero (x : HeckeAlgebraB R ((t : R) - 1) t n)
    (h : ∀ μ, representation ht n μ x = 0) : x = 0 := by
  rw [← rev_rev _ _ x, seminormalRep_injective ht n (a₁ := rev _ _ x) (a₂ := 0), map_zero]
  rw [map_zero]
  ext V U
  by_cases hUV : V.shape = U.shape
  · exact (representation_apply ht x ⟨U, rfl⟩ ⟨V, hUV⟩).symm.trans (congrFun (congrFun (h _) _) _)
  · exact seminormalRep_apply_of_shape_ne ht _ _ _ hUV

/-- Every matrix is the matrix of an element of the Hecke algebra, so that the representation is
irreducible. -/
theorem representation_surjective : Function.Surjective (representation ht n μ) := by
  intro M
  refine ⟨∑ U, ∑ V, M U V • rev _ _ (matUnit ht V.1 U.1), ?_⟩
  have h (U V : StandardTableau n μ) :
      representation ht n μ (rev _ _ (matUnit ht V.1 U.1)) = Matrix.single U V 1 := by
    ext U' V'
    rw [representation_apply, rev_rev, seminormalRep_matUnit ht (V.2.trans U.2.symm),
      Matrix.single_apply, Matrix.single_apply]
    simp only [Subtype.ext_iff, and_comm]
  conv_rhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum, map_smul, h, Matrix.smul_single, smul_eq_mul, mul_one]

/-- The Jucys–Murphy elements in terms of the additive ones of the library. -/
theorem jucysMurphy_eq (i : Fin (n + 1)) : heckeJucysMurphy ((t : R) - 1) t i =
    (t : R) ^ (i : ℕ) • (1 + ((t : R) - 1) • jm t (n + 1) i) := by
  induction i using Fin.induction with
  | zero =>
    rw [heckeJucysMurphy_fin_zero]
    simp [jm_zero]
  | succ i ih =>
    have h1 : jm t (n + 1) (i + 1) = ((t⁻¹ : Rˣ) : R) •
        (T ((t : R) - 1) (t : R) (n := n + 1) i * jm t (n + 1) i *
            T ((t : R) - 1) (t : R) (n := n + 1) i + T ((t : R) - 1) (t : R) (n := n + 1) i) :=
      jm_succ_of_lt (m := n + 1) t (i := i) i.2
    have h2 : T ((t : R) - 1) (t : R) (n := n + 1) i * T ((t : R) - 1) (t : R) (n := n + 1) i =
        ((t : R) - 1) • T ((t : R) - 1) (t : R) (n := n + 1) i + (t : R) • 1 :=
      T_mul_self_smul (m := n + 1) t i
    have h3 : (t : R) ^ ((i : ℕ) + 1) * (((t : R) - 1) * ((t⁻¹ : Rˣ) : R)) =
        (t : R) ^ (i : ℕ) * ((t : R) - 1) := by
      linear_combination (t : R) ^ (i : ℕ) * ((t : R) - 1) * Units.mul_inv t
    rw [heckeJucysMurphy_fin_succ, ih, Fin.val_succ, h1]
    simp only [Fin.val_castSucc, smul_add, smul_smul, mul_assoc, h3, mul_smul_comm, smul_mul_assoc,
      mul_add, add_mul, mul_one, h2]
    module

/-- Reversing the words does not change the Jucys–Murphy elements. -/
theorem rev_jucysMurphy (i : Fin (n + 1)) :
    rev _ _ (heckeJucysMurphy ((t : R) - 1) t i) = heckeJucysMurphy ((t : R) - 1) t i := by
  simp only [jucysMurphy_eq, map_smul, map_add, rev_one, rev_jm]

/-- The Jucys–Murphy elements act by diagonal matrices: on the basis vector of a tableau the element
of the strand `i` is `t ^ i` times `t` to the power of the content of the entry `i`. -/
theorem representation_jucysMurphy (i : Fin (n + 1)) :
    representation ht (n + 1) μ (heckeJucysMurphy _ _ i) =
      Matrix.diagonal fun V => ((t ^ ((i : ℤ) + V.1.content i) : Rˣ) : R) := by
  ext U V
  rw [representation_apply, rev_jucysMurphy, jucysMurphy_eq, map_smul, map_add, map_smul, map_one,
    seminormalRep_jm, Matrix.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : U = V
  · subst h
    rw [if_pos rfl, if_pos rfl, if_pos rfl, smul_eq_mul, smul_eq_mul, sub_one_mul_qnum,
      add_sub_cancel, zp, zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  · rw [if_neg fun h' => h (Subtype.ext h'.symm), if_neg fun h' => h (Subtype.ext h'.symm),
      if_neg h, smul_zero, add_zero, smul_zero]

/-- In the only standard tableau with one row the entries are in their order. -/
theorem box_of_row (hμ : ∀ c ∈ μ, c.1 = 0) (V : StandardTableau n μ) (j : Fin n) :
    V.1.box j = (0, (j : ℕ)) := by
  have h0 (j : Fin n) : (V.1.box j).1 = 0 := hμ _ (V.2.le (Std.mem_shape.2 ⟨j, rfl⟩))
  obtain ⟨j, hj⟩ := j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    refine Prod.ext (h0 _) ((V.1.isStdSeq.snd_le ⟨j, hj⟩).eq_or_lt.resolve_right fun h => ?_)
    have h1 := ih _ h (lt_trans h hj)
    have h2 : V.1.box ⟨j, hj⟩ = (0, (V.1.box ⟨j, hj⟩).2) := Prod.ext (h0 _) rfl
    exact h.ne (congrArg Fin.val (V.1.isStdSeq.1 (h1.trans h2.symm)))

/-- In the only standard tableau with one column the entries are in their order. -/
theorem box_of_column (hμ : ∀ c ∈ μ, c.2 = 0) (V : StandardTableau n μ) (j : Fin n) :
    V.1.box j = ((j : ℕ), 0) := by
  have h0 (j : Fin n) : (V.1.box j).2 = 0 := hμ _ (V.2.le (Std.mem_shape.2 ⟨j, rfl⟩))
  obtain ⟨j, hj⟩ := j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    refine Prod.ext ((V.1.isStdSeq.fst_le ⟨j, hj⟩).eq_or_lt.resolve_right fun h => ?_) (h0 _)
    have h1 := ih _ h (lt_trans h hj)
    have h2 : V.1.box ⟨j, hj⟩ = ((V.1.box ⟨j, hj⟩).1, 0) := Prod.ext rfl (h0 _)
    exact h.ne (congrArg Fin.val (V.1.isStdSeq.1 (h1.trans h2.symm)))

/-- The representation of a diagram with one row is the character `T i ↦ t`. -/
theorem representation_T_of_row (hμ : ∀ c ∈ μ, c.1 = 0) (i : Fin (n - 1)) :
    representation ht n μ (T _ _ i) = (t : R) • 1 := by
  have hsub (U V : StandardTableau n μ) : U = V :=
    Subtype.ext (Std.ext fun j => (box_of_row hμ U j).trans (box_of_row hμ V j).symm)
  ext U V
  rw [hsub U V, representation_T, generatorMatrix, if_pos rfl, Matrix.smul_apply,
    Matrix.one_apply_eq, Std.content, Std.content, box_of_row hμ, box_of_row hμ]
  simp

/-- The representation of a diagram with one column is the character `T i ↦ -1`. -/
theorem representation_T_of_column (hμ : ∀ c ∈ μ, c.2 = 0) (i : Fin (n - 1)) :
    representation ht n μ (T _ _ i) = -1 := by
  have hsub (U V : StandardTableau n μ) : U = V :=
    Subtype.ext (Std.ext fun j => (box_of_column hμ U j).trans (box_of_column hμ V j).symm)
  ext U V
  rw [hsub U V, representation_T, generatorMatrix, if_pos rfl, Matrix.neg_apply,
    Matrix.one_apply_eq, Std.content, Std.content, box_of_column hμ, box_of_column hμ,
    ← diagC_neg_one ht]
  simp [diagC, zp, qinv]

section Field

open Published.Hecke

variable {K : Type*} [Field K] {t : Kˣ} {n : ℕ} {μ : YoungDiagram}

/-- The quantum integers over a field. -/
theorem quantumInteger_eq_qnum (t : Kˣ) (d : ℤ) : quantumInteger (t : K) d = qnum t d := by
  rw [← Seminormal.qInt_eq_qnum, quantumInteger, Seminormal.qInt]

/-- Over a field it is the representation `Published.Hecke.seminormalRepresentation`, which is
defined for all skew diagrams, in the basis of the standard tableaux. -/
theorem representation_eq_seminormalRepresentation (ht : Admissible t) (hq : IsGeneric (t : K))
    (e : Published.Young.StandardTableau μ.cells n ≃ StandardTableau n μ)
    (he : ∀ V j, (e V).1.box j = V.1.symm j) (x : HeckeAlgebraB K ((t : K) - 1) t n)
    (U V : Published.Young.StandardTableau μ.cells n) :
    representation ht n μ x (e U) (e V) = seminormalRepresentation (s := 1) hq (by simp) (by simp)
      μ.cells μ.isLowerSet.ordConnected n x (Finsupp.single V 1) U := by
  classical
  let b := (Finsupp.basisSingleOne (R := K)
    (ι := Published.Young.StandardTableau μ.cells n)).reindex e
  let ρ : HeckeAlgebraB K ((t : K) - 1) t n →ₐ[K] _ := seminormalRepresentation (s := 1) hq
    (by simp) (by simp) μ.cells μ.isLowerSet.ordConnected n
  have hb (f : Module.End K (Published.Young.StandardTableau μ.cells n →₀ K)) (U V) :
      LinearMap.toMatrixAlgEquiv b f (e U) (e V) = f (Finsupp.single V 1) U := by
    simp [b, LinearMap.toMatrixAlgEquiv_apply]
  suffices h : representation ht n μ = (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ from
    (congrFun (congrFun (DFunLike.congr_fun h x) _) _).trans (hb _ U V)
  refine algHom_ext _ _ fun i => Matrix.ext fun U V => ?_
  obtain ⟨V, rfl⟩ := e.surjective V
  obtain ⟨U, rfl⟩ := e.surjective U
  refine Eq.trans ?_ (hb _ U V).symm
  have hv (t' : μ.cells ≃ Fin n) : tableauVector K t' U = if U.1 = t' then 1 else 0 := by
    by_cases h : Published.Young.IsStandard t'
    · rw [tableauVector, dif_pos h, Finsupp.single_apply]
      exact if_congr (eq_comm.trans Subtype.ext_iff) rfl rfl
    · have h' : U.1 ≠ t' := fun h' => h (h' ▸ U.2)
      rw [tableauVector_of_not h, if_neg h', Finsupp.zero_apply]
  have hρ : ρ (T _ _ i) (Finsupp.single V 1) U =
      diagCoeff (t : K) (axialDistance V.1 i) * (if U.1 = V.1 then 1 else 0) +
        offCoeff (t : K) (axialDistance V.1 i) *
          (if U.1 = V.1.trans (Braid.BraidGroup.adjSwap n i) then 1 else 0) := by
    rw [← hv, ← hv, ← smul_eq_mul, ← smul_eq_mul, ← Finsupp.smul_apply, ← Finsupp.smul_apply,
      ← Finsupp.add_apply, ← seminormalOperator_apply V.2, tableauVector_val]
    exact congrArg (fun f : Module.End K _ => f (Finsupp.single V 1) U)
      ((lift_T ..).trans (one_smul K _))
  have hU : (e U).1.box = (e V).1.box ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ↔
      U.1 = V.1.trans (Braid.BraidGroup.adjSwap n i) := by
    rw [← Equiv.symm_bijective.injective.eq_iff, Equiv.ext_iff, funext_iff]
    refine forall_congr' fun j => ?_
    rw [he, Function.comp_apply, he, symm_trans_adjSwap_apply, Subtype.ext_iff]
    rfl
  have hd : (e V).1.content ⟨i + 1, by omega⟩ - (e V).1.content ⟨i, by omega⟩ =
      axialDistance V.1 i := by
    rw [Std.content, Std.content, he, he]
    rfl
  have hne : V.1 ≠ V.1.trans (Braid.BraidGroup.adjSwap n i) := fun h => by
    have h1 := Equiv.congr_fun h (V.1.symm ⟨i, by omega⟩)
    rw [Equiv.trans_apply, Equiv.apply_symm_apply, Braid.BraidGroup.adjSwap,
      Equiv.swap_apply_left] at h1
    exact absurd (congrArg Fin.val h1) (Nat.succ_ne_self _).symm
  refine Eq.trans ?_ hρ.symm
  rw [representation_T, generatorMatrix]
  simp only [hd, hU, e.injective.eq_iff, Ring.inverse_eq_inv', diagCoeff, offCoeff,
    quantumInteger_eq_qnum, Units.val_zpow_eq_zpow_val, div_eq_mul_inv]
  by_cases h : U = V
  · simp [h, hne]
  · simp [h, Subtype.ext_iff.not.1 h]

end Field

end Published2.HeckeSeminormal.RepresentationSanity
