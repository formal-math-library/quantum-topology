/-
Tests for the charge conjugation matrix.
-/
import Canon.TensorCat.ChargeConjugation
import Canon.TensorCat.Simples.Sanity
import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Modular
import Canon.Lemmas.TensorCat.Pointed
import Canon.Lemmas.TensorCat.SignRep
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SimpleClassDual
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests for the charge conjugation matrix

`TensorCat.chargeConjugationMatrix` is tested on

* finite-dimensional vector spaces, which have one label: the matrix is the identity;
* the representations of the group of units of the field with seven elements, a fusion category
  in which the line `L` on which the units act by multiplication is not its own dual: the entry
  at `(L, L)` is `0`, the entry at `(L, L*)` is `1`, and the matrix is not the identity.

For every multifusion category the matrix is shown to be symmetric, to square to the identity
(the relation `C² = I` of the source), to permute the coordinates of a vector by duality, and to
have for trace the number of self-dual labels; its row at the unit label is the unit vector of
that label, and over an algebraically closed field its entries are the multiplicities of the
unit object in the products of two labels. Over `ℂ` the matrix is the matrix
`CategoryTheory.RibbonCategory.chargeConjugationMatrix`, once the labels of the two are
identified.
-/

namespace TensorCat.ChargeConjugationSanity

open CategoryTheory MonoidalCategory

universe w v u

/-! ### Entries -/

section Entries

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultifusion k C]

include k in
/-- Property. The label set is finite, as the source's label set `M`: a multifusion category
has finitely many isomorphism classes of simple objects. -/
theorem finite_simpleClass : Finite (SimpleClass C) :=
  SimpleClass.finite_of_isFiniteAbelian k C

/-- Value. The entry at a label and its dual label is `1`. -/
theorem apply_dual (a : SimpleClass C) :
    chargeConjugationMatrix k C a (SimpleClass.dual k a) = 1 := by
  simp [chargeConjugationMatrix]

/-- Value. The entry at a label `a` and a label other than the dual of `a` is `0`. -/
theorem apply_of_ne (a b : SimpleClass C) (h : b ≠ SimpleClass.dual k a) :
    chargeConjugationMatrix k C a b = 0 := by
  simp [chargeConjugationMatrix, Ne.symm h]

/-- Property. Each row has exactly one non-zero entry. -/
theorem existsUnique_apply_ne_zero (a : SimpleClass C) :
    ∃! b, chargeConjugationMatrix k C a b ≠ 0 := by
  refine ⟨SimpleClass.dual k a, ?_, fun b hb => ?_⟩
  · simp only [apply_dual]
    exact one_ne_zero
  · by_contra h
    exact hb (apply_of_ne k a b h)

/-- Property. The matrix is symmetric: `b` is the dual of `a` exactly when `a` is the dual of
`b`. -/
theorem transpose_eq :
    (chargeConjugationMatrix k C).transpose = chargeConjugationMatrix k C := by
  ext a b
  rw [Matrix.transpose_apply]
  by_cases h : b = SimpleClass.dual k a
  · subst h
    rw [apply_dual]
    have h2 := apply_dual k (SimpleClass.dual k a)
    rwa [SimpleClass.dual_dual] at h2
  · rw [apply_of_ne k a b h]
    refine apply_of_ne k b a fun h2 => h ?_
    rw [h2, SimpleClass.dual_dual]

/-- Property. The relation `C² = I` of the source: the matrix is its own inverse. -/
theorem mul_self [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] :
    chargeConjugationMatrix k C * chargeConjugationMatrix k C = 1 := by
  ext a c
  rw [Matrix.mul_apply, Matrix.one_apply,
    Finset.sum_eq_single (SimpleClass.dual k a) (fun b _ hb => by
      rw [apply_of_ne k a b hb, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
    apply_dual, one_mul]
  by_cases h : a = c
  · subst h
    rw [if_pos rfl]
    have h2 := apply_dual k (SimpleClass.dual k a)
    rwa [SimpleClass.dual_dual] at h2
  · rw [if_neg h]
    refine apply_of_ne k _ c fun h2 => h ?_
    rw [h2, SimpleClass.dual_dual]

/-- Property. As an operator on the space of functions on the labels, the matrix permutes the
coordinates by duality: the coordinate of `C v` at `a` is the coordinate of `v` at the dual
label of `a`. -/
theorem mulVec_apply [Fintype (SimpleClass C)] (v : SimpleClass C → k) (a : SimpleClass C) :
    (chargeConjugationMatrix k C).mulVec v a = v (SimpleClass.dual k a) := by
  rw [Matrix.mulVec, dotProduct,
    Finset.sum_eq_single (SimpleClass.dual k a) (fun b _ hb => by
      rw [apply_of_ne k a b hb, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
    apply_dual, one_mul]

/-- Property. The trace of the matrix is the number of self-dual labels. -/
theorem trace_eq_card [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] :
    (chargeConjugationMatrix k C).trace =
      ((Finset.univ.filter fun a : SimpleClass C => SimpleClass.dual k a = a).card : k) := by
  rw [Matrix.trace, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply]
  by_cases h : SimpleClass.dual k a = a
  · rw [if_pos h]
    have h2 := apply_dual k a
    rwa [h] at h2
  · rw [if_neg h]
    exact apply_of_ne k a a (Ne.symm h)

end Entries

/-! ### The unit label and the fusion rules -/

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- Value. The unit label is its own dual: the entry at the unit label twice is `1`. -/
theorem apply_unit_unit :
    chargeConjugationMatrix k C (SimpleClass.unit k C) (SimpleClass.unit k C) = 1 := by
  have h := apply_dual k (SimpleClass.unit k C)
  rwa [SimpleClass.dual_unit] at h

/-- Value. The other entries of the row of the unit label are `0`. -/
theorem apply_unit_of_ne (b : SimpleClass C) (h : b ≠ SimpleClass.unit k C) :
    chargeConjugationMatrix k C (SimpleClass.unit k C) b = 0 :=
  apply_of_ne k _ b (by rwa [SimpleClass.dual_unit])

/-- Property. Over an algebraically closed field the entry at `(a, b)` is the multiplicity
`N_{ab}^1` of the unit object in the product of `a` and `b`. -/
theorem apply_eq_fusionCoeff [IsAlgClosed k] (a b : SimpleClass C) :
    chargeConjugationMatrix k C a b =
      (fusionCoeff k a.out b.out (SimpleClass.unit k C).out : k) := by
  classical
  rw [SimplesSanity.fusionCoeff_unit_eq_ite]
  by_cases h : b = SimpleClass.dual k a
  · subst h
    rw [apply_dual, if_pos rfl, Nat.cast_one]
  · rw [apply_of_ne k a b h, if_neg h, Nat.cast_zero]

end Fusion

/-! ### Vector spaces -/

section Vec

variable (k : Type u) [Field k]

attribute [local instance] fgModuleCat_isFusion

open Classical in
/-- Example. Finite-dimensional vector spaces have one label, and their charge conjugation
matrix is the identity matrix. -/
theorem chargeConjugationMatrix_fgModuleCat :
    chargeConjugationMatrix k (FGModuleCat.{u} k) = 1 := by
  ext a b
  rw [Matrix.one_apply]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl]
    have h2 := apply_dual k a
    rwa [SimplesSanity.dual_fgModuleCat] at h2
  · rw [if_neg h]
    exact apply_of_ne k a b (by rw [SimplesSanity.dual_fgModuleCat]; exact Ne.symm h)

end Vec

/-! ### Representations of the units of the field with seven elements -/

section Units

attribute [local instance] Pointed.fact_prime_seven fdRep_units_isFusion unitsLine_simple
  unitsInvLine_simple

/-- The dual label of the line on which the units of a finite field act by multiplication is
the line on which they act by their inverses. -/
theorem dual_mk_unitsLine (K : Type u) [Field K] [Finite K] :
    SimpleClass.dual K (SimpleClass.mk (unitsLine K)) = SimpleClass.mk (unitsInvLine K) := by
  obtain ⟨e₁⟩ := unitsLine_tensor_unitsInvLine K
  obtain ⟨e₂⟩ := unitsInvLine_tensor_unitsLine K
  obtain ⟨p, -, -⟩ := ExactPairing.exists_of_tensorIso e₁.symm e₂
  exact @SimpleClass.dual_mk K _ _ _ _ _ _ _ (unitsLine K) (unitsInvLine K) _ _ p

/-- The two lines are different labels over the field with seven elements, where the unit `3`
is not its own inverse. -/
theorem mk_unitsLine_ne_mk_unitsInvLine :
    SimpleClass.mk (unitsLine (ZMod 7)) ≠ SimpleClass.mk (unitsInvLine (ZMod 7)) := by
  intro h
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 h
  exact (unitsLine_not_iso_unitsInvLine (ZMod 7) (Units.mk0 3 (by decide))
    (fun h3 => absurd (congrArg Units.val h3) (by decide))).false e

/-- Value. For the representations of the units of the field with seven elements, the entry at
the line `L` on which the units act by multiplication and its dual, the line on which they act
by their inverses, is `1`. -/
theorem apply_unitsLine_unitsInvLine :
    chargeConjugationMatrix (ZMod 7) (FDRep (ZMod 7) (ZMod 7)ˣ)
      (SimpleClass.mk (unitsLine (ZMod 7))) (SimpleClass.mk (unitsInvLine (ZMod 7))) = 1 := by
  have h := apply_dual (ZMod 7) (SimpleClass.mk (unitsLine (ZMod 7)))
  rwa [dual_mk_unitsLine] at h

/-- Non-example. The line `L` is not its own dual: the entry at `(L, L)` is `0`, so the matrix
is not the matrix `δ_{a,b}`. -/
theorem apply_unitsLine_unitsLine :
    chargeConjugationMatrix (ZMod 7) (FDRep (ZMod 7) (ZMod 7)ˣ)
      (SimpleClass.mk (unitsLine (ZMod 7))) (SimpleClass.mk (unitsLine (ZMod 7))) = 0 :=
  apply_of_ne (ZMod 7) _ _ (by rw [dual_mk_unitsLine]; exact mk_unitsLine_ne_mk_unitsInvLine)

open Classical in
/-- Non-example. The charge conjugation matrix of the representations of the units of the
field with seven elements is not the identity matrix. -/
theorem chargeConjugationMatrix_fdRep_units_ne_one :
    chargeConjugationMatrix (ZMod 7) (FDRep (ZMod 7) (ZMod 7)ˣ) ≠ 1 := by
  intro h
  have h2 := apply_unitsLine_unitsLine
  rw [h, Matrix.one_apply_eq] at h2
  exact one_ne_zero h2

end Units

/-! ### The matrix indexed by `CategoryTheory.SimpleClass` -/

section Link

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The class in `TensorCat.SimpleClass` of a class of simple objects in the sense of
`CategoryTheory.SimpleClass`: the class of its representative. -/
noncomputable def ofSimpleClass (a : CategoryTheory.SimpleClass C) : SimpleClass C :=
  @SimpleClass.mk C _ _ a.1.out a.2

/-- The two sets of classes of simple objects correspond bijectively. -/
theorem bijective_ofSimpleClass : Function.Bijective (ofSimpleClass (C := C)) := by
  constructor
  · intro a b h
    have ha := a.2
    have hb := b.2
    obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff a.1.out b.1.out).mp h
    apply Subtype.ext
    rw [← Quotient.out_eq a.1, ← Quotient.out_eq b.1]
    exact Quotient.sound ⟨e⟩
  · intro b
    have hsimple : Simple (Quotient.mk (isIsomorphicSetoid C) b.out).out :=
      Simple.of_iso (Nonempty.some (Quotient.mk_out (s := isIsomorphicSetoid C) b.out))
    refine ⟨⟨Quotient.mk (isIsomorphicSetoid C) b.out, hsimple⟩, ?_⟩
    have h := (SimpleClass.mk_eq_mk_iff (Quotient.mk (isIsomorphicSetoid C) b.out).out b.out).mpr
      (Quotient.mk_out (s := isIsomorphicSetoid C) b.out)
    exact h.trans (SimpleClass.mk_out b)

variable [Linear ℂ C] [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion ℂ C]

/-- Link. Over `ℂ` the charge conjugation matrix is the matrix
`CategoryTheory.RibbonCategory.chargeConjugationMatrix`, under the correspondence of the two
sets of labels. -/
theorem chargeConjugationMatrix_eq (a b : CategoryTheory.SimpleClass C) :
    RibbonCategory.chargeConjugationMatrix C a b =
      chargeConjugationMatrix ℂ C (ofSimpleClass a) (ofSimpleClass b) := by
  have ha := a.2
  have hb := b.2
  have hdual := IsMultitensor.simple_of_exactPairing ℂ a.1.out (a.1.out)ᘁ
  have h1 : MonoidalCategory.dualClass a.1 =
      Quotient.mk (isIsomorphicSetoid C) ((a.1.out)ᘁ : C) := by
    conv_lhs => rw [← Quotient.out_eq a.1]
    rfl
  have h2 : SimpleClass.dual ℂ (ofSimpleClass a) = SimpleClass.mk ((a.1.out)ᘁ : C) :=
    SimpleClass.dual_mk ℂ a.1.out (a.1.out)ᘁ
  have h3 : MonoidalCategory.dualClass a.1 = b.1 ↔
      SimpleClass.dual ℂ (ofSimpleClass a) = ofSimpleClass b := by
    rw [h1, h2, ofSimpleClass, SimpleClass.mk_eq_mk_iff]
    conv_lhs => rw [← Quotient.out_eq b.1]
    exact Quotient.eq (r := isIsomorphicSetoid C)
  simp only [RibbonCategory.chargeConjugationMatrix, chargeConjugationMatrix, Matrix.of_apply]
  by_cases h : MonoidalCategory.dualClass a.1 = b.1
  · rw [if_pos h, if_pos (h3.mp h)]
  · rw [if_neg h, if_neg fun h' => h (h3.mpr h')]

end Link

end TensorCat.ChargeConjugationSanity
