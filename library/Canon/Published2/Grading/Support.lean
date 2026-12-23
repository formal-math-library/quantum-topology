/-
The support of a grading of a tensor category.
-/
import Canon.Lemmas.Links2.TensorCat.NonzeroTensor
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.QuotientExactPairing
import Canon.Lemmas.TensorCat.TensorZero
import Canon.TensorCat.Graded

/-!
# The support of a grading

Let a tensor category `C` be graded by a group `G`.  The degrees whose component is not zero form a
subgroup of `G`, the support of the grading, and `C` is faithfully graded by this subgroup.

* `Published2.Grading.support k γ`: the support, as a subgroup.
* `Published2.Grading.toSupport k γ`: the grading by the support.
-/

namespace Published2.Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w w' v u

variable (k : Type w') [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsTensor k C]

/-- The **support** of a grading `γ` of a tensor category `C` by a group `G`: the subgroup of the
degrees `g` for which the component `C_g` is not zero, that is, for which some object that is not
a zero object is homogeneous of degree `g`.

See more: egno-tensor-categories p.101
See more: standard notion (support of a grading) -/
def support (γ : TensorCat.Grading G C) : Subgroup G where
  carrier := {g | ∃ X : C, γ.component g X ∧ ¬ IsZero X}
  one_mem' := ⟨𝟙_ C, γ.unit_mem, have := simple_unit_of_isTensor k C; Simple.not_isZero _⟩
  mul_mem' := fun ⟨X, hX, hX0⟩ ⟨Y, hY, hY0⟩ =>
    ⟨X ⊗ Y, γ.tensor_mem hX hY, not_isZero_tensor_of_isTensor k hX0 hY0⟩
  inv_mem' := fun ⟨X, hX, hX0⟩ => by
    have := γ.monoidalPreadditive
    obtain ⟨Y, ⟨p⟩⟩ := IsMultitensor.exists_leftDual (k := k) X
    refine ⟨Y, γ.of_exactPairing_left Y X hX, fun hY => hX0 ?_⟩
    exact (IsZero.iff_id_eq_zero X).2 (p.id_eq_zero_of_coevaluation_eq_zero
      ((isZero_tensorObj_of_isZero_left hY X).eq_of_tgt _ _))

/-- The grading of a tensor category by the **support** of a grading `γ`: an object is homogeneous
of degree `g`, an element of the support, if it is so for `γ`.  All components are non-zero: the
grading is faithful.

See more: egno-tensor-categories p.101 -/
def toSupport (γ : TensorCat.Grading G C) : TensorCat.Grading (support k γ) C where
  component g := γ.component g
  tensor_mem hX hY := γ.tensor_mem hX hY
  eq_zero_of_ne hgh _ _ hX hY f := γ.eq_zero_of_ne (Subtype.coe_ne_coe.2 hgh) hX hY f
  unit_mem := γ.unit_mem
  exists_decomposition X := by
    classical
    obtain ⟨n, g, Y, b, hY, hb, e⟩ := γ.exists_decomposition X
    refine ⟨n, fun i => if h : g i ∈ support k γ then ⟨g i, h⟩ else 1, Y, b, fun i => ?_, hb, e⟩
    by_cases h : g i ∈ support k γ
    · simpa only [dif_pos h] using hY i
    · exact γ.of_isZero _ (not_not.1 fun h0 => h ⟨Y i, hY i, h0⟩)
  biproduct_mem g _ _ b hb hY := γ.biproduct_mem g b hb hY
  isClosedUnderIsomorphisms g := γ.isClosedUnderIsomorphisms g
  isClosedUnderKernels g := γ.isClosedUnderKernels g
  isClosedUnderCokernels g := γ.isClosedUnderCokernels g
  monoidalPreadditive := γ.monoidalPreadditive

end Published2.Grading
