import Canon.TensorCat.FusionCenter
import Canon.Lemmas.Checks.TensorCat.ReversedFusionCentre
import Canon.Lemmas.TensorCat.VecG.ExternalToric
import Canon.Lemmas.TensorCat.WittGroup.SmallModels
import Canon.TensorCat.WittGroup.Sanity

/-!
# Tests for centres of fusion categories

* The notion is invariant under braided equivalence and agrees with the one used in the Witt
  group for non-degenerate braided fusion categories.
* In characteristic zero such a category is a non-degenerate braided fusion category.
* Examples: finite-dimensional vector spaces; the toric code, which is not equivalent to them.
* The universe of the fusion category is no restriction, and neither is the choice between the two
  braidings of a Drinfeld centre, by the half-braidings or by their inverses.
* Non-examples: the Fibonacci category; `ℤ/2 × ℤ/2`-graded vector spaces with the symmetric
  braiding, which are tensor but not braided equivalent to the toric code.
-/

namespace TensorCat

namespace FusionCenterSanity

open CategoryTheory MonoidalCategory NondegenerateBraidedFusionCat WittGroupSanity groupCohomology

universe w v u u'

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {C' : Type u'} [Category.{v} C'] [Preadditive C']
  [Linear k C'] [MonoidalCategory C'] [BraidedCategory C']

/-- Property. A category braided equivalent to a centre is one. -/
theorem isFusionCenter_of_isBraidedEquivalent (h : IsBraidedEquivalent k C' C)
    (hC : IsFusionCenter k C) : IsFusionCenter k C' := by
  obtain ⟨A, _, _, _, _, _, _, hA, hB⟩ := hC
  exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hA, h.trans hB⟩

/-- Property. The centre of a fusion category is one. -/
theorem isFusionCenter_drinfeldCenter (A : Type (v + 1)) [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [IsFusion k A] : IsFusionCenter k (DrinfeldCenter A) :=
  ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, IsBraidedEquivalent.refl k _⟩

/-- Property. In characteristic zero a centre of a fusion category is a fusion category with
trivial Müger centre. -/
theorem isFusion_and_hasTrivialMugerCenter [IsAlgClosed k] [CharZero k]
    (h : IsFusionCenter k C) : IsFusion k C ∧ HasTrivialMugerCenter C := by
  obtain ⟨A, _, _, _, _, _, _, hA, hB⟩ := h
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have hZ : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  exact ⟨hB.symm.isTensorEquivalent.isFusion,
    hB.hasTrivialMugerCenter_iff.2 (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance)⟩

end General

/-- Property. The universe of the objects of the fusion category is no restriction. -/
theorem isFusionCenter_of_drinfeldCenter {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    (A : Type u') [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear k A] [IsFusion k A]
    (h : IsBraidedEquivalent k C (DrinfeldCenter A)) : IsFusionCenter k C :=
  exists_small_isBraidedEquivalent_drinfeldCenter k C h

/-- Convention. The braiding may be reversed: a braided category is the centre of a fusion category
exactly when it is one with the inverse braiding. -/
theorem isFusionCenter_reversed_iff (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] :
    IsFusionCenter k (RevBraided C) ↔ IsFusionCenter k C :=
  Checks.ReversedFusionCentre.isFusionCenter_revBraided_iff k C

/-- Convention. With the Drinfeld centres braided by the inverses of their half-braidings the notion
is the same. -/
theorem isFusionCenter_iff_reversed_centre (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] :
    IsFusionCenter k C ↔
      ∃ (A : Type (v + 1)) (_ : Category.{v} A) (_ : Preadditive A) (_ : Linear k A)
        (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A),
        IsFusion k A ∧ IsBraidedEquivalent k C (RevBraided (DrinfeldCenter A)) :=
  Checks.ReversedFusionCentre.isFusionCenter_iff_exists_revBraided k C

section Link

variable {k : Type w} [Field k]

/-- Link. For a non-degenerate braided fusion category the notion is the one by which the
neutral class of the Witt group is described. -/
theorem isFusionCenter_iff_isCenter (Z : NondegenerateBraidedFusionCat.{w, v} k) :
    IsFusionCenter k Z.Obj ↔ IsCenter Z := by
  constructor
  · rintro ⟨A, _, _, _, _, _, _, hA, hB⟩
    exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hA, inferInstance, inferInstance, DrinfeldCenter.isInherited k A, hB⟩
  · rintro ⟨A, _, _, _, _, _, _, hA, pA, lA, hI, hB⟩
    obtain rfl := hI.preadditive_eq
    obtain rfl := hI.linear_eq
    exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hA, hB⟩

end Link

section Examples

/-- Example. Finite-dimensional vector spaces are a centre, their own. -/
theorem isFusionCenter_fgModuleCat (k : Type v) [Field k] [IsAlgClosed k] :
    IsFusionCenter k (FGModuleCat.{v} k) :=
  (isFusionCenter_iff_isCenter (vec k)).2 (isCenter_vec k)

/-- Example. The toric code, which is not equivalent to vector spaces, is a centre. -/
theorem isFusionCenter_toricCode :
    IsFusionCenter ℂ toricCode.Obj ∧ ¬ IsBraidedEquivalent ℂ toricCode.Obj (vec ℂ).Obj :=
  ⟨@isFusionCenter_drinfeldCenter ℂ _
    (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) _ _ _ _ _ _
    inferInstance, cls_toricCode.2⟩

/-- Non-example. The Fibonacci category, a non-degenerate braided fusion category, is not a
centre. -/
theorem not_isFusionCenter_fib :
    ¬ IsFusionCenter ℂ (FSymbol.Fibonacci.Fib FSymbol.Fibonacci.complexDatum) := fun h =>
  not_isCenter_fib ((isFusionCenter_iff_isCenter fib).1 h)

/-- Non-example. The vector spaces graded by `ℤ/2 × ℤ/2` with the symmetric braiding are tensor
equivalent to the toric code and are no centre of a fusion category. -/
theorem not_isFusionCenter_symmetric :
    IsTensorEquivalent ℂ
      (VecG ℂ (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)))
      (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) ∧
    ¬ IsFusionCenter ℂ
      (VecG ℂ (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ))) := by
  refine ⟨?_, fun h =>
    VecG.not_hasTrivialMugerCenter_klein (isFusion_and_hasTrivialMugerCenter h).2⟩
  have h := VecG.isBraidedEquivalent_centerToric.isTensorEquivalent
  have he : mulAbelianCocycles₃.toCocycle VecG.centerToricCocycle =
      mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ) :=
    rfl
  rw [he] at h
  exact h

end Examples

end FusionCenterSanity

end TensorCat
