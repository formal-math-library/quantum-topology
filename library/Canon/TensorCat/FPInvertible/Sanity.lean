import Canon.TensorCat.FPInvertible
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.Grothendieck.FusionRuleValues

/-!
# Tests for `TensorCat.IsFPInvertible`

In a fusion category the objects of Frobenius–Perron dimension `1` are the invertible objects
`TensorCat.IsInvertible`: those with a dual whose evaluation and coevaluation are isomorphisms.
The unit object is invertible, tensor products of invertible objects are invertible, and an
invertible object is not zero. A vector space is invertible exactly when it is a line, and a
representation of a finite group exactly when it has dimension one: the rational plane, the
zero space and the two-dimensional simple real representation of the group of fourth roots of
unity are not invertible. The Fibonacci object `τ`, of dimension the golden ratio, is not
invertible.
-/

namespace TensorCat.FPInvertibleSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k

/-- In a fusion category an object has Frobenius–Perron dimension `1` exactly when it is
invertible: it has a dual whose evaluation and coevaluation are isomorphisms. -/
theorem isFPInvertible_iff_isInvertible (X : C) : IsFPInvertible X ↔ IsInvertible X :=
  (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k X).symm

/-- The unit object of a fusion category is invertible. -/
theorem isFPInvertible_unit : IsFPInvertible (𝟙_ C) :=
  FrobeniusPerron.FPdim_unit k

/-- In a fusion category the tensor product of two invertible objects is invertible. -/
theorem isFPInvertible_tensor (X Y : C) :
    IsFPInvertible X → IsFPInvertible Y → IsFPInvertible (X ⊗ Y) := by
  intro hX hY
  have h := FrobeniusPerron.FPdim_tensor k X Y
  rw [hX, hY, mul_one] at h
  exact h

/-- In a fusion category an object whose tensor product with some object is the unit object
is invertible. -/
theorem isFPInvertible_of_tensor_iso_unit (X Y : C) :
    Nonempty (X ⊗ Y ≅ 𝟙_ C) → IsFPInvertible X := by
  rintro ⟨e⟩
  have h1 : FPdim X * FPdim Y = 1 := by
    rw [← FrobeniusPerron.FPdim_tensor k X Y, FrobeniusPerron.FPdim_eq_of_iso e,
      FrobeniusPerron.FPdim_unit k]
  have hX : ¬ IsZero X := fun h0 => by
    rw [FrobeniusPerron.FPdim_of_isZero h0, zero_mul] at h1
    exact zero_ne_one h1
  have hY : ¬ IsZero Y := fun h0 => by
    rw [FrobeniusPerron.FPdim_of_isZero h0, mul_zero] at h1
    exact zero_ne_one h1
  have h2 := FrobeniusPerron.one_le_FPdim k X hX
  have h3 := FrobeniusPerron.one_le_FPdim k Y hY
  show FPdim X = 1
  nlinarith

end Fusion

section Values

/-- A zero object is not invertible. -/
theorem not_isFPInvertible_of_isZero {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [MonoidalCategory C] (X : C) : IsZero X → ¬ IsFPInvertible X := by
  intro h hX
  have h1 : FPdim X = 1 := hX
  rw [FrobeniusPerron.FPdim_of_isZero h] at h1
  exact zero_ne_one h1

/-- A finite-dimensional vector space is invertible exactly when it has dimension `1`. -/
theorem isFPInvertible_fgModuleCat_iff (k : Type w) [Field k] (V : FGModuleCat.{w} k) :
    IsFPInvertible V ↔ finrank k V = 1 := by
  show FPdim V = 1 ↔ _
  rw [FrobeniusPerron.FPdim_fgModuleCat]
  exact Nat.cast_eq_one

/-- The rational line is invertible. -/
theorem isFPInvertible_rat_line : IsFPInvertible (FGModuleCat.of ℚ ℚ) :=
  (isFPInvertible_fgModuleCat_iff ℚ _).2 (Module.finrank_self ℚ)

/-- The rational plane, of Frobenius–Perron dimension `2`, is not invertible. -/
theorem not_isFPInvertible_rat_plane : ¬ IsFPInvertible (FGModuleCat.of ℚ (Fin 2 → ℚ)) := by
  rw [isFPInvertible_fgModuleCat_iff]
  have h : finrank ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)) = 2 := by
    simpa using Module.finrank_fin_fun ℚ (n := 2)
  rw [h]
  norm_num

/-- The zero rational vector space, of Frobenius–Perron dimension `0`, is not invertible. -/
theorem not_isFPInvertible_rat_zero : ¬ IsFPInvertible (FGModuleCat.of ℚ PUnit.{1}) := by
  rw [isFPInvertible_fgModuleCat_iff]
  have h : finrank ℚ (FGModuleCat.of ℚ PUnit.{1}) = 0 := Module.finrank_zero_of_subsingleton
  rw [h]
  norm_num

/-- A representation of a finite group whose order is invertible in the field is invertible
exactly when it has dimension `1`. -/
theorem isFPInvertible_fdRep_iff {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
    [NeZero (Nat.card G : k)] (V : FDRep k G) : IsFPInvertible V ↔ finrank k V = 1 := by
  show FPdim V = 1 ↔ _
  rw [FrobeniusPerron.FPdim_fdRep]
  exact Nat.cast_eq_one

/-- The complex plane as a real representation of the group of fourth roots of unity is a
simple object of Frobenius–Perron dimension `2`: simple objects need not be invertible. -/
theorem simple_and_not_isFPInvertible_complexLine :
    Simple Witnesses.complexLine ∧ ¬ IsFPInvertible Witnesses.complexLine := by
  refine ⟨Witnesses.simple_complexLine, fun h => ?_⟩
  have h1 : FPdim Witnesses.complexLine = 1 := h
  have h2 : FPdim Witnesses.complexLine = 2 := Witnesses.perronEigenvalue_mk_complexLine
  rw [h2] at h1
  norm_num at h1

/-- In a Fibonacci category the simple object `τ` with `τ ⊗ τ ≅ 𝟙 ⊕ τ`, whose Frobenius–Perron
dimension is the golden ratio, is not invertible, and the unit object is. -/
theorem isFPInvertible_fib_zero_and_not_isFPInvertible_fib_one {k : Type} [Field k]
    [IsAlgClosed k] (d : FSymbol.Fibonacci.Datum k) :
    IsFPInvertible (FSymbol.Fibonacci.Fib.obj d 0) ∧
      ¬ IsFPInvertible (FSymbol.Fibonacci.Fib.obj d 1) := by
  refine ⟨GrothendieckRing.perronEigenvalue_mk_fib_zero d, fun h => ?_⟩
  have h1 : FPdim (FSymbol.Fibonacci.Fib.obj d 1) = 1 := h
  have h2 : FPdim (FSymbol.Fibonacci.Fib.obj d 1) = Real.goldenRatio :=
    GrothendieckRing.perronEigenvalue_mk_fib_one d
  rw [h2] at h1
  exact absurd h1 (ne_of_gt Real.one_lt_goldenRatio)

end Values

end TensorCat.FPInvertibleSanity
