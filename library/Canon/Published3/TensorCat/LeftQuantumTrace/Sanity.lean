/-
Tests for the left quantum trace.
-/
import Canon.CategoryTheory.Monoidal.Fusion.PivotalDimension
import Canon.CategoryTheory.Monoidal.Rigid.QuantumTrace
import Canon.Lemmas.TensorCat.VecTrace
import Canon.Published3.TensorCat.LeftQuantumTrace

namespace Published3.LeftQuantumTraceSanity

open CategoryTheory MonoidalCategory TensorCat HasRightDual

/-- For an endomorphism of a finite-dimensional vector space, followed by the canonical
isomorphism of the space with its double dual, it is the trace of linear algebra. -/
theorem leftQuantumTrace_fgModuleCat (K : Type) [Field K] (V : FGModuleCat K) (f : V ⟶ V) :
    leftQuantumTrace K V (f ≫ (fgModuleCatDoubleDualIso K V).hom) =
      LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat K)) :=
  fgModuleCat_loop_right K V f

section General

variable (k : Type*) [CommRing k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- In every linear monoidal category it is the left quantum trace of the library, for which the
category need not be linear. -/
theorem leftQuantumTrace_apply (X : C) [HasRightDual X] [HasRightDual (rightDual X)]
    (a : X ⟶ rightDual (rightDual X)) :
    leftQuantumTrace k X a = MonoidalCategory.leftQuantumTrace a ∧
      leftQuantumTrace k X a = quantumTrace a :=
  ⟨rfl, rfl⟩

/-- The trace is cyclic, Proposition 4.7.3 (4) of the source: `c : V ⟶ W` may be moved from the
front of `a : W ⟶ V**` to its end, where it becomes `c**`. -/
theorem leftQuantumTrace_comp {V W : C} [HasRightDual V] [HasRightDual (rightDual V)]
    [HasRightDual W] [HasRightDual (rightDual W)] (c : V ⟶ W)
    (a : W ⟶ rightDual (rightDual V)) :
    leftQuantumTrace k V (c ≫ a) =
      leftQuantumTrace k W (a ≫ rightAdjointMate (rightAdjointMate c)) := by
  change η_ _ _ ≫ (c ≫ a) ▷ _ ≫ ε_ _ _ = η_ _ _ ≫ (a ≫ _) ▷ _ ≫ ε_ _ _
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightAdjointMate_comp_evaluation (rightAdjointMate c), ← whisker_exchange_assoc,
    ← coevaluation_comp_rightAdjointMate_assoc]

/-- The unit object is its own dual, and an endomorphism of it is its own trace. -/
theorem leftQuantumTrace_unit (a : 𝟙_ C ⟶ 𝟙_ C) :
    @leftQuantumTrace k _ C _ _ _ _ _ _ (𝟙_ C) hasRightDualUnit (hasRightDualUnit (C := C)) a =
      a := by
  change (ρ_ (𝟙_ C)).inv ≫ a ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom = a
  rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]

end General

end Published3.LeftQuantumTraceSanity
