import Canon.PrTensor.Presentation.Proofs.Model4.Small.CompactCover
import Canon.PrTensor.Presentation.Proofs.Model4.Small.DenseEquivalence
import Canon.PrTensor.Presentation.Proofs.Model4.Small.MonoidalCode
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Units
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Compact
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Presentable.Dense

/-!
# Compact objects of the cells of BrFus by codes

The compact objects of a finite semisimple category form a dense subcategory, equivalent to the
category of a code; for a multifusion category it is monoidal, and braided for a braided one, and
then so is the code.

## Main results

* `BraidedDualizability.BrTensModel.Small.exists_linCode`
* `BraidedDualizability.BrTensModel.Small.exists_monCode`, `exists_brMonCode`
-/

open CategoryTheory Limits

universe u

namespace BraidedDualizability.BrTensModel.Small

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable (k : Type u) [Field k]

section Linear

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]

include k in
/-- A finite semisimple category in the presentable setting is finitely accessible. -/
theorem isFinitelyAccessible_of_isFiniteSemisimple (h : PrTensor.IsFiniteSemisimple k M) :
    IsFinitelyAccessibleCategory.{u} M := by
  obtain ⟨ha, hind⟩ := Closure.exists_isIndFiniteSemisimple h
  let := ha.abelian
  have := Canon.IsIndFiniteSemisimple.hasColimits k (M := M)
  obtain ⟨r, hr⟩ := exists_cover_compacts k h
  let P := isCardinalPresentable M Cardinal.aleph0.{u}
  let Q : ObjectProperty M := ObjectProperty.ofObj fun a : ULift.{u} ℕ ↦ (r a.down).obj
  have hPQ : P ≤ Q.isoClosure := fun X hX ↦ by
    obtain ⟨a, ⟨e⟩⟩ := hr ⟨X, hX⟩
    exact ⟨(r a).obj,
      ObjectProperty.ofObj.mk (X := fun a : ULift.{u} ℕ ↦ (r a.down).obj) (ULift.up a),
      ⟨((P.ι).mapIso e).symm⟩⟩
  have hQ : ObjectProperty.EssentiallySmall.{u} P := ⟨Q, inferInstance, hPQ⟩
  have hg : P.IsCardinalFilteredGenerator Cardinal.aleph0.{u} :=
    { le_isCardinalPresentable := le_rfl
      exists_colimitsOfShape := fun Y ↦ by
        obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ :=
          Closure.exists_filtered_isColimit_compact k Y
        exact ⟨J, inferInstance, (CategoryTheory.isCardinalFiltered_aleph0_iff.{u} J).2
          inferInstance, ⟨⟨⟨F ⋙ P.ι, (Cocone.extend c e.hom).ι,
            IsColimit.extendIso _ hc⟩, fun j ↦ (F.obj j).property⟩⟩⟩ }
  exact
    { exists_generator := ⟨P, hQ, hg⟩
      hasColimitsOfShape := fun J _ _ ↦ inferInstance }

include k in
/-- An equivalence with the compact objects of a finite semisimple category gives a compact dense
functor. -/
theorem isCompactDense_comp_ι (h : PrTensor.IsFiniteSemisimple k M) {ℬ : Type u} [SmallCategory ℬ]
    (G : ℬ ⥤ Compacts M) [G.IsEquivalence] :
    IsCompactDense (G ⋙ (isCardinalPresentable M Cardinal.aleph0.{u}).ι) where
  full := inferInstance
  faithful := inferInstance
  dense :=
    have := isFinitelyAccessible_of_isFiniteSemisimple k h
    inferInstance
  compact b := (G.obj b).property
  filtered x := by
    have := isFinitelyAccessible_of_isFiniteSemisimple k h
    have : IsFiltered (CostructuredArrow (isCardinalPresentable M Cardinal.aleph0.{u}).ι x) :=
      (CategoryTheory.isCardinalFiltered_aleph0_iff.{u} _).1 inferInstance
    exact IsFiltered.of_equivalence
      (CostructuredArrow.pre G (isCardinalPresentable M Cardinal.aleph0.{u}).ι x).asEquivalence.symm

/-- The compact objects of a finite semisimple category are the category of a code. -/
theorem exists_linCode (h : PrTensor.IsFiniteSemisimple k M) :
    ∃ (c : LinCode k) (j : c.Obj ⥤ M), j.Additive ∧ j.Linear k ∧ IsCompactDense j := by
  obtain ⟨r, hr⟩ := exists_cover_compacts k h
  have := finite_hom_compacts k h
  have := LinCode.isEquivalence_toCover (k := k) r hr
  exact ⟨LinCode.ofCover r, LinCode.toCover r ⋙ (isCardinalPresentable M Cardinal.aleph0.{u}).ι,
    inferInstance, inferInstance, isCompactDense_comp_ι k h _⟩

variable {k} in
/-- A compact dense functor is dense for cocontinuous linear functors. -/
theorem isCocontDense_of_isCompactDense {ℬ : Type u} [SmallCategory ℬ] {j : ℬ ⥤ M}
    (hj : IsCompactDense j) : TensDual.IsCocontDense k j := by
  intro L _ _ _ _ F G hF _
  have := hF.2.2
  have : PreservesFilteredColimitsOfSize.{u, u} F := ⟨fun J _ _ ↦ inferInstance⟩
  exact whiskerLeft_bijective hj F G

end Linear

variable {k}

/-- The compact objects of a multifusion category in the presentable setting are closed under the
tensor product and contain the unit. -/
theorem isMonoidal_compacts (C : PrTensor.TensCat k)
    (h : PrTensor.IsPrMultifusion k C.carrier) :
    (isCardinalPresentable C.carrier Cardinal.aleph0.{u}).IsMonoidal := by
  obtain ⟨hA, hI⟩ := Closure.exists_isIndMultifusionCategory C h
  let := hA.abelian
  have := C.isPrTensor.monoidalPreadditiveB
  have := C.isPrTensor.monoidalLinear
  exact Canon.IsIndMultifusionCategory.isMonoidal_compact k

/-- The compact objects of a multifusion category are, monoidally, the category of a code. -/
theorem exists_monCode (C : PrTensor.TensCat k) (h : PrTensor.IsPrMultifusion k C.carrier) :
    ∃ (c : MonCode k) (j : c.Obj ⥤ C.carrier) (_ : j.Monoidal),
      j.Additive ∧ j.Linear k ∧ IsCompactDense j := by
  have hs := Closure.isFiniteSemisimple_of_isPrMultifusion C h
  have := isMonoidal_compacts C h
  obtain ⟨r, hr⟩ := exists_cover_compacts k hs
  have := finite_hom_compacts k hs
  obtain ⟨c, G, hG, _, hadd, hlin⟩ := BrTensModel.exists_monCode k r hr
  exact ⟨c, G ⋙ (isCardinalPresentable C.carrier Cardinal.aleph0.{u}).ι, inferInstance,
    inferInstance, inferInstance, isCompactDense_comp_ι k hs G⟩

/-- The compact objects of a braided multifusion category are, as a braided category, the
category of a code. -/
theorem exists_brMonCode (X : PrTensor.BrTensCat k) (h : PrTensor.IsPrMultifusion k X.carrier) :
    ∃ (c : BrMonCode k) (j : c.Obj ⥤ X.carrier) (_ : j.Braided),
      j.Additive ∧ j.Linear k ∧ IsCompactDense j := by
  have hs : PrTensor.IsFiniteSemisimple k X.carrier :=
    Closure.isFiniteSemisimple_of_isPrMultifusion X.toTensCat h
  have : (isCardinalPresentable X.carrier Cardinal.aleph0.{u}).IsMonoidal :=
    isMonoidal_compacts X.toTensCat h
  obtain ⟨r, hr⟩ := exists_cover_compacts k hs
  have := finite_hom_compacts k hs
  obtain ⟨c, G, hG, _, hadd, hlin⟩ := BrTensModel.exists_brMonCode k r hr
  exact ⟨c, G ⋙ (isCardinalPresentable X.carrier Cardinal.aleph0.{u}).ι, inferInstance,
    inferInstance, inferInstance, isCompactDense_comp_ι k hs G⟩

end BraidedDualizability.BrTensModel.Small
