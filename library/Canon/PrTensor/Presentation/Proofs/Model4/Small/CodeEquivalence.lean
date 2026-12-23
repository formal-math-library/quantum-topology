import Canon.PrTensor.Presentation.Proofs.Model4.Small.CompactCode
import Canon.BraidedDualizability.Base.Proofs.TripleProduct

/-!
# Tensor categories with one code

Two tensor categories with compact dense monoidal functors from the category of one code are
equivalent by a cocontinuous linear monoidal functor, carrying one to the other monoidally; if
both functors are braided, so is the equivalence.

## Main results

* `BraidedDualizability.BrTensModel.Small.exists_monoidal_equivalence`
* `BraidedDualizability.BrTensModel.Small.exists_braided_equivalence`
-/

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace BraidedDualizability.BrTensModel.Small

variable {k : Type u} [Field k]

/-- Two tensor categories with compact dense monoidal functors from one small category are
monoidally equivalent. -/
theorem exists_monoidal_equivalence (C D : PrTensor.TensCat k) {ℬ : Type u} [SmallCategory ℬ]
    [Preadditive ℬ] [Linear k ℬ] [MonoidalCategory ℬ] (j : ℬ ⥤ C.carrier) (i : ℬ ⥤ D.carrier)
    [j.Monoidal] [i.Monoidal] [j.Additive] [j.Linear k] [i.Additive] [i.Linear k]
    (hj : IsCompactDense j) (hi : IsCompactDense i) :
    ∃ (Φ : C.carrier ⥤ D.carrier) (_ : Φ.Monoidal) (ι : j ⋙ Φ ≅ i),
      Φ.IsEquivalence ∧ PrTensor.IsCocontinuousLinear k Φ ∧ NatTrans.IsMonoidal ι.hom := by
  have := C.isPrTensor.locallyPresentable
  have := D.isPrTensor.locallyPresentable
  obtain ⟨κ, _, hκ⟩ := IsLocallyPresentable.exists_cardinal.{u} C.carrier
  obtain ⟨κ', _, hκ'⟩ := IsLocallyPresentable.exists_cardinal.{u} D.carrier
  obtain ⟨Φ, hΦe, ⟨ι⟩⟩ := exists_equivalence_of_compactDense hj hi
  have : HasFiniteCoproducts C.carrier := ⟨fun _ ↦ inferInstance⟩
  have : HasFiniteBiproducts C.carrier := HasFiniteBiproducts.of_hasFiniteCoproducts
  obtain ⟨hΦ, -, -⟩ := isCocontinuousLinear_of_compactDense (k := k) hj ι
  obtain ⟨_, hμ, hε⟩ := (extendsAlong_of_isCocontDense (P := C) (E := D) (box := j)
    (isCocontDense_of_isCompactDense hj)).exists_monoidal hΦ ι
    (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim)
  refine ⟨Φ, ‹_›, ι, hΦe, hΦ, ⟨?_, fun x y => ?_⟩⟩
  · exact (Category.assoc _ _ _).trans hε
  · exact (Category.assoc _ _ _).trans (hμ x y)

/-- Two braided tensor categories with compact dense braided functors from one small category are
braided equivalent. -/
theorem exists_braided_equivalence (X Y : PrTensor.BrTensCat k) {ℬ : Type u} [SmallCategory ℬ]
    [Preadditive ℬ] [Linear k ℬ] [MonoidalCategory ℬ] [BraidedCategory ℬ] (j : ℬ ⥤ X.carrier)
    (i : ℬ ⥤ Y.carrier) [j.Braided] [i.Braided] [j.Additive] [j.Linear k] [i.Additive]
    [i.Linear k] (hj : IsCompactDense j) (hi : IsCompactDense i) :
    ∃ (Φ : X.carrier ⥤ Y.carrier) (_ : Φ.Braided) (ι : j ⋙ Φ ≅ i),
      Φ.IsEquivalence ∧ PrTensor.IsCocontinuousLinear k Φ ∧ NatTrans.IsMonoidal ι.hom := by
  obtain ⟨Φ, m, ι, he, hΦ, hι⟩ := @exists_monoidal_equivalence k _ X.toTensCat Y.toTensCat ℬ _ _ _
    _ j i (inferInstance : j.Monoidal) (inferInstance : i.Monoidal) (inferInstance : j.Additive)
    (inferInstance : j.Linear k) (inferInstance : i.Additive) (inferInstance : i.Linear k)
    hj hi
  let Φ' : X.carrier ⥤ Y.carrier := Φ
  let : Φ'.Monoidal := m
  let ι' : j ⋙ Φ' ≅ i := ι
  have : NatTrans.IsMonoidal ι'.hom := hι
  have base (x y : ℬ) : μ Φ' (j.obj x) (j.obj y) ≫ Φ'.map (β_ (j.obj x) (j.obj y)).hom =
      (β_ (Φ'.obj (j.obj x)) (Φ'.obj (j.obj y))).hom ≫ μ Φ' (j.obj y) (j.obj x) := by
    have h₁ := NatTrans.IsMonoidal.tensor (τ := ι'.hom) x y
    have h₂ := NatTrans.IsMonoidal.tensor (τ := ι'.hom) y x
    have n := ι'.hom.naturality (β_ x y).hom
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at h₁ h₂
    simp only [Functor.comp_map] at n
    rw [← cancel_mono (Φ'.map (μ j y x)), ← cancel_mono (ι'.hom.app (y ⊗ x))]
    simp only [Category.assoc]
    rw [h₂, ← Φ'.map_comp_assoc, ← Functor.LaxBraided.braided, Φ'.map_comp_assoc, n,
      reassoc_of% h₁, Functor.LaxBraided.braided]
    exact BraidedCategory.braiding_naturality_assoc _ _ _
  have hS : Canon.ExtendsAlong j (fun _ _ _ => False)
      (fun G : X.carrier ⥤ Y.carrier => PrTensor.IsCocontinuousLinear k G) :=
    extendsAlong_of_isCocontDense (P := X.toTensCat) (E := Y.toTensCat) (box := j)
      (isCocontDense_of_isCompactDense hj)
  exact ⟨Φ', { braided := fun p q => map_braiding_of_extendsAlong hS hΦ base p q },
    ι', he, hΦ, hι⟩

end BraidedDualizability.BrTensModel.Small
