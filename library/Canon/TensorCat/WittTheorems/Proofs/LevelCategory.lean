/-
The category of a simple Lie algebra at a level is a non-degenerate braided fusion category.
-/
import Canon.Lemmas.QuantumGroup.LevelParameter
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.RankFiniteness.Braidings
import Canon.Published3.QuantumGroup.LevelCategory
import Canon.TensorCat.LowRankClassification.Proofs.QuantumGroupModular

/-!
# The category of a simple Lie algebra at a level is non-degenerate

With all weights the category of a simple Lie algebra at a level (`Published3.IsLevelCategory`) is
braided equivalent to the category of its quantum group.  That category is modular for the braiding
of the R-matrix, so both are non-degenerate braided fusion categories.

## Main results

* `Tilting.quantumGroupCategory.IsRMatrixRibbon.hasTrivialMugerCenter`: the category of a quantum
  group at a level is non-degenerate for the braiding of the R-matrix.
* `Published3.IsLevelCategory.exists_isBraidedEquivalent`: the equivalence.
* `Published3.IsLevelCategory.hasTrivialMugerCenter`: the category at a level is non-degenerate.
-/

open CategoryTheory MonoidalCategory QuantumGroup Tilting TensorCat

universe v u w

variable {I : Type w} [Fintype I] [DecidableEq I] {C : CartanDatum I}

namespace Tilting.quantumGroupCategory.IsRMatrixRibbon

/-- There is only one braiding of the R-matrix. -/
theorem braidedCategory_eq {s : ℂˣ} {b b' : BraidedCategory (quantumGroupCategory C (s ^ C.index))}
    {Θ Θ' : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 _}
    (h : @IsRMatrixRibbon I _ _ C ℂ _ _ s b Θ) (h' : @IsRMatrixRibbon I _ _ C ℂ _ _ s b' Θ') :
    b = b' := by
  obtain ⟨w, hw⟩ := (isFiniteType (b := b) h).exists_isLongestWord
  refine braidedCategory_eq_of_braiding_eq fun X Y => ?_
  obtain ⟨⟨c, hc, e⟩, -⟩ := forall_isLongestWord (b := b) h w hw X.as Y.as
  obtain ⟨⟨c', hc', e'⟩, -⟩ := forall_isLongestWord (b := b') h' w hw X.as Y.as
  refine Iso.ext (e.trans (Eq.trans (congrArg _ ?_) e'.symm))
  exact ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (hc.trans hc'.symm))

/-- **The category of a quantum group at a level is non-degenerate**: with the braiding of the
R-matrix its transparent objects are the multiples of the unit object. -/
theorem hasTrivialMugerCenter (hC : C.IsSimple) {k : ℕ}
    [b : BraidedCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))]
    {Θ : 𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) ≅ 𝟭 _}
    (hΘ : IsRMatrixRibbon C (C.levelRMatrixRoot k) Θ) :
    HasTrivialMugerCenter (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) := by
  obtain ⟨b', _, Θ', hΘ', hmod⟩ := quantumGroupCategory.exists_isRMatrixRibbon_isModular C hC
    (k + C.dualCoxeterNumber) (Nat.le_add_left _ _) (C.levelRMatrixRoot k)
    ((C.levelRMatrixRoot_val k).trans (by push_cast; rfl))
  obtain rfl := hΘ.braidedCategory_eq hΘ'
  have := hmod.1.1
  exact ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ Θ' hmod.1 fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end ℂ X).1 hmod).2

end Tilting.quantumGroupCategory.IsRMatrixRibbon

namespace Published3.IsLevelCategory

variable {k : ℕ} {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalCategory 𝒞]
  [BraidedCategory 𝒞] {θ : 𝟭 𝒞 ≅ 𝟭 𝒞}

/-- The category of a simple Lie algebra at a level, with all weights, is braided equivalent to the
category of the quantum group with the braiding of the R-matrix. -/
theorem exists_isBraidedEquivalent (h : IsLevelCategory C k ⊤ θ) :
    ∃ (_ : BraidedCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)))
      (Θ : 𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) ≅ 𝟭 _),
      quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot k) Θ ∧
        IsBraidedEquivalent ℂ 𝒞 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) := by
  obtain ⟨-, -, b, Θ, F, _, _, hΘ, _, _, _, -, hF⟩ := h
  have : F.EssSurj := ⟨fun Y =>
    (congrFun hF Y).mpr ⟨Y, fun _ _ => AddSubgroup.mem_top _, ⟨Iso.refl _⟩⟩⟩
  have : F.IsEquivalence := { }
  exact ⟨b, Θ, hΘ, F, inferInstance, IsTensorFunctor.of_isEquivalence F, inferInstance⟩

/-- The category of a simple Lie algebra at a level is a fusion category. -/
theorem isFusion (h : IsLevelCategory C k ⊤ θ) : IsFusion ℂ 𝒞 := by
  obtain ⟨b, Θ, -, e⟩ := h.exists_isBraidedEquivalent
  have := (quantumGroupCategory.isFusion_of_eq_exp C h.1 (Nat.le_add_left _ k)
    ((C.levelRMatrixRoot_val k).trans (by push_cast; rfl))).1
  exact e.symm.isTensorEquivalent.isFusion

/-- **The category of a simple Lie algebra at a level is non-degenerate.** -/
theorem hasTrivialMugerCenter (h : IsLevelCategory C k ⊤ θ) : HasTrivialMugerCenter 𝒞 := by
  obtain ⟨b, Θ, hΘ, e⟩ := h.exists_isBraidedEquivalent
  exact e.hasTrivialMugerCenter_iff.2 (hΘ.hasTrivialMugerCenter h.1)

end Published3.IsLevelCategory
