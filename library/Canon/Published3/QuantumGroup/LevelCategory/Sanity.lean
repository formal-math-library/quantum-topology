/-
Tests for the category of a simple Lie algebra at a level.
-/
import Canon.Lemmas.Links3.QuantumGroup.SUTwoTwist
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.Tilting.LowRank.FrobeniusPerron
import Canon.Lemmas.Tilting.LowRank.IntegerWeightRank
import Canon.Published3.QuantumGroup.LevelCategory
import Canon.TensorCat.RestrictTwist

/-!
# Tests for the category of a simple Lie algebra at a level

For every simple Lie algebra and every level the tilting modules modulo negligible morphisms form
the category with all weights, and its objects with integer weights form that of the root lattice.
For `SU(2)` at level `k` the first has `k + 1` simple objects and the second half of them, and at
level `1` the twist is not trivial.  Two categories with the same datum are equivalent.
-/

namespace Published3.IsLevelCategory

open CategoryTheory MonoidalCategory QuantumGroup Tilting TensorCat

universe v v' u u' w

variable {I : Type w} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}

/-- All objects have weights in the weight lattice. -/
theorem hasWeightsIn_top : hasWeightsIn C k ⊤ = ⊤ := by
  ext Y
  exact ⟨fun _ => trivial, fun _ => ⟨Y, fun _ _ => trivial, ⟨Iso.refl Y⟩⟩⟩

/-- Tilting modules modulo negligible morphisms form the category with all weights. -/
theorem exists_top (hC : C.IsSimple) (k : ℕ) :
    ∃ (_ : BraidedCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)))
      (θ : 𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) ≅ 𝟭 _),
      IsLevelCategory C k ⊤ θ := by
  obtain ⟨b, -, θ, hθ, -⟩ :=
    quantumGroupCategory.exists_isRMatrixRibbon_isRibbon C hC.1 (C.levelRMatrixRoot k)
  refine ⟨b, θ, hC, fun _ => trivial, b, θ, 𝟭 _, inferInstance, inferInstance, hθ, inferInstance,
    inferInstance, inferInstance, fun X => rfl, ?_⟩
  rw [hasWeightsIn_top]
  ext Y
  exact ⟨fun _ => trivial, fun _ => ⟨Y, ⟨Iso.refl _⟩⟩⟩

/-- The objects of the category with weights in the root lattice are those with integer weights. -/
theorem hasWeightsIn_closure (hC : C.IsSimple) :
    hasWeightsIn C k (AddSubgroup.closure (Set.range C.simpleRoot)) =
      quantumGroupCategory.integerWeight C (C.levelRMatrixRoot k ^ C.index) := by
  ext Y
  constructor
  · rintro ⟨Z, hZ, ⟨e⟩⟩
    exact ⟨Z, (quantumGroupCategory.integerWeight.representation_iff C _ hC.1 _).2
      ⟨(quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C _ hC.1).le _ Z.as.property,
        hZ⟩, ⟨e⟩⟩
  · rintro ⟨Z, hZ, ⟨e⟩⟩
    exact ⟨Z, ((quantumGroupCategory.integerWeight.representation_iff C _ hC.1 _).1 hZ).2, ⟨e⟩⟩

/-- The objects with integer weights form the category of the root lattice. -/
theorem integerWeight (hC : C.IsSimple)
    [BraidedCategory (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index))]
    {Θ : 𝟭 (quantumGroupCategory C (C.levelRMatrixRoot k ^ C.index)) ≅ 𝟭 _}
    (h : quantumGroupCategory.IsRMatrixRibbon C (C.levelRMatrixRoot k) Θ) :
    IsLevelCategory C k (AddSubgroup.closure (Set.range C.simpleRoot))
      (restrictTwist (quantumGroupCategory.integerWeight C (C.levelRMatrixRoot k ^ C.index))
        Θ) := by
  refine ⟨hC, fun i => AddSubgroup.subset_closure ⟨i, rfl⟩, inferInstance, Θ,
    (quantumGroupCategory.integerWeight C (C.levelRMatrixRoot k ^ C.index)).ι, inferInstance,
    inferInstance, h, inferInstance, inferInstance, inferInstance, fun X => rfl, ?_⟩
  rw [hasWeightsIn_closure hC]
  ext Y
  exact ⟨fun ⟨X, ⟨e⟩⟩ => ObjectProperty.prop_of_iso _ e X.property,
    fun h => ⟨⟨Y, h⟩, ⟨Iso.refl Y⟩⟩⟩

variable {Λ : AddSubgroup (I → ℤ)} {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalCategory 𝒞] [BraidedCategory 𝒞] {θ : 𝟭 𝒞 ≅ 𝟭 𝒞}

/-- The category is equivalent to the objects with weights in the lattice. -/
theorem nonempty_equivalence (h : IsLevelCategory C k Λ θ) :
    Nonempty (𝒞 ≌ (hasWeightsIn C k Λ).FullSubcategory) := by
  obtain ⟨-, -, -, -, F, -, -, -, _, _, -, -, he⟩ := h
  let G := (hasWeightsIn C k Λ).lift F fun X => he.le _ (F.obj_mem_essImage X)
  have : G.EssSurj := ⟨fun Y => by
    obtain ⟨X, ⟨e⟩⟩ : F.essImage Y.obj := he.ge _ Y.property
    exact ⟨X, ⟨ObjectProperty.isoMk _ e⟩⟩⟩
  have : G.IsEquivalence := {}
  exact ⟨G.asEquivalence⟩

/-- Two categories with the same datum are equivalent. -/
theorem nonempty_equivalence_of {𝒟 : Type u'} [Category.{v'} 𝒟] [Preadditive 𝒟] [Linear ℂ 𝒟]
    [MonoidalCategory 𝒟] [BraidedCategory 𝒟] {θ' : 𝟭 𝒟 ≅ 𝟭 𝒟} (h : IsLevelCategory C k Λ θ)
    (h' : IsLevelCategory C k Λ θ') : Nonempty (𝒞 ≌ 𝒟) := by
  obtain ⟨e⟩ := h.nonempty_equivalence
  obtain ⟨e'⟩ := h'.nonempty_equivalence
  exact ⟨e.trans e'.symm⟩

section TypeA

variable {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalCategory 𝒞]
  [BraidedCategory 𝒞] {θ : 𝟭 𝒞 ≅ 𝟭 𝒞}

/-- The category of `SU(2)` at level `k` has `k + 1` simple objects. -/
theorem rank_top (h : IsLevelCategory (CartanDatum.typeA 1) k ⊤ θ) : rank 𝒞 = k + 1 := by
  obtain ⟨_, θ', h'⟩ := exists_top (CartanDatum.isSimple_typeA (n := 1) le_rfl) k
  obtain ⟨e⟩ := h.nonempty_equivalence_of h'
  rw [rank_eq_of_equivalence e]
  exact quantumGroupCategory.rank_typeA_one_levelRMatrixRoot k

/-- Its part of integer weights has half of them. -/
theorem rank_closure (h : IsLevelCategory (CartanDatum.typeA 1) k
    (AddSubgroup.closure (Set.range (CartanDatum.typeA 1).simpleRoot)) θ) :
    rank 𝒞 = (k + 2) / 2 := by
  obtain ⟨e⟩ := h.nonempty_equivalence
  rw [hasWeightsIn_closure (CartanDatum.isSimple_typeA (n := 1) le_rfl)] at e
  rw [rank_eq_of_equivalence e]
  exact quantumGroupCategory.rank_integerWeight_typeA_one_levelRMatrixRoot k

/-- The twist of the category of `SU(2)` at level `1` is not trivial. -/
theorem not_refl : ¬ IsLevelCategory (CartanDatum.typeA 1) 1 ⊤ (Iso.refl (𝟭 𝒞)) := by
  rintro ⟨-, -, b, Θ, F, _, _, hΘ, -, -, -, hF, he⟩
  obtain ⟨X, hX⟩ := exists_twist_ne_id hΘ
  obtain ⟨Y, ⟨e⟩⟩ : F.essImage X := by
    rw [he, hasWeightsIn_top]
    trivial
  refine hX ((cancel_epi e.hom).1 ?_)
  have h1 := Θ.hom.naturality e.hom
  rw [← hF Y] at h1
  simpa using h1

end TypeA

end Published3.IsLevelCategory
