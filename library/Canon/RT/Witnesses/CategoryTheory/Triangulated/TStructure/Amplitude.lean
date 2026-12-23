import Canon.CategoryTheory.Triangulated.TStructure.Amplitude
import Canon.CategoryTheory.Triangulated.TStructure.Amplitude.Sanity
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
  _root_.CategoryTheory.Triangulated _root_.ZeroObject

namespace RT.Witnesses.CategoryTheory.Triangulated.TStructure.Amplitude

section General

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

/-- The direct sum of two objects, as a functor of two variables `(Fin 2 → C) ⥤ C`. -/
@[simps]
noncomputable def biprodMulti : (∀ _ : Fin 2, C) ⥤ C where
  obj K := K 0 ⊞ K 1
  map f := biprod.map (f 0) (f 1)
  map_id K := by
    change biprod.map (𝟙 (K 0)) (𝟙 (K 1)) = 𝟙 (K 0 ⊞ K 1)
    ext <;> simp
  map_comp f g := by
    change biprod.map (f 0 ≫ g 0) (f 1 ≫ g 1) = biprod.map (f 0) (f 1) ≫ biprod.map (g 0) (g 1)
    ext <;> simp

/-- The direct sum of two variables is a t-exact multifunctor (the classes `C^{≤0}`, `C^{≥0}`
are closed under extensions). -/
theorem biprodMulti_isTExactMulti (t : TStructure C) :
    TStructure.IsTExactMulti (fun _ : Fin 2 => t) t biprodMulti := by
  constructor
  · intro K hK
    exact (t.isGE₂ _ (binaryBiproductTriangle_distinguished (K 0) (K 1)) 0
      ⟨hK 0⟩ ⟨hK 1⟩).ge
  · intro K hK
    exact (t.isLE₂ _ (binaryBiproductTriangle_distinguished (K 0) (K 1)) 0
      ⟨hK 0⟩ ⟨hK 1⟩).le

variable [IsTriangulated C]

/-- The bounded objects `t.bounded` form a subcategory compatible with `t`. -/
theorem bounded_isCompatibleWithTStructure (t : TStructure C) :
    t.bounded.IsCompatibleWithTStructure t where
  isTriangulated := inferInstance
  mem_iff_of_shortExact := by
    intro X Y Z f g h
    obtain ⟨hX, hY, hZ, -⟩ := h
    have hb : ∀ W : C, t.heart W → t.bounded W := fun W hW =>
      ⟨⟨0, ((t.mem_heart_iff W).1 hW).2⟩, ⟨0, ((t.mem_heart_iff W).1 hW).1⟩⟩
    exact ⟨fun _ => ⟨hb X hX, hb Z hZ⟩, fun _ => hb Y hY⟩
  hasInducedTStructure := inferInstance

end General

attribute [local instance] HasDerivedCategory.standard

/-- The canonical t-structure on `D(ℤ-Mod)`. -/
noncomputable abbrev tZ : TStructure (DerivedCategory (ModuleCat.{0} ℤ)) :=
  DerivedCategory.TStructure.t

/-- The translation `⟦1⟧` of `D(ℤ-Mod)` has cohomological amplitude `[-1, -1]` for the canonical
t-structure.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 4.2.1. -/
theorem dZ_shift_one_amplitude :
    (shiftFunctor (DerivedCategory (ModuleCat.{0} ℤ)) (1 : ℤ)).HasCohomologicalAmplitude tZ tZ
      ((-1 : ℤ) : WithBot ℤ) ((-1 : ℤ) : WithTop ℤ) :=
  _root_.CategoryTheory.Triangulated.TStructure.AmplitudeSanity.shift_one_hasCohomologicalAmplitude
    tZ

/-- The direct sum `(K₀, K₁) ↦ K₀ ⊞ K₁` on `D(ℤ-Mod)` is a t-exact multifunctor in two variables
for the canonical t-structures.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.3.20. -/
theorem dZ_biprod_isTExactMulti :
    TStructure.IsTExactMulti (fun _ : Fin 2 => tZ) tZ biprodMulti :=
  biprodMulti_isTExactMulti tZ

/-- The bounded derived category `D^b(ℤ-Mod) ⊂ D(ℤ-Mod)` is compatible with the canonical
t-structure.
See more: Gaitsgory, *On a vanishing conjecture appearing in the geometric Langlands
correspondence*, Definition 2.9. -/
theorem dZ_bounded_isCompatible :
    tZ.bounded.IsCompatibleWithTStructure tZ :=
  bounded_isCompatibleWithTStructure tZ

/-- Non-degeneracy of the models: `ℤ` placed in degree `0` lies in the heart of the canonical
t-structure on `D(ℤ-Mod)` (hence in `D^b(ℤ-Mod)`) and is not a zero object. -/
theorem heart_derivedCategory_int_single_zero :
    tZ.heart ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) ∧
      ¬ IsZero ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) := by
  refine ⟨(DerivedCategory.TStructure.t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩, ?_⟩
  intro h
  have h' : IsZero (ModuleCat.of ℤ ℤ) := by
    rw [IsZero.iff_id_eq_zero]
    apply (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map_injective
    rw [_root_.CategoryTheory.Functor.map_id, _root_.CategoryTheory.Functor.map_zero]
    exact h.eq_of_src _ _
  have : (1 : ℤ) = 0 := by
    simpa using congrArg (fun φ => (φ : ModuleCat.of ℤ ℤ ⟶ _).hom (1 : ℤ))
      (h'.eq_of_src (𝟙 _) 0)
  exact one_ne_zero this

end RT.Witnesses.CategoryTheory.Triangulated.TStructure.Amplitude
