import Canon.RingTheory.CotangentComplex.Perfect
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

universe w v u

open CategoryTheory Limits

namespace DerivedCategory

/-- `ℤ` is a nonzero `ℤ`-module. -/
theorem not_isZero_moduleCat_int : ¬ IsZero (ModuleCat.of ℤ ℤ) := by
  intro h
  have h1 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ f.hom (1 : ℤ))
    (h.eq_of_src (𝟙 _) 0)
  simp at h1

section General

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A nonzero object placed in cohomological degree `n` is connective iff `n ≤ 0`.
Catalogue: nt-def-connective-object-coconnective-object. -/
theorem isConnective_singleFunctor_iff {X : C} (hX : ¬ IsZero X) (n : ℤ) :
    ((singleFunctor C n).obj X).IsConnective ↔ n ≤ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ TStructure.t.isLE_of_le _ n 0 h⟩
  by_contra hn
  have : DerivedCategory.IsLE ((singleFunctor C n).obj X) 0 := h
  exact hX ((((singleFunctor C n).obj X).isZero_of_isLE 0 n (by omega)).of_iso
    ((singleFunctorCompHomologyFunctorIso C n).app X).symm)

/-- A nonzero object placed in cohomological degree `n` is coconnective iff `0 ≤ n`.
Catalogue: nt-def-connective-object-coconnective-object. -/
theorem isCoconnective_singleFunctor_iff {X : C} (hX : ¬ IsZero X) (n : ℤ) :
    ((singleFunctor C n).obj X).IsCoconnective ↔ 0 ≤ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ TStructure.t.isGE_of_ge _ 0 n h⟩
  by_contra hn
  have : DerivedCategory.IsGE ((singleFunctor C n).obj X) 0 := h
  exact hX ((((singleFunctor C n).obj X).isZero_of_isGE 0 n (by omega)).of_iso
    ((singleFunctorCompHomologyFunctorIso C n).app X).symm)

/-- A nonzero object placed in cohomological degree `n` is discrete iff `n = 0`.
Catalogue: nt-def-discrete-object-in-the-derived-category. -/
theorem isDiscrete_singleFunctor_iff {X : C} (hX : ¬ IsZero X) (n : ℤ) :
    ((singleFunctor C n).obj X).IsDiscrete ↔ n = 0 :=
  (and_congr (isConnective_singleFunctor_iff hX n) (isCoconnective_singleFunctor_iff hX n)).trans
    ⟨fun h ↦ by omega, fun h ↦ ⟨by omega, by omega⟩⟩

/-- An object of `D(C)` is discrete iff it is isomorphic to an object of `C` placed in
degree `0`.
Catalogue: nt-def-discrete-object-in-the-derived-category. -/
theorem isDiscrete_iff_exists_iso_singleFunctor_zero (M : DerivedCategory C) :
    M.IsDiscrete ↔ ∃ Y : C, Nonempty (M ≅ (singleFunctor C 0).obj Y) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have : DerivedCategory.IsLE M 0 := h₁
    have : DerivedCategory.IsGE M 0 := h₂
    exact M.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  · rintro ⟨Y, ⟨e⟩⟩
    exact ⟨TStructure.t.isLE_of_iso e.symm 0, TStructure.t.isGE_of_iso e.symm 0⟩

/-- The degenerate case: a zero object of `D(C)` is connective, coconnective and discrete.
Catalogue: nt-def-connective-object-coconnective-object,
nt-def-discrete-object-in-the-derived-category. -/
theorem isConnective_and_isCoconnective_and_isDiscrete_of_isZero {M : DerivedCategory C}
    (hM : IsZero M) : M.IsConnective ∧ M.IsCoconnective ∧ M.IsDiscrete :=
  ⟨TStructure.t.isLE_of_isZero hM 0, TStructure.t.isGE_of_isZero hM 0,
    TStructure.t.isLE_of_isZero hM 0, TStructure.t.isGE_of_isZero hM 0⟩

/-- An object of `D(C)` is discrete iff it lies in Mathlib's heart
`CategoryTheory.Triangulated.TStructure.heart` of the canonical t-structure.
Catalogue: nt-def-discrete-object-in-the-derived-category. -/
theorem isDiscrete_iff_heart (M : DerivedCategory C) :
    M.IsDiscrete ↔ TStructure.t.heart M :=
  (TStructure.t.mem_heart_iff M).symm

end General

section Int

attribute [local instance] HasDerivedCategory.standard

/-- `ℤ[1]` (`ℤ` in cohomological degree `-1`) is connective and `ℤ[-1]` (degree `1`) is not.
Catalogue: nt-def-connective-object-coconnective-object. -/
theorem isConnective_singleFunctor_int :
    ((singleFunctor (ModuleCat.{0} ℤ) (-1)).obj (ModuleCat.of ℤ ℤ)).IsConnective ∧
      ¬ ((singleFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).IsConnective :=
  ⟨(isConnective_singleFunctor_iff not_isZero_moduleCat_int _).2 (by norm_num),
    fun h ↦ absurd ((isConnective_singleFunctor_iff not_isZero_moduleCat_int _).1 h)
      (by norm_num)⟩

/-- `ℤ[-1]` (`ℤ` in cohomological degree `1`) is coconnective and `ℤ[1]` (degree `-1`) is not.
Catalogue: nt-def-connective-object-coconnective-object. -/
theorem isCoconnective_singleFunctor_int :
    ((singleFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).IsCoconnective ∧
      ¬ ((singleFunctor (ModuleCat.{0} ℤ) (-1)).obj (ModuleCat.of ℤ ℤ)).IsCoconnective :=
  ⟨(isCoconnective_singleFunctor_iff not_isZero_moduleCat_int _).2 (by norm_num),
    fun h ↦ absurd ((isCoconnective_singleFunctor_iff not_isZero_moduleCat_int _).1 h)
      (by norm_num)⟩

/-- `ℤ` in degree `0` is discrete, while `ℤ[1]` (degree `-1`) is connective but not discrete.
Catalogue: nt-def-discrete-object-in-the-derived-category. -/
theorem isDiscrete_singleFunctor_int :
    ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).IsDiscrete ∧
      ¬ ((singleFunctor (ModuleCat.{0} ℤ) (-1)).obj (ModuleCat.of ℤ ℤ)).IsDiscrete :=
  ⟨(isDiscrete_singleFunctor_iff not_isZero_moduleCat_int _).2 rfl,
    fun h ↦ absurd ((isDiscrete_singleFunctor_iff not_isZero_moduleCat_int _).1 h)
      (by norm_num)⟩

/-- On `ℤ` placed in degree `n`, `IsConnective` is Mathlib's `DerivedCategory.IsLE · 0`.
Catalogue: nt-def-connective-object-coconnective-object. -/
theorem isConnective_iff_isLE_singleFunctor_int (n : ℤ) :
    ((singleFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).IsConnective ↔
      DerivedCategory.IsLE ((singleFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)) 0 :=
  Iff.rfl

/-- On `ℤ` placed in degree `n`, `IsCoconnective` is Mathlib's `DerivedCategory.IsGE · 0`.
Catalogue: nt-def-connective-object-coconnective-object. -/
theorem isCoconnective_iff_isGE_singleFunctor_int (n : ℤ) :
    ((singleFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).IsCoconnective ↔
      DerivedCategory.IsGE ((singleFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)) 0 :=
  Iff.rfl

end Int

end DerivedCategory

namespace CategoryTheory.SimplicialObject

open AlgebraicTopology

/-- If `δ_1 ∘ σ_0 = id` on `X_{k+1}`, the normalized Moore complex vanishes in degree `k + 1`. -/
theorem isZero_normalizedMooreComplex_X_succ (X : SimplicialObject AddCommGrpCat.{u}) (k : ℕ)
    (hX : X.δ (0 : Fin (k + 1)).succ ≫ X.σ 0 = 𝟙 _) :
    IsZero (((normalizedMooreComplex AddCommGrpCat.{u}).obj X).X (k + 1)) := by
  refine @IsZero.of_mono_eq_zero _ _ _ _ _ (NormalizedMooreComplex.objX X (k + 1)).arrow
    (Subobject.arrow_mono _) ?_
  have h0 : (NormalizedMooreComplex.objX X (k + 1)).arrow ≫ X.δ (0 : Fin (k + 1)).succ = 0 := by
    rw [NormalizedMooreComplex.objX_add_one, ← Subobject.factorThru_arrow _ _
      (Subobject.finset_inf_arrow_factors Finset.univ _ (0 : Fin (k + 1)) (by simp)),
      Category.assoc, kernelSubobject_arrow_comp, comp_zero]
  rw [← Category.comp_id (NormalizedMooreComplex.objX X (k + 1)).arrow, ← hX,
    ← Category.assoc, h0]
  exact zero_comp

/-- Every constant simplicial commutative ring is discrete (its higher homotopy groups vanish,
whatever `π_0` is).
Catalogue: nt-def-discrete-object-in-the-derived-category. -/
theorem isDiscrete_const (R : CommRingCat.{u}) :
    SimplicialObject.IsDiscrete ((Functor.const SimplexCategoryᵒᵖ).obj R) := by
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  refine ShortComplex.isZero_homology_of_isZero_X₂ _
    (isZero_normalizedMooreComplex_X_succ _ k ?_)
  simp [SimplicialObject.δ, SimplicialObject.σ]

/-- The constant simplicial ring on `ℤ` is discrete.
Catalogue: nt-def-discrete-object-in-the-derived-category. -/
theorem isDiscrete_const_int :
    SimplicialObject.IsDiscrete ((Functor.const SimplexCategoryᵒᵖ).obj (CommRingCat.of ℤ)) :=
  isDiscrete_const _

/-- A simplicial commutative ring is discrete iff the homology of the alternating face map
complex of its underlying simplicial abelian group vanishes in every degree `i > 0` (the
normalized Moore complex and the alternating face map complex are homotopy equivalent).
Catalogue: nt-def-discrete-object-in-the-derived-category. -/
theorem isDiscrete_iff_isZero_homology_alternatingFaceMapComplex
    (A : SimplicialObject CommRingCat.{u}) :
    SimplicialObject.IsDiscrete A ↔ ∀ i : ℕ, 0 < i → IsZero
      (((alternatingFaceMapComplex AddCommGrpCat.{u}).obj
        (A ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)).homology i) :=
  forall_congr' fun i ↦ imp_congr_right fun _ ↦ Iso.isZero_iff
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex.toHomologyIso i)

end CategoryTheory.SimplicialObject

