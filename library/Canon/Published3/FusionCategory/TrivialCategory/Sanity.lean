/-
Tests for trivial fusion categories.
-/
import Canon.Lemmas.Links3.FusionCategory.TrivialCategory
import Canon.Lemmas.TensorCat.FPdimCatOne
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.Bicategory.VectFiniteSemisimple
import Canon.Published3.FusionCategory.TrivialCategory

/-!
# Tests for trivial fusion categories

The category of finite-dimensional vector spaces is trivial, and up to tensor equivalence it is the
only trivial fusion category over the field.  A semisimple monoidal category is trivial if and only
if its unit object is simple and isomorphic to every simple object.  Spaces graded by a group form a
trivial fusion category only for the trivial group.  The category with one morphism is not trivial,
for its unit object is zero, and neither is the category of all vector spaces, whose
infinite-dimensional objects are no finite direct sums of lines.
-/

namespace Published3.TrivialCategorySanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- A semisimple monoidal category is trivial if and only if its unit object is simple and every
simple object is isomorphic to the unit object. -/
theorem isTrivialFusion_iff_simple : ∀ (C : Type) [SmallCategory C] [Preadditive C]
    [MonoidalCategory C] [TensorCat.IsSemisimple C], IsTrivialFusion C ↔
      Simple (𝟙_ C) ∧ ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C) := by
  intro C _ _ _ _
  exact ⟨fun h => ⟨h.simple_unit, fun X _ => h.nonempty_iso_unit X⟩,
    fun h => .of_simple h.1 h.2⟩

/-- Finite-dimensional vector spaces over a field form a trivial fusion category. -/
theorem isTrivialFusion_fgModuleCat : ∀ (k : Type) [Field k], IsTrivialFusion (FGModuleCat k) := by
  intro k _
  have := TensorCat.fgModuleCat_isSemisimple (k := k)
  exact .of_simple (FinSemisimpleLinCat.simple_fgModuleCat_self k)
    fun X _ => FinSemisimpleLinCat.nonempty_iso_fgModuleCat_self k X

/-- A fusion category over a field is trivial if and only if it is tensor equivalent to the
category of finite-dimensional vector spaces. -/
theorem isTrivialFusion_iff_isTensorEquivalent : ∀ (k C : Type) [Field k] [SmallCategory C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [TensorCat.IsFusion k C],
    IsTrivialFusion C ↔ TensorCat.IsTensorEquivalent k C (FGModuleCat k) := by
  intro k C _ _ _ _ _ _
  constructor
  · intro h
    refine TensorCat.isTensorEquivalent_fgModuleCat_of_sum_comp_eq_id fun X => ?_
    obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_iso X
    refine ⟨n, fun j => b.ι j ≫ e.inv, fun j => e.hom ≫ b.π j, ?_⟩
    calc ∑ j, (e.hom ≫ b.π j) ≫ b.ι j ≫ e.inv = e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 X := by simp [IsBilimit.total hb]
  · rintro ⟨F, _, ⟨hF, -, -, -, -⟩, _⟩
    refine .of_simple (TensorCat.IsFusion.simple_unit k C) fun X _ => ?_
    have := simple_obj F X
    obtain ⟨e⟩ := FinSemisimpleLinCat.nonempty_iso_fgModuleCat_self k (F.obj X)
    exact ⟨F.preimageIso (e ≪≫ Functor.Monoidal.εIso F)⟩

/-- The fusion category of the finite-dimensional vector spaces graded by a finite group `G`, with
the associativity twisted by a 3-cocycle, is trivial only for the trivial group. -/
theorem isTrivialFusion_vecG_iff : ∀ (k G : Type) [Field k] [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G kˣ),
    IsTrivialFusion (TensorCat.VecG k ω) ↔ Subsingleton G := by
  intro k G _ _ _ ω
  have hunit := TensorCat.VecG.nonempty_unit_iso_single (k := k) (ω := ω)
  constructor
  · intro h
    have key (g : G) : g = 1 := by
      obtain ⟨e⟩ := h.nonempty_iso_unit (TensorCat.VecG.single k ω g)
      exact TensorCat.VecG.single_iso_iff.1 ⟨e ≪≫ hunit.some⟩
    exact ⟨fun g g' => (key g).trans (key g').symm⟩
  · intro _
    refine .of_simple (TensorCat.IsFusion.simple_unit k _) fun X _ => ?_
    obtain ⟨i, _⟩ := TensorCat.VecG.exists_iso_single_of_simple X
    exact ⟨(asIso (TensorCat.VecG.incl X i)).symm ≪≫
      eqToIso (by rw [Subsingleton.elim (X.deg i) 1]) ≪≫ hunit.some.symm⟩

/-- The category with one morphism is not a trivial fusion category: its only object is a direct
sum of no copies of the unit object, but it is zero, hence not simple. -/
theorem not_isTrivialFusion_punit : ¬ IsTrivialFusion (Discrete PUnit.{1}) := fun h =>
  have := h.simple_unit
  id_nonzero (𝟙_ (Discrete PUnit.{1})) (Subsingleton.elim _ _)

/-- All vector spaces over a field do not form a trivial fusion category, although the line is up
to isomorphism the only simple object. -/
theorem not_isTrivialFusion_moduleCat :
    ∀ (k : Type) [Field k], ¬ IsTrivialFusion (ModuleCat k) := by
  intro k _ h
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_iso (ModuleCat.of k (ℕ →₀ k))
  have hid : 𝟙 (ModuleCat.of k (ℕ →₀ k)) = ∑ j, (e.hom ≫ b.π j) ≫ b.ι j ≫ e.inv := by
    calc 𝟙 (ModuleCat.of k (ℕ →₀ k)) = e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv := by
          simp [IsBilimit.total hb]
      _ = _ := by simp [Preadditive.sum_comp, Preadditive.comp_sum]
  let f : (ℕ →₀ k) →ₗ[k] (Fin n → k) := LinearMap.pi fun j => (e.hom ≫ b.π j).hom
  have hf (x : ℕ →₀ k) : x = ∑ j, (b.ι j ≫ e.inv).hom (f x j) := by
    have := congrArg (fun g : ModuleCat.of k (ℕ →₀ k) ⟶ ModuleCat.of k (ℕ →₀ k) => g.hom x) hid
    rw [ModuleCat.hom_sum, LinearMap.sum_apply] at this
    exact this
  have : Module.Finite k (ℕ →₀ k) := Module.Finite.of_injective f fun x y hxy => by
    rw [hf x, hf y, hxy]
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ)
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ)))

end Published3.TrivialCategorySanity
