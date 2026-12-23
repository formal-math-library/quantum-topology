/-
Tests for copowers of the objects of a linear category.
-/
import Canon.CategoryTheory.Enriched.Tensored
import Canon.Published3.CategoryTheory.Copower
import Canon.TensorCat.FiniteCopower.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Tests for copowers

* `exists_iff_natural`: an object is a copower exactly when it has the natural isomorphisms of the
  source.
* `existsUnique_iso`: copowers are unique.
* `exists_copower_unit`, `exists_copower_tensor`: the copower by the ring, and copowers of modules.
* `exists_projections`: the copower by a free module of rank `n` is a sum of `n` copies.
* `isFiniteCopower_copowerFunctor`: by finite-dimensional spaces the functor is a copower in the
  sense of `TensorCat.IsFiniteCopower`.
* `exists_equiv_enrichedTensor`: copowers are the tensors of the category enriched in modules.
-/

namespace Published3.CopowerSanity

open CategoryTheory Limits MonoidalCategory

universe u

section

variable {R : Type*} [Ring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]
  {V : Type*} [AddCommGroup V] [Module R V] {X : C}

/-- The object `T` is a copower of `X` by `V` exactly when the morphisms from `T` to `Y` correspond
to the linear families of morphisms from `X` to `Y`, naturally in `Y`. -/
theorem exists_iff_natural (T : C) : (∃ c : Copower R V X, c.obj = T) ↔
    ∃ e : ∀ Y, (T ⟶ Y) ≃ (V →ₗ[R] (X ⟶ Y)),
      ∀ {Y Y'} (f : T ⟶ Y) (g : Y ⟶ Y') v, e Y' (f ≫ g) v = e Y f v ≫ g := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun Y => Equiv.ofBijective _ (c.bijective_comp Y), fun f g v =>
      (Category.assoc _ _ _).symm⟩
  · rintro ⟨e, he⟩
    refine ⟨⟨T, e T (𝟙 T), fun Y => ?_⟩, rfl⟩
    convert (e Y).bijective using 1
    ext f v
    change e T (𝟙 T) v ≫ f = e Y f v
    rw [← he, Category.id_comp]

/-- The morphism out of a copower given by a linear family is the only one through which the family
factors. -/
theorem desc_eq_iff (c : Copower R V X) {Y : C} (φ : V →ₗ[R] (X ⟶ Y)) (f : c.obj ⟶ Y) :
    c.desc φ = f ↔ ∀ v, φ v = c.ι v ≫ f :=
  ⟨fun h v => by rw [← h, c.ι_comp_desc], fun h => c.hom_ext fun v => by rw [c.ι_comp_desc, h]⟩

/-- Two copowers are isomorphic by exactly one isomorphism that respects the universal families. -/
theorem existsUnique_iso (c c' : Copower R V X) :
    ∃! i : c.obj ≅ c'.obj, ∀ v, c.ι v ≫ i.hom = c'.ι v :=
  ⟨⟨c.desc c'.ι, c'.desc c.ι, by ext; simp, by ext; simp⟩, fun v => by simp, fun j hj =>
    Iso.ext (c.hom_ext fun v => by simp [hj])⟩

/-- The copower by the ring is the object itself. -/
theorem exists_copower_unit (X : C) : ∃ c : Copower R R X, c.obj = X :=
  ⟨⟨X, LinearMap.toSpanSingleton R _ (𝟙 X), fun Y => ⟨fun f g h => by
    simpa using LinearMap.congr_fun h 1, fun φ => ⟨φ 1, LinearMap.ext_ring (by simp)⟩⟩⟩, rfl⟩

/-- In a copower by the ring the universal morphism at `1` is an isomorphism. -/
theorem isIso_ι_one (c : Copower R R X) : IsIso (c.ι 1) :=
  ⟨c.desc (LinearMap.toSpanSingleton R _ (𝟙 X)), by simp, c.hom_ext fun r => by
    rw [c.ι_comp_desc_assoc, LinearMap.toSpanSingleton_apply, Linear.smul_comp, Category.id_comp,
      Category.comp_id, ← map_smul, smul_eq_mul, mul_one]⟩

/-- So it is not zero if the object is not zero. -/
theorem not_isZero_copower (hX : ¬ IsZero X) (c : Copower R R X) : ¬ IsZero c.obj := fun h =>
  hX (h.of_iso (@asIso _ _ _ _ (c.ι 1) (isIso_ι_one c)))

/-- The copower by a free module of rank `n` is a direct sum of `n` copies of the object, with the
universal morphisms at the vectors of a basis as inclusions. -/
theorem exists_projections {n : ℕ} (b : Module.Basis (Fin n) R V) (c : Copower R V X) :
    ∃ π : Fin n → (c.obj ⟶ X), (∀ i j, c.ι (b i) ≫ π j = if i = j then 𝟙 X else 0) ∧
      ∑ i, π i ≫ c.ι (b i) = 𝟙 c.obj := by
  refine ⟨fun i => c.desc ((b.coord i).smulRight (𝟙 X)), fun i j => ?_, c.hom_ext fun v => ?_⟩
  · rw [c.ι_comp_desc]
    split_ifs with h
    · simp [h]
    · simp [h]
  · conv_rhs => rw [Category.comp_id, ← b.sum_repr v, map_sum]
    simp [Preadditive.comp_sum]

end

/-- The copower of a module `X` by a module `V` over a commutative ring is their tensor product. -/
theorem exists_copower_tensor {R : Type} [CommRing R] (V X : ModuleCat.{0} R) :
    ∃ c : Copower R V X, c.obj = ModuleCat.of R (TensorProduct R V X) := by
  refine ⟨⟨_, (ModuleCat.homLinearEquiv (S := R)).symm.toLinearMap ∘ₗ TensorProduct.mk R V X,
    fun Y => ⟨fun f g h => ?_, fun φ => ⟨ModuleCat.ofHom (TensorProduct.lift
      ((ModuleCat.homLinearEquiv (S := R)).toLinearMap ∘ₗ φ)), ?_⟩⟩⟩, rfl⟩
  · exact ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun v =>
      congrArg ModuleCat.Hom.hom (LinearMap.congr_fun h v)))
  · ext v x
    exact TensorProduct.lift.tmul _ _

/-- The copowers by finite-dimensional vector spaces form a copower functor in the sense of
`TensorCat.IsFiniteCopower`. -/
theorem isFiniteCopower_copowerFunctor {k : Type} [Field k] {C : Type} [SmallCategory C]
    [Preadditive C] [Linear k C] (c : ∀ (V : FGModuleCat.{0} k) (X : C), Copower k V.obj X) :
    TensorCat.IsFiniteCopower k (copowerFunctor c) := by
  refine TensorCat.FiniteCopowerTest.isFiniteCopower_of_unitIso (fun X => ⟨⟨?_⟩, ⟨?_⟩⟩) ?_
  · intro V W a b
    change (c V X).desc ((c W X).ι.comp (a + b).hom.hom) =
      (c V X).desc ((c W X).ι.comp a.hom.hom) + (c V X).desc ((c W X).ι.comp b.hom.hom)
    refine (c V X).hom_ext fun v => ?_
    rw [Preadditive.comp_add, Copower.ι_comp_desc, Copower.ι_comp_desc, Copower.ι_comp_desc]
    exact map_add (c W X).ι _ _
  · intro V W a r
    change (c V X).desc ((c W X).ι.comp (r • a).hom.hom) =
      r • (c V X).desc ((c W X).ι.comp a.hom.hom)
    refine (c V X).hom_ext fun v => ?_
    rw [Linear.comp_smul, Copower.ι_comp_desc, Copower.ι_comp_desc]
    exact map_smul (c W X).ι _ _
  · let d (X : C) : Copower k k X := c (FGModuleCat.of k k) X
    have h (X : C) : IsIso ((d X).ι 1) := isIso_ι_one (d X)
    exact (NatIso.ofComponents (fun X => @asIso _ _ _ _ ((d X).ι 1) (h X)) fun {X Y} f =>
      ((d X).ι_comp_desc ((Linear.leftComp k _ f).comp (d Y).ι) 1).symm).symm

/-- A linear category is enriched in modules. -/
@[implicit_reducible]
noncomputable def enrichment (R : Type u) [CommRing R] (C : Type*) [Category.{u} C] [Preadditive C]
    [Linear R C] : EnrichedCategory (ModuleCat.{u} R) C where
  Hom X Y := ModuleCat.of R (X ⟶ Y)
  id X := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (𝟙 X))
  comp X Y Z := ModuleCat.ofHom (TensorProduct.lift (Linear.comp X Y Z))
  id_comp X Y := by
    ext f
    exact (congrArg (· ≫ f) (one_smul R (𝟙 X))).trans (Category.id_comp f)
  comp_id X Y := by
    ext f
    exact (congrArg (f ≫ ·) (one_smul R (𝟙 Y))).trans (Category.comp_id f)
  assoc W X Y Z := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun f x => ?_)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | tmul g h => exact Category.assoc f g h

attribute [local instance] enrichment in
/-- Copowers in a linear category are the tensors of the category enriched in modules. -/
theorem exists_equiv_enrichedTensor {R : Type u} [CommRing R] {C : Type*} [Category.{u} C]
    [Preadditive C] [Linear R C] (V : ModuleCat.{u} R) (X : C) :
    ∃ e : Copower R V X ≃ EnrichedTensor (ModuleCat.{u} R) V X,
      ∀ c, (e c).obj = c.obj ∧ (e c).unit ≍ ModuleCat.ofHom c.ι := by
  have h {T : C} (η : V ⟶ (X ⟶[ModuleCat.{u} R] T)) (Y : C) :
      IsIso (tensorComparison (ModuleCat.{u} R) η Y) ↔
        Function.Bijective fun f : T ⟶ Y => (Linear.rightComp R X f).comp η.hom := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact (ModuleCat.homEquiv (M := V) (N := X ⟶[ModuleCat.{u} R] Y).comp_bijective _).symm
  exact ⟨⟨fun c => ⟨c.obj, ModuleCat.ofHom c.ι, fun Y => (h _ Y).2 (c.bijective_comp Y)⟩,
    fun t => ⟨t.obj, t.unit.hom, fun Y => (h _ Y).1 (t.isIso_comparison Y)⟩,
    fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨rfl, HEq.rfl⟩⟩

end Published3.CopowerSanity
