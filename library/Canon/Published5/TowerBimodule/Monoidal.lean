import Canon.Lemmas.Published5.TowerBimodule
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The realisation of a tensor category by bimodules is a monoidal functor

Let `A` be the tower algebra of a sequence of objects of a linear monoidal category `C`. The functor
`Published5.towerRealization` from `C` to the category of `A`-`A`-bimodules is lax monoidal. It is
monoidal on the full subcategory of the objects `U` for which `P n ⊗ U` is, for some `n`, a direct
summand of a finite direct sum of copies of `P n`.

## Main definitions

* `Published5.HasTowerFrame`: the objects of this subcategory.
* `Published5.towerRealization.monoidal`: the monoidal structure of the functor on this subcategory.
-/

namespace Published5

open CategoryTheory MonoidalCategory MulOpposite Subfactor Filter

open scoped TensorProduct

universe w v u

/-- An object `Z` of a preadditive category is a direct summand of a finite direct sum of copies of
an object `Y`: the identity of `Z` is a finite sum of morphisms `w i ≫ v i` that pass through
`Y`. -/
def IsFiniteSummand {C : Type u} [Category.{v} C] [Preadditive C] (Y Z : C) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → (Y ⟶ Z)) (w : ι → (Z ⟶ Y)), ∑ i, w i ≫ v i = 𝟙 Z

namespace IsFiniteSummand

variable {C : Type u} [Category.{v} C] [Preadditive C] {Y Z W : C}

theorem of_iso (e : Y ≅ Z) : IsFiniteSummand Y Z :=
  ⟨Unit, inferInstance, fun _ => e.hom, fun _ => e.inv, by simp⟩

theorem trans (h : IsFiniteSummand Y Z) (h' : IsFiniteSummand Z W) : IsFiniteSummand Y W := by
  obtain ⟨ι, _, v, w, h⟩ := h
  obtain ⟨κ, _, v', w', h'⟩ := h'
  refine ⟨κ × ι, inferInstance, fun i => v i.2 ≫ v' i.1, fun i => w' i.1 ≫ w i.2, ?_⟩
  have (j : κ) : ∑ i, (w' j ≫ w i) ≫ v i ≫ v' j = w' j ≫ v' j := by
    have := congrArg (fun f => w' j ≫ f ≫ v' j) h
    simpa [Preadditive.comp_sum, Preadditive.sum_comp] using this
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun j _ => this j, h']

variable [MonoidalCategory C] [MonoidalPreadditive C]

theorem whiskerLeft (h : IsFiniteSummand Y Z) (A : C) : IsFiniteSummand (A ⊗ Y) (A ⊗ Z) := by
  obtain ⟨ι, _, v, w, h⟩ := h
  refine ⟨ι, inferInstance, fun i => A ◁ v i, fun i => A ◁ w i, ?_⟩
  simp only [← MonoidalCategory.whiskerLeft_comp, ← whiskerLeft_sum, h, whiskerLeft_id]

theorem whiskerRight (h : IsFiniteSummand Y Z) (A : C) : IsFiniteSummand (Y ⊗ A) (Z ⊗ A) := by
  obtain ⟨ι, _, v, w, h⟩ := h
  refine ⟨ι, inferInstance, fun i => v i ▷ A, fun i => w i ▷ A, ?_⟩
  simp only [← comp_whiskerRight, ← sum_whiskerRight, h, id_whiskerRight]

end IsFiniteSummand

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

namespace Tower

theorem whiskerHom_comp_tensor {Z Y U V : C} (f : Y ⟶ Y ⊗ U) (g : Y ⟶ Y ⊗ V) :
    whiskerHom k Z Y (U ⊗ V) (g ≫ f ▷ V ≫ (α_ Y U V).hom) =
      whiskerHom k Z Y V g ≫ whiskerHom k Z Y U f ▷ V ≫ (α_ (Z ⊗ Y) U V).hom := by
  simp [whiskerHom]

theorem homMap_comp_tensor (X : ℕ → C) (U V : C) (i j : ℕ) (h : i ≤ j)
    (f : towerObj X i ⟶ towerObj X i ⊗ U) (g : towerObj X i ⟶ towerObj X i ⊗ V) :
    homMap k X (U ⊗ V) i j h (g ≫ f ▷ V ≫ (α_ (towerObj X i) U V).hom) =
      homMap k X V i j h g ≫ homMap k X U i j h f ▷ V ≫ (α_ (towerObj X j) U V).hom := by
  induction j, h using Nat.le_induction with
  | base => simp only [homMap_self]
  | succ n hn ih =>
    rw [homMap_succ k X _ _ _ hn, ih, homMap_succ k X U _ _ hn, homMap_succ k X V _ _ hn]
    exact whiskerHom_comp_tensor k _ _

end Tower

variable {k} {X : ℕ → C} {U V W : C}

namespace towerBimodule

/-- The product of `f : P n ⟶ P n ⊗ U` and `g : P n ⟶ P n ⊗ V` is
`g ≫ (f ⊗ V) : P n ⟶ P n ⊗ (U ⊗ V)`. -/
noncomputable def mul : towerBimodule k X U → towerBimodule k X V → towerBimodule k X (U ⊗ V) :=
  DirectLimit.map₂ (Tower.homMap k X U) (Tower.homMap k X V) (Tower.homMap k X (U ⊗ V))
    (fun n f g => g ≫ f ▷ V ≫ (α_ (towerObj X n) U V).hom) (Tower.homMap_comp_tensor k X U V)

theorem mul_of (n : ℕ) (f : towerObj X n ⟶ towerObj X n ⊗ U)
    (g : towerObj X n ⟶ towerObj X n ⊗ V) : mul (of k X U n f) (of k X V n g) =
      of k X (U ⊗ V) n (g ≫ f ▷ V ≫ (α_ (towerObj X n) U V).hom) :=
  DirectLimit.map₂_def (Tower.homMap k X U) (Tower.homMap k X V) (Tower.homMap k X (U ⊗ V))
    (fun n f g => g ≫ f ▷ V ≫ (α_ (towerObj X n) U V).hom) (Tower.homMap_comp_tensor k X U V) n f g

theorem left_smul_of (n : ℕ) (a : End (towerObj X n)) (f : towerObj X n ⟶ towerObj X n ⊗ U) :
    (TowerAlgebra.of k X n a ⊗ₜ[k] (1 : (TowerAlgebra k X)ᵐᵒᵖ)) • of k X U n f =
      of k X U n (f ≫ a ▷ U) := by
  rw [← op_one, ← map_one (TowerAlgebra.of k X n), smul_of, End.one_def, Category.id_comp]

theorem right_smul_of (n : ℕ) (a : End (towerObj X n)) (f : towerObj X n ⟶ towerObj X n ⊗ U) :
    ((1 : TowerAlgebra k X) ⊗ₜ[k] op (TowerAlgebra.of k X n a)) • of k X U n f =
      of k X U n (a ≫ f) := by
  rw [← map_one (TowerAlgebra.of k X n), smul_of, End.one_def, id_whiskerRight, Category.comp_id]

open ModuleCat.Algebra

theorem base_smul_of (r : k) (n : ℕ) (f : towerObj X n ⟶ towerObj X n ⊗ U) :
    r • of k X U n f = of k X U n (r • f) := by
  rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply,
    ← AlgHom.commutes (TowerAlgebra.of k X n), left_smul_of]
  congr 1
  change f ≫ (r • 𝟙 _) ▷ U = _
  simp

variable (k X U V) in
/-- The product as a bilinear map. -/
noncomputable def mulₗ :
    towerBimodule k X U →ₗ[k] towerBimodule k X V →ₗ[k] towerBimodule k X (U ⊗ V) :=
  LinearMap.mk₂ k mul
    (fun x y z => by
      obtain ⟨n, ⟨⟨x, rfl⟩, y, rfl⟩, z, rfl⟩ :=
        (((eventually x).and (eventually y)).and (eventually z)).exists
      simp only [← map_add, mul_of, ← Preadditive.comp_add, ← Preadditive.add_comp,
        MonoidalPreadditive.add_whiskerRight])
    (fun r x y => by
      obtain ⟨n, ⟨x, rfl⟩, y, rfl⟩ := ((eventually x).and (eventually y)).exists
      simp only [base_smul_of, mul_of, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
        Linear.comp_smul])
    (fun x y z => by
      obtain ⟨n, ⟨⟨x, rfl⟩, y, rfl⟩, z, rfl⟩ :=
        (((eventually x).and (eventually y)).and (eventually z)).exists
      simp only [← map_add, mul_of, Preadditive.add_comp])
    (fun r x y => by
      obtain ⟨n, ⟨x, rfl⟩, y, rfl⟩ := ((eventually x).and (eventually y)).exists
      simp only [base_smul_of, mul_of, Linear.smul_comp])

theorem mulₗ_of (n : ℕ) (f : towerObj X n ⟶ towerObj X n ⊗ U)
    (g : towerObj X n ⟶ towerObj X n ⊗ V) : mulₗ k X U V (of k X U n f) (of k X V n g) =
      of k X (U ⊗ V) n (g ≫ f ▷ V ≫ (α_ (towerObj X n) U V).hom) := by
  rw [mulₗ, LinearMap.mk₂_apply, mul_of]

variable (k X U V) in
/-- The map of bimodules from the tensor product of the bimodules of `U` and `V` over the tower
algebra to the bimodule of `U ⊗ V`. It sends `f ⊗ g` to `g ≫ (f ⊗ V)`. -/
noncomputable def μ :
    bimodTensor (towerBimodule k X U) (towerBimodule k X V) ⟶ towerBimodule k X (U ⊗ V) :=
  bimodTensor.homMk (bimodTensor.liftK (mulₗ k X U V)
    (fun x b y => by
      obtain ⟨n, ⟨⟨x, rfl⟩, y, rfl⟩, b, rfl⟩ :=
        (((eventually x).and (eventually y)).and b.eventually).exists
      simp only [left_smul_of, right_smul_of, mulₗ_of, comp_whiskerRight, Category.assoc]))
    (fun a b x y => by
      obtain ⟨b, rfl⟩ := op_surjective b
      obtain ⟨n, ⟨⟨x, rfl⟩, y, rfl⟩, ⟨a, rfl⟩, b, rfl⟩ :=
        (((eventually x).and (eventually y)).and (a.eventually.and b.eventually)).exists
      rw [left_smul_of, right_smul_of, bimodTensor.liftK_tmul, bimodTensor.liftK_tmul, mulₗ_of,
        mulₗ_of, smul_of]
      simp)

theorem μ_tmul (n : ℕ) (f : towerObj X n ⟶ towerObj X n ⊗ U)
    (g : towerObj X n ⟶ towerObj X n ⊗ V) :
    (μ k X U V).hom (bimodTensor.tmul (of k X U n f) (of k X V n g)) =
      of k X (U ⊗ V) n (g ≫ f ▷ V ≫ (α_ (towerObj X n) U V).hom) := by
  rw [μ, bimodTensor.homMk_tmul, bimodTensor.liftK_tmul, mulₗ_of]

variable (k X) in
/-- The map of bimodules from the tower algebra to the bimodule of the unit object. -/
noncomputable def ε : regularBimod k (TowerAlgebra k X) ⟶ towerBimodule k X (𝟙_ C) :=
  bimodTensor.homOfPure (AddMonoidHom.mk'
    (fun a => unitMap k X ((regularBimod.equiv k (TowerAlgebra k X)).symm a)) fun a b => by
      rw [map_add, unitMap_add]) fun a b x => by
    obtain ⟨x, rfl⟩ := (regularBimod.equiv k (TowerAlgebra k X)).surjective x
    rw [AddMonoidHom.mk'_apply, regularBimod.smul_equiv, AddEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply, unitMap_mul_mul, op_unop]

theorem ε_of (n : ℕ) (a : End (towerObj X n)) :
    (ε k X).hom (regularBimod.equiv k (TowerAlgebra k X) (TowerAlgebra.of k X n a)) =
      of k X (𝟙_ C) n (a ≫ (ρ_ (towerObj X n)).inv) :=
  rfl

theorem μ_natural_left (g : U ⟶ V) :
    bimodTensor.map (map g) (𝟙 (towerBimodule k X W)) ≫ μ k X V W = μ k X U W ≫ map (g ▷ W) := by
  refine bimodTensor.hom_ext fun x y => ?_
  obtain ⟨n, ⟨x, rfl⟩, y, rfl⟩ := ((eventually x).and (eventually y)).exists
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, bimodTensor.map_tmul, ModuleCat.hom_id,
    LinearMap.id_apply, μ_tmul, map_of]
  simp

theorem μ_natural_right (g : U ⟶ V) :
    bimodTensor.map (𝟙 (towerBimodule k X W)) (map g) ≫ μ k X W V = μ k X W U ≫ map (W ◁ g) := by
  refine bimodTensor.hom_ext fun x y => ?_
  obtain ⟨n, ⟨x, rfl⟩, y, rfl⟩ := ((eventually x).and (eventually y)).exists
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, bimodTensor.map_tmul, ModuleCat.hom_id,
    LinearMap.id_apply, μ_tmul, map_of]
  simp [whisker_exchange_assoc]

theorem μ_assoc : bimodTensor.map (μ k X U V) (𝟙 (towerBimodule k X W)) ≫ μ k X (U ⊗ V) W ≫
    map (α_ U V W).hom = bimodTensor.assocHom _ _ _ ≫ bimodTensor.map (𝟙 _) (μ k X V W) ≫
      μ k X U (V ⊗ W) := by
  refine bimodTensor.hom_ext₃ _ _ _ fun x y z => ?_
  obtain ⟨n, ⟨⟨x, rfl⟩, y, rfl⟩, z, rfl⟩ :=
    (((eventually x).and (eventually y)).and (eventually z)).exists
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, bimodTensor.map_tmul, ModuleCat.hom_id,
    LinearMap.id_apply, bimodTensor.assocHom_tmul, μ_tmul, map_of]
  simp

theorem μ_leftUnitor : bimodTensor.leftUnitorHom (towerBimodule k X U) =
    bimodTensor.map (ε k X) (𝟙 _) ≫ μ k X (𝟙_ C) U ≫ map (λ_ U).hom := by
  refine bimodTensor.hom_ext fun a x => ?_
  obtain ⟨a, rfl⟩ := (regularBimod.equiv k (TowerAlgebra k X)).surjective a
  obtain ⟨n, ⟨a, rfl⟩, x, rfl⟩ := (a.eventually.and (eventually x)).exists
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, bimodTensor.map_tmul, ModuleCat.hom_id,
    LinearMap.id_apply, bimodTensor.leftUnitorHom_tmul, AddEquiv.symm_apply_apply, left_smul_of,
    ε_of, μ_tmul, map_of]
  simp

theorem μ_rightUnitor : bimodTensor.rightUnitorHom (towerBimodule k X U) =
    bimodTensor.map (𝟙 _) (ε k X) ≫ μ k X U (𝟙_ C) ≫ map (ρ_ U).hom := by
  refine bimodTensor.hom_ext fun x a => ?_
  obtain ⟨a, rfl⟩ := (regularBimod.equiv k (TowerAlgebra k X)).surjective a
  obtain ⟨n, ⟨a, rfl⟩, x, rfl⟩ := (a.eventually.and (eventually x)).exists
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, bimodTensor.map_tmul, ModuleCat.hom_id,
    LinearMap.id_apply, bimodTensor.rightUnitorHom_tmul, AddEquiv.symm_apply_apply, right_smul_of,
    ε_of, μ_tmul, map_of]
  simp

end towerBimodule

open towerBimodule in
/-- The realisation by bimodules is a lax monoidal functor. -/
noncomputable instance towerRealization.laxMonoidal : (towerRealization k X).LaxMonoidal where
  ε := ε k X
  μ U V := μ k X U V
  μ_natural_left g _ := μ_natural_left g
  μ_natural_right _ g := μ_natural_right g
  associativity _ _ _ := μ_assoc
  left_unitality _ := μ_leftUnitor
  right_unitality _ := μ_rightUnitor

/-- An object `U` has a frame if `P n ⊗ U` is, for some `n`, a direct summand of a finite direct sum
of copies of `P n`. -/
def HasTowerFrame (X : ℕ → C) : ObjectProperty C := fun U =>
  ∃ n, IsFiniteSummand (towerObj X n) (towerObj X n ⊗ U)

theorem HasTowerFrame.eventually (h : HasTowerFrame X U) :
    ∀ᶠ n in atTop, IsFiniteSummand (towerObj X n) (towerObj X n ⊗ U) := by
  obtain ⟨n, h⟩ := h
  refine (eventually_ge_atTop n).mono fun j hj => ?_
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j hj ih => exact (ih.whiskerLeft _).trans (.of_iso (α_ _ _ _).symm)

instance : (HasTowerFrame X).IsMonoidal where
  prop_unit := ⟨0, .of_iso (ρ_ _).symm⟩
  prop_tensor U V hU hV := by
    obtain ⟨n, hU, hV⟩ := (hU.eventually.and hV.eventually).exists
    exact ⟨n, (hV.trans (hU.whiskerRight V)).trans (.of_iso (α_ _ _ _))⟩

namespace towerBimodule

open bimodTensor

theorem sum_tmul {ι : Type} [Fintype ι] (x : ι → towerBimodule k X U) (y : towerBimodule k X V) :
    tmul (∑ i, x i) y = ∑ i, tmul (x i) y :=
  map_sum (AddMonoidHom.mk' (tmul · y) fun x x' => add_tmul x x' y) x _

theorem tmul_eq_sum {n : ℕ} {ι : Type} [Fintype ι] {v : ι → (towerObj X n ⟶ towerObj X n ⊗ U)}
    {w : ι → (towerObj X n ⊗ U ⟶ towerObj X n)} (h : ∑ i, w i ≫ v i = 𝟙 _)
    (f : towerObj X n ⟶ towerObj X n ⊗ U) (g : towerObj X n ⟶ towerObj X n ⊗ V) :
    tmul (of k X U n f) (of k X V n g) = ∑ i, tmul (of k X U n (v i)) (of k X V n
      ((g ≫ f ▷ V ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ w i ▷ V)) := by
  have h1 (i : ι) : tmul (of k X U n (v i)) (of k X V n
      ((g ≫ f ▷ V ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ w i ▷ V)) =
        tmul (of k X U n (f ≫ w i ≫ v i)) (of k X V n g) := by
    have := tmul_balanced (of k X U n (v i)) (TowerAlgebra.of k X n (f ≫ w i)) (of k X V n g)
    rw [left_smul_of, right_smul_of] at this
    simpa using this.symm
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← sum_tmul, ← map_sum, ← Preadditive.comp_sum, h,
    Category.comp_id]

/-- An element `t` of the tensor product is determined by its image `z` under `μ`: for each frame
`v`, `w` it is the sum of the elements `v i ⊗ (z ≫ (w i ⊗ V))`. -/
theorem exists_expansion (t : bimodTensor (towerBimodule k X U) (towerBimodule k X V)) :
    ∃ (n : ℕ) (z : towerObj X n ⟶ towerObj X n ⊗ U ⊗ V), (μ k X U V).hom t = of k X (U ⊗ V) n z ∧
      ∀ (N : ℕ) (hN : n ≤ N) (ι : Type) [Fintype ι] (v : ι → (towerObj X N ⟶ towerObj X N ⊗ U))
        (w : ι → (towerObj X N ⊗ U ⟶ towerObj X N)), ∑ i, w i ≫ v i = 𝟙 _ →
          t = ∑ i, tmul (of k X U N (v i)) (of k X V N
            (Tower.homMap k X (U ⊗ V) n N hN z ≫ (α_ _ _ _).inv ≫ w i ▷ V)) := by
  induction t using bimodTensor.induction with
  | h x y =>
    obtain ⟨n, ⟨x, rfl⟩, y, rfl⟩ := ((eventually x).and (eventually y)).exists
    refine ⟨n, _, μ_tmul n x y, fun N hN ι _ v w h => ?_⟩
    rw [← of_homMap n N hN, ← of_homMap n N hN, tmul_eq_sum h, Tower.homMap_comp_tensor]
  | hadd s t hs ht =>
    obtain ⟨n, y, hy, hs⟩ := hs
    obtain ⟨m, z, hz, ht⟩ := ht
    refine ⟨max n m, Tower.homMap k X _ n _ (le_max_left n m) y +
      Tower.homMap k X _ m _ (le_max_right n m) z, ?_, fun N hN ι _ v w h => ?_⟩
    · rw [map_add, map_add, of_homMap, of_homMap, ← hy, ← hz]
    · rw [hs N ((le_max_left n m).trans hN) ι v w h, ht N ((le_max_right n m).trans hN) ι v w h,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← tmul_add, ← map_add, ← Preadditive.add_comp, map_add,
        DirectedSystem.map_map' (Tower.homMap k X (U ⊗ V)),
        DirectedSystem.map_map' (Tower.homMap k X (U ⊗ V))]

theorem isIso_μ (hU : HasTowerFrame X U) : IsIso (μ k X U V) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun z => ?_⟩
  · refine (injective_iff_map_eq_zero (μ k X U V).hom).2 fun t ht => ?_
    obtain ⟨n, z, h, h'⟩ := exists_expansion t
    obtain ⟨m, hm, hz⟩ := exists_homMap_eq_zero (h.symm.trans ht)
    obtain ⟨N, ⟨ι, _, v, w, hv⟩, hN⟩ := (hU.eventually.and (eventually_ge_atTop m)).exists
    rw [h' N (hm.trans hN) ι v w hv]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← DirectedSystem.map_map' (Tower.homMap k X (U ⊗ V)) hm hN, hz, map_zero, Limits.zero_comp,
      map_zero, tmul_zero]
  · obtain ⟨n, ⟨z, rfl⟩, ι, _, v, w, hv⟩ := ((eventually z).and hU.eventually).exists
    refine ⟨∑ i, tmul (of k X U n (v i)) (of k X V n (z ≫ (α_ _ _ _).inv ≫ w i ▷ V)), ?_⟩
    change (μ k X U V).hom _ = _
    simp only [map_sum, μ_tmul]
    rw [← map_sum]
    congr 1
    have := congrArg (fun f => z ≫ (α_ _ _ _).inv ≫ f ▷ V ≫ (α_ _ _ _).hom) hv
    simpa [sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp] using this

theorem isIso_ε : IsIso (ε k X) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    (unitMap_bijective.comp (regularBimod.equiv k (TowerAlgebra k X)).symm.bijective)

end towerBimodule

open Functor.LaxMonoidal in
instance (U V : (HasTowerFrame X).FullSubcategory) :
    IsIso (μ ((HasTowerFrame X).ι ⋙ towerRealization k X) U V) := by
  have : IsIso (μ (towerRealization k X) U.1 V.1) := towerBimodule.isIso_μ U.2
  rw [Functor.LaxMonoidal.comp_μ]
  exact IsIso.comp_isIso' this inferInstance

open Functor.LaxMonoidal in
instance : IsIso (ε ((HasTowerFrame X).ι ⋙ towerRealization k X)) := by
  have : IsIso (ε (towerRealization k X)) := towerBimodule.isIso_ε
  rw [Functor.LaxMonoidal.comp_ε]
  infer_instance

open Functor.Monoidal in
/-- The realisation of a `k`-linear monoidal category by bimodules over the tower algebra `A` of a
sequence of its objects is a monoidal functor on the objects with a frame. For such objects `U` and
`V`, the isomorphism from the tensor product of their bimodules over `A` to the bimodule of `U ⊗ V`
sends `f ⊗ g` to `g ≫ (f ⊗ V)`. The isomorphism from `A` to the bimodule of the unit object sends an
endomorphism `a` of `P n` to `a`, seen as a morphism from `P n` to `P n ⊗ 𝟙`.

See more: standard textbooks
Convention: the algebra and the bimodules are direct limits over `k`, not completed. -/
noncomputable instance towerRealization.monoidal :
    ((HasTowerFrame X).ι ⋙ towerRealization k X).Monoidal :=
  let F := ofLaxMonoidal ((HasTowerFrame X).ι ⋙ towerRealization k X)
  { toLaxMonoidal := inferInstance
    toOplaxMonoidal := F.toOplaxMonoidal
    ε_η := F.ε_η
    η_ε := F.η_ε
    μ_δ := F.μ_δ
    δ_μ := F.δ_μ }

end Published5
