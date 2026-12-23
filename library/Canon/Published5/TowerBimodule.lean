import Canon.Published5.TowerAlgebra
import Canon.Subfactor.BimodCat
import Mathlib.Algebra.Module.MinimalAxioms

/-!
# The realisation of a tensor category by bimodules over a tower algebra

Let `A` be the tower algebra of a sequence `X 0, X 1, …` of objects of a linear monoidal category
`C`, the direct limit of the algebras `End (P n)` with `P n = X (n - 1) ⊗ ⋯ ⊗ X 0`. An object `U` of
`C` gives an `A`-`A`-bimodule, the direct limit of the spaces `Hom (P n, P n ⊗ U)`. This defines a
functor from `C` to the category of `A`-`A`-bimodules.

## Main definitions

* `Published5.towerBimodule`: the bimodule of an object `U`.
* `Published5.towerRealization`: the functor from `C` to the category of bimodules.
-/

namespace Published5

open CategoryTheory MonoidalCategory MulOpposite Subfactor Filter

open scoped TensorProduct

universe w v u

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

namespace Tower

/-- The map `f ↦ Z ⊗ f` from `Hom (Y, Y ⊗ U)` to `Hom (Z ⊗ Y, (Z ⊗ Y) ⊗ U)`. -/
def whiskerHom (Z Y U : C) : (Y ⟶ Y ⊗ U) →ₗ[k] (Z ⊗ Y ⟶ (Z ⊗ Y) ⊗ U) where
  toFun f := Z ◁ f ≫ (α_ Z Y U).inv
  map_add' f g := by simp
  map_smul' r f := by simp

theorem whiskerHom_comp_left {Z Y U : C} (a : Y ⟶ Y) (f : Y ⟶ Y ⊗ U) :
    whiskerHom k Z Y U (a ≫ f) = Z ◁ a ≫ whiskerHom k Z Y U f := by
  simp [whiskerHom]

theorem whiskerHom_comp_right {Z Y U : C} (a : Y ⟶ Y) (f : Y ⟶ Y ⊗ U) :
    whiskerHom k Z Y U (f ≫ a ▷ U) = whiskerHom k Z Y U f ≫ (Z ◁ a) ▷ U := by
  simp [whiskerHom]

theorem whiskerHom_comp_map {Z Y U V : C} (f : Y ⟶ Y ⊗ U) (g : U ⟶ V) :
    whiskerHom k Z Y V (f ≫ Y ◁ g) = whiskerHom k Z Y U f ≫ (Z ⊗ Y) ◁ g := by
  simp [whiskerHom]

variable (X : ℕ → C) (U : C)

/-- The map `f ↦ X n ⊗ f` from `Hom (P n, P n ⊗ U)` to `Hom (P (n + 1), P (n + 1) ⊗ U)`. -/
def homSucc (n : ℕ) : (towerObj X n ⟶ towerObj X n ⊗ U) →ₗ[k]
    (towerObj X (n + 1) ⟶ towerObj X (n + 1) ⊗ U) :=
  whiskerHom k _ (towerObj X n) U

/-- The map `f ↦ X (j - 1) ⊗ (⋯ ⊗ (X i ⊗ f))` from `Hom (P i, P i ⊗ U)` to
`Hom (P j, P j ⊗ U)`. -/
def homMap (i j : ℕ) (h : i ≤ j) : (towerObj X i ⟶ towerObj X i ⊗ U) →ₗ[k]
    (towerObj X j ⟶ towerObj X j ⊗ U) :=
  Nat.leRec (motive := fun j _ => (towerObj X i ⟶ towerObj X i ⊗ U) →ₗ[k]
    (towerObj X j ⟶ towerObj X j ⊗ U)) LinearMap.id (fun n _ f => homSucc k X U n ∘ₗ f) h

theorem homMap_self (i : ℕ) (f : towerObj X i ⟶ towerObj X i ⊗ U) :
    homMap k X U i i le_rfl f = f := by
  simp [homMap]

theorem homMap_succ (i j : ℕ) (h : i ≤ j) (f : towerObj X i ⟶ towerObj X i ⊗ U) :
    homMap k X U i (j + 1) (h.trans j.le_succ) f = homSucc k X U j (homMap k X U i j h f) := by
  rw [homMap, Nat.leRec_succ _ _ h]
  rfl

instance : DirectedSystem (fun n => towerObj X n ⟶ towerObj X n ⊗ U) (homMap k X U · · ·) where
  map_self i f := homMap_self k X U i f
  map_map j i l hij hjl f := by
    induction j, hjl using Nat.le_induction with
    | base => exact homMap_self k X U _ _
    | succ n hn ih => rw [homMap_succ k X U _ _ hn, ih, homMap_succ k X U _ _ (hij.trans hn)]

theorem homMap_comp_left (i j : ℕ) (h : i ≤ j) (a : End (towerObj X i))
    (f : towerObj X i ⟶ towerObj X i ⊗ U) :
    homMap k X U i j h (a ≫ f) = endMap k X i j h a ≫ homMap k X U i j h f := by
  induction j, h using Nat.le_induction with
  | base => simp only [homMap_self, endMap_self]
  | succ n hn ih =>
    rw [homMap_succ k X U _ _ hn, ih, homMap_succ k X U _ _ hn, endMap_succ k X _ _ hn]
    exact whiskerHom_comp_left k _ _

theorem homMap_comp_right (i j : ℕ) (h : i ≤ j) (a : End (towerObj X i))
    (f : towerObj X i ⟶ towerObj X i ⊗ U) :
    homMap k X U i j h (f ≫ a ▷ U) = homMap k X U i j h f ≫ endMap k X i j h a ▷ U := by
  induction j, h using Nat.le_induction with
  | base => simp only [homMap_self, endMap_self]
  | succ n hn ih =>
    rw [homMap_succ k X U _ _ hn, ih, homMap_succ k X U _ _ hn, endMap_succ k X _ _ hn]
    exact whiskerHom_comp_right k _ _

theorem homMap_comp_map {V : C} (i j : ℕ) (h : i ≤ j) (f : towerObj X i ⟶ towerObj X i ⊗ U)
    (g : U ⟶ V) :
    homMap k X V i j h (f ≫ towerObj X i ◁ g) = homMap k X U i j h f ≫ towerObj X j ◁ g := by
  induction j, h using Nat.le_induction with
  | base => simp only [homMap_self]
  | succ n hn ih =>
    rw [homMap_succ k X V _ _ hn, ih, homMap_succ k X U _ _ hn]
    exact whiskerHom_comp_map k _ _

end Tower

variable (X : ℕ → C) (U : C)

/-- The direct limit of the spaces `Hom (P n, P n ⊗ U)` under the maps `f ↦ X n ⊗ f`, where `P n` is
`X (n - 1) ⊗ ⋯ ⊗ X 0`. -/
def TowerModule : Type v :=
  DirectLimit (fun n => towerObj X n ⟶ towerObj X n ⊗ U) (Tower.homMap k X U)

namespace TowerModule

noncomputable instance : AddCommGroup (TowerModule k X U) :=
  (inferInstance : AddCommGroup (DirectLimit (fun n => towerObj X n ⟶ towerObj X n ⊗ U)
    (Tower.homMap k X U)))

noncomputable instance : Module k (TowerModule k X U) :=
  (inferInstance : Module k (DirectLimit (fun n => towerObj X n ⟶ towerObj X n ⊗ U)
    (Tower.homMap k X U)))

/-- The map from `Hom (P n, P n ⊗ U)` to the direct limit. -/
noncomputable def of (n : ℕ) : (towerObj X n ⟶ towerObj X n ⊗ U) →ₗ[k] TowerModule k X U :=
  DirectLimit.Module.of k ℕ (fun n => towerObj X n ⟶ towerObj X n ⊗ U) (Tower.homMap k X U) n

/-- An element `a` of `End (P n)` acts on `Hom (P n, P n ⊗ U)` from the left by
`f ↦ f ≫ (a ⊗ U)`. -/
noncomputable instance : SMul (TowerAlgebra k X) (TowerModule k X U) where
  smul := DirectLimit.map₂ (Tower.endMap k X) (Tower.homMap k X U) (Tower.homMap k X U)
    (fun _ a f => f ≫ a ▷ U) (Tower.homMap_comp_right k X U)

/-- An element `a` of `End (P n)` acts on `Hom (P n, P n ⊗ U)` from the right by `f ↦ a ≫ f`. -/
noncomputable instance : SMul (TowerAlgebra k X)ᵐᵒᵖ (TowerModule k X U) where
  smul a := DirectLimit.map₂ (Tower.endMap k X) (Tower.homMap k X U) (Tower.homMap k X U)
    (fun _ a f => a ≫ f) (Tower.homMap_comp_left k X U) a.unop

variable {k X U}

/-- Each element of the direct limit comes from `Hom (P n, P n ⊗ U)` for all large `n`. -/
theorem eventually (x : TowerModule k X U) : ∀ᶠ n in atTop, ∃ f, of k X U n f = x := by
  induction x using DirectLimit.induction with
  | ih i f =>
    filter_upwards [eventually_ge_atTop i] with n hn
    exact ⟨_, (DirectLimit.mk_apply (f := Tower.homMap k X U) i n f hn :)⟩

theorem of_homMap (i j : ℕ) (h : i ≤ j) (f : towerObj X i ⟶ towerObj X i ⊗ U) :
    of k X U j (Tower.homMap k X U i j h f) = of k X U i f :=
  DirectLimit.Module.of_f (G := fun n => towerObj X n ⟶ towerObj X n ⊗ U)
    (f := Tower.homMap k X U)

theorem smul_of (n : ℕ) (a : End (towerObj X n)) (f : towerObj X n ⟶ towerObj X n ⊗ U) :
    TowerAlgebra.of k X n a • of k X U n f = of k X U n (f ≫ a ▷ U) :=
  DirectLimit.map₂_def (Tower.endMap k X) (Tower.homMap k X U) (Tower.homMap k X U) _ _ n a f

theorem op_smul_of (n : ℕ) (a : End (towerObj X n)) (f : towerObj X n ⟶ towerObj X n ⊗ U) :
    op (TowerAlgebra.of k X n a) • of k X U n f = of k X U n (a ≫ f) :=
  DirectLimit.map₂_def (Tower.endMap k X) (Tower.homMap k X U) (Tower.homMap k X U) _ _ n a f

noncomputable instance : Module (TowerAlgebra k X) (TowerModule k X U) :=
  .ofMinimalAxioms
    (fun a x y => by
      obtain ⟨n, ⟨⟨a, rfl⟩, f, rfl⟩, g, rfl⟩ :=
        ((a.eventually.and x.eventually).and y.eventually).exists
      simp only [← map_add, smul_of, Preadditive.add_comp])
    (fun a b x => by
      obtain ⟨n, ⟨⟨a, rfl⟩, b, rfl⟩, f, rfl⟩ :=
        ((a.eventually.and b.eventually).and x.eventually).exists
      simp only [← map_add, smul_of, ← Preadditive.comp_add]
      rw [← MonoidalPreadditive.add_whiskerRight])
    (fun a b x => by
      obtain ⟨n, ⟨⟨a, rfl⟩, b, rfl⟩, f, rfl⟩ :=
        ((a.eventually.and b.eventually).and x.eventually).exists
      simp only [← map_mul, smul_of, End.mul_def, comp_whiskerRight, Category.assoc])
    (fun x => by
      obtain ⟨n, f, rfl⟩ := x.eventually.exists
      rw [← map_one (TowerAlgebra.of k X n), smul_of, End.one_def, id_whiskerRight,
        Category.comp_id])

noncomputable instance : Module (TowerAlgebra k X)ᵐᵒᵖ (TowerModule k X U) :=
  .ofMinimalAxioms
    (fun a x y => by
      obtain ⟨a, rfl⟩ := op_surjective a
      obtain ⟨n, ⟨⟨a, rfl⟩, f, rfl⟩, g, rfl⟩ :=
        ((a.eventually.and x.eventually).and y.eventually).exists
      simp only [← map_add, op_smul_of, Preadditive.comp_add])
    (fun a b x => by
      obtain ⟨a, rfl⟩ := op_surjective a
      obtain ⟨b, rfl⟩ := op_surjective b
      obtain ⟨n, ⟨⟨a, rfl⟩, b, rfl⟩, f, rfl⟩ :=
        ((a.eventually.and b.eventually).and x.eventually).exists
      simp only [← op_add, ← map_add, op_smul_of, ← Preadditive.add_comp])
    (fun a b x => by
      obtain ⟨a, rfl⟩ := op_surjective a
      obtain ⟨b, rfl⟩ := op_surjective b
      obtain ⟨n, ⟨⟨a, rfl⟩, b, rfl⟩, f, rfl⟩ :=
        ((a.eventually.and b.eventually).and x.eventually).exists
      simp only [← op_mul, ← map_mul, op_smul_of, End.mul_def, Category.assoc])
    (fun x => by
      obtain ⟨n, f, rfl⟩ := x.eventually.exists
      rw [← op_one, ← map_one (TowerAlgebra.of k X n), op_smul_of, End.one_def, Category.id_comp])

instance : SMulCommClass (TowerAlgebra k X) (TowerAlgebra k X)ᵐᵒᵖ (TowerModule k X U) where
  smul_comm a b x := by
    obtain ⟨b, rfl⟩ := op_surjective b
    obtain ⟨n, ⟨⟨a, rfl⟩, b, rfl⟩, f, rfl⟩ :=
      ((a.eventually.and b.eventually).and x.eventually).exists
    simp only [op_smul_of, smul_of, Category.assoc]

instance : IsScalarTower k (TowerAlgebra k X) (TowerModule k X U) :=
  .of_algebraMap_smul fun r x => by
    obtain ⟨n, f, rfl⟩ := x.eventually.exists
    rw [← AlgHom.commutes (TowerAlgebra.of k X n), smul_of, ← map_smul]
    congr 1
    change f ≫ (r • 𝟙 _) ▷ U = _
    simp

instance : IsScalarTower k (TowerAlgebra k X)ᵐᵒᵖ (TowerModule k X U) :=
  .of_algebraMap_smul fun r x => by
    obtain ⟨n, f, rfl⟩ := x.eventually.exists
    rw [algebraMap_apply, ← AlgHom.commutes (TowerAlgebra.of k X n), op_smul_of, ← map_smul]
    congr 1
    change (r • 𝟙 _) ≫ f = _
    simp

/-- The linear map induced by a morphism `g`: it sends `f` to `f ≫ (P n ⊗ g)`. -/
noncomputable def map {V : C} (g : U ⟶ V) : TowerModule k X U →ₗ[k] TowerModule k X V :=
  DirectLimit.Module.lift k ℕ (fun n => towerObj X n ⟶ towerObj X n ⊗ U) (Tower.homMap k X U)
    (fun n => of k X V n ∘ₗ Linear.rightComp k _ (towerObj X n ◁ g)) fun i j h f => by
      simp only [LinearMap.comp_apply, Linear.rightComp_apply]
      rw [← Tower.homMap_comp_map, of_homMap]

end TowerModule

/-- The bimodule of an object `U` over the tower algebra of a sequence `X 0, X 1, …` of objects of a
`k`-linear monoidal category. With `P n = X (n - 1) ⊗ ⋯ ⊗ X 0`, it is the direct limit of the spaces
`Hom (P n, P n ⊗ U)` under the maps `f ↦ X n ⊗ f`. The class of an endomorphism `a` of `P n` acts
from the left by `f ↦ f ≫ (a ⊗ U)` and from the right by `f ↦ a ≫ f`.

See more: standard textbooks
Convention: `U` stands to the right of the tower; the direct limit is not completed. -/
noncomputable def towerBimodule : ModuleCat.{v} (TowerAlgebra k X ⊗[k] (TowerAlgebra k X)ᵐᵒᵖ) :=
  @ModuleCat.of (TowerAlgebra k X ⊗[k] (TowerAlgebra k X)ᵐᵒᵖ) _ (TowerModule k X U) _
    TensorProduct.Algebra.module

namespace towerBimodule

/-- The map from `Hom (P n, P n ⊗ U)` to the bimodule of `U`. -/
noncomputable def of (n : ℕ) : (towerObj X n ⟶ towerObj X n ⊗ U) →+ towerBimodule k X U :=
  (TowerModule.of k X U n).toAddMonoidHom

variable {k X U}

/-- Each element of the bimodule comes from `Hom (P n, P n ⊗ U)` for all large `n`. -/
theorem eventually (x : towerBimodule k X U) : ∀ᶠ n in atTop, ∃ f, of k X U n f = x :=
  TowerModule.eventually x

theorem of_homMap (i j : ℕ) (h : i ≤ j) (f : towerObj X i ⟶ towerObj X i ⊗ U) :
    of k X U j (Tower.homMap k X U i j h f) = of k X U i f :=
  TowerModule.of_homMap i j h f

/-- The two actions on classes of morphisms: `a f b` is the class of `b ≫ f ≫ (a ⊗ U)`. -/
theorem smul_of (n : ℕ) (a b : End (towerObj X n)) (f : towerObj X n ⟶ towerObj X n ⊗ U) :
    (TowerAlgebra.of k X n a ⊗ₜ[k] op (TowerAlgebra.of k X n b)) • of k X U n f =
      of k X U n (b ≫ f ≫ a ▷ U) := by
  change TowerAlgebra.of k X n a • op (TowerAlgebra.of k X n b) • TowerModule.of k X U n f = _
  rw [TowerModule.op_smul_of, TowerModule.smul_of, Category.assoc]
  rfl

theorem hom_ext {Z : ModuleCat.{v} (TowerAlgebra k X ⊗[k] (TowerAlgebra k X)ᵐᵒᵖ)}
    {f g : towerBimodule k X U ⟶ Z} (h : ∀ n x, f.hom (of k X U n x) = g.hom (of k X U n x)) :
    f = g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨n, x, rfl⟩ := (eventually x).exists
  exact h n x

/-- The map of bimodules induced by a morphism `g`: it sends `f` to `f ≫ (P n ⊗ g)`. -/
noncomputable def map {V : C} (g : U ⟶ V) : towerBimodule k X U ⟶ towerBimodule k X V :=
  bimodTensor.homOfPure (TowerModule.map g).toAddMonoidHom fun a b x => by
    obtain ⟨b, rfl⟩ := op_surjective b
    obtain ⟨n, ⟨⟨a, rfl⟩, b, rfl⟩, f, rfl⟩ :=
      ((a.eventually.and b.eventually).and (eventually x)).exists
    rw [smul_of]
    change of k X V n _ = _ • of k X V n _
    rw [smul_of]
    simp [whisker_exchange]

theorem map_of {V : C} (g : U ⟶ V) (n : ℕ) (f : towerObj X n ⟶ towerObj X n ⊗ U) :
    (map g).hom (of k X U n f) = of k X V n (f ≫ towerObj X n ◁ g) :=
  rfl

end towerBimodule

/-- The realisation of a `k`-linear monoidal category by bimodules over the tower algebra of a
sequence of its objects: the functor that sends an object `U` to its bimodule, the direct limit of
the spaces `Hom (P n, P n ⊗ U)`, and a morphism `g` from `U` to `V` to the map `f ↦ f ≫ (P n ⊗ g)`.

This is the algebraic form of the realisation of a tensor category by bimodules over an AFD algebra
(T. Hayashi and S. Yamagami), where the algebra and the bimodules are completed.

See more: standard textbooks
Convention: the algebra and the bimodules are direct limits over `k`, not completed. -/
noncomputable def towerRealization : C ⥤ BimodCatB k (TowerAlgebra k X) where
  obj U := towerBimodule k X U
  map g := towerBimodule.map g
  map_id U := towerBimodule.hom_ext fun n f => congrArg (towerBimodule.of k X U n) (by simp)
  map_comp {U V W} g h := towerBimodule.hom_ext fun n f => by
    change towerBimodule.of k X W n (f ≫ towerObj X n ◁ (g ≫ h)) =
      towerBimodule.of k X W n ((f ≫ towerObj X n ◁ g) ≫ towerObj X n ◁ h)
    simp

end Published5
