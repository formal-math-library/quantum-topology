import Canon.TensorCat.DoubleDualFunctor
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.VecFusion

/-!
# Tests for the evaluation action and the canonical functor to the double dual

* Evaluation: a composite acts by applying the right factor first, morphisms act by their
  components, and the constraints are identities.
* The double dual: its unit is the identity functor and its tensor product is composition.
* The canonical functor: its values and lineators.
* The canonical functor is `k`-linear.
* For the regular module category right multiplications act by tensoring on the right, in the
  reversed order, and the canonical functor is an equivalence: a transformation that commutes with all
  right multiplications is left multiplication by a morphism, and an endofunctor that commutes
  with them is left multiplication by an object.
* For rational vector spaces it sends the scalar two to doubling. On a module category with
  only zero objects, which is not faithful, it identifies two with one.
-/

namespace TensorCat.DoubleDualFunctorSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂ v u

section Values

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- In the action of the dual category a product `F ⊗ G` acts as `F` after `G`, the unit acts as
the identity, and both constraints have identity components. -/
theorem evaluation_constraints (F G : ModuleEnd k C M) (m : M) :
    (F ⊗ G) ⊙ₗ m = F.toFunctor.obj (G.toFunctor.obj m) ∧
      (αₗ F G m).hom = 𝟙 (F.toFunctor.obj (G.toFunctor.obj m)) ∧
      (λₗ[ModuleEnd k C M] m).hom = 𝟙 m :=
  ⟨rfl, rfl, rfl⟩

/-- A morphism of the dual category acts by its components, a module endofunctor on morphisms
by its value. -/
theorem evaluation_morphisms {F G : ModuleEnd k C M} (ν : F ⟶ G) {m m' : M} (g : m ⟶ m') :
    ν ⊵ₗ m = (ModuleEnd.natTrans ν).app m ∧ F ⊴ₗ g = F.toFunctor.map g :=
  ⟨rfl, rfl⟩

/-- The tensor product of the double dual is composition of functors and its unit is the
identity functor. -/
theorem doubleDualTensorCat_tensor (P Q : doubleDualTensorCat k C M) :
    ((dualTensorCat.toModuleEnd k (ModuleEnd k C M) M).obj
        (P ⊗ Q : doubleDualTensorCat k C M)).toFunctor =
      ((dualTensorCat.toModuleEnd k (ModuleEnd k C M) M).obj Q).toFunctor ⋙
        ((dualTensorCat.toModuleEnd k (ModuleEnd k C M) M).obj P).toFunctor ∧
      ((dualTensorCat.toModuleEnd k (ModuleEnd k C M) M).obj
        (𝟙_ (doubleDualTensorCat k C M))).toFunctor = 𝟭 M :=
  ⟨rfl, rfl⟩

/-- The associator and the unitors of the double dual have identity components. -/
theorem doubleDualTensorCat_constraints (P Q R : doubleDualTensorCat k C M) (m : M) :
    (ModuleEnd.natTrans (k := k) (C := ModuleEnd k C M) (α_ P Q R).hom).app m = 𝟙 _ ∧
      (ModuleEnd.natTrans (k := k) (C := ModuleEnd k C M) (λ_ P).hom).app m = 𝟙 _ ∧
      (ModuleEnd.natTrans (k := k) (C := ModuleEnd k C M) (ρ_ P).hom).app m = 𝟙 _ :=
  ⟨rfl, rfl, rfl⟩

variable [IsMultitensor k C]

/-- The image of `X` under the canonical functor. -/
def can (X : C) : ModuleEnd k (ModuleEnd k C M) M :=
  (doubleDualFunctor k C M).obj X

/-- The image of `X` is the functor `X ⊙ₗ -` on objects and on morphisms. -/
theorem can_values (X : C) {m m' : M} (g : m ⟶ m') :
    (can k C M X).toFunctor.obj m = X ⊙ₗ m ∧ (can k C M X).toFunctor.map g = X ⊴ₗ g :=
  ⟨rfl, rfl⟩

/-- The image of `X` commutes with `F` by the module structure of `F`, read from
`F (X ⊙ₗ m)` to `X ⊙ₗ F m` as lax structure and backwards as oplax structure. -/
theorem can_lineators (X : C) (F : ModuleEnd k C M) (m : M) :
    μₗ (can k C M X).toFunctor F m = δₗ F.toFunctor X m ∧
      δₗ (can k C M X).toFunctor F m = μₗ F.toFunctor X m :=
  ⟨rfl, rfl⟩

/-- The image of a morphism has the components `f ⊵ₗ m`. -/
theorem can_map {X Y : C} (f : X ⟶ Y) (m : M) :
    (ModuleEnd.natTrans (k := k) (C := ModuleEnd k C M)
      ((doubleDualFunctor k C M).map f)).app m = f ⊵ₗ m :=
  rfl

/-- The canonical functor is `k`-linear. -/
theorem can_linear {X Y : C} (r : k) (f g : X ⟶ Y) :
    (doubleDualFunctor k C M).map (f + r • g) =
      (doubleDualFunctor k C M).map f + r • (doubleDualFunctor k C M).map g :=
  ModuleEnd.hom_ext fun m =>
    (ActionLinear.add_actionHomLeft (k := k) f (r • g) m).trans
      (congrArg _ (ActionLinear.smul_actionHomLeft r g m))

end Values

section Regular

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsMultitensor k C]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

omit [IsMultitensor k C] in
/-- In the regular case a product of two right multiplications acts as the second one and then
the first one: `(- ⊗ X) ⊗ (- ⊗ Y)` sends `m` to `(m ⊗ Y) ⊗ X`, and sends the unit object to an
object isomorphic to `Y ⊗ X`. -/
theorem evaluation_rightMul (X Y m : C) :
    (rightMul k C X ⊗ rightMul k C Y) ⊙ₗ m = (m ⊗ Y) ⊗ X ∧
      Nonempty ((rightMul k C X ⊗ rightMul k C Y) ⊙ₗ 𝟙_ C ≅ Y ⊗ X) :=
  ⟨rfl, ⟨whiskerRightIso (λ_ Y) X⟩⟩

/-- On the regular module category the canonical functor is faithful. -/
theorem faithful_regular : (doubleDualFunctor k C C).Faithful where
  map_injective {X Y f g} h := by
    have h1 : f ▷ 𝟙_ C = g ▷ 𝟙_ C :=
      congrArg (fun t => (ModuleEnd.natTrans (k := k) (C := ModuleEnd k C C) t).app (𝟙_ C)) h
    rwa [MonoidalCategory.whiskerRight_id, MonoidalCategory.whiskerRight_id, cancel_epi,
      cancel_mono] at h1

/-- On the regular module category the canonical functor is full: a natural transformation that
commutes with all right multiplications is whiskering with one morphism. -/
theorem full_regular : (doubleDualFunctor k C C).Full where
  map_surjective {X Y} η := by
    let η' : can k C C X ⟶ can k C C Y := η
    let a : ∀ n : C, X ⊗ n ⟶ Y ⊗ n := fun n => (ModuleEnd.natTrans η').app n
    refine ⟨(ρ_ X).inv ≫ a (𝟙_ C) ≫ (ρ_ Y).hom, ModuleEnd.hom_ext fun n => ?_⟩
    have hnat : ∀ {n n' : C} (g : n ⟶ n'), X ◁ g ≫ a n' = a n ≫ Y ◁ g :=
      fun g => (ModuleEnd.natTrans η').naturality g
    have hmod : (α_ X (𝟙_ C) n).inv ≫ a (𝟙_ C) ▷ n = a (𝟙_ C ⊗ n) ≫ (α_ Y (𝟙_ C) n).inv :=
      ModuleEnd.δₗ_natTrans η' (rightMul k C n) (𝟙_ C)
    change ((ρ_ X).inv ≫ a (𝟙_ C) ≫ (ρ_ Y).hom) ▷ n = a n
    have h1 : a n = X ◁ (λ_ n).inv ≫ a (𝟙_ C ⊗ n) ≫ Y ◁ (λ_ n).hom := by
      rw [← hnat (λ_ n).hom]
      simp
    have h2 : a (𝟙_ C ⊗ n) =
        ((α_ X (𝟙_ C) n).inv ≫ a (𝟙_ C) ▷ n) ≫ (α_ Y (𝟙_ C) n).hom := by
      rw [hmod, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h1, h2]
    simp

/-- On the regular module category the canonical functor is essentially surjective: an
endofunctor that commutes with all module endofunctors is left multiplication by its value at
the unit object. -/
theorem essSurj_regular : (doubleDualFunctor k C C).EssSurj where
  mem_essImage G := by
    let G' : ModuleEnd k (ModuleEnd k C C) C := G
    let X : C := G'.toFunctor.obj (𝟙_ C)
    let ν : ∀ n : C, X ⊗ n ≅ G'.toFunctor.obj (𝟙_ C ⊗ n) := fun n =>
      { hom := μₗ G'.toFunctor (rightMul k C n) (𝟙_ C)
        inv := δₗ G'.toFunctor (rightMul k C n) (𝟙_ C)
        hom_inv_id := μₗ_comp_δₗ _ _ _
        inv_hom_id := δₗ_comp_μₗ _ _ _ }
    let ψ : ∀ n : C, X ⊗ n ≅ G'.toFunctor.obj n := fun n =>
      ν n ≪≫ G'.toFunctor.mapIso (λ_ n)
    have hψ : ∀ {n n' : C} (g : n ⟶ n'),
        X ◁ g ≫ (ψ n').hom = (ψ n).hom ≫ G'.toFunctor.map g := by
      intro n n' g
      change X ◁ g ≫ (ν n').hom ≫ G'.toFunctor.map (λ_ n').hom =
        ((ν n).hom ≫ G'.toFunctor.map (λ_ n).hom) ≫ _
      have h : X ◁ g ≫ (ν n').hom = (ν n).hom ≫ G'.toFunctor.map (𝟙_ C ◁ g) :=
        μₗ_naturality_left G'.toFunctor (rightMulMap k C g) (𝟙_ C)
      rw [reassoc_of% h, Category.assoc, ← G'.toFunctor.map_comp, ← G'.toFunctor.map_comp,
        leftUnitor_naturality]
    refine ⟨X, ⟨ModuleEnd.isoMk (NatIso.ofComponents ψ (fun g => hψ g)) fun F n => ?_⟩⟩
    change μₗ F.toFunctor X n ≫ F.toFunctor.map (ψ n).hom =
      (ψ (F.toFunctor.obj n)).hom ≫ δₗ G'.toFunctor F n
    rw [← cancel_mono (μₗ G'.toFunctor F n), Category.assoc, Category.assoc, δₗ_comp_μₗ]
    erw [Category.comp_id]
    let e : rightMul k C (F.toFunctor.obj n) ⟶ F ⊗ rightMul k C n :=
      ⟨{ app := fun m => μₗ F.toFunctor m n
         naturality := fun m m' f => μₗ_naturality_left F.toFunctor f n },
        fun c m => by
          change (α_ c m (F.toFunctor.obj n)).hom ≫ c ◁ μₗ F.toFunctor m n =
            μₗ F.toFunctor (c ⊗ m) n ≫ F.toFunctor.map (α_ c m n).hom ≫
              δₗ F.toFunctor c (m ⊗ n)
          have h := μₗ_associativity F.toFunctor c m n
          change μₗ F.toFunctor (c ⊗ m) n ≫ F.toFunctor.map (α_ c m n).hom =
            (α_ c m (F.toFunctor.obj n)).hom ≫ c ◁ μₗ F.toFunctor m n ≫
              μₗ F.toFunctor c (m ⊗ n) at h
          rw [reassoc_of% h, μₗ_comp_δₗ]
          exact (congrArg _ (Category.comp_id _)).symm⟩
    have h1 := μₗ_naturality_left G'.toFunctor e (𝟙_ C)
    change μₗ F.toFunctor X n ≫ μₗ G'.toFunctor (F ⊗ rightMul k C n) (𝟙_ C) =
      μₗ G'.toFunctor (rightMul k C (F.toFunctor.obj n)) (𝟙_ C) ≫
        G'.toFunctor.map (μₗ F.toFunctor (𝟙_ C) n) at h1
    have h2 := μₗ_associativity G'.toFunctor F (rightMul k C n) (𝟙_ C)
    erw [G'.toFunctor.map_id, Category.comp_id, Category.id_comp] at h2
    rw [h2] at h1
    change μₗ F.toFunctor X n ≫ F.toFunctor.map ((ν n).hom ≫
        G'.toFunctor.map (λ_ n).hom) ≫ μₗ G'.toFunctor F n =
      (ν (F.toFunctor.obj n)).hom ≫ G'.toFunctor.map (λ_ (F.toFunctor.obj n)).hom
    have h3 := μₗ_naturality_right G'.toFunctor F (λ_ n).hom
    have h4 : (λ_ (F.toFunctor.obj n)).hom =
        μₗ F.toFunctor (𝟙_ C) n ≫ F.toFunctor.map (λ_ n).hom :=
      μₗ_unitality (C := C) F.toFunctor n
    change F.toFunctor.map (G'.toFunctor.map (λ_ n).hom) ≫ μₗ G'.toFunctor F n =
      μₗ G'.toFunctor F (𝟙_ C ⊗ n) ≫ G'.toFunctor.map (F.toFunctor.map (λ_ n).hom) at h3
    rw [h4, G'.toFunctor.map_comp, F.toFunctor.map_comp, Category.assoc]
    erw [h3]
    have h5 := congrArg (fun t => t ≫ G'.toFunctor.map (F.toFunctor.map (λ_ n).hom)) h1
    refine Eq.trans ?_ (h5.trans (Category.assoc _ _ _))
    exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

/-- On the regular module category the canonical functor is an equivalence. -/
theorem isEquivalence_regular : (doubleDualFunctor k C C).IsEquivalence :=
  have := faithful_regular k C
  have := full_regular k C
  have := essSurj_regular k C
  { }

end Regular

section Examples

/-- For rational vector spaces over themselves the canonical functor is an equivalence, so it
identifies no two distinct morphisms: the scalar two does not go to the identity. -/
theorem map_two_ne_map_one_rat :
    haveI : IsMultitensor ℚ (FGModuleCat.{0} ℚ) :=
      (fgModuleCat_isFusion (k := ℚ)).toIsMultifusion.toIsMultitensor
    (doubleDualFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).map
        ((2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ≠
      (doubleDualFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).map (𝟙 _) := by
  intro h
  have hf := fgModuleCat_isFusion (k := ℚ)
  obtain ⟨_⟩ := hf.rigid
  have : ∀ X : FGModuleCat.{0} ℚ, PreservesFiniteColimits (tensorRight X) :=
    preservesFiniteColimits_tensorRight
  have h1 := (faithful_regular ℚ (FGModuleCat.{0} ℚ)).map_injective h
  have h2 : algebraMap ℚ (End (𝟙_ (FGModuleCat.{0} ℚ))) 2 = algebraMap ℚ _ 1 := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, one_smul]
    exact h1
  exact absurd (hf.unit_end.1 h2) (by norm_num)

/-- The preadditive structure on the category with one morphism. -/
local instance : Preadditive (Discrete PUnit.{2}) where
  homGroup X Y :=
    { add := fun f _ => f
      zero := ⟨⟨Subsingleton.elim _ _⟩⟩
      neg := fun f => f
      sub := fun f _ => f
      nsmul := fun _ _ => ⟨⟨Subsingleton.elim _ _⟩⟩
      zsmul := fun _ _ => ⟨⟨Subsingleton.elim _ _⟩⟩
      add_assoc := fun _ _ _ => Subsingleton.elim _ _
      zero_add := fun _ => Subsingleton.elim _ _
      add_zero := fun _ => Subsingleton.elim _ _
      neg_add_cancel := fun _ => Subsingleton.elim _ _
      add_comm := fun _ _ => Subsingleton.elim _ _
      sub_eq_add_neg := fun _ _ => Subsingleton.elim _ _
      nsmul_zero := fun _ => Subsingleton.elim _ _
      nsmul_succ := fun _ _ => Subsingleton.elim _ _
      zsmul_zero' := fun _ => Subsingleton.elim _ _
      zsmul_succ' := fun _ _ => Subsingleton.elim _ _
      zsmul_neg' := fun _ _ => Subsingleton.elim _ _ }
  add_comp := fun _ _ _ _ _ _ => Subsingleton.elim _ _
  comp_add := fun _ _ _ _ _ _ => Subsingleton.elim _ _

/-- The linear structure on the category with one morphism. -/
local instance : Linear ℚ (Discrete PUnit.{2}) where
  homModule X Y :=
    { smul := fun _ f => f
      one_smul := fun _ => Subsingleton.elim _ _
      mul_smul := fun _ _ _ => Subsingleton.elim _ _
      smul_zero := fun _ => Subsingleton.elim _ _
      smul_add := fun _ _ _ => Subsingleton.elim _ _
      add_smul := fun _ _ _ => Subsingleton.elim _ _
      zero_smul := fun _ => Subsingleton.elim _ _ }
  smul_comp := fun _ _ _ _ _ _ => Subsingleton.elim _ _
  comp_smul := fun _ _ _ _ _ _ => Subsingleton.elim _ _

/-- Rational vector spaces act on the category with one morphism. -/
local instance : MonoidalLeftAction (FGModuleCat.{0} ℚ) (Discrete PUnit.{2}) where
  actionObj _ d := d
  actionHomLeft _ d := 𝟙 d
  actionHomRight _ {_ _} g := g
  actionAssocIso _ _ d := Iso.refl d
  actionUnitIso d := Iso.refl d
  actionHom_comp := fun _ _ _ _ => Subsingleton.elim _ _
  actionHom_def := fun _ _ => Subsingleton.elim _ _
  actionAssocIso_hom_naturality := fun _ _ _ => Subsingleton.elim _ _
  actionUnitIso_hom_naturality := fun _ => Subsingleton.elim _ _
  whiskerLeft_actionHomLeft := fun _ {_ _} _ _ => Subsingleton.elim _ _
  whiskerRight_actionHomLeft := fun _ _ _ => Subsingleton.elim _ _
  associator_actionHom := fun _ _ _ _ => Subsingleton.elim _ _
  leftUnitor_actionHom := fun _ _ => Subsingleton.elim _ _
  rightUnitor_actionHom := fun _ _ => Subsingleton.elim _ _
  id_actionHomLeft := fun _ _ => Subsingleton.elim _ _
  actionHomRight_id := fun _ _ => Subsingleton.elim _ _

/-- For a module category that is not faithful the canonical functor is not faithful: with only
zero objects it sends two and one to the same transformation. -/
theorem map_two_eq_map_one_point :
    haveI : IsMultitensor ℚ (FGModuleCat.{0} ℚ) :=
      (fgModuleCat_isFusion (k := ℚ)).toIsMultifusion.toIsMultitensor
    haveI : ActionLinear ℚ (FGModuleCat.{0} ℚ) (Discrete PUnit.{2}) :=
      { add_actionHomLeft := fun _ _ _ => Subsingleton.elim _ _
        actionHomRight_add := fun _ _ _ _ _ => Subsingleton.elim _ _
        smul_actionHomLeft := fun _ _ _ _ _ => Subsingleton.elim _ _
        actionHomRight_smul := fun _ _ _ _ _ => Subsingleton.elim _ _ }
    (doubleDualFunctor ℚ (FGModuleCat.{0} ℚ) (Discrete PUnit.{2})).map
        ((2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) =
      (doubleDualFunctor ℚ (FGModuleCat.{0} ℚ) (Discrete PUnit.{2})).map (𝟙 _) :=
  haveI : IsMultitensor ℚ (FGModuleCat.{0} ℚ) :=
    (fgModuleCat_isFusion (k := ℚ)).toIsMultifusion.toIsMultitensor
  ModuleEnd.hom_ext fun _ => Subsingleton.elim _ _

end Examples

end TensorCat.DoubleDualFunctorSanity
