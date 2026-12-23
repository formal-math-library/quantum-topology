/-
The internal Hom functor of a right module category, with values in modules over the algebra of
internal endomorphisms.
-/
import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Canon.CategoryTheory.Monoidal.Module.ModuleFunctor
import Canon.CategoryTheory.Monoidal.Module.Twisted
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction

/-!
# The internal Hom functor of a right module category

Let a monoidal category `C` act on the right on a category `D`, and let `m` be an object of `D`
such that the functor `X ↦ m ⊙ᵣ X` has a right adjoint, the internal Hom `n ↦ Hom(m, n)`. The
algebra `End(m) = Hom(m, m)` acts on the left on each `Hom(m, n)` by composition.

* `internalHomTensor m n X`: the canonical morphism `Hom(m, n) ⊗ X ⟶ Hom(m, n ⊙ᵣ X)`.
* `internalHomMod m`: the functor `n ↦ Hom(m, n)` from `D` to the left modules over `End(m)` in `C`.
* `internalHomModuleFunctor m`: if every object of `C` has a left dual, this functor is a functor of
  right module categories over `C`, by the inverses of the canonical morphisms.
-/

universe v u₁ u₂

noncomputable section

namespace Published.ModuleCategory

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj Functor.LaxRightLinear
  Functor.OplaxRightLinear Functor.RightLinear

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] {D : Type u₂} [Category.{v} D]
  [MonoidalRightAction C D]

/-- The functor `X ↦ m ⊙ᵣ X` from `C` to `D` commutes with the right actions of `C`, by the
associativity constraints of the action on `D`. -/
@[instance_reducible]
def actionLeftRightLinear (m : D) : (actionLeft C m).RightLinear C where
  μᵣ X Y := (αᵣ m X Y).inv
  δᵣ X Y := (αᵣ m X Y).hom
  μᵣ_naturality_right X _ _ f := by
    change (m ⊙ᵣ X) ⊴ᵣ f ≫ (αᵣ m X _).inv = (αᵣ m X _).inv ≫ m ⊴ᵣ (X ◁ f)
    simp
  μᵣ_naturality_left f Y := by
    change (m ⊴ᵣ f) ⊵ᵣ Y ≫ (αᵣ m _ Y).inv = (αᵣ m _ Y).inv ≫ m ⊴ᵣ (f ▷ Y)
    simp
  μᵣ_associativity X Y Z := by
    change (αᵣ m X (Y ⊗ Z)).inv ≫ m ⊴ᵣ (α_ X Y Z).inv =
      (αᵣ (m ⊙ᵣ X) Y Z).hom ≫ (αᵣ m X Y).inv ⊵ᵣ Z ≫ (αᵣ m (X ⊗ Y) Z).inv
    rw [Iso.inv_comp_eq, ← cancel_mono (αᵣ m (X ⊗ Y) Z).hom, ← cancel_mono ((αᵣ m X Y).hom ⊵ᵣ Z)]
    simp [← actionHom_associator]
  μᵣ_unitality X := by
    change (ρᵣ (m ⊙ᵣ X)).hom = (αᵣ m X (𝟙_ C)).inv ≫ m ⊴ᵣ (ρ_ X).hom
    simp
  δᵣ_naturality_right X _ _ f := by
    change m ⊴ᵣ (X ◁ f) ≫ (αᵣ m X _).hom = (αᵣ m X _).hom ≫ (m ⊙ᵣ X) ⊴ᵣ f
    simp
  δᵣ_naturality_left f Y := by
    change m ⊴ᵣ (f ▷ Y) ≫ (αᵣ m _ Y).hom = (αᵣ m _ Y).hom ≫ (m ⊴ᵣ f) ⊵ᵣ Y
    simp
  δᵣ_associativity X Y Z := by
    change (αᵣ m X (Y ⊗ Z)).hom ≫ (αᵣ (m ⊙ᵣ X) Y Z).hom =
      m ⊴ᵣ (α_ X Y Z).inv ≫ (αᵣ m (X ⊗ Y) Z).hom ≫ (αᵣ m X Y).hom ⊵ᵣ Z
    rw [← actionHom_associator, actionHomRight_inv_hom_assoc]
  δᵣ_unitality_inv X := by
    change (ρᵣ (m ⊙ᵣ X)).inv = m ⊴ᵣ (ρ_ X).inv ≫ (αᵣ m X (𝟙_ C)).hom
    rw [← cancel_mono (ρᵣ (m ⊙ᵣ X)).hom, Category.assoc, ← actionHom_rightUnitor,
      actionHomRight_inv_hom, Iso.inv_hom_id]
  μᵣ_comp_δᵣ X Y := (αᵣ m X Y).inv_hom_id
  δᵣ_comp_μᵣ X Y := (αᵣ m X Y).hom_inv_id

variable (m : D) [(actionLeft C m).IsLeftAdjoint]

/-- The canonical morphism `Hom(m, n) ⊗ X ⟶ Hom(m, n ⊙ᵣ X)`, where `Hom(m, -)` is the internal
Hom, the right adjoint of `X ↦ m ⊙ᵣ X`: it corresponds under the adjunction to the associativity
constraint `m ⊙ᵣ (Hom(m, n) ⊗ X) ≅ (m ⊙ᵣ Hom(m, n)) ⊙ᵣ X` followed by the evaluation
`m ⊙ᵣ Hom(m, n) ⟶ n` acted on by `X`. -/
def internalHomTensor (n : D) (X : C) :
    (actionLeft C m).rightAdjoint.obj n ⊗ X ⟶ (actionLeft C m).rightAdjoint.obj (n ⊙ᵣ X) :=
  (Adjunction.ofIsLeftAdjoint (actionLeft C m)).homEquiv _ _
    ((αᵣ m _ X).hom ≫ internalHomEv m n ⊵ᵣ X)

section Lemmas

variable {m} in
/-- Two morphisms into an internal Hom agree if they agree after evaluation. -/
theorem hom_ext {n : D} {X : C} {f g : X ⟶ (actionLeft C m).rightAdjoint.obj n}
    (h : m ⊴ᵣ f ≫ internalHomEv m n = m ⊴ᵣ g ≫ internalHomEv m n) : f = g := by
  apply ((Adjunction.ofIsLeftAdjoint (actionLeft C m)).homEquiv X n).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  exact h

/-- A morphism out of `m ⊙ᵣ X` is its transpose followed by the evaluation. -/
theorem homEquiv_ev {n : D} {X : C} (f : m ⊙ᵣ X ⟶ n) :
    m ⊴ᵣ ((Adjunction.ofIsLeftAdjoint (actionLeft C m)).homEquiv X n f) ≫ internalHomEv m n =
      f :=
  ((Adjunction.ofIsLeftAdjoint (actionLeft C m)).homEquiv_counit X n _).symm.trans
    (Equiv.symm_apply_apply _ f)

/-- The evaluation is natural. -/
@[reassoc]
theorem map_ev {n n' : D} (f : n ⟶ n') :
    m ⊴ᵣ (actionLeft C m).rightAdjoint.map f ≫ internalHomEv m n' = internalHomEv m n ≫ f :=
  (Adjunction.ofIsLeftAdjoint (actionLeft C m)).counit_naturality f

/-- The canonical morphism followed by the evaluation. -/
@[reassoc]
theorem internalHomTensor_ev (n : D) (X : C) :
    m ⊴ᵣ internalHomTensor m n X ≫ internalHomEv m (n ⊙ᵣ X) =
      (αᵣ m _ X).hom ≫ internalHomEv m n ⊵ᵣ X :=
  homEquiv_ev m _

/-- The composition of internal Homs followed by the evaluation. -/
@[reassoc]
theorem internalHomComp_ev (n : D) :
    m ⊴ᵣ internalHomComp (A := C) m m n ≫ internalHomEv m n =
      (αᵣ m _ _).hom ≫ internalHomEv m m ⊵ᵣ _ ≫ internalHomEv m n :=
  homEquiv_ev m _

/-- The unit of the algebra of internal endomorphisms acts trivially on internal Homs. -/
theorem one_internalHomComp (n : D) :
    η[(actionLeft C m).rightAdjoint.obj m] ▷ _ ≫ internalHomComp m m n = (λ_ _).hom := by
  have h : m ⊴ᵣ η[(actionLeft C m).rightAdjoint.obj m] ≫ internalHomEv m m = (ρᵣ m).hom :=
    homEquiv_ev m _
  apply hom_ext
  rw [actionHomRight_comp_assoc, internalHomComp_ev, actionHomRight_whiskerRight_assoc,
    Iso.inv_hom_id_assoc, ← comp_actionHomLeft_assoc, h, actionHom_leftUnitor_assoc]

/-- A product in the algebra of internal endomorphisms acts by acting twice. -/
theorem mul_internalHomComp (n : D) :
    μ[(actionLeft C m).rightAdjoint.obj m] ▷ _ ≫ internalHomComp m m n =
      (α_ _ _ _).hom ≫ _ ◁ internalHomComp m m n ≫ internalHomComp m m n := by
  have h : m ⊴ᵣ μ[(actionLeft C m).rightAdjoint.obj m] ≫ internalHomEv m m =
      (αᵣ m _ _).hom ≫ internalHomEv m m ⊵ᵣ _ ≫ internalHomEv m m := internalHomComp_ev m m
  apply hom_ext
  simp only [actionHomRight_comp, Category.assoc]
  rw [internalHomComp_ev, actionHomRight_whiskerRight_assoc, Iso.inv_hom_id_assoc,
    ← comp_actionHomLeft_assoc, h, whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, action_exchange_assoc, internalHomComp_ev, actionHomLeft_tensor_assoc,
    Iso.inv_hom_id_assoc, actionHom_associator_assoc, comp_actionHomLeft_assoc,
    comp_actionHomLeft_assoc]

/-- The internal Hom carries morphisms to morphisms of modules. -/
theorem internalHomComp_map {n n' : D} (f : n ⟶ n') :
    internalHomComp m m n ≫ (actionLeft C m).rightAdjoint.map f =
      _ ◁ (actionLeft C m).rightAdjoint.map f ≫ internalHomComp m m n' := by
  apply hom_ext
  simp only [actionHomRight_comp, Category.assoc]
  rw [map_ev, internalHomComp_ev_assoc, internalHomComp_ev, whiskerRight_actionHomLeft,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, action_exchange_assoc, map_ev]

/-- The canonical morphism is a morphism of modules. -/
theorem internalHomComp_internalHomTensor (n : D) (X : C) :
    ((α_ _ _ X).inv ≫ internalHomComp m m n ▷ X) ≫ internalHomTensor m n X =
      _ ◁ internalHomTensor m n X ≫ internalHomComp m m (n ⊙ᵣ X) := by
  apply hom_ext
  simp only [actionHomRight_comp, Category.assoc]
  rw [internalHomTensor_ev, internalHomComp_ev, actionHomRight_whiskerRight_assoc,
    Iso.inv_hom_id_assoc, ← comp_actionHomLeft, internalHomComp_ev, whiskerRight_actionHomLeft,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, action_exchange_assoc,
    internalHomTensor_ev, comp_actionHomLeft, comp_actionHomLeft, ← actionHom_associator_assoc,
    actionHomRight_inv_hom_assoc, actionHomLeft_tensor_assoc, Iso.inv_hom_id_assoc]

/-- The inverse of an invertible morphism of modules is a morphism of modules. -/
theorem smul_inverse {A : C} [MonObj A] {M N : Mod C A} (f : M ⟶ N) (g : N.X ⟶ M.X)
    (h₁ : f.hom ≫ g = 𝟙 _) (h₂ : g ≫ f.hom = 𝟙 _) : γ[A, N.X] ≫ g = A ◁ g ≫ γ[A, M.X] := by
  have h : γ[A, M.X] ≫ f.hom = A ◁ f.hom ≫ γ[A, N.X] := IsModHom.smul_hom
  rw [← Category.comp_id γ[A, M.X], ← h₁, reassoc_of% h, ← whiskerLeft_comp_assoc, h₂,
    whiskerLeft_id, Category.id_comp]

end Lemmas

/-- The functor `n ↦ Hom(m, n)` from `D` to the category of left modules over the algebra `End(m)`
of internal endomorphisms, which acts on `Hom(m, n)` by composition. -/
def internalHomMod : D ⥤ Mod C (internalEnd (A := C) m).X where
  obj n :=
    { X := (actionLeft C m).rightAdjoint.obj n
      mod :=
        { smul := internalHomComp m m n
          one_smul := one_internalHomComp m n
          mul_smul := mul_internalHomComp m n } }
  map f := Mod.Hom.mk' ((actionLeft C m).rightAdjoint.map f) (internalHomComp_map m f)
  map_id n := Mod.hom_ext _ _ ((actionLeft C m).rightAdjoint.map_id n)
  map_comp f g := Mod.hom_ext _ _ ((actionLeft C m).rightAdjoint.map_comp f g)

/-- The canonical morphism `Hom(m, n) ⊗ X ⟶ Hom(m, n ⊙ᵣ X)` as a morphism of left modules over
`End(m)`. -/
def internalHomModTensor (n : D) (X : C) :
    (internalHomMod (C := C) m).obj n ⊙ᵣ X ⟶ (internalHomMod m).obj (n ⊙ᵣ X) :=
  Mod.Hom.mk' (internalHomTensor m n X) (internalHomComp_internalHomTensor m n X)

variable [LeftRigidCategory C]

/-- If every object of `C` has a left dual, then `n ↦ Hom(m, n)` commutes with the right actions
of `C`, by the canonical morphisms `internalHomTensor m n X`. -/
@[instance_reducible]
def internalHomRightLinear : (actionLeft C m).rightAdjoint.RightLinear C :=
  letI := actionLeftRightLinear (C := C) m
  TensorCat.rightAdjointRightLinear (Adjunction.ofIsLeftAdjoint (actionLeft C m))

/-- If every object of `C` has a left dual, then the canonical morphisms are invertible. -/
instance isIso_internalHomModTensor (n : D) (X : C) : IsIso (internalHomModTensor m n X) :=
  letI := internalHomRightLinear (C := C) m
  ⟨Mod.Hom.mk' (δᵣ (actionLeft C m).rightAdjoint n X)
      (smul_inverse (internalHomModTensor m n X) _ (μᵣ_comp_δᵣ (actionLeft C m).rightAdjoint n X)
        (δᵣ_comp_μᵣ (actionLeft C m).rightAdjoint n X)),
    Mod.hom_ext _ _ (μᵣ_comp_δᵣ (actionLeft C m).rightAdjoint n X),
    Mod.hom_ext _ _ (δᵣ_comp_μᵣ (actionLeft C m).rightAdjoint n X)⟩

/-- The *internal Hom functor* `n ↦ Hom(m, n)` of an object `m` of a right module category `D` over
a monoidal category `C` in which every object has a left dual, as a functor of right module
categories from `D` to the category of left modules over the algebra `End(m)` in `C`. The algebra
acts on `Hom(m, n)` by composition, `C` acts on modules by tensoring on the right, and the
structure isomorphisms `Hom(m, n ⊙ᵣ X) ≅ Hom(m, n) ⊗ X` are the inverses of the canonical morphisms
`internalHomTensor m n X`.

See more: bzbj-integrating-quantum-groups p.28
See more: egno-tensor-categories p.166
Convention: `C` acts on the right; for left actions the order of all products is reversed. -/
def internalHomModuleFunctor : RightModuleFunctor C D (Mod C (internalEnd (A := C) m).X) where
  functor := internalHomMod m
  oplaxRightLinear :=
    letI := internalHomRightLinear (C := C) m
    { δᵣ n X := inv (internalHomModTensor m n X)
      δᵣ_naturality_right n _ _ f := by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        exact (Mod.hom_ext _ _ (μᵣ_naturality_right (actionLeft C m).rightAdjoint n f)).symm
      δᵣ_naturality_left f X := by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        exact (Mod.hom_ext _ _ (μᵣ_naturality_left (actionLeft C m).rightAdjoint f X)).symm
      δᵣ_associativity n X Y := by
        have h : internalHomModTensor m n (X ⊗ Y) ≫ (internalHomMod m).map (αᵣ n X Y).hom =
            (αᵣ ((internalHomMod m).obj n) X Y).hom ≫ internalHomModTensor m n X ⊵ᵣ Y ≫
              internalHomModTensor m (n ⊙ᵣ X) Y :=
          Mod.hom_ext _ _ (μᵣ_associativity (actionLeft C m).rightAdjoint n X Y)
        rw [IsIso.inv_comp_eq, reassoc_of% h, IsIso.hom_inv_id_assoc, hom_inv_actionHomLeft',
          Category.comp_id]
      δᵣ_unitality_inv n := by
        rw [IsIso.eq_comp_inv]
        exact Mod.hom_ext _ _ (μᵣ_unitality_inv (actionLeft C m).rightAdjoint (C := C) n) }
  isIso_δᵣ n X := (inferInstance : IsIso (inv (internalHomModTensor m n X)))

end Published.ModuleCategory
