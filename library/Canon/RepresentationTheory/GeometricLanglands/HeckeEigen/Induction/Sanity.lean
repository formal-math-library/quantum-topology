import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen.Induction

universe u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace CategoryTheory.DeEquivariantization

attribute [local instance] Rep.regularAlgebraMonObj

variable (k : Type u) [Field k] (G : Type u) [Group G] [Finite G]

/-- `Ind(𝟙) = 𝟙 ⋆ O_H` for `Rep(G)` acting on itself has dimension `|G|`: it is the regular
representation, not a rank-one module.
Catalogue: rt-con-induction-functor-ind-c-c-hecke. -/
theorem finrank_ind_unit :
    Module.finrank k ((ind k G (Rep.FinDim k G)).obj (𝟙_ (Rep.FinDim k G))).X.obj.V =
      Nat.card G := by
  have := Fintype.ofFinite G
  show Module.finrank k (TensorProduct k (G → k) k) = Nat.card G
  rw [Module.finrank_tensorProduct, Module.finrank_self, _root_.mul_one,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- The unit `M → Ind(M)`, `m ↦ 1 ⊗ m`, followed by the `Fun(G)`-action on `Ind(M)` is the
identity of `Fun(G) ⊙ₗ M` (the triangle identity of `Ind ⊣ forget`): `Ind(M)` is the free module.
Catalogue: rt-con-induction-functor-ind-c-c-hecke. -/
theorem ind_smul_unit {D : Type u₁} [Category.{v₁} D] [MonoidalLeftAction (Rep.FinDim k G) D]
    (X : D) :
    Rep.FinDim.funAlgebra k G ⊴ₗ ((λₗ X).inv ≫ η[Rep.FinDim.funAlgebra k G] ⊵ₗ X) ≫
      ModObj.smul (M := Rep.FinDim.funAlgebra k G) (X := ((ind k G D).obj X).X) = 𝟙 _ := by
  change Rep.FinDim.funAlgebra k G ⊴ₗ ((λₗ X).inv ≫ η[Rep.FinDim.funAlgebra k G] ⊵ₗ X) ≫
    (αₗ _ _ X).inv ≫ μ[Rep.FinDim.funAlgebra k G] ⊵ₗ X = 𝟙 _
  have h : Rep.FinDim.funAlgebra k G ⊴ₗ (η[Rep.FinDim.funAlgebra k G] ⊵ₗ X) ≫
      (αₗ (Rep.FinDim.funAlgebra k G) (Rep.FinDim.funAlgebra k G) X).inv =
      (αₗ (Rep.FinDim.funAlgebra k G) (𝟙_ _) X).inv ≫
        (Rep.FinDim.funAlgebra k G ◁ η[Rep.FinDim.funAlgebra k G]) ⊵ₗ X := by
    rw [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [actionHomRight_comp_assoc, reassoc_of% h, ← comp_actionHomLeft, MonObj.mul_one,
    rightUnitor_actionHom, Iso.inv_hom_id_assoc, ← actionHomRight_comp, Iso.inv_hom_id,
    actionHomRight_id]

/-- Degenerate case `G` trivial: `Fun(PUnit) = k` is the unit, so the unit
`X ≅ 𝟙 ⊙ₗ X → Fun(G) ⊙ₗ X = (Ind X).X` of `Ind ⊣ forget` is an isomorphism for every `X`
(`Ind` is the identity up to `λₗ`).
Catalogue: rt-con-induction-functor-ind-c-c-hecke. -/
theorem isIso_ind_unit_punit {D : Type u₁} [Category.{v₁} D]
    [MonoidalLeftAction (Rep.FinDim k PUnit.{u + 1}) D] (X : D) :
    IsIso ((λₗ X).inv ≫ η[Rep.FinDim.funAlgebra k PUnit.{u + 1}] ⊵ₗ X :
      X ⟶ ((ind k PUnit.{u + 1} D).obj X).X) := by
  have : IsIso ((forget (Rep.{u} k PUnit.{u + 1})).map η[(Rep.regularAlgebra k PUnit.{u + 1}).X]) := by
    rw [isIso_iff_bijective]
    exact ⟨fun a b h => congrFun h PUnit.unit, fun f => ⟨f PUnit.unit, funext fun _ => rfl⟩⟩
  have : IsIso η[(Rep.regularAlgebra k PUnit.{u + 1}).X] :=
    isIso_of_reflects_iso _ (forget (Rep.{u} k PUnit.{u + 1}))
  have : IsIso ((Rep.finiteDimensional k PUnit.{u + 1}).ι.map
      η[Rep.FinDim.funAlgebra k PUnit.{u + 1}]) := by
    simp only [Functor.FullyFaithful.monObj_one, ObjectProperty.ι_map, ObjectProperty.homMk_hom]
    infer_instance
  have : IsIso η[Rep.FinDim.funAlgebra k PUnit.{u + 1}] :=
    isIso_of_reflects_iso _ (Rep.finiteDimensional k PUnit.{u + 1}).ι
  exact IsIso.comp_isIso' inferInstance
    (isIso_actionHomLeft η[Rep.FinDim.funAlgebra k PUnit.{u + 1}] X)

end CategoryTheory.DeEquivariantization

namespace CategoryTheory.MonoidalCategory

/-- Through `𝟭 : Type ⥤ Type` acting on `Type` by `×`, `Fin 2` acts on `Fin 3` by
`Fin 2 × Fin 3`, with six elements.
Catalogue: rt-con-fl-bimodule-structure-d-hc-z. -/
theorem card_ofMonoidalFunctor_actionObj :
    Nat.card (MonoidalLeftActionStruct.actionObj
      (self := (MonoidalLeftAction.ofMonoidalFunctor Type (𝟭 Type)).toMonoidalLeftActionStruct)
      (Fin 2) (Fin 3)) = 6 := by
  show Nat.card (Fin 2 × Fin 3) = 6
  simp

/-- The associator of the induced left action in the model `Type`, `F = 𝟭`, is the associator of
`×`: `((x, x'), z) ↦ (x, (x', z))`.
Catalogue: rt-con-fl-bimodule-structure-d-hc-z. -/
theorem ofMonoidalFunctor_actionAssocIso_apply (a a' m : Type) (x : a) (x' : a') (z : m) :
    (MonoidalLeftActionStruct.actionAssocIso
      (self := (MonoidalLeftAction.ofMonoidalFunctor Type (𝟭 Type)).toMonoidalLeftActionStruct)
      a a' m).hom (((x, x'), z) : (a × a') × m) = ((x, (x', z)) : a × (a' × m)) :=
  rfl

/-- Through `Center.ofBraided : Type ⥤ Z(Type)`, `Fin 2` acts on `Fin 3` on the right by
`Fin 2 × Fin 3`, with six elements.
Catalogue: rt-con-fl-bimodule-structure-d-hc-z. -/
theorem card_ofCentralFunctor_actionObj :
    Nat.card (MonoidalRightActionStruct.actionObj
      (self := (MonoidalRightAction.ofCentralFunctor Type
        (Center.ofBraided Type)).toMonoidalRightActionStruct) (Fin 3) (Fin 2)) = 6 := by
  show Nat.card (Fin 2 × Fin 3) = 6
  simp

/-- The associator `m ⊙ᵣ (b ⊗ b') ≅ (m ⊙ᵣ b) ⊙ᵣ b'` of the induced right action in the model
`Type`, `Z = Center.ofBraided`: `((y, y'), z) ↦ (y', (y, z))` (`b'` acts last, hence outermost).
Catalogue: rt-con-fl-bimodule-structure-d-hc-z. -/
theorem ofCentralFunctor_actionAssocIso_apply (m b b' : Type) (y : b) (y' : b') (z : m) :
    (MonoidalRightActionStruct.actionAssocIso
      (self := (MonoidalRightAction.ofCentralFunctor Type
        (Center.ofBraided Type)).toMonoidalRightActionStruct) m b b').hom
      (((y, y'), z) : (b × b') × m) = ((y', (y, z)) : b' × (b × m)) :=
  rfl

/-- The middle associator is natural in the module variable, over an arbitrary (not necessarily
braided) `H`: `Z b ⊴ (F a ⊴ g) ≫ mid = mid ≫ F a ⊴ (Z b ⊴ g)`.
Catalogue: rt-con-fl-bimodule-structure-d-hc-z. -/
theorem centralMiddleAssoc_naturality_mid {A B H D : Type*} [Category A] [MonoidalCategory A]
    [Category B] [MonoidalCategory B] [Category H] [MonoidalCategory H] [Category D]
    [MonoidalLeftAction H D] (F : A ⥤ H) (Z : B ⥤ Center H) (a : A) {m m' : D} (g : m ⟶ m')
    (b : B) :
    (Z.obj b).1 ⊴ₗ F.obj a ⊴ₗ g ≫ (centralMiddleAssoc D F Z a m' b).hom =
      (centralMiddleAssoc D F Z a m b).hom ≫ F.obj a ⊴ₗ (Z.obj b).1 ⊴ₗ g := by
  have h₁ : (Z.obj b).1 ⊴ₗ F.obj a ⊴ₗ g ≫ (αₗ (Z.obj b).1 (F.obj a) m').inv =
      (αₗ (Z.obj b).1 (F.obj a) m).inv ≫ ((Z.obj b).1 ⊗ F.obj a) ⊴ₗ g := by
    simp
  have h₂ : (F.obj a ⊗ (Z.obj b).1) ⊴ₗ g ≫ (αₗ (F.obj a) (Z.obj b).1 m').hom =
      (αₗ (F.obj a) (Z.obj b).1 m).hom ≫ F.obj a ⊴ₗ (Z.obj b).1 ⊴ₗ g := by
    simp
  simp only [centralMiddleAssoc, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  rw [reassoc_of% h₁, action_exchange_assoc, h₂]

/-- In the model `H = D = Type`, `F = 𝟭`, `Z = Center.ofBraided`, the middle associator
`b × (a × m) ≅ a × (b × m)` exchanges the two acting factors: `(y, (x, z)) ↦ (x, (y, z))`.
Catalogue: rt-con-fl-bimodule-structure-d-hc-z. -/
theorem centralMiddleAssoc_types_apply (a m b : Type) (x : a) (z : m) (y : b) :
    (centralMiddleAssoc Type (𝟭 Type) (Center.ofBraided Type) a m b).hom
      ((y, (x, z)) : b × (a × m)) = ((x, (y, z)) : a × (b × m)) :=
  rfl

/-- The bimodule structure `BimoduleAction.ofCentralFunctor` in the model `H = D = Type`, `F = 𝟭`,
`Z = Center.ofBraided`, read through the class projection `BimoduleAction.middleAssoc`:
`(a ⊙ₗ m) ⊙ᵣ b = b × (a × m) ≅ a × (b × m) = a ⊙ₗ (m ⊙ᵣ b)`, `(y, (x, z)) ↦ (x, (y, z))`.
Catalogue: rt-con-fl-bimodule-structure-d-hc-z. -/
theorem ofCentralFunctor_middleAssoc_types_apply (a m b : Type) (x : a) (z : m) (y : b) :
    letI := MonoidalLeftAction.ofMonoidalFunctor Type (𝟭 Type)
    letI := MonoidalRightAction.ofCentralFunctor Type (Center.ofBraided Type)
    (BimoduleAction.middleAssoc (B := Type)
      (self := BimoduleAction.ofCentralFunctor Type (𝟭 Type) (Center.ofBraided Type)) a m b).hom
      ((y, (x, z)) : b × (a × m)) =
      ((x, (y, z)) : a × (b × m)) :=
  rfl

/-- Degenerate case `a = 𝟙_ A` of the bimodule structure, in the model `H = D = Type`, `F = 𝟭`,
`Z = Center.ofBraided`: the middle associator at the unit followed by the left unitor
`(𝟙 ⊙ₗ m) ⊙ᵣ b ≅ 𝟙 ⊙ₗ (m ⊙ᵣ b) ≅ m ⊙ᵣ b` is `λₗ m ⊵ᵣ b`, `(y, (⋆, z)) ↦ (y, z)`.
Catalogue: rt-con-fl-bimodule-structure-d-hc-z. -/
theorem ofCentralFunctor_middleAssoc_unit_left_types_apply (m b : Type) (z : m) (y : b) :
    letI := MonoidalLeftAction.ofMonoidalFunctor Type (𝟭 Type)
    letI := MonoidalRightAction.ofCentralFunctor Type (Center.ofBraided Type)
    ((BimoduleAction.middleAssoc (B := Type)
      (self := BimoduleAction.ofCentralFunctor Type (𝟭 Type) (Center.ofBraided Type))
      (𝟙_ Type) m b).hom ≫
        (λₗ (MonoidalRightActionStruct.actionObj m b)).hom)
      ((y, (PUnit.unit, z)) : b × (PUnit × m)) = ((y, z) : b × m) :=
  rfl

/-- Degenerate case `b = 𝟙_ B` of the bimodule structure, in the model `H = D = Type`, `F = 𝟭`,
`Z = Center.ofBraided`: the middle associator at the unit followed by the right unitor
`(a ⊙ₗ m) ⊙ᵣ 𝟙 ≅ a ⊙ₗ (m ⊙ᵣ 𝟙) ≅ a ⊙ₗ m` sends `(⋆, (x, z))` to `(x, z)`.
Catalogue: rt-con-fl-bimodule-structure-d-hc-z. -/
theorem ofCentralFunctor_middleAssoc_unit_right_types_apply (a m : Type) (x : a) (z : m) :
    letI := MonoidalLeftAction.ofMonoidalFunctor Type (𝟭 Type)
    letI := MonoidalRightAction.ofCentralFunctor Type (Center.ofBraided Type)
    ((BimoduleAction.middleAssoc (B := Type)
      (self := BimoduleAction.ofCentralFunctor Type (𝟭 Type) (Center.ofBraided Type))
      a m (𝟙_ Type)).hom ≫
        a ⊴ₗ (MonoidalRightActionStruct.actionUnitIso m).hom)
      ((PUnit.unit, (x, z)) : PUnit × (a × m)) = ((x, z) : a × m) :=
  rfl

end CategoryTheory.MonoidalCategory
