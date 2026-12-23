/-
Induced modules over the algebra of functions on a group.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber
import Canon.Lemmas.TensorCat.EquivariantObject
import Canon.Published2.Induction
import Canon.TensorCat.Gauging.RepEmbedding
import Mathlib.Tactic.Group

/-!
# Induced modules over the algebra of functions on a group

Let a finite group `G` act on a linear monoidal category `C`. The algebra of functions on `G` is an
algebra in the equivariantization of `C`, and the sum of the translates `T_g X` of an object `X` of
`C` is a module over it. In this way `C` is recovered from its equivariantization.

## Main definitions

* `Published2.DeEquivariantization.inducedModule he X`: the module induced from `X`.
* `Published2.DeEquivariantization.inducedFunctor he`: the functor from `C` to the modules.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat MonObj
open scoped Obj

universe w v u

noncomputable section

namespace Published2.DeEquivariantization

section Diagonal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
  {J : Type w} {P Q : J → C} [HasBiproduct P] [HasBiproduct Q] {A : C}

/-- The action of `A` on a direct sum that is given on the summand `P j` by the morphism `v j` from
`A` to the unit object. -/
def diagonalAction (P : J → C) [HasBiproduct P] (v : J → (A ⟶ 𝟙_ C)) : A ⊗ ⨁ P ⟶ ⨁ P :=
  biproduct.lift fun j => (v j ⊗ₘ biproduct.π P j) ≫ (λ_ (P j)).hom

private theorem diagonalAction_π (v : J → (A ⟶ 𝟙_ C)) (j : J) :
    diagonalAction P v ≫ biproduct.π P j = (v j ⊗ₘ biproduct.π P j) ≫ (λ_ (P j)).hom :=
  biproduct.lift_π _ _

private theorem one_diagonalAction {v : J → (A ⟶ 𝟙_ C)} {e : 𝟙_ C ⟶ A}
    (he : ∀ j, e ≫ v j = 𝟙 _) : e ▷ (⨁ P) ≫ diagonalAction P v = (λ_ (⨁ P)).hom := by
  refine biproduct.hom_ext _ _ fun j => ?_
  rw [Category.assoc, diagonalAction_π, MonoidalCategory.tensorHom_def, Category.assoc,
    ← comp_whiskerRight_assoc, he, id_whiskerRight, Category.id_comp, leftUnitor_naturality]

private theorem mul_diagonalAction {v : J → (A ⟶ 𝟙_ C)} {m : A ⊗ A ⟶ A}
    (hm : ∀ j, m ≫ v j = (v j ⊗ₘ v j) ≫ (λ_ _).hom) :
    m ▷ (⨁ P) ≫ diagonalAction P v =
      (α_ A A (⨁ P)).hom ≫ A ◁ diagonalAction P v ≫ diagonalAction P v := by
  refine biproduct.hom_ext _ _ fun j => ?_
  simp only [Category.assoc, diagonalAction_π]
  rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, hm,
    tensorHom_comp_tensorHom_assoc, diagonalAction_π, Category.id_comp, Category.id_comp,
    ← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft, Category.assoc, Category.assoc,
    ← associator_naturality_assoc, leftUnitor_naturality, leftUnitor_tensor_hom, Category.assoc,
    Iso.hom_inv_id_assoc]

private theorem map_diagonalAction {v : J → (A ⟶ 𝟙_ C)} (σ : Equiv.Perm J) (H : C ⥤ C) [H.Monoidal]
    {a : H.obj A ⟶ A} {s : H.obj (⨁ P) ⟶ ⨁ P} {c : ∀ j, H.obj (P j) ⟶ P (σ j)}
    (hs : ∀ j, s ≫ biproduct.π P (σ j) = H.map (biproduct.π P j) ≫ c j)
    (ha : ∀ j, a ≫ v (σ j) = H.map (v j) ≫ Functor.OplaxMonoidal.η H) :
    H.map (diagonalAction P v) ≫ s =
      (Functor.OplaxMonoidal.δ H A (⨁ P) ≫ (a ⊗ₘ s)) ≫ diagonalAction P v := by
  refine biproduct.hom_ext _ _ fun j => ?_
  obtain ⟨j, rfl⟩ := σ.surjective j
  rw [Category.assoc, hs, ← Functor.map_comp_assoc, diagonalAction_π, Category.assoc,
    Category.assoc, diagonalAction_π, tensorHom_comp_tensorHom_assoc, ha, hs,
    ← tensorHom_comp_tensorHom_assoc, Functor.OplaxMonoidal.δ_natural_assoc,
    MonoidalCategory.tensorHom_def (Functor.OplaxMonoidal.η H), Category.assoc,
    leftUnitor_naturality, Functor.OplaxMonoidal.left_unitality_hom_assoc, Functor.map_comp_assoc]

private theorem diagonalAction_naturality (v : J → (A ⟶ 𝟙_ C)) (q : ∀ j, P j ⟶ Q j) :
    diagonalAction P v ≫ biproduct.map q = A ◁ biproduct.map q ≫ diagonalAction Q v := by
  refine biproduct.hom_ext _ _ fun j => ?_
  rw [Category.assoc, Category.assoc, biproduct.map_π, ← Category.assoc, diagonalAction_π,
    diagonalAction_π, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, biproduct.map_π,
    Category.id_comp, Category.assoc, ← leftUnitor_naturality, tensorHom_comp_whiskerLeft_assoc]

end Diagonal

private theorem structureIso_π {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
    [Preadditive C] [HasFiniteBiproducts C] (T : CategoryGroupAction G C) (X : C) (h g : G) :
    (Induction.structureIso T X h).hom ≫ biproduct.π (fun g => (T.F g).obj X) (h * g) =
      (T.F h).map (biproduct.π (fun g => (T.F g).obj X) g) ≫ (T.γ h g).hom.app X := by
  refine Induction.hom_ext_map fun j => ?_
  rw [reassoc_of% Induction.map_ι_structureIso, ← Functor.map_comp_assoc]
  obtain rfl | hj := eq_or_ne j g
  · simp
  · simp [biproduct.ι_π_ne _ hj, biproduct.ι_π_ne _ fun e => hj (mul_left_cancel e)]

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G]

/-- The value of a function on `G` at the element `g`. -/
def eval (k : Type w) [Field k] {G : Type w} [Group G] [Finite G] (g : G) :
    (Rep.FinDim.regularAlgebraMon k G).X.obj.V →ₗ[k] k :=
  (LinearMap.proj g : (G → k) →ₗ[k] k)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {a : GroupAction G C} {F : Rep.FinDim k G ⥤ Equivariant a} [F.Monoidal]
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia F e)

/-- The evaluation of functions at the element `g`, as a morphism of `C` from the algebra of
functions on `G` to the unit object: for each function `f`, it sends the element `e f` of the
algebra to the scalar `f g`. -/
def value (g : G) : (F.obj (Rep.FinDim.regularAlgebraMon k G).X).obj ⟶ 𝟙_ C :=
  (Equiv.ofBijective _ (he.2.1 (Rep.FinDim.regularAlgebraMon k G).X (𝟙_ C))).symm
    ((LinearMap.toSpanSingleton k (𝟙_ C ⟶ 𝟙_ C) (𝟙 (𝟙_ C))).comp (eval k g))

/-- The evaluation at `g` of the element of the algebra that belongs to a function. -/
theorem comp_value (g : G) (f : (Rep.FinDim.regularAlgebraMon k G).X.obj.V) :
    e (Rep.FinDim.regularAlgebraMon k G).X f ≫ value he g = eval k g f • 𝟙 (𝟙_ C) :=
  LinearMap.congr_fun ((Equiv.ofBijective _ (he.2.1 (Rep.FinDim.regularAlgebraMon k G).X
    (𝟙_ C))).apply_symm_apply _) f

private theorem one_comp_value (g : G) :
    (η[F.obj (Rep.FinDim.regularAlgebraMon k G).X]).1 ≫ value he g = 𝟙 (𝟙_ C) := by
  have h := congrArg (· ≫ value he g) (he.1 _ _ η[(Rep.FinDim.regularAlgebraMon k G).X] (1 : k))
  rw [he.2.2.2.1] at h
  refine h.symm.trans ((comp_value he g _).trans ?_)
  change (1 : k) • _ = _
  rw [one_smul]

private theorem mul_comp_value (g : G) :
    (μ[F.obj (Rep.FinDim.regularAlgebraMon k G).X]).1 ≫ value he g =
      (value he g ⊗ₘ value he g) ≫ (λ_ _).hom := by
  let A := (Rep.FinDim.regularAlgebraMon k G).X
  have hμ : (Functor.LaxMonoidal.μ F A A).1 ≫ (Functor.OplaxMonoidal.δ F A A).1 = 𝟙 _ :=
    congrArg Subtype.val (Functor.Monoidal.μ_δ F A A)
  have h0 (f g : 𝟙_ C ⟶ 𝟙_ C) : (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom = f ≫ g := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
      rightUnitor_naturality_assoc, unitors_inv_equal, Iso.inv_hom_id_assoc]
  have h : (F.map μ[A]).1 ≫ value he g =
      (Functor.OplaxMonoidal.δ F A A).1 ≫ (value he g ⊗ₘ value he g) ≫ (λ_ _).hom := by
    refine (he.2.1 (A ⊗ A) _).1 (TensorProduct.ext' fun x y => ?_)
    change e (A ⊗ A) (x ⊗ₜ y) ≫ _ ≫ _ = e (A ⊗ A) (x ⊗ₜ y) ≫ _ ≫ _ ≫ _
    have h1 := congrArg (· ≫ value he g) (he.1 _ _ μ[A] (x ⊗ₜ y))
    refine ((Category.assoc _ _ _).symm.trans h1.symm).trans ((comp_value he g _).trans ?_)
    rw [he.2.2.2.2, Category.assoc, Category.assoc, reassoc_of% hμ, tensorHom_comp_tensorHom_assoc,
      comp_value, comp_value, h0, Linear.comp_smul, Linear.smul_comp, smul_smul,
      Category.comp_id, mul_comm]
    rfl
  have h2 : (μ[F.obj A]).1 ≫ value he g =
      (Functor.LaxMonoidal.μ F A A).1 ≫ (F.map μ[A]).1 ≫ value he g := Category.assoc _ _ _
  rw [h2, h, reassoc_of% hμ]

variable [∀ g, (a.F g).Linear k]

private theorem u_comp_value (h g : G) :
    ((F.obj (Rep.FinDim.regularAlgebraMon k G).X).u h).hom ≫ value he (h * g) =
      (a.F h).map (value he g) ≫ Functor.OplaxMonoidal.η (a.F h) := by
  let A := (Rep.FinDim.regularAlgebraMon k G).X
  rw [← cancel_epi ((F.obj A).u h).inv, Iso.inv_hom_id_assoc]
  refine (he.2.1 A _).1 (LinearMap.ext fun f => ?_)
  change e A f ≫ value he (h * g) = e A f ≫ _ ≫ _ ≫ _
  obtain ⟨f, rfl⟩ : ∃ f', A.obj.ρ h f' = f := ⟨A.obj.ρ h⁻¹ f, A.obj.ρ.self_inv_apply h f⟩
  have h1 : eval k (h * g) (A.obj.ρ h f) = eval k g f :=
    congrArg (f : G → k) (by group)
  rw [comp_value, h1, ← he.2.2.1 A h f, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc, comp_value, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
  simp

variable [HasFiniteBiproducts C]

/-- The **induced module** of an object `X` of `C`, a module over the algebra of functions on `G` in
the equivariantization of `C`. Its equivariant object is the sum of the translates `T_g X` with the
isomorphisms that permute them, and a function `f` acts on `T_g X` as the multiplication by `f g`.

The finite group `G` acts on the linear monoidal category `C`. The functor `F` with the maps `e` is
`V ↦ V ⊗ 𝟙` from the representations of `G` to the equivariantization, and the algebra of functions
is the image of the regular algebra.

See more: dgno-braided-fusion-i p.35
See more: dgno-braided-fusion-i p.41 -/
def inducedModule (X : C) :
    Mod (Equivariant a) (F.mapMon.obj (Rep.FinDim.regularAlgebraMon k G)).X where
  X := (EquivariantObject.equivalenceEquivariant a).inverse.obj
    (Induction.obj a.toCategoryGroupAction X)
  mod :=
    { smul := ⟨diagonalAction (fun g => (a.F g).obj X) (value he), fun h =>
        map_diagonalAction (Equiv.mulLeft h) (a.F h) (structureIso_π a.toCategoryGroupAction X h)
          (u_comp_value he h)⟩
      one_smul := Equivariant.hom_ext (one_diagonalAction (one_comp_value he))
      mul_smul := Equivariant.hom_ext (mul_diagonalAction (mul_comp_value he)) }

/-- The functor from a linear monoidal category `C` with an action of a finite group `G` to the
modules over the algebra of functions on `G` in the equivariantization of `C`. It sends an object to
its induced module and a morphism to the sum of its translates. When idempotents split in `C`, it is
an equivalence from `C` to the de-equivariantization of its equivariantization.

See more: dgno-braided-fusion-i p.35
See more: dgno-braided-fusion-i p.41 -/
def inducedFunctor :
    C ⥤ Mod (Equivariant a) (F.mapMon.obj (Rep.FinDim.regularAlgebraMon k G)).X where
  obj := inducedModule he
  map f := Mod.Hom.mk' ((EquivariantObject.equivalenceEquivariant a).inverse.map
    ((Induction.functor a.toCategoryGroupAction).map f))
      (Equivariant.hom_ext (diagonalAction_naturality (value he) fun g => (a.F g).map f))
  map_id X := Mod.hom_ext _ _ ((Induction.functor a.toCategoryGroupAction ⋙
    (EquivariantObject.equivalenceEquivariant a).inverse).map_id X)
  map_comp f f' := Mod.hom_ext _ _ ((Induction.functor a.toCategoryGroupAction ⋙
    (EquivariantObject.equivalenceEquivariant a).inverse).map_comp f f')

end Published2.DeEquivariantization
