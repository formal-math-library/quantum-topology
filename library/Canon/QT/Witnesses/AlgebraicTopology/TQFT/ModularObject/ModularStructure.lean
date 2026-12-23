/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Preadditive/Mat.lean
  Copyright (c) 2021 Kim Morrison. Authors: Kim Morrison
-/
import Canon.AlgebraicTopology.TQFT.ModularObject.ModularStructure
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Contraction
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

universe w

namespace QT.Witnesses.AlgebraicTopology.TQFT.ModularObject.ModularStructure

open CategoryTheory MonoidalCategory Limits Idempotents Bordism

section General

variable {C : Type*} [Category.{w} C] [Preadditive C] {D : Type*} [Category.{w} D]
  [Preadditive D] [HasFiniteBiproducts D]

attribute [local simp] biproduct.lift_desc in
/-- `Mat_.lift` without the constraint that the target live in the universe of the source. -/
@[simps]
def matLift (F : C ⥤ D) [F.Additive] : Mat_ C ⥤ D where
  obj X := ⨁ fun i => F.obj (X.X i)
  map f := biproduct.matrix fun i j => F.map (f i j)
  map_id X := by
    ext i j
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- `matLift F` is additive. -/
instance matLift_additive (F : C ⥤ D) [F.Additive] : (matLift F).Additive where
  map_add {X Y f g} := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    change (biproduct.ι _ i ≫ biproduct.matrix (fun i j => F.map (f i j + g i j))) ≫
      biproduct.π _ j =
      (biproduct.ι _ i ≫ (biproduct.matrix (fun i j => F.map (f i j)) +
        biproduct.matrix (fun i j => F.map (g i j)))) ≫ biproduct.π _ j
    rw [Category.assoc, Category.assoc, Preadditive.add_comp, Preadditive.comp_add,
      biproduct.matrix_π, biproduct.ι_desc, biproduct.matrix_π, biproduct.ι_desc,
      biproduct.matrix_π, biproduct.ι_desc, F.map_add]

/-- The biproduct over a one-point type. -/
def punitBiprodIso (Z : D) : (⨁ fun _ : PUnit.{1} => Z) ≅ Z where
  hom := biproduct.desc fun _ => 𝟙 Z
  inv := biproduct.lift fun _ => 𝟙 Z
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    cases i; cases j; simp
  inv_hom_id := by rw [biproduct.lift_desc]; simp

/-- `matLift F` restricts to `F` along the embedding. -/
def matLiftEmbeddingIso (F : C ⥤ D) [F.Additive] : Mat_.embedding C ⋙ matLift F ≅ F :=
  NatIso.ofComponents (fun X => punitBiprodIso (F.obj X)) (fun {X Y} f => by
    change biproduct.matrix (fun _ _ => F.map f) ≫ biproduct.desc (fun _ => 𝟙 (F.obj Y)) =
      biproduct.desc (fun _ => 𝟙 (F.obj X)) ≫ F.map f
    refine biproduct.hom_ext' _ _ fun i => ?_
    cases i
    simp only [biproduct.matrix_desc]
    erw [biproduct.ι_desc, biproduct.ι_desc_assoc, Category.id_comp]
    simp)

/-- `matLift F` is fully faithful when `F` is. -/
def matLiftFullyFaithful (F : C ⥤ D) [F.Additive] (hF : F.FullyFaithful) :
    (matLift F).FullyFaithful where
  preimage {X Y} g := fun i j => hF.preimage
    (biproduct.ι (fun i => F.obj (X.X i)) i ≫ g ≫ biproduct.π (fun j => F.obj (Y.X j)) j)
  map_preimage {X Y} g := by
    change biproduct.matrix _ = _
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, biproduct.matrix_π, biproduct.ι_desc,
      Functor.FullyFaithful.map_preimage]
    exact (Category.assoc _ _ _).symm
  preimage_map {X Y} f := by
    funext i j
    apply hF.map_injective
    rw [hF.map_preimage]
    change biproduct.ι _ i ≫ biproduct.matrix (fun i j => F.map (f i j)) ≫ biproduct.π _ j = _
    rw [biproduct.matrix_π, biproduct.ι_desc]

variable (k : Type*) [Field k] [Linear k C] [Linear k D]

/-- `matLift F` is `k`-linear when `F` is. -/
instance matLift_linear (F : C ⥤ D) [F.Additive] [F.Linear k] : (matLift F).Linear k where
  map_smul {X Y} f r := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    change (biproduct.ι _ i ≫ biproduct.matrix (fun i j => F.map (r • f i j))) ≫
      biproduct.π _ j =
      (biproduct.ι _ i ≫ (r • biproduct.matrix (fun i j => F.map (f i j)))) ≫ biproduct.π _ j
    rw [Category.assoc, Category.assoc, Linear.smul_comp, Linear.comp_smul, biproduct.matrix_π,
      biproduct.ι_desc, biproduct.matrix_π, biproduct.ι_desc, F.map_smul]

end General

section Karoubi

variable {C : Type*} [Category.{w} C] [Preadditive C] {D : Type*} [Category.{w} D]
  [Preadditive D] [IsIdempotentComplete D]

/-- `functorExtension₂` of a fully faithful functor is fully faithful. -/
def ext₂FullyFaithful (G : C ⥤ D) (hG : G.FullyFaithful) :
    ((functorExtension₂ C D).obj G).FullyFaithful where
  preimage {P Q} g := ⟨hG.preimage g.f, hG.map_injective (by
    rw [G.map_comp, G.map_comp]; erw [hG.map_preimage]; exact g.comm)⟩
  map_preimage {P Q} g := Karoubi.hom_ext _ _ (hG.map_preimage g.f)
  preimage_map {P Q} f := Karoubi.hom_ext _ _ (hG.preimage_map f.f)

/-- `functorExtension` of a fully faithful functor is fully faithful. -/
def extFullyFaithful (G : C ⥤ D) (hG : G.FullyFaithful) :
    ((functorExtension C D).obj G).FullyFaithful :=
  (ext₂FullyFaithful G hG).comp (toKaroubiEquivalence D).fullyFaithfulInverse

/-- The extension restricts to `G` along `toKaroubi`. -/
def extIso (G : C ⥤ D) : toKaroubi C ⋙ (functorExtension C D).obj G ≅ G :=
  Functor.isoWhiskerRight ((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app G)
      (toKaroubiEquivalence D).inverse ≪≫
    Functor.isoWhiskerLeft G (toKaroubiEquivalence D).unitIso.symm ≪≫ Functor.rightUnitor _

/-- `functorExtension` of an additive functor is additive. -/
instance ext_additive (G : C ⥤ D) [G.Additive] : ((functorExtension C D).obj G).Additive := by
  have : ((functorExtension₂ C D).obj G).Additive :=
    ⟨fun {_ _ f g} => Karoubi.hom_ext _ _ (G.map_add (f := f.f) (g := g.f))⟩
  show ((functorExtension₂ C D).obj G ⋙ (toKaroubiEquivalence D).inverse).Additive
  infer_instance

variable (k : Type*) [Field k] [Linear k C] [Linear k D]

open scoped CategoryTheory.Idempotents.Karoubi

/-- `toKaroubi` is `k`-linear. -/
instance toKaroubi_linear : (toKaroubi D).Linear k where
  map_smul _ _ := Karoubi.hom_ext _ _ rfl

/-- `functorExtension₂` of a `k`-linear functor is `k`-linear. -/
instance ext₂_linear (G : C ⥤ D) [G.Linear k] : ((functorExtension₂ C D).obj G).Linear k where
  map_smul f r := Karoubi.hom_ext _ _ (Functor.Linear.map_smul f.f r)

/-- `functorExtension` of a `k`-linear functor is `k`-linear. -/
instance ext_linear (G : C ⥤ D) [G.Linear k] : ((functorExtension C D).obj G).Linear k := by
  have : (toKaroubiEquivalence D).functor.Linear k := toKaroubi_linear k
  show ((functorExtension₂ C D).obj G ⋙ (toKaroubiEquivalence D).inverse).Linear k
  infer_instance

end Karoubi

section Phi

variable {k : Type w} [Field k] (M : ModularData.{w, w + 1} k)
  {F : (cauchyTensor k M.S.carrier M.S.carrier).carrier ⥤
    (cauchyTensor k M.S.carrier M.S.carrier).carrier} {G : M.S.carrier ⥤ M.S.carrier}

/-- (25) then (31) is the identity when the two adjunctions of `Z(pants) ⊣ Z(copants)` have
mutually inverse units and counits. -/
theorem phi_comp_phiInv (e : F ⋙ tensorLift k _ ≅ tensorLift k _ ⋙ G)
    (h₁ : ∀ X, M.mulCopants.counit.app X ≫ M.copantsMul.unit.app X = 𝟙 _)
    (h₂ : ∀ X, M.mulCopants.unit.app X ≫ M.copantsMul.counit.app X = 𝟙 _) :
    M.phi e ≫ M.phiInv e = 𝟙 _ := by
  ext X
  simp only [ModularData.phi, ModularData.phiInv, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_map, NatTrans.id_app, Category.assoc]
  have a : M.copants.map (G.map (M.mulCopants.counit.app X)) ≫
      M.copants.map (G.map (M.copantsMul.unit.app X)) = 𝟙 _ := by
    rw [← M.copants.map_comp, ← G.map_comp, h₁]; simp
  have b : M.copants.map (e.hom.app (M.copants.obj X)) ≫
      M.copants.map (e.inv.app (M.copants.obj X)) = 𝟙 _ := by
    rw [← M.copants.map_comp, Iso.hom_inv_id_app]; simp
  rw [reassoc_of% a, reassoc_of% b, h₂]
  rfl

/-- (31) then (25) is the identity under the same hypotheses, read the other way round. -/
theorem phiInv_comp_phi (e : F ⋙ tensorLift k _ ≅ tensorLift k _ ⋙ G)
    (h₁ : ∀ X, M.copantsMul.unit.app X ≫ M.mulCopants.counit.app X = 𝟙 _)
    (h₂ : ∀ X, M.copantsMul.counit.app X ≫ M.mulCopants.unit.app X = 𝟙 _) :
    M.phiInv e ≫ M.phi e = 𝟙 _ := by
  ext X
  simp only [ModularData.phi, ModularData.phiInv, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_map, NatTrans.id_app, Category.assoc]
  have c := h₂ ((M.copants ⋙ F).obj X)
  have d : M.copants.map (e.inv.app (M.copants.obj X)) ≫
      M.copants.map (e.hom.app (M.copants.obj X)) = 𝟙 _ := by
    rw [← M.copants.map_comp, Iso.inv_hom_id_app]; simp
  rw [← Category.assoc (M.copantsMul.counit.app ((M.copants ⋙ F).obj X)), c, Category.id_comp,
    reassoc_of% d, ← M.copants.map_comp, ← G.map_comp, h₁]
  simp

end Phi

section Vect

variable (k : Type w) [Field k]

/-- The trivial twist on `FGModuleCat k`, a balanced structure since the braiding is symmetric. -/
instance balancedFG : BalancedCategory (FGModuleCat.{w} k) where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by simp

/-- `FGModuleCat k` is Cauchy complete: it is abelian. -/
instance cauchyFG : IsCauchyComplete (FGModuleCat.{w} k) :=
  { toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
    toIsIdempotentComplete := inferInstance }

omit [Field k] in
/-- Scalars act on `End (𝟙_ (FGModuleCat k))` by multiplication. -/
theorem smul_id_unit_apply [Field k] (c x : k) :
    (c • 𝟙 (𝟙_ (FGModuleCat.{w} k))).hom.hom x = c * x := rfl

/-- `Z(cup)` on the point, `c ↦ c • 𝟙`, is fully faithful on `FGModuleCat k`. -/
def unitFunctorFullyFaithful : (tensorUnitFunctor k (FGModuleCat.{w} k)).FullyFaithful where
  preimage {X Y} g := (g.hom.hom (1 : k) : k)
  map_preimage {X Y} g := by
    ext
    change ((show k from g.hom.hom (1 : k)) • 𝟙 (𝟙_ (FGModuleCat.{w} k))).hom.hom 1 = _
    rw [smul_id_unit_apply]; exact mul_one _
  preimage_map {X Y} c := by
    change ((c : k) • 𝟙 (𝟙_ (FGModuleCat.{w} k))).hom.hom 1 = c
    rw [smul_id_unit_apply]; exact mul_one _

open scoped CategoryTheory.Idempotents.Karoubi


/-- `Z(cup) : Vect_k ⥤ FGModuleCat k`, the extension of `c ↦ c • 𝟙` to the Cauchy completion. -/
def unitL : (unitCategory k).carrier ⥤ FGModuleCat.{w} k :=
  (functorExtension (Mat_ (SingleObj k)) (FGModuleCat.{w} k)).obj
    (matLift (tensorUnitFunctor k (FGModuleCat.{w} k)))

/-- `Z(cup)` is additive. -/
instance : (unitL k).Additive := ext_additive _

/-- `Z(cup)` is `k`-linear. -/
instance : (unitL k).Linear k := by
  show ((functorExtension (Mat_ (SingleObj k)) (FGModuleCat.{w} k)).obj
    (matLift (tensorUnitFunctor k (FGModuleCat.{w} k)))).Linear k
  infer_instance

/-- `Z(cup)` is fully faithful. -/
def unitLFullyFaithful : (unitL k).FullyFaithful :=
  extFullyFaithful _ (matLiftFullyFaithful _ (unitFunctorFullyFaithful k))

omit [Field k] in
/-- Evaluation of a finite sum of morphisms of `FGModuleCat k`. -/
theorem fg_sum_apply [Field k] {V W : FGModuleCat.{w} k} {ι : Type*} (s : Finset ι)
    (f : ι → (V ⟶ W)) (v : V) : (∑ j ∈ s, f j).hom.hom v = ∑ j ∈ s, (f j).hom.hom v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- A basis of `V` exhibits `V` as the biproduct of `dim V` copies of `𝟙_`. -/
def basisBicone (V : FGModuleCat.{w} k) :
    Bicone (fun _ : Fin (Module.finrank k V) => 𝟙_ (FGModuleCat.{w} k)) where
  pt := V
  π i := ObjectProperty.homMk (ModuleCat.ofHom ((Module.finBasis k V).coord i))
  ι i := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k V
    (Module.finBasis k V i)))
  ι_π i j := by
    ext
    by_cases h : i = j
    · subst h
      simp
    · rw [dif_neg h]
      simp [h]

/-- The basis bicone is a biproduct. -/
def basisBiconeIsBilimit (V : FGModuleCat.{w} k) : (basisBicone k V).IsBilimit :=
  isBilimitOfTotal _ (by
    ext v
    refine (fg_sum_apply k (V := V) (W := V) Finset.univ
      (fun j => (basisBicone k V).π j ≫ (basisBicone k V).ι j) v).trans ?_
    change ∑ x, (Module.finBasis k V).repr v x • Module.finBasis k V x = v
    exact (Module.finBasis k V).sum_repr v)

instance : (unitL k).EssSurj where
  mem_essImage V := ⟨(toKaroubi _).obj ⟨Fin (Module.finrank k V), fun _ => SingleObj.star k⟩,
    ⟨(extIso _).app _ ≪≫ (biproduct.uniqueUpToIso _ (basisBiconeIsBilimit k V)).symm⟩⟩

/-- `Z(cup)` agrees with `c ↦ c • 𝟙` on the point. -/
def unitInclIso : cauchyCompletion.incl k (SingleObj k) ⋙ unitL k ≅
    tensorUnitFunctor k (FGModuleCat.{w} k) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (Mat_.embedding _) (extIso _) ≪≫
    matLiftEmbeddingIso _

/-- `Z(cup)` is an equivalence. -/
instance : (unitL k).IsEquivalence where
  faithful := (unitLFullyFaithful k).faithful
  full := (unitLFullyFaithful k).full

/-- Morphisms of `FGModuleCat k` are linear maps. -/
def homEquiv (V W : FGModuleCat.{w} k) : (V ⟶ W) ≃ₗ[k] (V →ₗ[k] W) where
  toFun f := f.hom.hom
  invFun g := ObjectProperty.homMk (ModuleCat.ofHom g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The map of `tensorPure` on `FGModuleCat k`, as a linear equivalence
`Hom(V, V') ⊗ Hom(W, W') ≃ Hom(V ⊗ W, V' ⊗ W')`. -/
def tensorPureEquiv (X Y : LinearTensor k (FGModuleCat.{w} k) (FGModuleCat.{w} k)) :
    (X ⟶ Y) ≃ₗ[k] ((tensorPure k (FGModuleCat.{w} k)).obj X ⟶
      (tensorPure k (FGModuleCat.{w} k)).obj Y) :=
  TensorProduct.congr (homEquiv k _ _) (homEquiv k _ _) ≪≫ₗ
    homTensorHomEquiv k X.fst X.snd Y.fst Y.snd ≪≫ₗ
      (homEquiv k (X.fst ⊗ X.snd) (Y.fst ⊗ Y.snd)).symm

theorem tensorPure_map_eq (X Y : LinearTensor k (FGModuleCat.{w} k) (FGModuleCat.{w} k))
    (f : X ⟶ Y) : (tensorPure k (FGModuleCat.{w} k)).map f = tensorPureEquiv k X Y f := by
  induction f using TensorProduct.induction_on with
  | zero => exact (Functor.map_zero _ _ _).trans (map_zero _).symm
  | add f g hf hg => rw [Functor.map_add, hf, hg, map_add]
  | tmul a b =>
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change (a.hom ⊗ₘ b.hom).hom (x ⊗ₜ y) =
      (homTensorHomEquiv k X.fst X.snd Y.fst Y.snd (a.hom.hom ⊗ₜ b.hom.hom)) (x ⊗ₜ y)
    rw [homTensorHomEquiv_apply, ModuleCat.hom_tensorHom]
    simp
    exact TensorProduct.map_tmul _ _ _ _

/-- `Z(pants)` on pure objects is fully faithful on `FGModuleCat k`. -/
def tensorPureFullyFaithful : (tensorPure k (FGModuleCat.{w} k)).FullyFaithful where
  preimage {X Y} g := (tensorPureEquiv k X Y).symm g
  map_preimage {X Y} g := by rw [tensorPure_map_eq, LinearEquiv.apply_symm_apply]
  preimage_map {X Y} f := by rw [tensorPure_map_eq, LinearEquiv.symm_apply_apply]

/-- `Z(pants)` on pure objects is `k`-linear. -/
instance : (tensorPure k (FGModuleCat.{w} k)).Linear k where
  map_smul {X Y} f r := by
    rw [tensorPure_map_eq, tensorPure_map_eq, map_smul]

/-- `Z(pants)` is `k`-linear. -/
instance : (tensorLift k (FGModuleCat.{w} k)).Linear k := by
  show ((functorExtension (Mat_ (LinearTensor k (FGModuleCat.{w} k) (FGModuleCat.{w} k)))
    (FGModuleCat.{w} k)).obj (matLift (tensorPure k (FGModuleCat.{w} k)))).Linear k
  infer_instance

/-- `Z(pants)` is fully faithful. -/
def tensorLiftFullyFaithful : (tensorLift k (FGModuleCat.{w} k)).FullyFaithful :=
  extFullyFaithful _ (matLiftFullyFaithful _ (tensorPureFullyFaithful k))

/-- `Z(pants)` is an equivalence. -/
instance : (tensorLift k (FGModuleCat.{w} k)).IsEquivalence where
  faithful := (tensorLiftFullyFaithful k).faithful
  full := (tensorLiftFullyFaithful k).full
  essSurj := ⟨fun V => ⟨cauchyTensor.pure k V (𝟙_ _),
    ⟨(cauchyCompletion.liftIso k _ (tensorPure k _)).app ⟨V, 𝟙_ _⟩ ≪≫ ρ_ V⟩⟩⟩

/-- The equivalence `Z(pants)` is additive. -/
instance : (tensorLift k (FGModuleCat.{w} k)).asEquivalence.functor.Additive :=
  inferInstanceAs (tensorLift k (FGModuleCat.{w} k)).Additive

/-- The equivalence `Z(pants)` is `k`-linear. -/
instance : (tensorLift k (FGModuleCat.{w} k)).asEquivalence.functor.Linear k :=
  inferInstanceAs ((tensorLift k (FGModuleCat.{w} k)).Linear k)

/-- The equivalence `Z(cup)` is additive. -/
instance : (unitL k).asEquivalence.functor.Additive := inferInstanceAs (unitL k).Additive

/-- The equivalence `Z(cup)` is `k`-linear. -/
instance : (unitL k).asEquivalence.functor.Linear k := inferInstanceAs ((unitL k).Linear k)

/-- `S = FGModuleCat k` as an object of `2Vect_k`. -/
def vectS : CauchyCompleteLinCat.{w, w, w + 1} k where
  carrier := FGModuleCat.{w} k

/-- The modular data of `Vect_k`: `Z(point) = FGModuleCat k` with the trivial twist,
`Z(copants)`, `Z(cap)` the inverses of the equivalences `Z(pants)`, `Z(cup)`. -/
def vectData : ModularData.{w, w + 1} k where
  S := vectS k
  monoidal := inferInstanceAs (MonoidalCategory (FGModuleCat.{w} k))
  monoidalPreadditive := inferInstanceAs (MonoidalPreadditive (FGModuleCat.{w} k))
  monoidalLinear := inferInstanceAs (MonoidalLinear k (FGModuleCat.{w} k))
  braided := inferInstanceAs (BraidedCategory (FGModuleCat.{w} k))
  balanced := balancedFG k
  copants := (tensorLift k (FGModuleCat.{w} k)).asEquivalence.inverse
  cap := (unitL k).asEquivalence.inverse
  unit := unitL k
  unitIso := unitInclIso k
  copantsAdditive :=
    (inferInstance : (tensorLift k (FGModuleCat.{w} k)).asEquivalence.inverse.Additive)
  copantsLinear :=
    (inferInstance : (tensorLift k (FGModuleCat.{w} k)).asEquivalence.inverse.Linear k)
  capAdditive := (inferInstance : (unitL k).asEquivalence.inverse.Additive)
  capLinear := (inferInstance : (unitL k).asEquivalence.inverse.Linear k)
  unitAdditive := (inferInstance : (unitL k).Additive)
  unitLinear := (inferInstance : (unitL k).Linear k)
  mulCopants := (tensorLift k (FGModuleCat.{w} k)).asEquivalence.toAdjunction
  copantsMul := (tensorLift k (FGModuleCat.{w} k)).asEquivalence.symm.toAdjunction
  unitCap := (unitL k).asEquivalence.toAdjunction
  capUnit := (unitL k).asEquivalence.symm.toAdjunction

/-- The twist of `Vect_k` is trivial. -/
theorem vectData_twist_hom : (vectData k).twist.hom = 𝟙 _ := by
  ext X; exact Category.id_comp (𝟙 (show FGModuleCat.{w} k from X))

/-- The inverse twist of `Vect_k` is trivial. -/
theorem vectData_twist_inv : (vectData k).twist.inv = 𝟙 _ := by
  ext X; exact Category.id_comp (𝟙 (show FGModuleCat.{w} k from X))

/-- `µ† ; µ = 1` for `Vect_k`. -/
theorem vectData_pmu : (vectData k).pmu = 𝟙 _ := by
  ext X
  exact (unitL k).asEquivalence.counitIso.inv_hom_id_app (show FGModuleCat.{w} k from X)

/-- `𝟙 ⊗̂ 𝟙 = 𝟙` on `C ⊗̂ D`. -/
theorem endo_id {C : Type*} [Category.{w} C] [Preadditive C] [Linear k C] {D : Type*}
    [Category.{w} D] [Preadditive D] [Linear k D] :
    cauchyTensor.endo k (𝟙 (𝟭 C)) (𝟙 (𝟭 D)) = 𝟙 _ := by
  unfold cauchyTensor.endo cauchyCompletion.centralExt
  refine Eq.trans (congrArg (functorExtension₂ (Mat_ (LinearTensor k C D))
    (Mat_ (LinearTensor k C D))).map ?_) ((functorExtension₂ _ _).map_id (𝟭 _))
  ext M i j
  dsimp only [NatTrans.id_app, Functor.id_obj]
  exact Category.comp_id (𝟙 M i j)

/-- The handle with `𝟙` on both legs is the identity for `Vect_k`. -/
theorem vectData_handle_id (A : (vectData k).S.carrier) :
    (vectData k).handle (𝟙 _) (𝟙 _) A = 𝟙 A := by
  unfold ModularData.handle
  rw [endo_id, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact (tensorLift k (FGModuleCat.{w} k)).asEquivalence.counitIso.inv_hom_id_app
    (show FGModuleCat.{w} k from A)

/-- The modular structure of `Vect_k` (`vect 1`): the modular data `vectData` with the relations
(25)–(26)/(31)–(32), (27), (35), (36), all following from `Z(pants)`, `Z(cup)` being equivalences
and the twist being trivial. -/
def vect : ModularStructure.{w, w + 1} k where
  toModularData := vectData k
  phiL_phiInv A := phi_comp_phiInv _ _
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.counitIso.hom_inv_id_app
      (show FGModuleCat.{w} k from X))
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.unitIso.hom_inv_id_app X)
  phiInv_phiL A := phiInv_comp_phi _ _
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.counitIso.inv_hom_id_app
      (show FGModuleCat.{w} k from X))
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.unitIso.inv_hom_id_app X)
  phiR_phiInv B := phi_comp_phiInv _ _
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.counitIso.hom_inv_id_app
      (show FGModuleCat.{w} k from X))
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.unitIso.hom_inv_id_app X)
  phiInv_phiR B := phiInv_comp_phi _ _
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.counitIso.inv_hom_id_app
      (show FGModuleCat.{w} k from X))
    (fun X => (tensorLift k (FGModuleCat.{w} k)).asEquivalence.unitIso.inv_hom_id_app X)
  ribbon A B := by
    change (vectData k).cap.map (𝟙 A ▷ B) = (vectData k).cap.map (A ◁ 𝟙 B)
    rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id]
  pivotal := by
    rw [vectData_pmu, vectData_handle_id]; exact (vectData k).cap.map_id _
  pivotal' := by
    rw [vectData_pmu, vectData_handle_id]; exact (vectData k).cap.map_id _
  modular A := by
    rw [vectData_twist_hom, vectData_twist_inv, vectData_handle_id, vectData_pmu]; rfl
  modular' A := by
    rw [vectData_twist_hom, vectData_twist_inv, vectData_handle_id, vectData_pmu]; rfl

/-- `Vect_k` is anomaly-free: `vect` is BDSV's `vect 1`. -/
theorem vect_isAnomalyFree : (vect k).IsAnomalyFree := by
  intro V
  rw [show (vect k).twist = (vectData k).twist from rfl, vectData_twist_hom]
  erw [vectData_handle_id]
  exact (vectData k).cap.map_id _

end Vect

/-- The modular data of `Vect_ℂ`: `S = FGModuleCat ℂ`, trivial twist, `Z(copants)`, `Z(cap)` the
inverses of the equivalences `Z(pants) : S ⊗̂ S ≌ S`, `Z(cup) : Vect_ℂ ≌ S`.
See more: BDSV, §5, unnumbered (p. 31, prose); the trivial modular category `Vect`.
Catalogue: qt-def-modular-structure-in-2vect-k. -/
def vectDataComplex : ModularData.{0, 1} ℂ := vectData ℂ

/-- The modular structure of `Vect_ℂ` (BDSV's `vect 1`), anomaly-free by
`vectComplex_isAnomalyFree`.
See more: BDSV, §5, unnumbered (p. 31, prose); the trivial modular category `Vect`.
Catalogue: qt-def-modular-structure-in-2vect-k. -/
def vectComplex : ModularStructure.{0, 1} ℂ := vect ℂ

/-- `Vect_ℂ` is anomaly-free. -/
theorem vectComplex_isAnomalyFree : vectComplex.IsAnomalyFree := vect_isAnomalyFree ℂ

end QT.Witnesses.AlgebraicTopology.TQFT.ModularObject.ModularStructure
