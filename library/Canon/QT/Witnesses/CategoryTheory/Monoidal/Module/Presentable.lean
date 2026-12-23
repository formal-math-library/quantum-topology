import Canon.CategoryTheory.Monoidal.Module.Presentable
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe w v u

open CategoryTheory Limits MonoidalCategory Opposite Cardinal Pr
  MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

namespace QT.Witnesses.CategoryTheory.Monoidal.Module.Presentable

section Helpers

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The regular `(C, C)`-bimodule action on `C`, middle associativity the associator. -/
@[reducible]
def regularBimoduleAction : BimoduleAction C C C where
  middleAssoc a m b := α_ a m b
  middleAssoc_naturality_left f m b := by simp
  middleAssoc_naturality_mid a m _ g b := by simp
  middleAssoc_naturality_right a m _ _ h := by simp
  pentagon_left a a' m b := by simp
  pentagon_right a m b b' := by simp
  triangle_left m b := by simp
  triangle_right a m := by simp

/-- `− ⊗ V` is left `C`-linear, lineator `(α_ a m V)⁻¹`. -/
@[reducible]
def tensorRightLeftLinear (V : C) : (tensorRight V).LeftLinear C where
  μₗ a m := (α_ a m V).inv
  δₗ a m := (α_ a m V).hom
  μₗ_naturality_left f m := by simp
  μₗ_naturality_right a m m' f := by simp
  μₗ_associativity a a' m := by simp
  μₗ_unitality m := by simp
  δₗ_naturality_left f m := by simp
  δₗ_naturality_right a m m' f := by simp
  δₗ_associativity a a' m := by simp
  δₗ_unitality_inv m := by simp
  μₗ_comp_δₗ a m := by simp
  δₗ_comp_μₗ a m := by simp

/-- `V ⊗ −` is right `C`-linear, lineator `α_ V m b`. -/
@[reducible]
def tensorLeftRightLinear (V : C) : (tensorLeft V).RightLinear C where
  μᵣ m c := (α_ V m c).hom
  δᵣ m c := (α_ V m c).inv
  μᵣ_naturality_right m c c' f := by simp
  μᵣ_naturality_left f c := by simp
  μᵣ_associativity m c c' := by simp
  μᵣ_unitality m := by simp
  δᵣ_naturality_right m c c' f := by simp
  δᵣ_naturality_left f c := by simp
  δᵣ_associativity m c c' := by simp
  δᵣ_unitality_inv m := by simp
  μᵣ_comp_δᵣ m c := by simp
  δᵣ_comp_μᵣ m c := by simp

variable [BraidedCategory C]

/-- In a braided category `− ⊗ V` is right `C`-linear, lineator
`(m ⊗ V) ⊗ d ≅ m ⊗ (V ⊗ d) ≅ m ⊗ (d ⊗ V) ≅ (m ⊗ d) ⊗ V` through the braiding `β_{V,d}`. -/
@[reducible]
def tensorRightRightLinear (V : C) : (tensorRight V).RightLinear C where
  μᵣ m d := (α_ m V d).hom ≫ m ◁ (β_ V d).hom ≫ (α_ m d V).inv
  δᵣ m d := (α_ m d V).hom ≫ m ◁ (β_ V d).inv ≫ (α_ m V d).inv
  μᵣ_naturality_right m c c' f := by
    change (m ⊗ V) ◁ f ≫ (α_ m V c').hom ≫ m ◁ (β_ V c').hom ≫ (α_ m c' V).inv =
      ((α_ m V c).hom ≫ m ◁ (β_ V c).hom ≫ (α_ m c V).inv) ≫ (m ◁ f) ▷ V
    simp only [Category.assoc]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc,
      associator_inv_naturality_middle]
  μᵣ_naturality_left {d d'} f c := by
    change (f ▷ V) ▷ c ≫ (α_ d' V c).hom ≫ d' ◁ (β_ V c).hom ≫ (α_ d' c V).inv =
      ((α_ d V c).hom ≫ d ◁ (β_ V c).hom ≫ (α_ d c V).inv) ≫ (f ▷ c) ▷ V
    simp only [Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left]
  μᵣ_associativity m c c' := by
    change ((α_ m V (c ⊗ c')).hom ≫ m ◁ (β_ V (c ⊗ c')).hom ≫ (α_ m (c ⊗ c') V).inv) ≫
        (α_ m c c').inv ▷ V =
      (α_ (m ⊗ V) c c').inv ≫ ((α_ m V c).hom ≫ m ◁ (β_ V c).hom ≫ (α_ m c V).inv) ▷ c' ≫
        ((α_ (m ⊗ c) V c').hom ≫ (m ⊗ c) ◁ (β_ V c').hom ≫ (α_ (m ⊗ c) c' V).inv)
    rw [BraidedCategory.braiding_tensor_right_hom]
    monoidal
  μᵣ_unitality m := by
    change (ρ_ (m ⊗ V)).hom =
      ((α_ m V (𝟙_ C)).hom ≫ m ◁ (β_ V (𝟙_ C)).hom ≫ (α_ m (𝟙_ C) V).inv) ≫ (ρ_ m).hom ▷ V
    rw [braiding_tensorUnit_right]
    monoidal
  δᵣ_naturality_right m c c' f := by
    change (m ◁ f) ▷ V ≫ ((α_ m c' V).hom ≫ m ◁ (β_ V c').inv ≫ (α_ m V c').inv) =
      ((α_ m c V).hom ≫ m ◁ (β_ V c).inv ≫ (α_ m V c).inv) ≫ (m ⊗ V) ◁ f
    simp only [Category.assoc]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      BraidedCategory.braiding_inv_naturality_left, whiskerLeft_comp_assoc,
      associator_inv_naturality_right]
  δᵣ_naturality_left {d d'} f c := by
    change (f ▷ c) ▷ V ≫ ((α_ d' c V).hom ≫ d' ◁ (β_ V c).inv ≫ (α_ d' V c).inv) =
      ((α_ d c V).hom ≫ d ◁ (β_ V c).inv ≫ (α_ d V c).inv) ≫ (f ▷ V) ▷ c
    simp only [Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left]
  δᵣ_associativity m c c' := by
    change ((α_ m (c ⊗ c') V).hom ≫ m ◁ (β_ V (c ⊗ c')).inv ≫ (α_ m V (c ⊗ c')).inv) ≫
        (α_ (m ⊗ V) c c').inv =
      (α_ m c c').inv ▷ V ≫
        ((α_ (m ⊗ c) c' V).hom ≫ (m ⊗ c) ◁ (β_ V c').inv ≫ (α_ (m ⊗ c) V c').inv) ≫
          ((α_ m c V).hom ≫ m ◁ (β_ V c).inv ≫ (α_ m V c).inv) ▷ c'
    rw [BraidedCategory.braiding_tensor_right_inv]
    monoidal
  δᵣ_unitality_inv m := by
    change (ρ_ (m ⊗ V)).inv =
      (ρ_ m).inv ▷ V ≫ ((α_ m (𝟙_ C) V).hom ≫ m ◁ (β_ V (𝟙_ C)).inv ≫ (α_ m V (𝟙_ C)).inv)
    rw [braiding_inv_tensorUnit_right]
    monoidal
  μᵣ_comp_δᵣ m c := by simp
  δᵣ_comp_μᵣ m c := by simp

end Helpers

section Self

variable {k : Type w} [CommRing k] (A : Pr.{w, v, u} k) [MonoidalCategory A]
  [IsTensorCategory k A]

/-- A tensor category is a left module category over itself. -/
theorem isLeftModuleCategory_self : IsLeftModuleCategory k A A :=
  ⟨IsTensorCategory.isBilinearCocontinuous_tensor⟩

/-- A tensor category is a right module category over itself. -/
theorem isRightModuleCategory_self : IsRightModuleCategory k A A :=
  ⟨IsTensorCategory.isBilinearCocontinuous_tensor⟩

attribute [local instance] isLeftModuleCategory_self isRightModuleCategory_self

/-- `⊗ : A ⊠ A ⟶ A`, balanced by the associator `(m ⊗ a) ⊗ n ≅ m ⊗ (a ⊗ n)`. -/
@[simps]
def selfBalanced : BalancedFunctor A A A A where
  functor := curriedTensor A
  isBilinearCocontinuous := IsTensorCategory.isBilinearCocontinuous_tensor
  balancing m a n := α_ m a n
  naturality_left f a n := by simp
  naturality_mid m a a' g n := by simp
  naturality_right m a n n' h := by simp
  balancing_assoc m a a' n := by simp
  balancing_unit m n := by simp

section Descend

variable {A} {E : Pr.{w, v, u} k} {F F' : A ⟶ E}
  (η : (precomp (selfBalanced A).functor E).obj F ⟶ (precomp (selfBalanced A).functor E).obj F')

/-- The component `η_{x, n} : F(x ⊗ n) ⟶ F'(x ⊗ n)`. -/
def comp (x n : A) : F.functor.obj (x ⊗ n) ⟶ F'.functor.obj (x ⊗ n) :=
  (η.app x).app n

/-- Naturality of `η` in the first variable. -/
@[reassoc]
theorem comp_naturality_left {x y : A} (f : x ⟶ y) (n : A) :
    F.functor.map (f ▷ n) ≫ comp η y n = comp η x n ≫ F'.functor.map (f ▷ n) :=
  congrArg (fun t => NatTrans.app t n) (η.naturality f)

/-- Naturality of `η` in the second variable. -/
@[reassoc]
theorem comp_naturality_right (x : A) {n n' : A} (g : n ⟶ n') :
    F.functor.map (x ◁ g) ≫ comp η x n' = comp η x n ≫ F'.functor.map (x ◁ g) :=
  (η.app x).naturality g

/-- A balanced transformation between `F ∘ ⊗` and `F' ∘ ⊗` descends to `F ⟶ F'`:
`θ_x = F(ρ⁻¹) ≫ η_{x, 𝟙} ≫ F'(ρ)`. -/
@[simps]
def descendNatTrans : F.functor ⟶ F'.functor where
  app x := F.functor.map (ρ_ x).inv ≫ comp η x (𝟙_ A) ≫ F'.functor.map (ρ_ x).hom
  naturality x y f := by
    simp only [Category.assoc]
    rw [← F.functor.map_comp_assoc, rightUnitor_inv_naturality, F.functor.map_comp_assoc,
      comp_naturality_left_assoc, ← F'.functor.map_comp, ← F'.functor.map_comp,
      rightUnitor_naturality]

/-- `F ∘ ⊗ ⟶ F' ∘ ⊗` balanced descends uniquely to `F ⟶ F'`. -/
theorem existsUnique_descend
    (hη : IsBalancedNatTrans A η (fun m a n => F.functor.mapIso ((selfBalanced A).balancing m a n))
      (fun m a n => F'.functor.mapIso ((selfBalanced A).balancing m a n))) :
    ∃! θ : F ⟶ F', (precomp (selfBalanced A).functor E).map θ = η := by
  refine ⟨descendNatTrans η, ?_, fun θ hθ => ?_⟩
  · ext m n
    have hb : F.functor.map (α_ m n (𝟙_ A)).hom ≫ comp η m (n ⊗ 𝟙_ A) =
        comp η (m ⊗ n) (𝟙_ A) ≫ F'.functor.map (α_ m n (𝟙_ A)).hom := hη m n (𝟙_ A)
    change (descendNatTrans η).app (m ⊗ n) = comp η m n
    have hc : comp η (m ⊗ n) (𝟙_ A) =
        F.functor.map (α_ m n (𝟙_ A)).hom ≫ comp η m (n ⊗ 𝟙_ A) ≫
          F'.functor.map (α_ m n (𝟙_ A)).inv := by
      rw [reassoc_of% hb, ← F'.functor.map_comp, Iso.hom_inv_id, F'.functor.map_id,
        Category.comp_id]
    rw [descendNatTrans_app, hc, rightUnitor_tensor_inv, rightUnitor_tensor_hom]
    simp only [Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]
    rw [← comp_naturality_right, ← F.functor.map_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, F.functor.map_id, Category.id_comp]
  · have hx (x : A) : θ.app (x ⊗ 𝟙_ A) = comp η x (𝟙_ A) :=
      congrArg (fun t => NatTrans.app (NatTrans.app t x) (𝟙_ A)) hθ
    refine NatTrans.ext (funext fun x => ?_)
    rw [descendNatTrans_app, ← hx]
    rw [θ.naturality_assoc, ← F'.functor.map_comp, Iso.inv_hom_id, F'.functor.map_id,
      Category.comp_id]

end Descend

section Ascend

variable {A} {E : Pr.{w, v, u} k} (G : BalancedFunctor A A A E)

/-- The descent `x ↦ G(x, 𝟙)` of a balanced `G : A ⊠ A ⟶ E`. -/
def descendHom : A ⟶ E where
  functor := G.functor.flip.obj (𝟙_ A)
  additive := (G.isBilinearCocontinuous.2 (𝟙_ A)).fst
  linear := (G.isBilinearCocontinuous.2 (𝟙_ A)).snd.1
  preservesColimits := (G.isBilinearCocontinuous.2 (𝟙_ A)).snd.2

/-- `G(m ⊗ n, 𝟙) ≅ G(m, n ⊗ 𝟙) ≅ G(m, n)`, by the balancing and the right unitor. -/
def descendIso : (precomp (selfBalanced A).functor E).obj (descendHom G) ≅ G.functor :=
  NatIso.ofComponents
    (fun m => NatIso.ofComponents
      (fun n => G.balancing m n (𝟙_ A) ≪≫ (G.functor.obj m).mapIso (ρ_ n))
      (fun {n n'} h => by
        change (G.functor.map (m ◁ h)).app (𝟙_ A) ≫ (G.balancing m n' (𝟙_ A)).hom ≫
            (G.functor.obj m).map (ρ_ n').hom =
          ((G.balancing m n (𝟙_ A)).hom ≫ (G.functor.obj m).map (ρ_ n).hom) ≫
            (G.functor.obj m).map h
        have hM : (G.functor.map (m ◁ h)).app (𝟙_ A) ≫ (G.balancing m n' (𝟙_ A)).hom =
            (G.balancing m n (𝟙_ A)).hom ≫ (G.functor.obj m).map (h ▷ 𝟙_ A) :=
          G.naturality_mid m h (𝟙_ A)
        rw [reassoc_of% hM, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          rightUnitor_naturality]))
    (fun {m m'} f => by
      ext n
      change (G.functor.map (f ▷ n)).app (𝟙_ A) ≫ (G.balancing m' n (𝟙_ A)).hom ≫
          (G.functor.obj m').map (ρ_ n).hom =
        ((G.balancing m n (𝟙_ A)).hom ≫ (G.functor.obj m).map (ρ_ n).hom) ≫
          (G.functor.map f).app n
      have hL : (G.functor.map (f ▷ n)).app (𝟙_ A) ≫ (G.balancing m' n (𝟙_ A)).hom =
          (G.balancing m n (𝟙_ A)).hom ≫ (G.functor.map f).app (n ⊗ 𝟙_ A) :=
        G.naturality_left f n (𝟙_ A)
      rw [reassoc_of% hL, Category.assoc, NatTrans.naturality]
      rfl)

/-- `descendIso` intertwines the associator balancing of `ι` with that of `G`. -/
theorem isBalancedNatTrans_descendIso :
    IsBalancedNatTrans A (descendIso G).hom
      (fun m a n => (descendHom G).functor.mapIso ((selfBalanced A).balancing m a n))
      G.balancing := by
  intro m a n
  change (G.functor.map (α_ m a n).hom).app (𝟙_ A) ≫ (G.balancing m (a ⊗ n) (𝟙_ A)).hom ≫
      (G.functor.obj m).map (ρ_ (a ⊗ n)).hom =
    ((G.balancing (m ⊗ a) n (𝟙_ A)).hom ≫ (G.functor.obj (m ⊗ a)).map (ρ_ n).hom) ≫
      (G.balancing m a n).hom
  have hA : (G.balancing m (a ⊗ n) (𝟙_ A)).hom ≫ (G.functor.obj m).map (α_ a n (𝟙_ A)).hom =
      (G.functor.map (α_ m a n).inv).app (𝟙_ A) ≫ (G.balancing (m ⊗ a) n (𝟙_ A)).hom ≫
        (G.balancing m a (n ⊗ 𝟙_ A)).hom :=
    G.balancing_assoc m a n (𝟙_ A)
  have hR : (G.functor.obj (m ⊗ a)).map (ρ_ n).hom ≫ (G.balancing m a n).hom =
      (G.balancing m a (n ⊗ 𝟙_ A)).hom ≫ (G.functor.obj m).map (a ◁ (ρ_ n).hom) :=
    G.naturality_right m a (ρ_ n).hom
  have hA' : (G.balancing (m ⊗ a) n (𝟙_ A)).hom ≫ (G.balancing m a (n ⊗ 𝟙_ A)).hom =
      (G.functor.map (α_ m a n).hom).app (𝟙_ A) ≫ (G.balancing m (a ⊗ n) (𝟙_ A)).hom ≫
        (G.functor.obj m).map (α_ a n (𝟙_ A)).hom := by
    rw [hA, ← NatTrans.comp_app_assoc, ← G.functor.map_comp, Iso.hom_inv_id,
      G.functor.map_id, NatTrans.id_app, Category.id_comp]
  rw [Category.assoc, hR, reassoc_of% hA', rightUnitor_tensor_hom, Functor.map_comp]

end Ascend

/-- `A ⊠_A A = A`, with `ι(m, n) = m ⊗ n` balanced by the associator. -/
def selfRelativeTensor : RelativeDeligneKellyTensor A A A where
  pt := A
  ι := selfBalanced A
  existsUnique_hom _ _ _ η hη := existsUnique_descend η hη
  exists_iso _ G := ⟨descendHom G, descendIso G, isBalancedNatTrans_descendIso G⟩

end Self

section Vect

attribute [local instance] fact_isRegular_aleph0

/-- `Hom(ℚ, -)` is the forgetful functor of `ModuleCat ℚ`. -/
def coyonedaSelfIsoForget :
    coyoneda.obj (op (ModuleCat.of ℚ ℚ)) ≅ forget (ModuleCat.{0} ℚ) :=
  NatIso.ofComponents fun M => Equiv.toIso
    { toFun := fun f => f.hom 1
      invFun := fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ M x)
      left_inv := fun f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        simp
      right_inv := fun x => by simp }

/-- `ℚ` is a finitely presentable object of `ModuleCat ℚ`. -/
theorem isFinitelyPresentable_self : IsFinitelyPresentable.{0} (ModuleCat.of ℚ ℚ) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso coyonedaSelfIsoForget.symm⟩

/-- `ℚ` is a strong generator of `ModuleCat ℚ`. -/
theorem isStrongGenerator_self :
    (ObjectProperty.ofObj fun _ : Unit => ModuleCat.of ℚ ℚ).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g h => ?_, fun X Y i _ hi => ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext fun x => ?_
    have := h _ ⟨()⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x))
    simpa using congrArg (fun φ => φ.hom 1) this
  · have hinj : Function.Injective i.hom := (ModuleCat.mono_iff_injective i).1 inferInstance
    have hsurj : Function.Surjective i.hom := fun y => by
      obtain ⟨f, hf⟩ := hi _ ⟨()⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ Y y))
      exact ⟨f.hom 1, by simpa using congrArg (fun φ => φ.hom 1) hf⟩
    exact (ConcreteCategory.isIso_iff_bijective i).2 ⟨hinj, hsurj⟩

/-- `Vect_ℚ` is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_vect :
    IsLocallyFinitelyPresentable.{0} (ModuleCat.{0} ℚ) := by
  rw [IsLocallyFinitelyPresentable, IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨_, inferInstance, isStrongGenerator_self, ?_⟩
  rintro _ ⟨⟨⟩⟩
  exact isFinitelyPresentable_self

/-- `Vect_ℚ` is locally presentable. -/
theorem isLocallyPresentable_vect : IsLocallyPresentable.{0} (ModuleCat.{0} ℚ) :=
  ⟨ℵ₀, inferInstance, isLocallyFinitelyPresentable_vect⟩

/-- `Vect_ℚ = ModuleCat ℚ` as an object of `Pr ℚ`. -/
noncomputable def vectPr : Pr.{0, 0, 1} ℚ :=
  @Pr.mk ℚ _ (ModuleCat.{0} ℚ) _ _ _ isLocallyPresentable_vect

/-- The monoidal structure of `vectPr`, the tensor product of `ModuleCat ℚ`. -/
noncomputable instance : MonoidalCategory vectPr :=
  inferInstanceAs (MonoidalCategory (ModuleCat.{0} ℚ))

/-- The symmetry of `vectPr`, that of `ModuleCat ℚ`. -/
noncomputable instance : BraidedCategory vectPr :=
  inferInstanceAs (BraidedCategory (ModuleCat.{0} ℚ))

/-- `X ⊗ -` is cocontinuous on `Vect_ℚ` (left adjoint to `Hom(X, -)`). -/
instance preservesColimits_tensorLeft (X : ModuleCat.{0} ℚ) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  (ihom.adjunction X).leftAdjoint_preservesColimits

/-- `- ⊗ Y` is cocontinuous on `Vect_ℚ`. -/
instance preservesColimits_tensorRight (Y : ModuleCat.{0} ℚ) :
    PreservesColimitsOfSize.{0, 0} (tensorRight Y) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)

/-- `Vect_ℚ = ModuleCat ℚ` with its usual tensor product of vector spaces is a tensor category in
`Pr ℚ`: `⊗` is `ℚ`-linear and cocontinuous in each variable (BJS Definition 2.18; `Vect_k` is
the unit of `Pr k` and the basic tensor category). -/
instance vectIsTensorCategory : IsTensorCategory ℚ vectPr where
  isBilinearCocontinuous_tensor :=
    ⟨fun (X : ModuleCat.{0} ℚ) => ⟨(inferInstance : (tensorLeft X).Additive),
        (inferInstance : (tensorLeft X).Linear ℚ), preservesColimits_tensorLeft X⟩,
      fun (Y : ModuleCat.{0} ℚ) => ⟨(inferInstance : (tensorRight Y).Additive),
        (inferInstance : (tensorRight Y).Linear ℚ), preservesColimits_tensorRight Y⟩⟩

/-- `Vect_ℚ`, acting on itself by `⊗` on the left, is a left module category over the tensor
category `Vect_ℚ` (BJS Definition 2.22; the regular module category). -/
theorem vectIsLeftModuleCategory : IsLeftModuleCategory ℚ vectPr vectPr :=
  isLeftModuleCategory_self vectPr

/-- `Vect_ℚ`, acting on itself by `⊗` on the right, is a right module category over the tensor
category `Vect_ℚ` (BJS Definition 2.22; the regular module category). -/
theorem vectIsRightModuleCategory : IsRightModuleCategory ℚ vectPr vectPr :=
  isRightModuleCategory_self vectPr

attribute [local instance] vectIsLeftModuleCategory vectIsRightModuleCategory

/-- `Vect_ℚ` is a `Vect_ℚ`-`Vect_ℚ`-bimodule action on itself, by left and right `⊗`, middle
associativity the associator `(a ⊗ m) ⊗ b ≅ a ⊗ (m ⊗ b)` (EGNO Example 7.1.8 / DSPS 2.2.6: a
tensor category is a bimodule over itself). -/
@[reducible]
noncomputable def moduleCatBimoduleAction :
    BimoduleAction (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) :=
  regularBimoduleAction

/-- `Vect_ℚ` is a `Vect_ℚ`-`Vect_ℚ`-bimodule category in `Pr ℚ`: the regular bimodule, middle
associativity the associator (BJS Definition 2.23, DSPS Definition 2.2.6). -/
@[reducible]
noncomputable def vectBimoduleCategory : BimoduleCategory vectPr vectPr vectPr where
  toIsLeftModuleCategory := vectIsLeftModuleCategory
  toIsRightModuleCategory := vectIsRightModuleCategory
  toBimoduleAction := regularBimoduleAction

attribute [local instance] vectBimoduleCategory

/-- `ℚ²` as an object of `Vect_ℚ`. -/
noncomputable abbrev qTwo : vectPr := ModuleCat.of ℚ (Fin 2 → ℚ)

/-- `− ⊗ V : Vect_ℚ ⟶ Vect_ℚ` as a 1-morphism of `Pr ℚ`. -/
noncomputable def tensorRightHom (V : vectPr) : vectPr ⟶ vectPr where
  functor := tensorRight V
  additive := ((IsTensorCategory.isBilinearCocontinuous_tensor (k := ℚ) (A := vectPr)).2 V).fst
  linear := ((IsTensorCategory.isBilinearCocontinuous_tensor (k := ℚ) (A := vectPr)).2 V).snd.1
  preservesColimits :=
    ((IsTensorCategory.isBilinearCocontinuous_tensor (k := ℚ) (A := vectPr)).2 V).snd.2

/-- `V ⊗ − : Vect_ℚ ⟶ Vect_ℚ` as a 1-morphism of `Pr ℚ`. -/
noncomputable def tensorLeftHom (V : vectPr) : vectPr ⟶ vectPr where
  functor := tensorLeft V
  additive := ((IsTensorCategory.isBilinearCocontinuous_tensor (k := ℚ) (A := vectPr)).1 V).fst
  linear := ((IsTensorCategory.isBilinearCocontinuous_tensor (k := ℚ) (A := vectPr)).1 V).snd.1
  preservesColimits :=
    ((IsTensorCategory.isBilinearCocontinuous_tensor (k := ℚ) (A := vectPr)).1 V).snd.2

/-- `− ⊗ ℚ² : Vect_ℚ ⟶ Vect_ℚ` is a left `Vect_ℚ`-module functor of the regular left module, with
lineator `a ⊗ (m ⊗ ℚ²) ≅ (a ⊗ m) ⊗ ℚ²` the inverse associator (BJS Definition 2.24). -/
noncomputable def tensorRightLeftModuleFunctor : LeftModuleFunctor vectPr vectPr vectPr where
  toHom := tensorRightHom qTwo
  leftLinear := tensorRightLeftLinear qTwo

/-- `ℚ² ⊗ − : Vect_ℚ ⟶ Vect_ℚ` is a right `Vect_ℚ`-module functor of the regular right module,
with lineator `(ℚ² ⊗ m) ⊗ b ≅ ℚ² ⊗ (m ⊗ b)` the associator (BJS Definition 2.24). -/
noncomputable def tensorLeftRightModuleFunctor : RightModuleFunctor vectPr vectPr vectPr where
  toHom := tensorLeftHom qTwo
  rightLinear := tensorLeftRightLinear qTwo

/-- `− ⊗ ℚ²` is a `Vect_ℚ`-`Vect_ℚ`-bimodule endofunctor of the regular bimodule `Vect_ℚ`: left
lineator the inverse associator, right lineator through the symmetry `β_{ℚ², b}`, compatible with
the middle associativity (BJS Definition 2.24). -/
noncomputable def tensorRightBimoduleFunctor :
    BimoduleFunctor vectPr vectPr vectPr vectPr where
  toLeftModuleFunctor := tensorRightLeftModuleFunctor
  rightLinear := tensorRightRightLinear qTwo
  μ_middleAssoc c m d := by
    change (α_ c m qTwo).inv ▷ d ≫
        ((α_ (c ⊗ m) qTwo d).hom ≫ (c ⊗ m) ◁ (β_ qTwo d).hom ≫ (α_ (c ⊗ m) d qTwo).inv) ≫
          (α_ c m d).hom ▷ qTwo =
      (α_ c (m ⊗ qTwo) d).hom ≫
        c ◁ ((α_ m qTwo d).hom ≫ m ◁ (β_ qTwo d).hom ≫ (α_ m d qTwo).inv) ≫
          (α_ c (m ⊗ d) qTwo).inv
    monoidal

/-- The tensor product `⊗ : Vect_ℚ ⊠ Vect_ℚ ⟶ Vect_ℚ`, `(V, W) ↦ V ⊗ W`, is `Vect_ℚ`-balanced for
the regular right and left modules, balancing the associator `(V ⊗ U) ⊗ W ≅ V ⊗ (U ⊗ W)` (BJS
Definition 2.25; the universal balanced functor of the regular modules). -/
noncomputable def vectBalancedFunctor : BalancedFunctor vectPr vectPr vectPr vectPr :=
  selfBalanced vectPr

/-- `Vect_ℚ ⊠_{Vect_ℚ} Vect_ℚ = Vect_ℚ`: the relative Deligne–Kelly tensor product of the regular
right and left `Vect_ℚ`-modules is `Vect_ℚ`, with `ι(V, W) = V ⊗ W` balanced by the associator
(BJS Definition 2.26; `A ⊠_A A ≃ A`). -/
noncomputable def vectRelativeTensor : RelativeDeligneKellyTensor vectPr vectPr vectPr :=
  selfRelativeTensor vectPr

end Vect

end QT.Witnesses.CategoryTheory.Monoidal.Module.Presentable
