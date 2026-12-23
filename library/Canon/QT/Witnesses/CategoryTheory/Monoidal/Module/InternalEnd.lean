import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic


universe w v u

open CategoryTheory Limits MonoidalCategory Opposite Cardinal Pr
  MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

namespace QT.Witnesses.CategoryTheory.Monoidal.Module.InternalEnd


section Self

variable {k : Type w} [CommRing k] (A : Pr.{w, v, u} k) [MonoidalCategory A]
  [IsTensorCategory k A]

theorem isLeftModuleCategory_self : IsLeftModuleCategory k A A :=
  ⟨IsTensorCategory.isBilinearCocontinuous_tensor⟩

theorem isRightModuleCategory_self : IsRightModuleCategory k A A :=
  ⟨IsTensorCategory.isBilinearCocontinuous_tensor⟩

attribute [local instance] isLeftModuleCategory_self isRightModuleCategory_self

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

def comp (x n : A) : F.functor.obj (x ⊗ n) ⟶ F'.functor.obj (x ⊗ n) :=
  (η.app x).app n

@[reassoc]
theorem comp_naturality_left {x y : A} (f : x ⟶ y) (n : A) :
    F.functor.map (f ▷ n) ≫ comp η y n = comp η x n ≫ F'.functor.map (f ▷ n) :=
  congrArg (fun t => NatTrans.app t n) (η.naturality f)

@[reassoc]
theorem comp_naturality_right (x : A) {n n' : A} (g : n ⟶ n') :
    F.functor.map (x ◁ g) ≫ comp η x n' = comp η x n ≫ F'.functor.map (x ◁ g) :=
  (η.app x).naturality g

@[simps]
def descendNatTrans : F.functor ⟶ F'.functor where
  app x := F.functor.map (ρ_ x).inv ≫ comp η x (𝟙_ A) ≫ F'.functor.map (ρ_ x).hom
  naturality x y f := by
    simp only [Category.assoc]
    rw [← F.functor.map_comp_assoc, rightUnitor_inv_naturality, F.functor.map_comp_assoc,
      comp_naturality_left_assoc, ← F'.functor.map_comp, ← F'.functor.map_comp,
      rightUnitor_naturality]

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

def descendHom : A ⟶ E where
  functor := G.functor.flip.obj (𝟙_ A)
  additive := (G.isBilinearCocontinuous.2 (𝟙_ A)).fst
  linear := (G.isBilinearCocontinuous.2 (𝟙_ A)).snd.1
  preservesColimits := (G.isBilinearCocontinuous.2 (𝟙_ A)).snd.2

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

def selfRelativeTensor : RelativeDeligneKellyTensor A A A where
  pt := A
  ι := selfBalanced A
  existsUnique_hom _ _ _ η hη := existsUnique_descend η hη
  exists_iso _ G := ⟨descendHom G, descendIso G, isBalancedNatTrans_descendIso G⟩

@[reducible]
def leftLinearTensorRight (n : A) : ((curriedTensor A).flip.obj n).LeftLinear A where
  μₗ a m := (α_ a m n).inv
  δₗ a m := (α_ a m n).hom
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

@[reducible]
def rightLinearTensorLeft (m : A) : ((curriedTensor A).obj m).RightLinear A where
  μᵣ n a := (α_ m n a).hom
  δᵣ n a := (α_ m n a).inv
  μᵣ_naturality_left f a := by simp
  μᵣ_naturality_right n a a' f := by simp
  μᵣ_associativity n a a' := by simp
  μᵣ_unitality n := by simp
  δᵣ_naturality_left f a := by simp
  δᵣ_naturality_right n a a' f := by simp
  δᵣ_associativity n a a' := by simp
  δᵣ_unitality_inv n := by simp
  μᵣ_comp_δᵣ n a := by simp
  δᵣ_comp_μᵣ n a := by simp

def tensorLeftHom (m : A) : A ⟶ A where
  functor := (curriedTensor A).obj m
  additive := ((IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).1 m).fst
  linear := ((IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).1 m).snd.1
  preservesColimits :=
    ((IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).1 m).snd.2

def tensorRightHom (n : A) : A ⟶ A where
  functor := (curriedTensor A).flip.obj n
  additive := ((IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).2 n).fst
  linear := ((IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).2 n).snd.1
  preservesColimits :=
    ((IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).2 n).snd.2

def tensorLeftHomFunctor : A ⥤ (A ⟶ A) where
  obj m := tensorLeftHom A m
  map f := (curriedTensor A).map f
  map_id m := (curriedTensor A).map_id m
  map_comp f g := (curriedTensor A).map_comp f g

def tensorRightHomFunctor : A ⥤ (A ⟶ A) where
  obj n := tensorRightHom A n
  map g := (curriedTensor A).flip.map g
  map_id n := (curriedTensor A).flip.map_id n
  map_comp f g := (curriedTensor A).flip.map_comp f g

open MonoidalLeftAction MonoidalRightAction Functor.LaxLeftLinear Functor.LaxRightLinear in
theorem zigLineator_app_ι {M N : Pr.{w, v, u} k} [MonoidalLeftAction A M]
    [IsLeftModuleCategory k A M] [MonoidalRightAction A N] [IsRightModuleCategory k A N]
    (T : RelativeDeligneKellyTensor A N M) (ev : M ⥤ N ⥤ A)
    [∀ n : N, (ev.flip.obj n).LeftLinear A] [∀ m : M, (ev.obj m).RightLinear A]
    (hnat : ∀ (a : A) (m : M) {n n' : N} (f : n ⟶ n'),
      a ⊴ₗ (ev.obj m).map f ≫ μₗ (ev.flip.obj n') a m =
        μₗ (ev.flip.obj n) a m ≫ (ev.obj (a ⊙ₗ m)).map f)
    (hmid : ∀ (a : A) (m : M) (n : N) (b : A),
      μₗ (ev.flip.obj n) a m ⊵ᵣ b ≫ μᵣ (ev.obj (a ⊙ₗ m)) n b =
        (α_ a ((ev.obj m).obj n) b).hom ≫ a ⊴ₗ μᵣ (ev.obj m) n b ≫ μₗ (ev.flip.obj (n ⊙ᵣ b)) a m)
    (Z : M ⥤ (T.pt ⟶ M))
    (Zι : Z ⋙ precomp T.ι.functor M ≅
      ev ⋙ (Functor.whiskeringRight N A (M ⥤ M)).obj (MonoidalLeftAction.curriedAction A M))
    (hZ : ∀ m : M, IsBalancedNatTrans A (Zι.app m).hom
      (fun n b m' => (Z.obj m).functor.mapIso (T.ι.balancing n b m'))
      (fun n b m' => (MonoidalLeftAction.actionRight A m').mapIso
        (Functor.RightLinear.μᵣIso (ev.obj m) n b).symm ≪≫ αₗ ((ev.obj m).obj n) b m'))
    (a : A) (m : M) (n : N) (m' : M) :
    NatTrans.app (zigLineator A T ev hnat hmid Z Zι hZ a m) ((T.ι.functor.obj n).obj m') =
      a ⊴ₗ (((Zι.app m).app n).app m').hom ≫ ((zigLineatorι A ev hnat a m).app n).app m' ≫
        (((Zι.app (a ⊙ₗ m)).app n).app m').inv := by
  have h : (precomp T.ι.functor M).map (zigLineator A T ev hnat hmid Z Zι hZ a m) =
      Functor.whiskerRight (Zι.app m).hom
          ((Functor.whiskeringRight M M M).obj ((MonoidalLeftAction.curriedAction A M).obj a)) ≫
        zigLineatorι A ev hnat a m ≫ (Zι.app (a ⊙ₗ m)).inv := by
    delta zigLineator
    exact Exists.choose_spec (p := fun θ => (precomp T.ι.functor M).map θ = _) _
  exact NatTrans.congr_app (NatTrans.congr_app h n) m'

open MonoidalLeftAction MonoidalRightAction Functor.LaxLeftLinear Functor.LaxRightLinear in
theorem zagLineator_app_ι {M N : Pr.{w, v, u} k} [MonoidalLeftAction A M]
    [IsLeftModuleCategory k A M] [MonoidalRightAction A N] [IsRightModuleCategory k A N]
    (T : RelativeDeligneKellyTensor A N M) (ev : M ⥤ N ⥤ A)
    [∀ n : N, (ev.flip.obj n).LeftLinear A] [∀ m : M, (ev.obj m).RightLinear A]
    (hnat : ∀ {m m' : M} (f : m ⟶ m') (n : N) (b : A),
      (ev.map f).app n ⊵ᵣ b ≫ μᵣ (ev.obj m') n b = μᵣ (ev.obj m) n b ≫ (ev.map f).app (n ⊙ᵣ b))
    (hmid : ∀ (a : A) (m : M) (n : N) (b : A),
      μₗ (ev.flip.obj n) a m ⊵ᵣ b ≫ μᵣ (ev.obj (a ⊙ₗ m)) n b =
        (α_ a ((ev.obj m).obj n) b).hom ≫ a ⊴ₗ μᵣ (ev.obj m) n b ≫ μₗ (ev.flip.obj (n ⊙ᵣ b)) a m)
    (Z : N ⥤ (T.pt ⟶ N))
    (Zι : Z ⋙ precomp T.ι.functor N ≅
      ev.flip ⋙ (Functor.whiskeringRight M A (N ⥤ N)).obj
        (MonoidalRightAction.curriedAction A N) ⋙ flipFunctor M N N)
    (hZ : ∀ n : N, IsBalancedNatTrans A (Zι.app n).hom
      (fun n' a m => (Z.obj n).functor.mapIso (T.ι.balancing n' a m))
      (fun n' a m => (αᵣ n' a ((ev.obj m).obj n)).symm ≪≫
        (MonoidalRightAction.actionLeft A n').mapIso
          (Functor.LeftLinear.μₗIso (ev.flip.obj n) a m)))
    (b : A) (n : N) (n' : N) (m : M) :
    NatTrans.app (zagLineator A T ev hnat hmid Z Zι hZ b n) ((T.ι.functor.obj n').obj m) =
      (((Zι.app n).app n').app m).hom ⊵ᵣ b ≫ ((zagLineatorι A ev hnat b n).app n').app m ≫
        (((Zι.app (n ⊙ᵣ b)).app n').app m).inv := by
  have h : (precomp T.ι.functor N).map (zagLineator A T ev hnat hmid Z Zι hZ b n) =
      Functor.whiskerRight (Zι.app n).hom
          ((Functor.whiskeringRight M N N).obj ((MonoidalRightAction.curriedAction A N).obj b)) ≫
        zagLineatorι A ev hnat b n ≫ (Zι.app (n ⊙ᵣ b)).inv := by
    delta zagLineator
    exact Exists.choose_spec (p := fun θ => (precomp T.ι.functor N).map θ = _) _
  exact NatTrans.congr_app (NatTrans.congr_app h n') m

theorem natTrans_app_eq_of_iso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (θ : F ⟶ G) {X Y : C} (e : X ≅ Y) : θ.app Y = F.map e.inv ≫ θ.app X ≫ G.map e.hom := by
  rw [← NatTrans.naturality, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]

def selfRelativeDual : RelativeDual A A where
  dual := A
  isRightModuleCategory := isRightModuleCategory_self A
  tensor := selfRelativeTensor A
  coev := (𝟙_ A : A)
  ev := curriedTensor A
  isBilinearCocontinuous_ev := IsTensorCategory.isBilinearCocontinuous_tensor
  leftLinear n := leftLinearTensorRight A n
  rightLinear m := rightLinearTensorLeft A m
  μₗ_naturality_dual a m n n' f := by
    change a ◁ (m ◁ f) ≫ (α_ a m n').inv = (α_ a m n).inv ≫ (a ⊗ m) ◁ f
    simp
  μᵣ_naturality_module {m m'} f n a := by
    change (f ▷ n) ▷ a ≫ (α_ m' n a).hom = (α_ m n a).hom ≫ f ▷ (n ⊗ a)
    simp
  μ_middle a m n b := by
    change (α_ a m n).inv ▷ b ≫ (α_ (a ⊗ m) n b).hom =
      (α_ a (m ⊗ n) b).hom ≫ a ◁ (α_ m n b).hom ≫ (α_ a m (n ⊗ b)).inv
    monoidal
  zigFunctor := tensorLeftHomFunctor A
  zigι := NatIso.ofComponents
    (fun m => NatIso.ofComponents
      (fun n => NatIso.ofComponents (fun m' => (α_ m n m').symm)
        (fun {X Y} f => by
          change m ◁ n ◁ f ≫ (α_ m n Y).inv = (α_ m n X).inv ≫ (m ⊗ n) ◁ f
          simp))
      (fun {X Y} f => by
        ext x
        change m ◁ (f ▷ x) ≫ (α_ m Y x).inv = (α_ m X x).inv ≫ (m ◁ f) ▷ x
        simp))
    (fun {X Y} f => by
      ext x₁ x
      change f ▷ (x₁ ⊗ x) ≫ (α_ Y x₁ x).inv = (α_ X x₁ x).inv ≫ (f ▷ x₁) ▷ x
      simp)
  zigι_balanced m n a m' := by
    change m ◁ (α_ n a m').hom ≫ (α_ m n (a ⊗ m')).inv =
      (α_ m (n ⊗ a) m').inv ≫ (α_ m n a).inv ▷ m' ≫ (α_ (m ⊗ n) a m').hom
    monoidal
  zig m := ρ_ m
  zig_naturality f := rightUnitor_naturality f
  zagFunctor := tensorRightHomFunctor A
  zagι := NatIso.ofComponents
    (fun n => NatIso.ofComponents
      (fun n' => NatIso.ofComponents (fun m => α_ n' m n)
        (fun {X Y} f => by
          change (n' ◁ f) ▷ n ≫ (α_ n' Y n).hom = (α_ n' X n).hom ≫ n' ◁ (f ▷ n)
          simp))
      (fun {X Y} f => by
        ext x
        change (f ▷ x) ▷ n ≫ (α_ Y x n).hom = (α_ X x n).hom ≫ f ▷ (x ⊗ n)
        simp))
    (fun {X Y} f => by
      ext x₁ x
      change (x₁ ⊗ x) ◁ f ≫ (α_ x₁ x Y).hom = (α_ x₁ x X).hom ≫ x₁ ◁ (x ◁ f)
      simp)
  zagι_balanced n n' a m := by
    change (α_ n' a m).hom ▷ n ≫ (α_ n' (a ⊗ m) n).hom =
      (α_ (n' ⊗ a) m n).hom ≫ (α_ n' a (m ⊗ n)).hom ≫ n' ◁ (α_ a m n).inv
    monoidal
  zag n := λ_ n
  zag_naturality g := leftUnitor_naturality g
  zig_leftLinear a m := by
    refine Eq.trans (congrArg (· ≫ _) (natTrans_app_eq_of_iso _ (λ_ (𝟙_ A.carrier)))) ?_
    erw [zigLineator_app_ι]
    change (a ◁ m ◁ (λ_ (𝟙_ A.carrier)).inv ≫ (a ◁ (α_ m (𝟙_ _) (𝟙_ _)).inv ≫
        ((α_ a (m ⊗ 𝟙_ _) (𝟙_ _)).inv ≫ (α_ a m (𝟙_ _)).inv ▷ 𝟙_ _) ≫
          (α_ (a ⊗ m) (𝟙_ _) (𝟙_ _)).hom) ≫ (a ⊗ m) ◁ (λ_ (𝟙_ _)).hom) ≫ (ρ_ (a ⊗ m)).hom =
      a ◁ (ρ_ m).hom
    monoidal
  zag_rightLinear b n := by
    refine Eq.trans (congrArg (· ≫ _) (natTrans_app_eq_of_iso _ (λ_ (𝟙_ A.carrier)))) ?_
    erw [zagLineator_app_ι]
    change (((λ_ (𝟙_ A.carrier)).inv ▷ n) ▷ b ≫ ((α_ (𝟙_ _) (𝟙_ _) n).hom ▷ b ≫
        ((α_ (𝟙_ _) (𝟙_ _ ⊗ n) b).hom ≫ 𝟙_ _ ◁ (α_ (𝟙_ _) n b).hom) ≫
          (α_ (𝟙_ _) (𝟙_ _) (n ⊗ b)).inv) ≫ (λ_ (𝟙_ _)).hom ▷ (n ⊗ b)) ≫ (λ_ (n ⊗ b)).hom =
      (λ_ n).hom ▷ b
    monoidal

end Self


section Vect

attribute [local instance] fact_isRegular_aleph0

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

theorem isFinitelyPresentable_self : IsFinitelyPresentable.{0} (ModuleCat.of ℚ ℚ) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso coyonedaSelfIsoForget.symm⟩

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

theorem isLocallyFinitelyPresentable_vect :
    IsLocallyFinitelyPresentable.{0} (ModuleCat.{0} ℚ) := by
  rw [IsLocallyFinitelyPresentable, IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨_, inferInstance, isStrongGenerator_self, ?_⟩
  rintro _ ⟨⟨⟩⟩
  exact isFinitelyPresentable_self

theorem isLocallyPresentable_vect : IsLocallyPresentable.{0} (ModuleCat.{0} ℚ) :=
  ⟨ℵ₀, inferInstance, isLocallyFinitelyPresentable_vect⟩

noncomputable def vectPr : Pr.{0, 0, 1} ℚ :=
  @Pr.mk ℚ _ (ModuleCat.{0} ℚ) _ _ _ isLocallyPresentable_vect

noncomputable instance : MonoidalCategory vectPr :=
  inferInstanceAs (MonoidalCategory (ModuleCat.{0} ℚ))

instance preservesColimits_tensorLeft (X : ModuleCat.{0} ℚ) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  (ihom.adjunction X).leftAdjoint_preservesColimits

instance preservesColimits_tensorRight (Y : ModuleCat.{0} ℚ) :
    PreservesColimitsOfSize.{0, 0} (tensorRight Y) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)

instance vectIsTensorCategory : IsTensorCategory ℚ vectPr where
  isBilinearCocontinuous_tensor :=
    ⟨fun (X : ModuleCat.{0} ℚ) => ⟨(inferInstance : (tensorLeft X).Additive),
        (inferInstance : (tensorLeft X).Linear ℚ), preservesColimits_tensorLeft X⟩,
      fun (Y : ModuleCat.{0} ℚ) => ⟨(inferInstance : (tensorRight Y).Additive),
        (inferInstance : (tensorRight Y).Linear ℚ), preservesColimits_tensorRight Y⟩⟩

attribute [local instance] isLeftModuleCategory_self

noncomputable def relativeDual_vect : RelativeDual vectPr vectPr :=
  selfRelativeDual vectPr

def actionLeftUnitIso :
    𝟭 (ModuleCat.{0} ℚ) ≅
      MonoidalRightAction.actionLeft (ModuleCat.{0} ℚ) (𝟙_ (ModuleCat.{0} ℚ)) :=
  NatIso.ofComponents (fun a => (λ_ a).symm) fun f => leftUnitor_inv_naturality f

def unitAdj :
    MonoidalRightAction.actionLeft (ModuleCat.{0} ℚ) (𝟙_ (ModuleCat.{0} ℚ)) ⊣
      𝟭 (ModuleCat.{0} ℚ) :=
  (Adjunction.id (C := ModuleCat.{0} ℚ)).ofNatIsoLeft actionLeftUnitIso

theorem isLeftAdjoint_actionLeft_unit :
    (MonoidalRightAction.actionLeft (ModuleCat.{0} ℚ) (𝟙_ (ModuleCat.{0} ℚ))).IsLeftAdjoint :=
  unitAdj.isLeftAdjoint

attribute [local instance] isLeftAdjoint_actionLeft_unit

theorem isActionProgenerator_vect :
    MonoidalRightAction.IsActionProgenerator (A := ModuleCat.{0} ℚ) (M := ModuleCat.{0} ℚ)
      (𝟙_ (ModuleCat.{0} ℚ)) := by
  have e := Adjunction.rightAdjointUniq (Adjunction.ofIsLeftAdjoint
    (MonoidalRightAction.actionLeft (ModuleCat.{0} ℚ) (𝟙_ (ModuleCat.{0} ℚ)))) unitAdj
  exact ⟨preservesColimits_of_natIso e.symm, Functor.Faithful.of_iso e.symm⟩

end Vect



end QT.Witnesses.CategoryTheory.Monoidal.Module.InternalEnd
