import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Canon.PrTensor.Presentation.Proofs.Model.CollageEdgeHom

/-!
# Morphisms of edges with trivial ends

Morphisms of edge collages that are trivialised at both vertices come from cocontinuous bimodule
functors, and the icons fixing the vertices are exactly the bimodule transformations.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction Simplicial
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace BraidedDualizability.TensModel

universe u

/-- An icon between morphisms of collages on `[1]` fixes the ends when it restricts to an identity
at each of the two points. -/
def CollageHom.FixesEnds {k : Type u} [Field k] {B B' : CollageData k ⦋1⦌} {F G : CollageHom B B'}
    (η : F ⟶ G) : Prop :=
  ∀ f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌,
    HEq ((CollageHom.pullbackFunctor f).map η) (𝟙 (F.pullback f))

variable {k : Type u} [Field k] {A B : PrCode k}
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N : PrCode k} [MonoidalLeftAction A.Obj M.Obj] [MonoidalRightAction B.Obj M.Obj]
  [BimoduleCategory k A.Obj B.Obj M.Obj]
  [IsCocontinuousBimodule A.Obj B.Obj M.Obj]
  [MonoidalLeftAction A.Obj N.Obj] [MonoidalRightAction B.Obj N.Obj]
  [BimoduleCategory k A.Obj B.Obj N.Obj]
  [IsCocontinuousBimodule A.Obj B.Obj N.Obj]

namespace Collage

/-- The icons of bimodule transformations fix the ends. -/
theorem edgeIcon_fixesEnds {F G : BimHom k A.Obj B.Obj M.Obj N.Obj} (η : F ⟶ G) :
    CollageHom.FixesEnds (edgeIcon η) := fun f ↦ by
  rw [SimplexCategory.eq_const_of_zero f]
  generalize f.toOrderHom 0 = i
  fin_cases i
  · exact heq_of_eq rfl
  · exact heq_of_eq rfl

/-- Transformations are the icons fixing the ends. -/
theorem edgeIcon_bijective (F G : BimHom k A.Obj B.Obj M.Obj N.Obj) :
    Function.Bijective fun η : F ⟶ G ↦
      (⟨edgeIcon η, edgeIcon_fixesEnds η⟩ :
        { u : edgeMap F ⟶ edgeMap G // CollageHom.FixesEnds u }) := by
  refine ⟨fun η θ h ↦ InducedCategory.hom_ext (BimoduleFunctor.hom_ext
    (congrArg (fun u ↦ u.1.app 0 1 (by decide)) h)), fun ⟨u, hu⟩ ↦ ?_⟩
  have h₀ : u.app 0 0 le_rfl = 𝟙 (𝟭 A.Obj) :=
    congrArg (fun v : CollageHom.id (point A) ⟶ CollageHom.id (point A) ↦ v.app 0 0 le_rfl)
      (eq_of_heq (hu (SimplexCategory.const ⦋0⦌ _ 0)))
  have h₁ : u.app 1 1 le_rfl = 𝟙 (𝟭 B.Obj) :=
    congrArg (fun v : CollageHom.id (point B) ⟶ CollageHom.id (point B) ↦ v.app 0 0 le_rfl)
      (eq_of_heq (hu (SimplexCategory.const ⦋0⦌ _ 1)))
  refine ⟨ObjectProperty.homMk
      { toNatTrans := u.app 0 1 (by decide), left_comm := ?_, right_comm := ?_ },
    Subtype.ext (CollageHom.hom_ext fun i j h ↦ ?_)⟩
  · intro c m
    refine (u.μ_comm (i := 0) (j := 0) (l := 1) le_rfl (by decide) c m).trans ?_
    rw [h₀]
    change 𝟙 c ⊵ₗ F.obj.toFunctor.obj m ≫ c ⊴ₗ _ ≫ μₗ G.obj.toFunctor c m = _
    simp
  · intro m d
    refine (u.μ_comm (i := 0) (j := 1) (l := 1) (by decide) le_rfl m d).trans ?_
    rw [h₁]
    change _ ⊵ᵣ d ≫ G.obj.toFunctor.obj m ⊴ᵣ 𝟙 d ≫ μᵣ G.obj.toFunctor m d = _
    simp
    rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [h₀.symm, rfl, h₁.symm]

section Converse

/-- A trivialisation at the source of a morphism of edges. -/
abbrev SourceTrivialisation (H : CollageHom (edge A B M) (edge A B N)) : Type _ :=
  CollageHom.id (point A) ≅ H.pullback (SimplexCategory.const ⦋0⦌ _ 0)

/-- A trivialisation at the target of a morphism of edges. -/
abbrev TargetTrivialisation (H : CollageHom (edge A B M) (edge A B N)) : Type _ :=
  CollageHom.id (point B) ≅ H.pullback (SimplexCategory.const ⦋0⦌ _ 1)

variable (H : CollageHom (edge A B M) (edge A B N))
  (e₀ : SourceTrivialisation H) (e₁ : TargetTrivialisation H)

/-- The functor between the bimodule categories of a morphism of edges. -/
abbrev middleFunctor : M.Obj ⥤ N.Obj :=
  H.app 0 1 (by decide : (0 : Fin 2) ≤ 1)

/-- The functor at the source of a morphism of edges. -/
abbrev sourceFunctor : A.Obj ⥤ A.Obj :=
  H.app 0 0 (le_refl (0 : Fin 2))

/-- The functor at the target of a morphism of edges. -/
abbrev targetFunctor : B.Obj ⥤ B.Obj :=
  H.app 1 1 (le_refl (1 : Fin 2))

/-- The components at the source of the trivialisation. -/
def sourceIso : 𝟭 A.Obj ≅ sourceFunctor H where
  hom := e₀.hom.app 0 0 le_rfl
  inv := e₀.inv.app 0 0 le_rfl
  hom_inv_id := congrArg (fun v : CollageHom.Icon _ _ ↦ v.app 0 0 le_rfl) e₀.hom_inv_id
  inv_hom_id := congrArg (fun v : CollageHom.Icon _ _ ↦ v.app 0 0 le_rfl) e₀.inv_hom_id

/-- The components at the target of the trivialisation. -/
def targetIso : 𝟭 B.Obj ≅ targetFunctor H where
  hom := e₁.hom.app 0 0 le_rfl
  inv := e₁.inv.app 0 0 le_rfl
  hom_inv_id := congrArg (fun v : CollageHom.Icon _ _ ↦ v.app 0 0 le_rfl) e₁.hom_inv_id
  inv_hom_id := congrArg (fun v : CollageHom.Icon _ _ ↦ v.app 0 0 le_rfl) e₁.inv_hom_id

/-- The comparison at the source for composition. -/
def sourceμ (a b : A.Obj) :
    (sourceFunctor H).obj a ⊗ (sourceFunctor H).obj b ≅ (sourceFunctor H).obj (a ⊗ b) :=
  H.μ (i := 0) (j := 0) (l := 0) le_rfl le_rfl a b

/-- The comparison at the target for composition. -/
def targetμ (a b : B.Obj) :
    (targetFunctor H).obj a ⊗ (targetFunctor H).obj b ≅ (targetFunctor H).obj (a ⊗ b) :=
  H.μ (i := 1) (j := 1) (l := 1) le_rfl le_rfl a b

/-- The comparison for the left action. -/
def leftμ (c : A.Obj) (m : M.Obj) :
    (sourceFunctor H).obj c ⊙ₗ (middleFunctor H).obj m ≅ (middleFunctor H).obj (c ⊙ₗ m) :=
  H.μ (i := 0) (j := 0) (l := 1) le_rfl (by decide) c m

/-- The comparison for the right action. -/
def rightμ (m : M.Obj) (d : B.Obj) :
    (middleFunctor H).obj m ⊙ᵣ (targetFunctor H).obj d ≅ (middleFunctor H).obj (m ⊙ᵣ d) :=
  H.μ (i := 0) (j := 1) (l := 1) (by decide) le_rfl m d

/-- The comparison with the left action of a morphism of edges with trivialised source. -/
def leftComparison (c : A.Obj) (m : M.Obj) :
    c ⊙ₗ (middleFunctor H).obj m ≅ (middleFunctor H).obj (c ⊙ₗ m) :=
  (MonoidalLeftAction.actionRight A.Obj ((middleFunctor H).obj m)).mapIso
      ((sourceIso H e₀).app c) ≪≫
    leftμ H c m

/-- The comparison with the right action of a morphism of edges with trivialised target. -/
def rightComparison (m : M.Obj) (d : B.Obj) :
    (middleFunctor H).obj m ⊙ᵣ d ≅ (middleFunctor H).obj (m ⊙ᵣ d) :=
  (MonoidalRightAction.actionLeft B.Obj ((middleFunctor H).obj m)).mapIso
      ((targetIso H e₁).app d) ≪≫
    rightμ H m d

theorem leftComparison_hom (c : A.Obj) (m : M.Obj) : (leftComparison H e₀ c m).hom =
    (sourceIso H e₀).hom.app c ⊵ₗ (middleFunctor H).obj m ≫ (leftμ H c m).hom :=
  rfl

theorem rightComparison_hom (m : M.Obj) (d : B.Obj) : (rightComparison H e₁ m d).hom =
    (middleFunctor H).obj m ⊴ᵣ (targetIso H e₁).hom.app d ≫ (rightμ H m d).hom :=
  rfl

theorem sourceIso_tensor (X Y : A.Obj) : (sourceIso H e₀).hom.app (X ⊗ Y) =
    (sourceIso H e₀).hom.app X ▷ Y ≫
      (sourceFunctor H).obj X ◁ (sourceIso H e₀).hom.app Y ≫ (sourceμ H X Y).hom :=
  (Category.id_comp _).symm.trans (e₀.hom.μ_comm (i := 0) (j := 0) (l := 0) le_rfl le_rfl X Y)

theorem targetIso_tensor (X Y : B.Obj) : (targetIso H e₁).hom.app (X ⊗ Y) =
    (targetIso H e₁).hom.app X ▷ Y ≫
      (targetFunctor H).obj X ◁ (targetIso H e₁).hom.app Y ≫ (targetμ H X Y).hom :=
  (Category.id_comp _).symm.trans (e₁.hom.μ_comm (i := 0) (j := 0) (l := 0) le_rfl le_rfl X Y)

theorem leftμ_natural {c c' : A.Obj} (f : c ⟶ c') {m m' : M.Obj} (g : m ⟶ m') :
    (sourceFunctor H).map f ⊵ₗ (middleFunctor H).obj m ≫
        (sourceFunctor H).obj c' ⊴ₗ (middleFunctor H).map g ≫ (leftμ H c' m').hom =
      (leftμ H c m).hom ≫ (middleFunctor H).map (f ⊵ₗ m ≫ c' ⊴ₗ g) := by
  have n₁ : (sourceFunctor H).map f ⊵ₗ (middleFunctor H).obj m ≫ (leftμ H c' m).hom =
      (leftμ H c m).hom ≫ (middleFunctor H).map (f ⊵ₗ m) :=
    H.μ_naturality_left (i := 0) (j := 0) (l := 1) le_rfl (by decide) f m
  have n₂ : (sourceFunctor H).obj c' ⊴ₗ (middleFunctor H).map g ≫ (leftμ H c' m').hom =
      (leftμ H c' m).hom ≫ (middleFunctor H).map (c' ⊴ₗ g) :=
    H.μ_naturality_right (i := 0) (j := 0) (l := 1) le_rfl (by decide) c' g
  rw [n₂, reassoc_of% n₁, Functor.map_comp]

theorem rightμ_natural {m m' : M.Obj} (g : m ⟶ m') {d d' : B.Obj} (f : d ⟶ d') :
    (middleFunctor H).map g ⊵ᵣ (targetFunctor H).obj d ≫
        (middleFunctor H).obj m' ⊴ᵣ (targetFunctor H).map f ≫ (rightμ H m' d').hom =
      (rightμ H m d).hom ≫ (middleFunctor H).map (g ⊵ᵣ d ≫ m' ⊴ᵣ f) := by
  have n₁ : (middleFunctor H).map g ⊵ᵣ (targetFunctor H).obj d ≫ (rightμ H m' d).hom =
      (rightμ H m d).hom ≫ (middleFunctor H).map (g ⊵ᵣ d) :=
    H.μ_naturality_left (i := 0) (j := 1) (l := 1) (by decide) le_rfl g d
  have n₂ : (middleFunctor H).obj m' ⊴ᵣ (targetFunctor H).map f ≫ (rightμ H m' d').hom =
      (rightμ H m' d).hom ≫ (middleFunctor H).map (m' ⊴ᵣ f) :=
    H.μ_naturality_right (i := 0) (j := 1) (l := 1) (by decide) le_rfl m' f
  rw [n₂, reassoc_of% n₁, Functor.map_comp]

theorem leftμ_assoc (a b : A.Obj) (m : M.Obj) :
    (sourceμ H a b).hom ⊵ₗ (middleFunctor H).obj m ≫ (leftμ H (a ⊗ b) m).hom ≫
        (middleFunctor H).map (αₗ a b m).hom =
      (αₗ ((sourceFunctor H).obj a) ((sourceFunctor H).obj b) ((middleFunctor H).obj m)).hom ≫
        (sourceFunctor H).obj a ⊴ₗ (leftμ H b m).hom ≫ (leftμ H a (b ⊙ₗ m)).hom :=
  H.μ_assoc (i := 0) (j := 0) (l := 0) (p := 1) le_rfl le_rfl (by decide) a b m

theorem rightμ_assoc (m : M.Obj) (a b : B.Obj) :
    (rightμ H m a).hom ⊵ᵣ (targetFunctor H).obj b ≫ (rightμ H (m ⊙ᵣ a) b).hom ≫
        (middleFunctor H).map (αᵣ m a b).inv =
      (αᵣ ((middleFunctor H).obj m) ((targetFunctor H).obj a) ((targetFunctor H).obj b)).inv ≫
        (middleFunctor H).obj m ⊴ᵣ (targetμ H a b).hom ≫ (rightμ H m (a ⊗ b)).hom :=
  H.μ_assoc (i := 0) (j := 1) (l := 1) (p := 1) (by decide) le_rfl le_rfl m a b

theorem middle_assoc (c : A.Obj) (m : M.Obj) (d : B.Obj) :
    (leftμ H c m).hom ⊵ᵣ (targetFunctor H).obj d ≫ (rightμ H (c ⊙ₗ m) d).hom ≫
        (middleFunctor H).map (BimoduleCategory.middle k c m d).hom =
      (BimoduleCategory.middle k ((sourceFunctor H).obj c) ((middleFunctor H).obj m)
          ((targetFunctor H).obj d)).hom ≫
        (sourceFunctor H).obj c ⊴ₗ (rightμ H m d).hom ≫ (leftμ H c (m ⊙ᵣ d)).hom :=
  H.μ_assoc (i := 0) (j := 0) (l := 1) (p := 1) le_rfl (by decide) le_rfl c m d

theorem leftμ_unit (m : M.Obj) :
    (sourceIso H e₀).hom.app (𝟙_ A.Obj) ⊵ₗ (middleFunctor H).obj m ≫
        (leftμ H (𝟙_ A.Obj) m).hom ≫ (middleFunctor H).map (λₗ m).hom =
      (λₗ ((middleFunctor H).obj m)).hom := by
  rw [show (sourceIso H e₀).hom.app (𝟙_ A.Obj) = (H.ε (0 : Fin 2)).hom from
    (Category.id_comp _).symm.trans (e₀.hom.ε_comm 0)]
  exact H.μ_lu (i := 0) (j := 1) (by decide) m

theorem rightμ_unit (m : M.Obj) :
    (middleFunctor H).obj m ⊴ᵣ (targetIso H e₁).hom.app (𝟙_ B.Obj) ≫
        (rightμ H m (𝟙_ B.Obj)).hom ≫ (middleFunctor H).map (ρᵣ m).hom =
      (ρᵣ ((middleFunctor H).obj m)).hom := by
  rw [show (targetIso H e₁).hom.app (𝟙_ B.Obj) = (H.ε (1 : Fin 2)).hom from
    (Category.id_comp _).symm.trans (e₁.hom.ε_comm 0)]
  exact H.μ_ru (i := 0) (j := 1) (by decide) m

/-- The bimodule functor of a morphism of edges with trivialised ends. -/
def toBimoduleFunctor : BimoduleFunctor k A.Obj B.Obj M.Obj N.Obj where
  toFunctor := middleFunctor H
  rightExactLinear := (H.cocontinuous 0 1 (by decide)).isRightExactLinear k
  leftLinear := leftLinearOfIso (leftComparison H e₀)
    (fun {c c'} f m ↦ by
      have s : f ≫ (sourceIso H e₀).hom.app c' =
          (sourceIso H e₀).hom.app c ≫ (sourceFunctor H).map f :=
        (sourceIso H e₀).hom.naturality f
      have n := leftμ_natural H f (𝟙 m)
      simp only [CategoryTheory.Functor.map_id, MonoidalLeftAction.actionHomRight_id,
        Category.id_comp, Category.comp_id] at n
      rw [leftComparison_hom, leftComparison_hom, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
        s, MonoidalLeftAction.comp_actionHomLeft_assoc, n, Category.assoc])
    (fun c {m m'} g ↦ by
      have n := leftμ_natural H (𝟙 c) g
      simp only [CategoryTheory.Functor.map_id, MonoidalLeftAction.id_actionHomLeft,
        Category.id_comp] at n
      rw [leftComparison_hom, leftComparison_hom, MonoidalLeftAction.action_exchange_assoc, n,
        Category.assoc])
    (fun a b m ↦ by
      simp only [leftComparison_hom, sourceIso_tensor, MonoidalLeftAction.comp_actionHomLeft,
        Category.assoc, MonoidalLeftAction.actionHomRight_comp]
      rw [leftμ_assoc H a b m]
      rw [MonoidalLeftAction.whiskerRight_actionHomLeft,
        MonoidalLeftAction.whiskerLeft_actionHomLeft]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      simp only [← MonoidalLeftAction.action_exchange_assoc]
      rfl)
    (fun m ↦ by rw [leftComparison_hom, Category.assoc, leftμ_unit H e₀ m])
  rightLinear := rightLinearOfIso (rightComparison H e₁)
    (fun m {d d'} f ↦ by
      have s : f ≫ (targetIso H e₁).hom.app d' =
          (targetIso H e₁).hom.app d ≫ (targetFunctor H).map f :=
        (targetIso H e₁).hom.naturality f
      have n := rightμ_natural H (𝟙 m) f
      simp only [CategoryTheory.Functor.map_id, MonoidalRightAction.id_actionHomLeft,
        Category.id_comp] at n
      rw [rightComparison_hom, rightComparison_hom,
        ← MonoidalRightAction.actionHomRight_comp_assoc, s,
        MonoidalRightAction.actionHomRight_comp_assoc, n, Category.assoc])
    (fun {m m'} g d ↦ by
      have n := rightμ_natural H g (𝟙 d)
      simp only [CategoryTheory.Functor.map_id, MonoidalRightAction.actionHomRight_id,
        Category.id_comp, Category.comp_id] at n
      rw [rightComparison_hom, rightComparison_hom, ← MonoidalRightAction.action_exchange_assoc,
        n, Category.assoc])
    (fun m a b ↦ by
      rw [← cancel_mono ((middleFunctor H).map (αᵣ m a b).inv)]
      simp only [rightComparison_hom, targetIso_tensor, MonoidalRightAction.comp_actionHomLeft,
        Category.assoc, MonoidalRightAction.actionHomRight_comp, ← Functor.map_comp,
        Iso.hom_inv_id]
      rw [← MonoidalRightAction.action_exchange_assoc (rightμ H m a).hom, rightμ_assoc H m a b]
      rw [MonoidalRightAction.whiskerRight_actionHomLeft]
      simp)
    (fun m ↦ by rw [rightComparison_hom, Category.assoc, rightμ_unit H e₁ m])
  μ_middle c m d := by
    change (leftComparison H e₀ c m).hom ⊵ᵣ d ≫ (rightComparison H e₁ (c ⊙ₗ m) d).hom ≫
        (middleFunctor H).map (BimoduleCategory.middle k c m d).hom =
      (BimoduleCategory.middle k c ((middleFunctor H).obj m) d).hom ≫
        c ⊴ₗ (rightComparison H e₁ m d).hom ≫ (leftComparison H e₀ c (m ⊙ᵣ d)).hom
    simp only [leftComparison_hom, rightComparison_hom, MonoidalRightAction.comp_actionHomLeft,
      MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [← MonoidalRightAction.action_exchange_assoc (leftμ H c m).hom, middle_assoc H c m d,
      reassoc_of% BimoduleCategory.middle_naturality_right (k := k) ((sourceFunctor H).obj c)
        ((middleFunctor H).obj m) ((targetIso H e₁).hom.app d),
      reassoc_of% BimoduleCategory.middle_naturality_left (k := k)
        ((sourceIso H e₀).hom.app c) ((middleFunctor H).obj m) d,
      MonoidalLeftAction.action_exchange_assoc, MonoidalLeftAction.action_exchange_assoc]

/-- The cocontinuous bimodule functor of a morphism of edges with trivialised ends. -/
def toBimHom : BimHom k A.Obj B.Obj M.Obj N.Obj :=
  ⟨toBimoduleFunctor H e₀ e₁, H.cocontinuous 0 1 (by decide)⟩

/-- The components of the comparison of a morphism of edges with that of its bimodule functor. -/
def endsIconApp : ∀ i j (h : i ≤ j), H.app i j h ⟶ (edgeMap (toBimHom H e₀ e₁)).app i j h
  | 0, 0, _ => (sourceIso H e₀).inv
  | 0, 1, _ => 𝟙 _
  | 1, 1, _ => (targetIso H e₁).inv
  | 1, 0, h => absurd h (by decide)

/-- The inverse components of the comparison. -/
def endsIconInv : ∀ i j (h : i ≤ j), (edgeMap (toBimHom H e₀ e₁)).app i j h ⟶ H.app i j h
  | 0, 0, _ => (sourceIso H e₀).hom
  | 0, 1, _ => 𝟙 _
  | 1, 1, _ => (targetIso H e₁).hom
  | 1, 0, h => absurd h (by decide)

/-- The comparison of a morphism of edges with that of its bimodule functor. -/
def endsIcon : H ⟶ edgeMap (toBimHom H e₀ e₁) where
  app := endsIconApp H e₀ e₁
  μ_comm {i j l} h h' X Y := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · exact e₀.inv.μ_comm (i := 0) (j := 0) (l := 0) le_rfl le_rfl X Y
    · change A.Obj at X; change M.Obj at Y
      change (leftμ H X Y).hom ≫ 𝟙 _ = (sourceIso H e₀).inv.app X ⊵ₗ (middleFunctor H).obj Y ≫
        X ⊴ₗ 𝟙 ((middleFunctor H).obj Y) ≫ (leftComparison H e₀ X Y).hom
      simp [leftComparison_hom, ← MonoidalLeftAction.comp_actionHomLeft_assoc]
    · change M.Obj at X; change B.Obj at Y
      change (rightμ H X Y).hom ≫ 𝟙 _ = 𝟙 ((middleFunctor H).obj X) ⊵ᵣ _ ≫
        (middleFunctor H).obj X ⊴ᵣ (targetIso H e₁).inv.app Y ≫ (rightComparison H e₁ X Y).hom
      simp [rightComparison_hom, ← MonoidalRightAction.actionHomRight_comp_assoc]
    · exact e₁.inv.μ_comm (i := 0) (j := 0) (l := 0) le_rfl le_rfl X Y
  ε_comm i := by
    fin_cases i
    · exact e₀.inv.ε_comm 0
    · exact e₁.inv.ε_comm 0

/-- A morphism of edges with trivialised ends is that of a bimodule functor. -/
def endsIso : H ≅ edgeMap (toBimHom H e₀ e₁) :=
  CollageHom.isoMk (endsIcon H e₀ e₁) (endsIconInv H e₀ e₁)
    (fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
      exacts [(sourceIso H e₀).inv_hom_id, Category.id_comp _, (targetIso H e₁).inv_hom_id])
    (fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
      exacts [(sourceIso H e₀).hom_inv_id, Category.id_comp _, (targetIso H e₁).hom_inv_id])

/-- The comparison restricts to the given one at the source. -/
theorem endsIso_source : (CollageHom.pullbackFunctor (SimplexCategory.const ⦋0⦌ _ 0)).map
    (endsIso H e₀ e₁).hom = e₀.inv :=
  CollageHom.hom_ext fun i j h ↦ by fin_cases i; fin_cases j; rfl

/-- The comparison restricts to the given one at the target. -/
theorem endsIso_target : (CollageHom.pullbackFunctor (SimplexCategory.const ⦋0⦌ _ 1)).map
    (endsIso H e₀ e₁).hom = e₁.inv :=
  CollageHom.hom_ext fun i j h ↦ by fin_cases i; fin_cases j; rfl

end Converse

/-- A morphism of edges whose ends are identities is that of a bimodule functor, up to an icon
fixing the ends. -/
theorem exists_edgeMap_iso (H : CollageHom (edge A B M) (edge A B N))
    (h₀ : H.pullback (SimplexCategory.const ⦋0⦌ _ 0) = CollageHom.id (point A))
    (h₁ : H.pullback (SimplexCategory.const ⦋0⦌ _ 1) = CollageHom.id (point B)) :
    ∃ (F : BimHom k A.Obj B.Obj M.Obj N.Obj) (u : H ≅ edgeMap F),
      CollageHom.FixesEnds u.hom := by
  let e₀ : CollageHom.id (point A) ≅ H.pullback (SimplexCategory.const ⦋0⦌ _ 0) :=
    eqToIso h₀.symm
  let e₁ : CollageHom.id (point B) ≅ H.pullback (SimplexCategory.const ⦋0⦌ _ 1) :=
    eqToIso h₁.symm
  refine ⟨toBimHom H e₀ e₁, endsIso H e₀ e₁, fun f ↦ ?_⟩
  rw [SimplexCategory.eq_const_of_zero f]
  generalize f.toOrderHom 0 = i
  fin_cases i
  · refine (heq_of_eq (endsIso_source H e₀ e₁)).trans ?_
    exact eqToHom_heq_id_dom _ _ h₀
  · refine (heq_of_eq (endsIso_target H e₀ e₁)).trans ?_
    exact eqToHom_heq_id_dom _ _ h₁



end Collage

end BraidedDualizability.TensModel

end
