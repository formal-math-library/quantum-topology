import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Defs

noncomputable section

universe v u

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.DeEquivariantization

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.MonObj
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
attribute [local instance] Rep.regularAlgebraMonObj

section Scalar

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (B : C) [MonObj B]

/-- The unit `η : 𝟙 ⟶ B` of an algebra is an algebra map out of the trivial algebra. -/
instance isMonHom_one : IsMonHom η[B] where
  one_hom := by simp
  mul_hom := by simp [tensorHom_def']

/-- A module over the trivial algebra `𝟙` acts by the left unitor. -/
theorem smul_unit (X : C) (i : ModObj (𝟙_ C) X) :
    ModObj.smul (M := 𝟙_ C) (self := i) = (λ_ X).hom := by
  simpa using ModObj.one_smul (M := 𝟙_ C) (self := i) X

/-- The free `B`-module `B ⊗ X`, acting by `B ⊗ (B ⊗ X) ≅ (B ⊗ B) ⊗ X → B ⊗ X`. -/
def freeMod (X : C) : Mod C B where
  X := B ⊗ X
  mod :=
    { smul := (α_ B B X).inv ≫ μ[B] ▷ X
      one_smul := by
        change η[B] ▷ (B ⊗ X) ≫ (α_ _ _ _).inv ≫ μ[B] ▷ X = (λ_ _).hom
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
        monoidal
      mul_smul := by
        change μ[B] ▷ (B ⊗ X) ≫ (α_ _ _ _).inv ≫ μ[B] ▷ X =
          (α_ _ _ _).hom ≫ B ◁ ((α_ _ _ _).inv ≫ μ[B] ▷ X) ≫ (α_ _ _ _).inv ≫ μ[B] ▷ X
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
        monoidal }

/-- Extension of scalars along `η : 𝟙 ⟶ B`, the free module functor `X ↦ B ⊗ X`. -/
def freeFunctor : Mod C (𝟙_ C) ⥤ Mod C B where
  obj M := freeMod B M.X
  map {M N} f := Mod.Hom.mk' (M := freeMod B M.X) (N := freeMod B N.X) (B ◁ f.hom) (by
    change ((α_ _ _ _).inv ≫ μ[B] ▷ M.X) ≫ B ◁ f.hom =
      B ◁ B ◁ f.hom ≫ (α_ _ _ _).inv ≫ μ[B] ▷ N.X
    rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc])
  map_id M := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_id _ _)
  map_comp f g := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_comp _ _ _)

/-- The action `B ⊗ N → N` of a `B`-module, typed in `⊗`. -/
def act (N : Mod C B) : B ⊗ N.X ⟶ N.X := γ[B, N.X]

@[reassoc]
theorem act_one (N : Mod C B) : η[B] ▷ N.X ≫ act B N = (λ_ N.X).hom :=
  ModObj.one_smul (M := B) N.X

@[reassoc]
theorem act_assoc (N : Mod C B) :
    B ◁ act B N ≫ act B N = (α_ B B N.X).inv ≫ μ[B] ▷ N.X ≫ act B N :=
  ModObj.assoc_flip (M := B) N.X

theorem restrict_comm (M : Mod C (𝟙_ C)) (N : Mod C B) (u : M.X ⟶ N.X) :
    ModObj.smul (M := 𝟙_ C) (self := M.mod) ≫ u = 𝟙_ C ◁ u ≫ η[B] ▷ N.X ≫ act B N := by
  rw [smul_unit, act_one]
  simp

theorem extend_comm (M : Mod C (𝟙_ C)) (N : Mod C B) (u : M.X ⟶ N.X) :
    ((α_ B B M.X).inv ≫ μ[B] ▷ M.X) ≫ B ◁ u ≫ act B N =
      B ◁ (B ◁ u ≫ act B N) ≫ act B N := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, act_assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]

theorem extend_restrict (M : Mod C (𝟙_ C)) (N : Mod C B) (g : B ⊗ M.X ⟶ N.X)
    (h : ((α_ B B M.X).inv ≫ μ[B] ▷ M.X) ≫ g = B ◁ g ≫ act B N) :
    B ◁ ((λ_ M.X).inv ≫ η[B] ▷ M.X ≫ g) ≫ act B N = g := by
  rw [Category.assoc] at h
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← h, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, MonObj.mul_one]
  monoidal

theorem restrict_extend (M : Mod C (𝟙_ C)) (N : Mod C B) (u : M.X ⟶ N.X) :
    (λ_ M.X).inv ≫ η[B] ▷ M.X ≫ B ◁ u ≫ act B N = u := by
  rw [← whisker_exchange_assoc, act_one]
  simp

theorem extend_comp {M' M : Mod C (𝟙_ C)} (N : Mod C B) (a : M'.X ⟶ M.X) (b : M.X ⟶ N.X) :
    B ◁ (a ≫ b) ≫ act B N = B ◁ a ≫ B ◁ b ≫ act B N := by
  simp

theorem restrict_comp (M : Mod C (𝟙_ C)) {N N' : Mod C B} (a : B ⊗ M.X ⟶ N.X)
    (b : N.X ⟶ N'.X) :
    (λ_ M.X).inv ≫ η[B] ▷ M.X ≫ a ≫ b = ((λ_ M.X).inv ≫ η[B] ▷ M.X ≫ a) ≫ b := by
  simp

/-- `Hom_B(B ⊗ X, N) ≃ Hom(X, N)`, restriction along `X ≅ 𝟙 ⊗ X → B ⊗ X`. -/
def freeHomEquiv (M : Mod C (𝟙_ C)) (N : Mod C B) :
    ((freeFunctor B).obj M ⟶ N) ≃ (M ⟶ (Mod.comap (D := C) η[B]).obj N) where
  toFun g := Mod.Hom.mk' (M := M) (N := (Mod.comap (D := C) η[B]).obj N)
    ((λ_ M.X).inv ≫ η[B] ▷ M.X ≫ g.hom) (restrict_comm B M N ((λ_ M.X).inv ≫ η[B] ▷ M.X ≫ g.hom))
  invFun h := Mod.Hom.mk' (M := freeMod B M.X) (N := N) (B ◁ h.hom ≫ act B N)
    (extend_comm B M N h.hom)
  left_inv g := Mod.hom_ext _ _ (extend_restrict B M N g.hom g.isModHom.smul_hom)
  right_inv h := Mod.hom_ext _ _ (restrict_extend B M N h.hom)

/-- Extension of scalars along the unit `η : 𝟙 ⟶ B`: the free module functor `X ↦ B ⊗ X`, left
adjoint to restriction `Mod_B ⥤ Mod_𝟙`. -/
def unitScalarExtension : ScalarExtension C η[B] where
  functor := freeFunctor B
  adj := Adjunction.mkOfHomEquiv
    { homEquiv := freeHomEquiv B
      homEquiv_naturality_left_symm := fun {_ _ N} f g =>
        Mod.hom_ext _ _ (extend_comp B N f.hom g.hom)
      homEquiv_naturality_right := fun {M _ _} f g =>
        Mod.hom_ext _ _ (restrict_comp B M f.hom g.hom) }

end Scalar

section Translation

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G] (D : Type*) [Category D]
  [MonoidalLeftAction (Rep.FinDim k G) D]

/-- Extension of scalars along the right translation `r_g` of `Fun(G)`: the translation
`T_g = Res_{r_g⁻¹}` of `D_G`, left adjoint (indeed inverse) to `Res_{r_g}`. -/
def rightTranslationScalarExtension (g : G) :
    ScalarExtension D (Rep.FinDim.rightTranslation k G g) where
  functor := (DeEquivariantization.translateEquivalence D g).functor
  adj := (DeEquivariantization.translateEquivalence D g).toAdjunction

end Translation

section Extension

open _root_.CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B)

omit [MonObj A] in
/-- Associativity of `B` acting on the right of `B` through `f`. -/
theorem mul_f_assoc : μ[B] ▷ A ≫ B ◁ f ≫ μ[B] = (α_ B B A).hom ≫ B ◁ (B ◁ f ≫ μ[B]) ≫ μ[B] := by
  rw [← whisker_exchange_assoc, MonObj.mul_assoc, associator_naturality_right_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc]

omit [MonObj A] in
/-- `1 · f(a) = f(a)`. -/
theorem unit_f : (λ_ A).inv ≫ η[B] ▷ A ≫ B ◁ f ≫ μ[B] = f := by
  rw [← whisker_exchange_assoc, MonObj.one_mul]
  simp

omit [MonObj A] in
/-- `f(a) · 1 = f(a)`. -/
theorem f_unit : (ρ_ A).inv ≫ A ◁ η[B] ≫ f ▷ B ≫ μ[B] = f := by
  rw [whisker_exchange_assoc, MonObj.mul_one]
  simp

variable [IsMonHom f] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]

/-- `B ◁ γ_M`, one of the two actions of `A` on `B ⊗ M`. -/
def extLeft (B : C) (M : Mod C A) : B ⊗ (A ⊗ M.X) ⟶ B ⊗ M.X := B ◁ act A M

/-- `A` acting on `B ⊗ M` from the right of `B`, through `f`. -/
def extRight (M : Mod C A) : B ⊗ (A ⊗ M.X) ⟶ B ⊗ M.X :=
  (α_ B A M.X).inv ≫ (B ◁ f ≫ μ[B]) ▷ M.X

/-- `B ⊗_A M`, the coequalizer of the two actions. -/
def extObj (M : Mod C A) : C := coequalizer (extLeft B M) (extRight f M)

/-- The projection `B ⊗ M → B ⊗_A M`. -/
def extπ (M : Mod C A) : B ⊗ M.X ⟶ extObj f M := coequalizer.π _ _

omit [IsMonHom f] [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)] in
@[reassoc]
theorem extπ_condition (M : Mod C A) :
    B ◁ act A M ≫ extπ f M = (α_ B A M.X).inv ≫ (B ◁ f) ▷ M.X ≫ μ[B] ▷ M.X ≫ extπ f M := by
  have := coequalizer.condition (extLeft B M) (extRight f M)
  simp only [extLeft, extRight, comp_whiskerRight, Category.assoc] at this
  exact this

/-- `X ◁ π` is again a coequalizer. -/
def extIsColimit (X : C) (M : Mod C A) :=
  isColimitOfHasCoequalizerOfPreservesColimit (tensorLeft X) (extLeft B M) (extRight f M)

omit [IsMonHom f] in
theorem ext_hom_ext (X : C) (M : Mod C A) {Z : C} {a b : X ⊗ extObj f M ⟶ Z}
    (h : X ◁ extπ f M ≫ a = X ◁ extπ f M ≫ b) : a = b :=
  Cofork.IsColimit.hom_ext (extIsColimit f X M) h

omit [IsMonHom f] [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)] in
theorem extπ_hom_ext (M : Mod C A) {Z : C} {a b : extObj f M ⟶ Z}
    (h : extπ f M ≫ a = extπ f M ≫ b) : a = b :=
  coequalizer.hom_ext h

/-- The action of `B` on `B ⊗_A M`. -/
def extAct (M : Mod C A) : B ⊗ extObj f M ⟶ extObj f M :=
  Cofork.IsColimit.desc (extIsColimit f B M) ((α_ B B M.X).inv ≫ μ[B] ▷ M.X ≫ extπ f M) (by
    change B ◁ B ◁ act A M ≫ _ = B ◁ ((α_ B A M.X).inv ≫ (B ◁ f ≫ μ[B]) ▷ M.X) ≫ _
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, extπ_condition]
    calc _ = (α_ B B (A ⊗ M.X)).inv ≫ (α_ (B ⊗ B) A M.X).inv ≫
          (μ[B] ▷ A ≫ B ◁ f ≫ μ[B]) ▷ M.X ≫ extπ f M := by monoidal
      _ = _ := by rw [mul_f_assoc]; monoidal)

omit [IsMonHom f] in
@[reassoc]
theorem extπ_act (M : Mod C A) :
    B ◁ extπ f M ≫ extAct f M = (α_ B B M.X).inv ≫ μ[B] ▷ M.X ≫ extπ f M :=
  Cofork.IsColimit.π_desc' (extIsColimit f B M) _ _

/-- `B ⊗_A M` is a `B`-module. -/
abbrev extMod (M : Mod C A) : Mod C B where
  X := extObj f M
  mod :=
    { smul := extAct f M
      one_smul := by
        change η[B] ▷ extObj f M ≫ extAct f M = (λ_ _).hom
        refine ext_hom_ext f (𝟙_ C) M ?_
        rw [whisker_exchange_assoc, extπ_act, leftUnitor_naturality]
        calc _ = (λ_ (B ⊗ M.X)).hom ≫ ((λ_ B).inv ≫ η[B] ▷ B ≫ μ[B]) ▷ M.X ≫ extπ f M := by
              monoidal
          _ = _ := by rw [MonObj.one_mul]; simp
      mul_smul := by
        change μ[B] ▷ extObj f M ≫ extAct f M =
          (α_ B B _).hom ≫ B ◁ extAct f M ≫ extAct f M
        refine ext_hom_ext f (B ⊗ B) M ?_
        rw [whisker_exchange_assoc, extπ_act, associator_naturality_right_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, extπ_act]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, extπ_act]
        calc _ = (α_ (B ⊗ B) B M.X).inv ≫ (μ[B] ▷ B ≫ μ[B]) ▷ M.X ≫ extπ f M := by
              monoidal
          _ = _ := by simp only [MonObj.mul_assoc]; monoidal }

/-- The unit `M → B ⊗_A M`, `m ↦ 1 ⊗ m`. -/
def extUnit (M : Mod C A) : M.X ⟶ extObj f M := (λ_ M.X).inv ≫ η[B] ▷ M.X ≫ extπ f M

omit [IsMonHom f] in
/-- The unit is `A`-linear, `A` acting on `B ⊗_A M` through `f`. -/
@[reassoc]
theorem extUnit_linear (M : Mod C A) :
    act A M ≫ extUnit f M = A ◁ extUnit f M ≫ f ▷ extObj f M ≫ extAct f M := by
  simp only [extUnit, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, extπ_condition,
    whisker_exchange_assoc, extπ_act]
  calc _ = ((λ_ A).inv ≫ η[B] ▷ A ≫ B ◁ f ≫ μ[B]) ▷ M.X ≫ extπ f M := by monoidal
    _ = ((ρ_ A).inv ≫ A ◁ η[B] ≫ f ▷ B ≫ μ[B]) ▷ M.X ≫ extπ f M := by rw [unit_f, f_unit]
    _ = _ := by monoidal

omit [IsMonHom f] in
/-- `B ⊗ M → B ⊗ (B ⊗_A M) → B ⊗_A M` is the projection. -/
@[reassoc]
theorem extUnit_act (M : Mod C A) : B ◁ extUnit f M ≫ extAct f M = extπ f M := by
  simp only [extUnit, MonoidalCategory.whiskerLeft_comp, Category.assoc, extπ_act]
  calc _ = ((ρ_ B).inv ≫ B ◁ η[B] ≫ μ[B]) ▷ M.X ≫ extπ f M := by monoidal
    _ = _ := by rw [MonObj.mul_one]; simp

/-- The descent `B ⊗_A M → N` of `B ⊗ M → B ⊗ N → N`, for `h : M → N` `A`-linear. -/
def extDesc (M : Mod C A) (N : Mod C B) (h : M.X ⟶ N.X)
    (hh : act A M ≫ h = A ◁ h ≫ f ▷ N.X ≫ act B N) : extObj f M ⟶ N.X :=
  coequalizer.desc (B ◁ h ≫ act B N) (by
    change B ◁ act A M ≫ _ = ((α_ B A M.X).inv ≫ (B ◁ f ≫ μ[B]) ▷ M.X) ≫ _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hh]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, act_assoc]
    rw [← whisker_exchange_assoc]
    monoidal)

omit [IsMonHom f] [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)] in
@[reassoc]
theorem extπ_desc (M : Mod C A) (N : Mod C B) (h : M.X ⟶ N.X)
    (hh : act A M ≫ h = A ◁ h ≫ f ▷ N.X ≫ act B N) :
    extπ f M ≫ extDesc f M N h hh = B ◁ h ≫ act B N :=
  coequalizer.π_desc _ _

/-- Restriction of a `B`-linear `g : B ⊗_A M → N` along the unit. -/
def extHomFwd (M : Mod C A) (N : Mod C B) (g : extObj f M ⟶ N.X)
    (hg : extAct f M ≫ g = B ◁ g ≫ act B N) : M ⟶ (Mod.comap (D := C) f).obj N :=
  Mod.Hom.mk' (M := M) (N := (Mod.comap (D := C) f).obj N) (extUnit f M ≫ g) (by
    change act A M ≫ extUnit f M ≫ g = A ◁ (extUnit f M ≫ g) ≫ f ▷ N.X ≫ act B N
    rw [extUnit_linear_assoc, hg, ← whisker_exchange_assoc]
    simp)

/-- The `B`-linear extension `B ⊗_A M → N` of an `A`-linear `h : M → N`. -/
def extHomInv (M : Mod C A) (N : Mod C B) (h : M.X ⟶ N.X)
    (hh : act A M ≫ h = A ◁ h ≫ f ▷ N.X ≫ act B N) : extMod f M ⟶ N :=
  Mod.Hom.mk' (M := extMod f M) (N := N) (extDesc f M N h hh) (by
    change extAct f M ≫ _ = B ◁ _ ≫ act B N
    refine ext_hom_ext f B M ?_
    rw [extπ_act_assoc, extπ_desc, ← MonoidalCategory.whiskerLeft_comp_assoc, extπ_desc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, act_assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc])

omit [IsMonHom f] in
theorem extDesc_unit (M : Mod C A) (N : Mod C B) (g : extObj f M ⟶ N.X)
    (hg : extAct f M ≫ g = B ◁ g ≫ act B N) (hh : act A M ≫ extUnit f M ≫ g =
      A ◁ (extUnit f M ≫ g) ≫ f ▷ N.X ≫ act B N) :
    extDesc f M N (extUnit f M ≫ g) hh = g := by
  refine extπ_hom_ext f M ?_
  rw [extπ_desc, MonoidalCategory.whiskerLeft_comp_assoc, ← hg, extUnit_act_assoc]

omit [IsMonHom f] [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)] in
theorem extUnit_desc (M : Mod C A) (N : Mod C B) (h : M.X ⟶ N.X)
    (hh : act A M ≫ h = A ◁ h ≫ f ▷ N.X ≫ act B N) : extUnit f M ≫ extDesc f M N h hh = h := by
  simp only [extUnit, Category.assoc, extπ_desc]
  rw [← whisker_exchange_assoc, act_one]
  simp

/-- `Hom_B(B ⊗_A M, N) ≃ Hom_A(M, N)`. -/
def extHomEquiv (M : Mod C A) (N : Mod C B) :
    (extMod f M ⟶ N) ≃ (M ⟶ (Mod.comap (D := C) f).obj N) where
  toFun g := extHomFwd f M N g.hom g.isModHom.smul_hom
  invFun h := extHomInv f M N h.hom h.isModHom.smul_hom
  left_inv g := Mod.hom_ext _ _ (extDesc_unit f M N g.hom g.isModHom.smul_hom
    (extHomFwd f M N g.hom g.isModHom.smul_hom).isModHom.smul_hom)
  right_inv h := Mod.hom_ext _ _ (extUnit_desc f M N h.hom h.isModHom.smul_hom)

/-- Extension of scalars along an algebra map `f : A ⟶ B`: `M ↦ B ⊗_A M`, left adjoint to
restriction. -/
def scalarExtension : ScalarExtension C f where
  functor := Adjunction.leftAdjointOfEquiv (G := Mod.comap (D := C) f) (extHomEquiv f)
    (fun _ _ _ _ _ => Mod.hom_ext _ _ (by exact (Category.assoc _ _ _).symm))
  adj := Adjunction.adjunctionOfEquivLeft _ _

end Extension

section FunVia

variable (k : Type u) [Field k] {G H : Type u} [Group G] [Group H] (φ : G →* H)

/-- `Fun(H)` as an object of `Repr(G)`, `G` acting by left translation through `φ`
(for `φ : G → G/N` the quotient map, this is `Fun(G/N) = Fun(G)^N`). -/
abbrev funVia : Rep.{u} k G :=
  Rep.of ((TannakaDuality.FiniteGroup.leftRegular (k := k) (G := H)).comp φ)

/-- `Fun(H)` is an algebra of `Repr(G)`: pointwise product and constant unit. -/
local instance funViaMonObj : MonObj (funVia k φ) where
  one := Rep.ofHom ⟨Algebra.linearMap k (H → k), fun g => by
    ext
    simp only [Representation.trivial, MonoidHom.one_apply, LinearMap.coe_comp,
      Function.comp_apply, Module.End.one_apply, Algebra.linearMap_apply, Pi.algebraMap_apply,
      Algebra.algebraMap_self, map_one, MonoidHom.coe_comp,
      TannakaDuality.FiniteGroup.leftRegular_apply, Pi.one_apply]⟩
  mul := Rep.ofHom ⟨LinearMap.mul' k (H → k), fun g => by
    ext x y t
    simp only [Representation.tprod_apply, TensorProduct.AlgebraTensorModule.curry_apply,
      LinearMap.restrictScalars_self, TensorProduct.curry_apply, LinearMap.coe_comp,
      Function.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, Pi.mul_apply,
      MonoidHom.coe_comp, TannakaDuality.FiniteGroup.leftRegular_apply]⟩
  one_mul := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y => ?_))
    funext t
    simp only [Rep.tensorUnit_V, Rep.tensor_V, Rep.tensor_ρ, Rep.tensorUnit_ρ, Rep.hom_comp,
      ConcreteCategory.hom_ofHom, Rep.hom_whiskerRight,
      Representation.IntertwiningMap.comp_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_rTensor, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.rTensor_tmul, Algebra.linearMap_apply, LinearMap.mul'_apply, Pi.mul_apply,
      Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Rep.hom_hom_leftUnitor,
      Representation.TensorProduct.toLinearMap_lid, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
      Pi.smul_apply, smul_eq_mul]
  mul_one := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y => ?_))
    funext t
    simp only [Rep.tensorUnit_V, Rep.tensor_V, Rep.tensor_ρ, Rep.tensorUnit_ρ, Rep.hom_comp,
      ConcreteCategory.hom_ofHom, Rep.hom_whiskerLeft,
      Representation.IntertwiningMap.comp_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_lTensor, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.lTensor_tmul, Algebra.linearMap_apply, LinearMap.mul'_apply, Pi.mul_apply,
      Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, _root_.mul_comm,
      Rep.hom_hom_rightUnitor, Representation.TensorProduct.toLinearMap_rid, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, Pi.smul_apply, smul_eq_mul]
  mul_assoc := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext
      (TensorProduct.ext_threefold fun x y z => ?_))
    funext t
    simp only [Rep.tensor_V, Rep.tensor_ρ, Rep.hom_comp, ConcreteCategory.hom_ofHom,
      Rep.hom_whiskerRight, Representation.IntertwiningMap.comp_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_rTensor, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.rTensor_tmul, LinearMap.mul'_apply, Pi.mul_apply, _root_.mul_assoc,
      Rep.hom_whiskerLeft, Rep.hom_hom_associator,
      Representation.IntertwiningMap.toLinearMap_lTensor,
      Representation.TensorProduct.toLinearMap_assoc, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]

/-- Pullback of functions along `φ`, `Fun(H) ⟶ Fun(G)`, `x ↦ x ∘ φ`. -/
def funPullback : funVia k φ ⟶ (Rep.regularAlgebra k G).X :=
  Rep.ofHom ⟨LinearMap.funLeft k k φ, fun g => by
    ext x t
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply,
      MonoidHom.coe_comp, TannakaDuality.FiniteGroup.leftRegular_apply, map_mul, map_inv]⟩

/-- The pullback is an algebra map. -/
instance : IsMonHom (funPullback k φ) where
  one_hom := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun c => ?_))
    funext x
    simp only [Rep.tensorUnit_V, Rep.tensorUnit_ρ, MonObj.one, funPullback, Rep.hom_comp,
      ConcreteCategory.hom_ofHom, Representation.IntertwiningMap.comp_toLinearMap,
      LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply, LinearMap.funLeft_apply,
      Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  mul_hom := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y => ?_))
    funext t
    simp only [Rep.tensor_V, Rep.tensor_ρ, MonObj.mul, funPullback, Rep.hom_comp,
      ConcreteCategory.hom_ofHom, Representation.IntertwiningMap.comp_toLinearMap,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.mul'_apply, LinearMap.funLeft_apply,
      Pi.mul_apply, Rep.hom_tensorHom, Representation.IntertwiningMap.toLinearMap_tensor,
      TensorProduct.map_tmul]

end FunVia

attribute [local instance] funViaMonObj

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev G₂ : Type := Multiplicative (ZMod 2)

/-- The group `ℤ/4`, written multiplicatively. -/
abbrev G₄ : Type := Multiplicative (ZMod 4)

/-- Extension of scalars on `Rep_ℚ(ℤ/4)` (acting on itself) along the right translation
`r_1 : Fun(ℤ/4) ⟶ Fun(ℤ/4)` by the generator, a non-unit algebra automorphism: `M ↦ M` with
`Fun(ℤ/4)` acting through `r_1⁻¹` (DGNO, On braided fusion categories I, §4.1.4 and Remark 4.33,
formula (76), with `f` an automorphism of `A`). -/
def scalarExtensionTranslation :
    ScalarExtension (Rep.FinDim ℚ G₄) (Rep.FinDim.rightTranslation ℚ G₄ (Multiplicative.ofAdd 1)) :=
  rightTranslationScalarExtension (Rep.FinDim ℚ G₄) (Multiplicative.ofAdd 1)

/-- Reduction mod `2`, `ℤ/4 ⟶ ℤ/2 = (ℤ/4)/N` with `N = {0, 2}`. -/
def reduce : G₄ →* G₂ :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : (2 : ℕ) ∣ 4) (ZMod 2)).toAddMonoidHom

/-- Extension of scalars on `Repr_ℚ(ℤ/4)` (acting on itself) along the algebra inclusion
`A_F = Fun(ℤ/4)^N = Fun(ℤ/2) ⊂ A = Fun(ℤ/4)`, `N = {0, 2}` (pullback along reduction mod `2`,
`F = Rep(ℤ/2) ⊂ E = Rep(ℤ/4)`): `Ψ(M) = A ⊗_{A_F} M`, the coequalizer of the two actions of
`A_F` on `A ⊗ M`, left adjoint to restriction (DGNO, On braided fusion categories I,
Remark 4.33, formula (76)). -/
def scalarExtensionQuotient : ScalarExtension (Rep ℚ G₄) (funPullback ℚ reduce) :=
  scalarExtension (funPullback ℚ reduce)

/-- The algebra map `Fun(ℤ/2) ⟶ Fun(ℤ/4)` of `scalarExtensionQuotient` is not an isomorphism:
the indicator of `0 ∈ ℤ/4` is not pulled back from `ℤ/2`. -/
theorem funPullback_reduce_not_isIso : ¬ IsIso (funPullback ℚ reduce) := by
  intro h
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (funPullback ℚ reduce)).2
    (Pi.single (1 : G₄) 1 : G₄ → ℚ)
  have h1 := congrFun hx 1
  have h2 := congrFun hx (Multiplicative.ofAdd 2)
  have e : reduce (Multiplicative.ofAdd 2) = 1 := by decide
  simp only [funPullback, ConcreteCategory.hom_ofHom] at h1 h2
  simp [Pi.single_eq_of_ne (show (Multiplicative.ofAdd 2 : G₄) ≠ 1 by decide)] at h1 h2
  exact one_ne_zero (h1.symm.trans h2)

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.DeEquivariantization
