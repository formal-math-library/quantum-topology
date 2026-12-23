/-
Tests for biexact internal Homs.
-/
import Canon.Lemmas.Links2.InternalHom.LinearOrder
import Canon.Lemmas.TensorCat.ExactModuleInjective
import Canon.Lemmas.TensorCat.ModuleCategoryNonExact
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Published2.InternalHom.Biexact
import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# Tests for biexact internal Homs

* The theorem of the sources: for a module category over a multitensor category with enough
  projective objects, the internal Hom is biexact if and only if the module category is exact.
* An example: the regular module category of a finite multitensor category.
* The modules over the dual numbers, a module category over vector spaces, fail the condition.
* In general neither of the two variables can be left out: two linear orders with an internal Hom
  that is exact in only one of them.
-/

namespace Published2.InternalHomBiexactSanity

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction TensorCat Opposite
open InternalHom LinearOrderFunctor OrderDual
open scoped SemilatticeInf

universe w v u₁ u₂ u

/-! ### Biexact internal Homs and exact module categories -/

section Exact

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [HasInternalHom C M]

/-- A module category with a biexact internal Hom is exact. -/
theorem isExactModuleCategory_of_isBiexact [IsModuleCategory k C M] (h : IsBiexact C M) :
    IsExactModuleCategory k C M where
  projective_actionObj P m hP := by
    have : PreservesFiniteColimits (internalHomFunctor C m) := (h.exact_right m).2
    exact (internalHomAdjunction C m).map_projective P hP

private theorem homEquiv_comp_conjugateEquiv {A : Type u₁} [Category.{v} A] {B : Type u₂}
    [Category.{v} B] {L₁ L₂ : A ⥤ B} {R₁ R₂ : B ⥤ A} (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁)
    {X : A} {n : B} (g : L₁.obj X ⟶ n) :
    a₁.homEquiv X n g ≫ (conjugateEquiv a₁ a₂ α).app n = a₂.homEquiv X n (α.app X ≫ g) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    (conjugateEquiv a₁ a₂ α).naturality, reassoc_of% unit_conjugateEquiv a₁ a₂ α X,
    R₂.map_comp]

private theorem exactFunctor_of_epi {A : Type u₁} [Category.{v} A] {B : Type u₂}
    [Category.{v} B] [Abelian A] [Abelian B] (F : A ⥤ B) (h : PreservesFiniteLimits F)
    (h' : ∀ {X Y : A} (f : X ⟶ Y) [Epi f], Epi (F.map f)) : exactFunctor A B F := by
  have : F.Additive := F.additive_of_preserves_binary_products
  exact ⟨h, (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).2 fun S hS =>
    ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).1 h S hS).1,
      have := hS.epi_g
      h' S.g⟩⟩

/-- An exact module category over a multitensor category has a biexact internal Hom. -/
theorem isBiexact_of_isExactModuleCategory [IsMultitensor k C] [EnoughProjectives C]
    [IsExactModuleCategory k C M] : IsBiexact C M := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  obtain ⟨aM, haM⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst haM
  obtain ⟨aC, haC⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst haC
  refine ⟨fun m => exactFunctor_of_epi _ ?_ fun {n n'} p _ => ?_,
    fun n => exactFunctor_of_epi _ ?_ fun {m m'} i _ => ?_⟩
  · have : PreservesLimitsOfSize.{0, 0} (internalHomFunctor C m) :=
      (internalHomAdjunction C m).rightAdjoint_preservesLimits
    exact ⟨fun _ => inferInstance⟩
  · let Q := Projective.over ((internalHomFunctor C m).obj n')
    have hQ : Projective ((actionRight C m).obj Q) :=
      IsExactModuleCategory.projective_actionObj (k := k) Q m inferInstance
    let l : (actionRight C m).obj Q ⟶ n := Projective.factorThru
      (((internalHomAdjunction C m).homEquiv _ _).symm (Projective.π _)) p
    refine epi_of_epi_fac (f := (internalHomAdjunction C m).homEquiv _ _ l)
      (h := Projective.π ((internalHomFunctor C m).obj n')) ?_
    rw [← (internalHomAdjunction C m).homEquiv_naturality_right, Projective.factorThru_comp,
      Equiv.apply_symm_apply]
  · refine ⟨fun J _ _ => ?_⟩
    let H := (internalHomBifunctor C M).flip.obj n
    have : PreservesLimitsOfShape J (H ⋙ yoneda) :=
      preservesLimitsOfShape_of_evaluation _ J fun X => by
        have := preservesFiniteColimits_actionLeft M X.unop
        have := preservesFiniteLimits_op (actionLeft M X.unop)
        let e : (actionLeft M X.unop).op ⋙ yoneda.obj n ≅ (H ⋙ yoneda) ⋙ (evaluation _ _).obj X :=
          NatIso.ofComponents (fun m => ((internalHomAdjunction C m.unop).homEquiv X.unop n).toIso)
            fun {m m'} f => by
              ext g
              exact (homEquiv_comp_conjugateEquiv (internalHomAdjunction C m.unop)
                (internalHomAdjunction C m'.unop) ((curriedAction C M).flip.map f.unop) g).symm
        exact preservesLimitsOfShape_of_natIso e
    exact preservesLimitsOfShape_of_reflects_of_preserves H yoneda
  · let Q := Projective.over ((internalHomFunctor C m'.unop).obj n)
    obtain ⟨r, hr⟩ := exists_retraction_actionHomRight k Q inferInstance i.unop
    let g := ((internalHomAdjunction C m'.unop).homEquiv _ _).symm
      (Projective.π ((internalHomFunctor C m'.unop).obj n))
    let r' : (actionRight C m.unop).obj Q ⟶ (actionRight C m'.unop).obj Q := r
    have e := homEquiv_comp_conjugateEquiv (internalHomAdjunction C m.unop)
      (internalHomAdjunction C m'.unop) ((curriedAction C M).flip.map i.unop) (r' ≫ g)
    rw [← Category.assoc] at e
    exact @epi_of_epi_fac _ _ _ _ _ _ _ _ (Projective.π_epi _)
      (e.trans ((congrArg _ ((congrArg (· ≫ g) hr).trans (Category.id_comp g))).trans
        (Equiv.apply_symm_apply _ _)))

/-- For a module category over a multitensor category with enough projective objects, the internal
Hom is biexact if and only if the module category is exact. -/
theorem isBiexact_iff [IsMultitensor k C] [EnoughProjectives C] [IsModuleCategory k C M] :
    IsBiexact C M ↔ IsExactModuleCategory k C M :=
  ⟨isExactModuleCategory_of_isBiexact k C M, fun _ => isBiexact_of_isExactModuleCategory k C M⟩

end Exact

/-! ### Examples -/

/-- The internal Hom of the regular module category of a finite multitensor category is biexact. -/
theorem isBiexact_self (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsMultitensor k C] [IsFiniteAbelian k C] :
    have := isExactModuleCategory_self k C
    have := hasInternalHom_of_isModuleCategory (k := k) (C := C) (M := C)
    IsBiexact C C :=
  have := isExactModuleCategory_self k C
  have := hasInternalHom_of_isModuleCategory (k := k) (C := C) (M := C)
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  isBiexact_of_isExactModuleCategory k C C

/-- The internal Hom of the modules over the dual numbers, as a module category over vector spaces,
is not biexact. -/
theorem not_isBiexact_dualNumber (k : Type u) [Field k] :
    letI := vecAction k
    ∀ [HasInternalHom (FGModuleCat.{u} k) (FGModuleCat.{u} (DualNumber k))],
      ¬ IsBiexact (FGModuleCat.{u} k) (FGModuleCat.{u} (DualNumber k)) := by
  let := vecAction k
  have := isModuleCategory_vecAction k
  intro _ h
  exact not_isExactModuleCategory_vecAction k (isExactModuleCategory_of_isBiexact k _ _ h)

/-! ### The two variables -/

/-- For linear orders the exactness in one variable does not imply that in the other. The natural
numbers in the opposite order, with the minimum as tensor product, have an internal Hom that is
exact in the second variable; in the first variable it does not preserve the initial object. -/
theorem not_isBiexact_natDual : ¬ @IsBiexact ℕᵒᵈ _ _ ℕᵒᵈ _ _ hasInternalHom_natDual := by
  have := hasInternalHom_natDual
  intro h
  let F := (internalHomBifunctor ℕᵒᵈ ℕᵒᵈ).flip.obj ⊤
  have : PreservesFiniteColimits F := (h.exact_left ⊤).2
  have hi : IsInitial (op (⊤ : ℕᵒᵈ)) := initialOpOfTerminal (Preorder.isTerminalTop ℕᵒᵈ)
  have := leOfHom ((hi.isInitialObj F).to (toDual (ofDual (F.obj (op ⊤)) + 1)))
  exact absurd (ofDual_le_ofDual.2 this) (by simp)

/-- The internal Hom `m ≤ n` of the natural numbers, on which the truth values act, is exact in the
first variable; in the second variable it does not preserve the initial object, since `0 ≤ 0` is
true. -/
theorem not_isBiexact_boolAction :
    ¬ @IsBiexact Bool _ _ ℕ _ boolAction hasInternalHom_boolAction := by
  let := boolAction
  have := hasInternalHom_boolAction
  intro h
  let F := internalHomFunctor Bool (0 : ℕ)
  have : PreservesFiniteColimits F := (h.exact_right 0).2
  have hi : IsInitial (0 : ℕ) := Preorder.isInitialBot ℕ
  have := leOfHom ((internalHomAdjunction Bool (0 : ℕ)).homEquiv true 0 (homOfLE le_rfl) ≫
    (hi.isInitialObj F).to false)
  exact absurd this (by decide)

end Published2.InternalHomBiexactSanity
