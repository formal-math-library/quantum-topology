import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.Lemmas.HigherCat.ClosedCellsUnit

/-!
# The indices with a given number of labels

A diagram on `Γ × (Δᵒᵖ)ⁿ` gives, for each number of labels, a diagram on `(Δᵒᵖ)ⁿ` by
restriction.  Restriction is right adjoint to extension by the maps out of that number of labels,
so it keeps injective fibrancy and maps out of an extension are maps into the restriction.  A
diagram in which forgetting the labels changes nothing has the maps of its restriction to no
label; into a target whose levels without labels are contractible these form contractible spaces.

## Main definitions

* `TangleGeneral.Values.atLabels r N`: the indices with `r` labels.
* `TangleGeneral.Values.extendLabels r N`, `extendLabelsAdjunction`: extension from these indices.
* `TangleGeneral.Values.toNone`, `fromNone`: forgetting and creating labels.

## Main results

* `TangleGeneral.Values.isInjectivelyFibrant_atLabels`
* `TangleGeneral.Values.isWeakEquivalence_extendLabels`: maps out of an extension.
* `TangleGeneral.Values.isWeakEquivalence_precomp_of_noLabels`: maps out of diagrams without
  labels.
* `TangleGeneral.Values.isWeakEquivalence_toUnit_model_zero`: models of targets are contractible
  without labels.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat

noncomputable section

namespace TangleGeneral.Values

/-- The indices with `r` labels. -/
abbrev atLabels (r N : ℕ) : (Fin N → SimplexCategory)ᵒᵖ ⥤ CobordismLow.Local.Index N :=
  Prod.sectR (C := SegalGamma) r _

/-- The maps of labels out of `⟨r⟩`, as a diagram. -/
abbrev labelHom (r N : ℕ) : CobordismLow.Local.Diagram N :=
  CategoryTheory.Prod.fst _ _ ⋙ coyoneda.obj (op (r : SegalGamma)) ⋙ discrete

/-- The extension of a diagram from `r` labels: a simplex at an index is a map of labels out of
`⟨r⟩` with a simplex at the multi-index. -/
abbrev extendLabels (r N : ℕ) :
    ((Fin N → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⥤ CobordismLow.Local.Diagram N :=
  (Functor.whiskeringLeft _ _ SSet.{0}).obj (CategoryTheory.Prod.snd _ _) ⋙
    tensorLeft (labelHom r N)

variable {N : ℕ}

/-- Extension is left adjoint to restriction to the indices with `r` labels. -/
def extendLabelsAdjunction (r N : ℕ) :
    extendLabels r N ⊣ (Functor.whiskeringLeft _ _ SSet.{0}).obj (atLabels r N) where
  unit :=
    { app := fun W ↦
        { app := fun J ↦
            ({ app := fun l ↦ ↾fun w : (W.obj J).obj l ↦
                  (show ((labelHom r N).obj ((atLabels r N).obj J)).obj l × (W.obj J).obj l from
                    (𝟙 ((atLabels r N).obj J).1, w))
               naturality := fun _ _ _ ↦ rfl } :
              W.obj J ⟶ ((extendLabels r N).obj W).obj ((atLabels r N).obj J))
          naturality := fun J J' a ↦ by
            ext l w
            refine Prod.ext ?_ rfl
            exact (Category.id_comp _).symm }
      naturality := fun _ _ _ ↦ rfl }
  counit :=
    { app := fun A ↦
        { app := fun d ↦
            { app := fun l ↦ ↾fun z ↦
                (A.map ((z.1, 𝟙 d.2) : (atLabels r N).obj d.2 ⟶ d)).app l z.2
              naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦
                NatTrans.naturality_apply
                  (A.map ((z.1, 𝟙 d.2) : (atLabels r N).obj d.2 ⟶ d)) g z.2 }
          naturality := fun d d' a ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
            change (A.map ((z.1 ≫ a.1, 𝟙 d'.2) : (atLabels r N).obj d'.2 ⟶ d')).app l
                ((A.map ((atLabels r N).map a.2)).app l z.2) =
              (A.map a).app l ((A.map ((z.1, 𝟙 d.2) : (atLabels r N).obj d.2 ⟶ d)).app l z.2)
            rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← A.map_comp, ← A.map_comp]
            exact congrArg (fun t ↦ (A.map t).app l z.2) (Prod.ext (Category.id_comp (z.1 ≫ a.1))
              ((Category.comp_id a.2).trans (Category.id_comp a.2).symm)) }
      naturality := fun A B φ ↦ by
        ext d l z
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          (φ.naturality ((z.1, 𝟙 d.2) : (atLabels r N).obj d.2 ⟶ d)) l) z.2).symm }
  left_triangle_components W := by
    ext d l z
    refine Prod.ext (Category.id_comp z.1) ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_id d.2) l) z.2
  right_triangle_components A := by
    ext J l w
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id ((atLabels r N).obj J)) l) w

instance (r : ℕ) {W W' : (Fin N → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (i : W ⟶ W') [Mono i] :
    Mono ((extendLabels r N).map i) := by
  have : ∀ d, Mono (((extendLabels r N).map i).app d) := fun d ↦ by
    have : ∀ l, Mono ((((extendLabels r N).map i).app d).app l) := fun l ↦
      (mono_iff_injective _).2 fun z z' e ↦ Prod.ext (congrArg Prod.fst e :)
        ((mono_iff_injective _).1 (inferInstanceAs (Mono ((i.app d.2).app l)))
          (congrArg Prod.snd e :))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- Restriction to the indices with `r` labels keeps injective fibrancy. -/
theorem isInjectivelyFibrant_atLabels {Z : CobordismLow.Local.Diagram N}
    (hZ : Canon.IsInjectivelyFibrant Z) (r : ℕ) :
    Canon.IsInjectivelyFibrant (atLabels r N ⋙ Z) := fun P Q i hi hw u ↦ by
  obtain ⟨v, hv⟩ := hZ ((extendLabels r N).map i) inferInstance
    (fun d ↦ (hw d.2).whiskerLeft ((labelHom r N).obj d))
    (((extendLabelsAdjunction r N).homEquiv P Z).symm u)
  exact ⟨(extendLabelsAdjunction r N).homEquiv Q Z v,
    ((extendLabelsAdjunction r N).homEquiv P Z).symm.injective
      (((extendLabelsAdjunction r N).homEquiv_naturality_left_symm _ _).trans
        ((congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _)).trans hv))⟩

/-- Maps out of an extension are maps into the restriction. -/
theorem isWeakEquivalence_extendLabels (r : ℕ) (W : (Fin N → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (Z : CobordismLow.Local.Diagram N) :
    Canon.IsWeakEquivalence (CobordismLow.Powers.reindexMap (atLabels r N)
        ((extendLabels r N).obj W) Z ≫
      Canon.mapSpace.precomp ((extendLabelsAdjunction r N).unit.app W) (atLabels r N ⋙ Z)) := by
  let f := CobordismLow.Powers.reindexMap (atLabels r N) ((extendLabels r N).obj W) Z ≫
    Canon.mapSpace.precomp ((extendLabelsAdjunction r N).unit.app W) (atLabels r N ⋙ Z)
  have (l : SimplexCategoryᵒᵖ) : IsIso (f.app l) := by
    let D : SSet.{0} := SSet.stdSimplex.obj l.unop
    let e : (extendLabels r N).obj (W ⋙ tensorRight D) ≅
        (extendLabels r N).obj W ⋙ tensorRight D :=
      NatIso.ofComponents (fun d ↦ (α_ ((labelHom r N).obj d) (W.obj d.2) D).symm)
        fun {d d'} a ↦ rfl
    rw [isIso_iff_bijective]
    exact (((extendLabelsAdjunction r N).homEquiv (W ⋙ tensorRight D) Z).bijective.comp
      ((Iso.homCongr e (Iso.refl Z)).symm.bijective) :)
  have : IsIso f := NatIso.isIso_of_isIso_app _
  exact Canon.IsWeakEquivalence.of_isIso f

/-- Forgetting the labels of indices. -/
def toNone (N : ℕ) :
    𝟭 (CobordismLow.Local.Index N) ⟶ CategoryTheory.Prod.snd _ _ ⋙ atLabels 0 N where
  app d := (SegalGamma.zeroHom d.1, 𝟙 d.2)
  naturality _ _ a :=
    Prod.ext rfl ((Category.comp_id a.2).trans (Category.id_comp a.2).symm)

/-- Creating labels from none. -/
def fromNone (N : ℕ) :
    CategoryTheory.Prod.snd _ _ ⋙ atLabels 0 N ⟶ 𝟭 (CobordismLow.Local.Index N) where
  app d := (SegalGamma.unitHom d.1, 𝟙 d.2)
  naturality _ _ a :=
    Prod.ext (SegalGamma.hom_zero_ext _ _)
      ((Category.comp_id a.2).trans (Category.id_comp a.2).symm)

section

variable {J : Type} [SmallCategory J] {X X' Z : J ⥤ SSet.{0}}

/-- Restriction along any map is a weak equivalence into an injectively fibrant diagram with
contractible levels. -/
theorem isWeakEquivalence_precomp_of_contractible (hZ : Canon.IsInjectivelyFibrant Z)
    (h : ∀ j, Canon.IsWeakEquivalence (toUnit (Z.obj j))) (g : X ⟶ X') :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp g Z) := by
  let T : J ⥤ SSet.{0} := (Functor.const J).obj (𝟙_ SSet.{0})
  let t : Z ⟶ T := { app := fun j ↦ toUnit (Z.obj j), naturality := fun _ _ _ ↦ toUnit_unique _ _ }
  have hT : Canon.IsInjectivelyFibrant T := fun A B i _ _ u ↦
    ⟨{ app := fun j ↦ toUnit (B.obj j), naturality := fun _ _ _ ↦ toUnit_unique _ _ },
      NatTrans.ext (funext fun _ ↦ toUnit_unique _ _)⟩
  have ht := Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise (g := t) h hZ hT
  have hg : IsIso (Canon.mapSpace.precomp g T) := by
    have (l : SimplexCategoryᵒᵖ) : IsIso ((Canon.mapSpace.precomp g T).app l) := by
      rw [isIso_iff_bijective]
      exact ⟨fun a b _ ↦ NatTrans.ext (funext fun _ ↦ toUnit_unique _ _),
        fun b ↦ ⟨{ app := fun j ↦ toUnit _, naturality := fun _ _ _ ↦ toUnit_unique _ _ },
          NatTrans.ext (funext fun _ ↦ toUnit_unique _ _)⟩⟩
    exact NatIso.isIso_of_isIso_app _
  refine (Canon.IsWeakEquivalence.comp_iff_left (ht X)).1 ?_
  have e : Canon.mapSpace.precomp g Z ≫ Canon.mapSpace.postcomp X t =
      Canon.mapSpace.postcomp X' t ≫ Canon.mapSpace.precomp g T := rfl
  rw [e]
  exact (ht X').comp (Canon.IsWeakEquivalence.of_isIso _)

end

variable {X X' Z : CobordismLow.Local.Diagram N}

/-- A diagram in which forgetting the labels changes nothing has the maps of its restriction to
no label. -/
theorem isIso_reindexMap_atLabels_zero
    (hX : ∀ d, X.map ((toNone N).app d ≫ (fromNone N).app d) = 𝟙 _) :
    IsIso (CobordismLow.Powers.reindexMap (atLabels 0 N) X Z) := by
  refine ⟨CobordismLow.Powers.reindexMap (CategoryTheory.Prod.snd _ _) (atLabels 0 N ⋙ X)
    (atLabels 0 N ⋙ Z) ≫ Canon.mapSpace.precomp (Functor.whiskerRight (toNone N) X) _ ≫
      Canon.mapSpace.postcomp X (Functor.whiskerRight (fromNone N) Z), ?_, ?_⟩
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
      NatTrans.ext (funext fun d ↦ ?_)
    change (X.map ((toNone N).app d) ▷ _ ≫ φ.app ((atLabels 0 N).obj d.2)) ≫
      Z.map ((fromNone N).app d) = φ.app d
    refine (Category.assoc _ _ _).trans
      ((congrArg (X.map ((toNone N).app d) ▷ _ ≫ ·) (φ.naturality ((fromNone N).app d)).symm).trans
        ((comp_whiskerRight_assoc _ _ _ _).symm.trans ?_))
    refine (congrArg (· ▷ _ ≫ φ.app d) ((X.map_comp _ _).symm.trans (hX d))).trans ?_
    exact (congrArg (· ≫ φ.app d) (id_whiskerRight _ _)).trans (Category.id_comp _)
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ψ ↦
      NatTrans.ext (funext fun J ↦ ?_)
    change (X.map ((toNone N).app ((atLabels 0 N).obj J)) ▷ _ ≫ ψ.app J) ≫
      Z.map ((fromNone N).app ((atLabels 0 N).obj J)) = ψ.app J
    have e₁ : (toNone N).app ((atLabels 0 N).obj J) = 𝟙 _ :=
      Prod.ext (SegalGamma.hom_zero_ext _ _) rfl
    have e₂ : (fromNone N).app ((atLabels 0 N).obj J) = 𝟙 _ :=
      Prod.ext (SegalGamma.hom_zero_ext _ _) rfl
    rw [e₁, e₂]
    refine (congrArg₂ (fun a b ↦ (a ▷ SSet.stdSimplex.obj l.unop ≫ ψ.app J) ≫ b)
      (X.map_id _) (Z.map_id _)).trans ((Category.comp_id _).trans ?_)
    exact (congrArg (· ≫ ψ.app J) (id_whiskerRight _ _)).trans (Category.id_comp _)

/-- Restriction along a map of diagrams in which forgetting the labels changes nothing is a weak
equivalence into a target with contractible levels without labels. -/
theorem isWeakEquivalence_precomp_of_noLabels (hZ : Canon.IsInjectivelyFibrant Z)
    (h₀ : ∀ J, Canon.IsWeakEquivalence (toUnit (Z.obj ((atLabels 0 N).obj J))))
    (hX : ∀ d, X.map ((toNone N).app d ≫ (fromNone N).app d) = 𝟙 _)
    (hX' : ∀ d, X'.map ((toNone N).app d ≫ (fromNone N).app d) = 𝟙 _) (g : X ⟶ X') :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp g Z) := by
  have := isIso_reindexMap_atLabels_zero (Z := Z) hX
  have := isIso_reindexMap_atLabels_zero (Z := Z) hX'
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso
    (CobordismLow.Powers.reindexMap (atLabels 0 N) X Z))).1 ?_
  rw [CobordismLow.Powers.precomp_comp_reindexMap]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp
    (isWeakEquivalence_precomp_of_contractible (isInjectivelyFibrant_atLabels hZ 0) h₀ _)

/-- The model of a target is contractible without labels. -/
theorem isWeakEquivalence_toUnit_model_zero {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
    (hC : CobordismLow.Local.IsTarget C) (J : (Fin N → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence
      (toUnit ((CobordismLow.Local.model C).obj (CobordismLow.Local.Index.mk 0 J.unop))) := by
  have e : ∀ {A B : SSet.{0}} (f : A ⟶ B), Canon.IsWeakEquivalence f →
      Canon.IsWeakEquivalence (toUnit A) → Canon.IsWeakEquivalence (toUnit B) := fun f hf hA ↦
    (Canon.IsWeakEquivalence.comp_iff_right hf).1 (toUnit_unique (f ≫ toUnit _) (toUnit _) ▸ hA)
  refine e _ (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _) ?_
  have h : Canon.IsWeakEquivalence _ :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).2 (hC.special 0 J)
  have : IsIso (toUnit (∏ᶜ fun _ : Fin 0 ↦ (C.obj (1 : ℕ)).obj J)) :=
    ⟨Pi.lift fun β ↦ β.elim0, Pi.hom_ext _ _ fun β ↦ β.elim0, toUnit_unique _ _⟩
  have h' := h.comp (Canon.IsWeakEquivalence.of_isIso
    (toUnit (∏ᶜ fun _ : Fin 0 ↦ (C.obj (1 : ℕ)).obj J)))
  rwa [toUnit_unique (_ ≫ toUnit _) (toUnit _)] at h'

end TangleGeneral.Values
