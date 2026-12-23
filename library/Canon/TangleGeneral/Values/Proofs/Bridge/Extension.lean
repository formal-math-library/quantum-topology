import Canon.TangleGeneral.Local.Proofs.Extension

/-!
# Extensions read in another target

Extensions over chosen components pass between targets, also between targets on different
indexing categories: backwards along a square of restrictions which is homotopy cartesian, and in
both directions along squares of weak equivalences.  This moves the extension theorems for
labelled diagrams to planes, through the summand and the completion.

## Main results

* `TangleGeneral.Values.extendsOver_of_cartesian`
* `TangleGeneral.Values.extendsOver_of_weakEquivalence`,
  `extendsOver_preimage_of_weakEquivalence`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.Values

variable {J J' : Type} [SmallCategory J] [SmallCategory J'] {Z X Y : J ⥤ SSet.{0}}
  {W X' Y' : J' ⥤ SSet.{0}} {α : X ⟶ Y} {β : X' ⟶ Y'} {fX : mapSpace X Z ⟶ mapSpace X' W}
  {fY : mapSpace Y Z ⟶ mapSpace Y' W}

/-- **Extensions along a homotopy cartesian square.** When the restrictions to `X` and to `X'`
form a homotopy cartesian square, extensions along `β` give extensions along `α` over the
components sent to good ones. -/
theorem extendsOver_of_cartesian (hZ : IsInjectivelyFibrant Z) (hW : IsInjectivelyFibrant W)
    [Mono α] [Mono β] (w : fY ≫ mapSpace.precomp β W = mapSpace.precomp α Z ≫ fX)
    (hpb : Canon.IsWeakEquivalence (pullback.lift fY (mapSpace.precomp α Z) w))
    {T : Set (SSet.π₀ (mapSpace X' W))} (h : Local.ExtendsOver W T β) :
    Local.ExtendsOver Z (SSet.mapπ₀ fX ⁻¹' T) α := by
  rw [Local.extendsOver_iff hZ]
  let S : Set (SSet.π₀ (mapSpace X Z)) := SSet.mapπ₀ fX ⁻¹' T
  let P := pullback (mapSpace.precomp β W) fX
  let e : mapSpace Y Z ⟶ P := pullback.lift fY (mapSpace.precomp α Z) w
  let q : P ⟶ mapSpace X Z := pullback.snd _ _
  have := Canon.mapSpace.fibration_precomp β hW
  have := Canon.mapSpace.kanComplex (X := X) hZ
  have := Canon.mapSpace.kanComplex (X := Y) hZ
  have : Fibration q := Canon.fibration_pullback_snd _ _
  have : SSet.KanComplex P := isFibrant_of_fibration q
  have he : e ≫ q = mapSpace.precomp α Z := pullback.lift_snd _ _ _
  let qS : (componentsSubcomplex P (SSet.mapπ₀ q ⁻¹' S) : SSet.{0}) ⟶
      (componentsSubcomplex _ S : SSet.{0}) :=
    componentsLift S ((componentsSubcomplex P _).ι ≫ q) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex (SSet.mapπ₀ q ⁻¹' S) z
  have hqS : Canon.IsWeakEquivalence qS := by
    refine Canon.IsWeakEquivalence.of_rlp fun A B i hi ↦ ⟨fun {u v} sq ↦ ?_⟩
    have : Mono i := hi
    have e₀ : (u ≫ (componentsSubcomplex P _).ι) ≫ q = i ≫ v ≫ (componentsSubcomplex _ S).ι := by
      rw [← Category.assoc i, ← sq.w, Category.assoc, Category.assoc, Canon.componentsLift_ι]
    obtain ⟨r, hr, hr'⟩ := h i ((u ≫ (componentsSubcomplex P _).ι) ≫ pullback.fst _ _)
      ((v ≫ (componentsSubcomplex _ S).ι) ≫ fX)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc]; exact congrArg (· ≫ fX) e₀)
      fun b ↦ by
        have hb : SSet.π₀.mk ((componentsSubcomplex _ S).ι.app _ (v.app _ b)) ∈ S :=
          Canon.π₀_mk_mem_of_componentsSubcomplex S _
        rw [Set.mem_preimage, SSet.mapπ₀_mk] at hb
        exact hb
    let l : B ⟶ P := pullback.lift r (v ≫ (componentsSubcomplex _ S).ι) hr'
    have hl : l ≫ q = v ≫ (componentsSubcomplex _ S).ι := pullback.lift_snd _ _ _
    refine CommSq.HasLift.mk' ⟨componentsLift _ l fun b ↦ ?_, ?_, ?_⟩
    · rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, hl]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex S (v.app _ b)
    · refine (cancel_mono (componentsSubcomplex P (SSet.mapπ₀ q ⁻¹' S)).ι).1 ?_
      rw [Category.assoc, Canon.componentsLift_ι]
      exact pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hr])
        ((Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hl).trans e₀.symm))
    · refine (cancel_mono (componentsSubcomplex _ S).ι).1 ?_
      rw [Category.assoc, Canon.componentsLift_ι, Canon.componentsLift_ι_assoc, hl]
  have hS : ∀ c, c ∈ Local.classesOver Z α S ↔ SSet.mapπ₀ e c ∈ SSet.mapπ₀ q ⁻¹' S := fun c ↦ by
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    rw [Local.mk_mem_classesOver, SSet.mapπ₀_mk, Set.mem_preimage (f := SSet.mapπ₀ q),
      SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, he]
  let g : (componentsSubcomplex _ (Local.classesOver Z α S) : SSet.{0}) ⟶
      (componentsSubcomplex P (SSet.mapπ₀ q ⁻¹' S) : SSet.{0}) :=
    componentsLift _ ((componentsSubcomplex _ _).ι ≫ e) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
      exact (hS _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ z)
  have hg : Canon.IsWeakEquivalence g :=
    Canon.isWeakEquivalence_componentsLift hpb hS (Canon.componentsLift_ι _ _ _)
  have key : g ≫ qS = Local.restrictOver α S := by
    refine (cancel_mono (componentsSubcomplex _ S).ι).1 ?_
    rw [Category.assoc, Canon.componentsLift_ι, Canon.componentsLift_ι_assoc, Local.restrictOver_ι,
      Category.assoc, he]
  exact key ▸ hg.comp hqS

/-- Extensions along `β` give extensions along `α` across a square of weak equivalences. -/
theorem extendsOver_preimage_of_weakEquivalence (hZ : IsInjectivelyFibrant Z)
    (hW : IsInjectivelyFibrant W) [Mono α] [Mono β]
    (w : fY ≫ mapSpace.precomp β W = mapSpace.precomp α Z ≫ fX)
    (hX : Canon.IsWeakEquivalence fX) (hY : Canon.IsWeakEquivalence fY)
    {T : Set (SSet.π₀ (mapSpace X' W))} (h : Local.ExtendsOver W T β) :
    Local.ExtendsOver Z (SSet.mapπ₀ fX ⁻¹' T) α := by
  refine extendsOver_of_cartesian hZ hW w ?_ h
  have := Canon.mapSpace.fibration_precomp β hW
  have := Canon.mapSpace.kanComplex (X := X) hZ
  have := Canon.mapSpace.kanComplex (X := X') hW
  have hfst : Canon.IsWeakEquivalence
      (pullback.fst (mapSpace.precomp β W) fX) :=
    Canon.IsWeakEquivalence.of_isPullback hX (IsPullback.of_hasPullback _ _)
  refine (Canon.IsWeakEquivalence.comp_iff_left hfst).1 ?_
  rw [pullback.lift_fst]
  exact hY

/-- Extensions along `α` give extensions along `β` across a square of weak equivalences. -/
theorem extendsOver_of_weakEquivalence (hZ : IsInjectivelyFibrant Z)
    (hW : IsInjectivelyFibrant W) [Mono α] [Mono β]
    (w : fY ≫ mapSpace.precomp β W = mapSpace.precomp α Z ≫ fX)
    (hX : Canon.IsWeakEquivalence fX) (hY : Canon.IsWeakEquivalence fY)
    {T : Set (SSet.π₀ (mapSpace X' W))}
    (h : Local.ExtendsOver Z (SSet.mapπ₀ fX ⁻¹' T) α) : Local.ExtendsOver W T β := by
  rw [Local.extendsOver_iff hZ] at h
  rw [Local.extendsOver_iff hW]
  have := Canon.mapSpace.kanComplex (X := X) hZ
  have := Canon.mapSpace.kanComplex (X := Y) hZ
  have := Canon.mapSpace.kanComplex (X := X') hW
  have := Canon.mapSpace.kanComplex (X := Y') hW
  have hS : ∀ c, c ∈ Local.classesOver Z α (SSet.mapπ₀ fX ⁻¹' T) ↔
      SSet.mapπ₀ fY c ∈ Local.classesOver W β T := fun c ↦ by
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    rw [Local.mk_mem_classesOver, SSet.mapπ₀_mk, Local.mk_mem_classesOver, Set.mem_preimage,
      SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← w, NatTrans.comp_app_apply]
  let gX : (componentsSubcomplex _ (SSet.mapπ₀ fX ⁻¹' T) : SSet.{0}) ⟶
      (componentsSubcomplex _ T : SSet.{0}) :=
    componentsLift T ((componentsSubcomplex _ _).ι ≫ fX) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex (SSet.mapπ₀ fX ⁻¹' T) z
  let gY : (componentsSubcomplex _ (Local.classesOver Z α (SSet.mapπ₀ fX ⁻¹' T)) : SSet.{0}) ⟶
      (componentsSubcomplex _ (Local.classesOver W β T) : SSet.{0}) :=
    componentsLift _ ((componentsSubcomplex _ _).ι ≫ fY) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
      exact (hS _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ z)
  have hgX : Canon.IsWeakEquivalence gX :=
    Canon.isWeakEquivalence_componentsLift hX (fun _ ↦ Iff.rfl) (Canon.componentsLift_ι _ _ _)
  have hgY : Canon.IsWeakEquivalence gY :=
    Canon.isWeakEquivalence_componentsLift hY hS (Canon.componentsLift_ι _ _ _)
  have key : gY ≫ Local.restrictOver β T = Local.restrictOver α _ ≫ gX := by
    refine (cancel_mono (componentsSubcomplex _ T).ι).1 ?_
    rw [Category.assoc, Category.assoc, Local.restrictOver_ι, Canon.componentsLift_ι,
      Canon.componentsLift_ι_assoc, Local.restrictOver_ι_assoc, Category.assoc, w]
  exact (Canon.IsWeakEquivalence.comp_iff_right hgY).1 (key ▸ h.comp hgX)

end TangleGeneral.Values
