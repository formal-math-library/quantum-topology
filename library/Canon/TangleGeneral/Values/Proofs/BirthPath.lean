import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapPairs
import Canon.TangleGeneral.Local.Proofs.Families
import Canon.TangleGeneral.Values.Proofs.Pointed.Components

/-!
# Extension along a cell and a path of cells in families

Let a cell `i` be attached to a diagram with parameters `S`, and a second cell `r`, the path which
is the birth of a pair, be attached with the same parameters to the result.  Suppose that the value
of the boundary of the second cell is read, up to homotopy, from the parameter, the map on the
diagram and the filler of the first cell at that parameter.  If over each parameter and each chosen
map the pairs of the two fillers form a contractible space, maps extend along both steps at once.

## Main definitions

* `TangleGeneral.Values.Fillers`: the parameters with a chosen map and a filler of the first cell.
* `TangleGeneral.Values.fillerOf`: the fillers of the maps out of the first step.
* `TangleGeneral.Values.ChosenFillers`: the chosen maps with fillers at all parameters.
* `TangleGeneral.Values.sectionsThrough`: the maps with all their configurations in chosen
  components.

## Main results

* `TangleGeneral.Values.extendsOver_of_fillers`
* `TangleGeneral.Values.extendsOver_sectionsThrough`: the same when the boundary is read from
  configurations and the pairs of fillers are a trivial family over their chosen components.
* `TangleGeneral.Values.mk_mem_classesOver_sectionsThrough`: every map out of the second step has
  its configurations in the components of those with a pair of fillers.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift IsInjectivelyFibrant)
open TangleGeneral.Local (classesOver restrictOver ExtendsOver tensorEquiv_precompose)

noncomputable section

namespace TangleGeneral.Values

variable {J : Type} [SmallCategory J] {Z V A B W R D Y : J ⥤ SSet.{0}} {S : SSet.{0}}
  (b : A ⋙ tensorRight S ⟶ V) (i : A ⟶ B) (T : Set (SSet.π₀ (mapSpace V Z)))

/-- The values on the boundary of the first cell at the parameters, of the chosen maps. -/
def sides : S ⊗ (componentsSubcomplex (mapSpace V Z) T : SSet.{0}) ⟶ mapSpace A Z :=
  mapSpace.tensorEquiv A Z S _ ((componentsSubcomplex _ T).ι ≫ mapSpace.precomp b Z)

/-- The parameters with a chosen map and a filler of the first cell there. -/
abbrev Fillers : SSet.{0} :=
  pullback (sides b T) (mapSpace.precomp i Z)

variable {b i T} {c : B ⋙ tensorRight S ⟶ W} {j : V ⟶ W}
  (w₁ : b ≫ j = Functor.whiskerRight i (tensorRight S) ≫ c)

/-- The fillers of the maps out of the first step, at each parameter. -/
def fillerOf : S ⊗ (componentsSubcomplex _ (classesOver Z j T) : SSet.{0}) ⟶ Fillers b i T :=
  pullback.lift (S ◁ restrictOver j T)
    (mapSpace.tensorEquiv B Z S _
      ((componentsSubcomplex _ (classesOver Z j T)).ι ≫ mapSpace.precomp c Z))
    (by
      rw [sides, ← tensorEquiv_precompose, Local.restrictOver_ι_assoc,
        ← Canon.mapSpace.precomp_comp, w₁, Canon.mapSpace.precomp_comp, ← Category.assoc,
        mapSpace.tensorEquiv_precomp])

variable {r : R ⟶ D} {ρ : R ⋙ tensorRight S ⟶ W} {d : D ⋙ tensorRight S ⟶ Y} {t : W ⟶ Y}
  (w₂ : ρ ≫ t = Functor.whiskerRight r (tensorRight S) ≫ d)

variable (b i T) in
/-- The chosen maps with fillers of the first cell at all parameters. -/
abbrev ChosenFillers : SSet.{0} :=
  (componentsSubcomplex (pullback (mapSpace.precomp b Z)
    (mapSpace.precomp (Functor.whiskerRight i (tensorRight S)) Z))
    (SSet.mapπ₀ (pullback.fst _ _) ⁻¹' T) : SSet.{0})

variable (b i T) in
/-- Their maps. -/
def chosenMap : ChosenFillers b i T ⟶ (componentsSubcomplex _ T : SSet.{0}) :=
  componentsLift T ((componentsSubcomplex _ _).ι ≫ pullback.fst _ _) fun z ↦ by
    rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex (SSet.mapπ₀ (pullback.fst _ _) ⁻¹' T) z

variable (b i T) in
/-- Their fillers at each parameter. -/
def chosenFiller : S ⊗ ChosenFillers b i T ⟶ Fillers b i T :=
  pullback.lift (S ◁ chosenMap b i T)
    (mapSpace.tensorEquiv B Z S _ ((componentsSubcomplex _ _).ι ≫ pullback.snd _ _)) (by
      rw [sides, ← tensorEquiv_precompose, chosenMap, Canon.componentsLift_ι_assoc,
        Category.assoc, pullback.condition, ← Category.assoc, mapSpace.tensorEquiv_precomp])

/-- Maps with fillers at all parameters are chosen maps with fillers. -/
theorem exists_lift_chosenFillers {K : SSet.{0}}
    (v : K ⟶ (componentsSubcomplex _ T : SSet.{0})) (l : S ⊗ K ⟶ Fillers b i T)
    (hl : l ≫ pullback.fst _ _ = S ◁ v) :
    ∃ w : K ⟶ ChosenFillers b i T, w ≫ chosenMap b i T = v ∧ S ◁ w ≫ chosenFiller b i T = l := by
  let x : K ⟶ pullback (mapSpace.precomp b Z)
      (mapSpace.precomp (Functor.whiskerRight i (tensorRight S)) Z) :=
    pullback.lift (v ≫ (componentsSubcomplex _ T).ι)
      ((mapSpace.tensorEquiv B Z S K).symm (l ≫ pullback.snd _ _)) (by
        refine (mapSpace.tensorEquiv A Z S K).injective ?_
        rw [Category.assoc, tensorEquiv_precompose, mapSpace.tensorEquiv_precomp,
          Equiv.apply_symm_apply, Category.assoc, ← pullback.condition, ← Category.assoc, hl]
        rfl)
  let w : K ⟶ ChosenFillers b i T := componentsLift _ x fun z ↦ by
    rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, pullback.lift_fst,
      NatTrans.comp_app_apply]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex T _
  have hwv : w ≫ chosenMap b i T = v := by
    refine (cancel_mono (componentsSubcomplex _ T).ι).1 ?_
    rw [Category.assoc, chosenMap, Canon.componentsLift_ι, Canon.componentsLift_ι_assoc,
      pullback.lift_fst]
  refine ⟨w, hwv, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, chosenFiller, pullback.lift_fst, ← MonoidalCategory.whiskerLeft_comp, hwv,
      hl]
  · rw [Category.assoc, chosenFiller, pullback.lift_snd, ← tensorEquiv_precompose,
      Canon.componentsLift_ι_assoc, pullback.lift_snd, Equiv.apply_symm_apply]

/-- Maps to chosen fillers with the same maps and fillers are equal. -/
theorem chosenFillers_hom_ext {K : SSet.{0}} {w w' : K ⟶ ChosenFillers b i T}
    (h : w ≫ chosenMap b i T = w' ≫ chosenMap b i T)
    (h' : S ◁ w ≫ chosenFiller b i T = S ◁ w' ≫ chosenFiller b i T) : w = w' := by
  refine (cancel_mono (componentsSubcomplex _ _).ι).1 (pullback.hom_ext ?_ ?_)
  · have e := congrArg (· ≫ (componentsSubcomplex _ T).ι) h
    simpa [chosenMap] using e
  · refine (mapSpace.tensorEquiv B Z S K).injective ?_
    have e := congrArg (· ≫ pullback.snd _ _) h'
    simp only [chosenFiller, Category.assoc] at e
    erw [pullback.lift_snd] at e
    rw [← tensorEquiv_precompose, ← tensorEquiv_precompose] at e
    simpa only [Category.assoc] using e

/-- **Over the chosen maps with fillers the fillers of the second cell are contractible.** -/
theorem isWeakEquivalence_pairs_chosen [SSet.KanComplex S] [Mono i] [Mono r]
    (hZ : IsInjectivelyFibrant Z) (φ : Fillers b i T ⟶ mapSpace R Z)
    (hq : Canon.IsWeakEquivalence
      (pullback.fst φ (mapSpace.precomp r Z) ≫ pullback.fst (sides b T) (mapSpace.precomp i Z))) :
    Canon.IsWeakEquivalence
      (pullback.fst ((mapSpace.tensorEquiv R Z S _).symm (chosenFiller b i T ≫ φ))
        (mapSpace.precomp (Functor.whiskerRight r (tensorRight S)) Z) ≫ chosenMap b i T) := by
  have := Canon.mapSpace.fibration_precomp i hZ
  have := Canon.mapSpace.fibration_precomp r hZ
  have := Canon.fibration_pullback_fst (sides b T) (mapSpace.precomp i Z)
  have := Canon.fibration_pullback_fst φ (mapSpace.precomp r Z)
  have : SSet.KanComplex (mapSpace V Z) := Canon.mapSpace.kanComplex hZ
  have := Canon.fibration_componentsSubcomplex_ι (mapSpace V Z) T
  have : SSet.KanComplex (componentsSubcomplex (mapSpace V Z) T : SSet.{0}) :=
    isFibrant_of_fibration (componentsSubcomplex (mapSpace V Z) T).ι
  have := HigherCat.kanComplex_tensor S (componentsSubcomplex (mapSpace V Z) T : SSet.{0})
  refine .of_rlp fun A₀ K i₀ hi₀ ↦ ⟨fun {u v} sq ↦ ?_⟩
  have : Mono i₀ := hi₀
  have : Mono (S ◁ i₀) := (NatTrans.mono_iff_mono_app _).2 fun n ↦ (mono_iff_injective _).2
    fun x y hxy ↦ Prod.ext (congrArg Prod.fst hxy :)
      ((mono_iff_injective _).1 (inferInstanceAs (Mono (i₀.app n))) (congrArg Prod.snd hxy :))
  let u₁ := u ≫ pullback.fst _ _
  let u₂ := u ≫ pullback.snd _ _
  have hu₁ : u₁ ≫ chosenMap b i T = i₀ ≫ v := (Category.assoc _ _ _).trans sq.w
  let u' : S ⊗ A₀ ⟶ pullback φ (mapSpace.precomp r Z) :=
    pullback.lift (S ◁ u₁ ≫ chosenFiller b i T) (mapSpace.tensorEquiv D Z S A₀ u₂) (by
      have h : u₂ ≫ mapSpace.precomp (Functor.whiskerRight r (tensorRight S)) Z =
          u₁ ≫ (mapSpace.tensorEquiv R Z S _).symm (chosenFiller b i T ≫ φ) := by
        simp only [u₁, u₂, Category.assoc, pullback.condition]
      rw [← mapSpace.tensorEquiv_precomp, h, tensorEquiv_precompose, Equiv.apply_symm_apply,
        Category.assoc])
  have sq' : CommSq u' (S ◁ i₀) (pullback.fst φ (mapSpace.precomp r Z) ≫
      pullback.fst (sides b T) (mapSpace.precomp i Z)) (S ◁ v) :=
    ⟨by rw [pullback.lift_fst_assoc, Category.assoc, chosenFiller, pullback.lift_fst,
      ← MonoidalCategory.whiskerLeft_comp, hu₁, MonoidalCategory.whiskerLeft_comp]⟩
  have := hq.rlp_of_fibration (S ◁ i₀) (inferInstanceAs (Mono (S ◁ i₀)))
  let l := sq'.lift
  let l₁ := l ≫ pullback.fst φ (mapSpace.precomp r Z)
  obtain ⟨w, hwv, hwl⟩ := exists_lift_chosenFillers v l₁
    ((Category.assoc _ _ _).trans sq'.fac_right)
  let y : K ⟶ pullback ((mapSpace.tensorEquiv R Z S _).symm (chosenFiller b i T ≫ φ))
      (mapSpace.precomp (Functor.whiskerRight r (tensorRight S)) Z) := pullback.lift w
    ((mapSpace.tensorEquiv D Z S K).symm (l ≫ pullback.snd _ _)) (by
      refine (mapSpace.tensorEquiv R Z S K).injective ?_
      rw [tensorEquiv_precompose, Equiv.apply_symm_apply, mapSpace.tensorEquiv_precomp,
        Equiv.apply_symm_apply, Category.assoc, ← pullback.condition, reassoc_of% hwl]
      rfl)
  refine CommSq.HasLift.mk' ⟨y, pullback.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, pullback.lift_fst]
    refine chosenFillers_hom_ext ?_ ?_
    · rw [Category.assoc, hwv, ← hu₁]
    · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hwl, sq'.fac_left_assoc,
        pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd]
    refine (mapSpace.tensorEquiv D Z S A₀).injective ?_
    rw [tensorEquiv_precompose, Equiv.apply_symm_apply, sq'.fac_left_assoc, pullback.lift_snd]
  · rw [pullback.lift_fst_assoc, hwv]

/-- The maps out of an attachment seen as a pushout are those of the two parts. -/
theorem isWeakEquivalence_lift_precomp {A' B' V' W' : J ⥤ SSet.{0}} {f : A' ⟶ V'}
    {i' : A' ⟶ B'} {j' : V' ⟶ W'} {c' : B' ⟶ W'} (w : f ≫ j' = i' ≫ c')
    (he : Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc j' c' w) Z)) :
    Canon.IsWeakEquivalence (pullback.lift (f := mapSpace.precomp f Z)
      (g := mapSpace.precomp i' Z) (mapSpace.precomp j' Z) (mapSpace.precomp c' Z)
      (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, w])) := by
  have e : pullback.lift (f := mapSpace.precomp f Z) (g := mapSpace.precomp i' Z)
      (mapSpace.precomp j' Z) (mapSpace.precomp c' Z)
      (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, w]) =
      mapSpace.precomp (pushout.desc j' c' w) Z ≫
        (Canon.mapSpace.isPullback_precomp (IsPushout.of_hasPushout f i') Z).isoPullback.hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst,
        ← Canon.mapSpace.precomp_comp, pushout.inl_desc]
    · rw [pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd,
        ← Canon.mapSpace.precomp_comp, pushout.inr_desc]
  exact e ▸ he.comp (.of_isIso _)

/-- The components of a pullback over chosen components are the pullback over these. -/
theorem exists_iso_componentsSubcomplex_pullback {X M E : SSet.{0}} (f : X ⟶ M) (g : E ⟶ M)
    (U : Set (SSet.π₀ X)) :
    ∃ e : (componentsSubcomplex (pullback f g) (SSet.mapπ₀ (pullback.fst _ _) ⁻¹' U) :
        SSet.{0}) ⟶ pullback ((componentsSubcomplex X U).ι ≫ f) g, IsIso e ∧
      e ≫ pullback.fst _ _ ≫ (componentsSubcomplex X U).ι =
        (componentsSubcomplex _ _).ι ≫ pullback.fst f g := by
  let U₂ : Set (SSet.π₀ ↑(pullback f g)) := SSet.mapπ₀ (pullback.fst f g) ⁻¹' U
  let h₁ : (componentsSubcomplex (pullback f g) U₂ : SSet.{0}) ⟶
      (componentsSubcomplex X U : SSet.{0}) :=
    componentsLift U ((componentsSubcomplex _ U₂).ι ≫ pullback.fst _ _) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex U₂ z
  let e : (componentsSubcomplex (pullback f g) U₂ : SSet.{0}) ⟶
      pullback ((componentsSubcomplex X U).ι ≫ f) g :=
    pullback.lift h₁ ((componentsSubcomplex _ U₂).ι ≫ pullback.snd _ _) (by
      rw [Canon.componentsLift_ι_assoc, Category.assoc, Category.assoc, pullback.condition])
  let e₀ : pullback ((componentsSubcomplex X U).ι ≫ f) g ⟶ pullback f g :=
    pullback.lift (pullback.fst _ _ ≫ (componentsSubcomplex X U).ι) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)
  refine ⟨e, ⟨componentsLift U₂ e₀ fun z ↦ ?_, ?_, ?_⟩, ?_⟩
  · rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, pullback.lift_fst,
      NatTrans.comp_app_apply]
    exact Canon.π₀_mk_mem_of_componentsSubcomplex U _
  · refine (cancel_mono (componentsSubcomplex _ U₂).ι).1 (pullback.hom_ext ?_ ?_)
    · simp only [Category.assoc, e₀, pullback.lift_fst, e, pullback.lift_fst_assoc, h₁,
        Canon.componentsLift_ι, Category.id_comp]
    · simp only [Category.assoc, Canon.componentsLift_ι_assoc, e₀, pullback.lift_snd, e,
        Category.id_comp]
  · refine pullback.hom_ext ?_ ?_
    · refine (cancel_mono (componentsSubcomplex X U).ι).1 ?_
      simp only [Category.assoc, e, h₁, Canon.componentsLift_ι, Canon.componentsLift_ι_assoc, e₀,
        pullback.lift_fst, Category.id_comp]
    · simp only [Category.assoc, e, pullback.lift_snd, Canon.componentsLift_ι_assoc, e₀,
        Category.id_comp]
  · simp only [e, h₁, pullback.lift_fst_assoc, Canon.componentsLift_ι]
    rfl

include w₁ in
/-- **The maps out of the first step are the chosen maps with fillers.** -/
theorem exists_chosenFillers_of_classesOver [Mono i] (hZ : IsInjectivelyFibrant Z)
    (he₁ : Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc j c w₁) Z)) :
    ∃ g : (componentsSubcomplex _ (classesOver Z j T) : SSet.{0}) ⟶ ChosenFillers b i T,
      Canon.IsWeakEquivalence g ∧ g ≫ chosenMap b i T = restrictOver j T ∧
        S ◁ g ≫ chosenFiller b i T = fillerOf w₁ := by
  have : Mono (Functor.whiskerRight i (tensorRight S)) := Local.mono_whiskerRight i S
  let G := pullback.lift (f := mapSpace.precomp b Z)
    (g := mapSpace.precomp (Functor.whiskerRight i (tensorRight S)) Z) (mapSpace.precomp j Z)
    (mapSpace.precomp c Z)
    (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, w₁])
  have hG : Canon.IsWeakEquivalence G := isWeakEquivalence_lift_precomp w₁ he₁
  have hG' : ∀ y, y ∈ classesOver Z j T ↔
      SSet.mapπ₀ G y ∈ SSet.mapπ₀ (pullback.fst _ _) ⁻¹' T := fun y ↦ by
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective y
    rw [Local.mk_mem_classesOver, SSet.mapπ₀_mk, Set.mem_preimage, SSet.mapπ₀_mk,
      ← NatTrans.comp_app_apply, pullback.lift_fst]
  let g : (componentsSubcomplex _ (classesOver Z j T) : SSet.{0}) ⟶ ChosenFillers b i T :=
    componentsLift _ ((componentsSubcomplex _ _).ι ≫ G) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
      exact (hG' _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ z)
  have := Canon.mapSpace.fibration_precomp (Functor.whiskerRight i (tensorRight S)) hZ
  have : SSet.KanComplex (mapSpace V Z) := Canon.mapSpace.kanComplex hZ
  have : SSet.KanComplex (mapSpace W Z) := Canon.mapSpace.kanComplex hZ
  have := Canon.fibration_pullback_fst (mapSpace.precomp b Z)
    (mapSpace.precomp (Functor.whiskerRight i (tensorRight S)) Z)
  have := isFibrant_of_fibration
    (pullback.fst (mapSpace.precomp b Z)
      (mapSpace.precomp (Functor.whiskerRight i (tensorRight S)) Z))
  have hgv : g ≫ chosenMap b i T = restrictOver j T := by
    refine (cancel_mono (componentsSubcomplex _ T).ι).1 ?_
    rw [Category.assoc, chosenMap, Canon.componentsLift_ι, Canon.componentsLift_ι_assoc,
      Category.assoc, pullback.lift_fst, Local.restrictOver_ι]
  refine ⟨g, Canon.isWeakEquivalence_componentsLift hG hG' (Canon.componentsLift_ι _ _ _), hgv,
    pullback.hom_ext ?_ ?_⟩
  · rw [fillerOf, pullback.lift_fst, Category.assoc, chosenFiller, pullback.lift_fst,
      ← MonoidalCategory.whiskerLeft_comp, hgv]
  · rw [fillerOf, pullback.lift_snd, Category.assoc, chosenFiller, pullback.lift_snd,
      ← tensorEquiv_precompose, Canon.componentsLift_ι_assoc, Category.assoc, pullback.lift_snd]

include w₂ in
/-- **Extension along the second step**: when the pairs of the maps out of the first with fillers
of the second cell are trivial over the chosen maps. -/
theorem extendsOver_of_isWeakEquivalence_pairs [Mono r] [Mono j] [Mono t]
    (hZ : IsInjectivelyFibrant Z)
    (he₂ : Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc t d w₂) Z))
    (hQ : Canon.IsWeakEquivalence
      (pullback.fst ((componentsSubcomplex _ (classesOver Z j T)).ι ≫ mapSpace.precomp ρ Z)
        (mapSpace.precomp (Functor.whiskerRight r (tensorRight S)) Z) ≫ restrictOver j T)) :
    ExtendsOver Z T (j ≫ t) := by
  have : Mono (Functor.whiskerRight r (tensorRight S)) := Local.mono_whiskerRight r S
  have := Canon.mapSpace.fibration_precomp (Functor.whiskerRight r (tensorRight S)) hZ
  have : SSet.KanComplex (mapSpace W Z) := Canon.mapSpace.kanComplex hZ
  have : SSet.KanComplex (mapSpace Y Z) := Canon.mapSpace.kanComplex hZ
  have := Canon.fibration_pullback_fst (mapSpace.precomp ρ Z)
    (mapSpace.precomp (Functor.whiskerRight r (tensorRight S)) Z)
  have : SSet.KanComplex ↑(pullback (mapSpace.precomp ρ Z)
      (mapSpace.precomp (Functor.whiskerRight r (tensorRight S)) Z)) :=
    isFibrant_of_fibration (pullback.fst (mapSpace.precomp ρ Z)
      (mapSpace.precomp (Functor.whiskerRight r (tensorRight S)) Z))
  let G₂ := pullback.lift (f := mapSpace.precomp ρ Z)
    (g := mapSpace.precomp (Functor.whiskerRight r (tensorRight S)) Z)
    (mapSpace.precomp t Z) (mapSpace.precomp d Z)
    (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, w₂])
  have hG₂ : Canon.IsWeakEquivalence G₂ := isWeakEquivalence_lift_precomp w₂ he₂
  have hU₂ : ∀ y, y ∈ classesOver Z (j ≫ t) T ↔
      SSet.mapπ₀ G₂ y ∈ SSet.mapπ₀ (pullback.fst _ _) ⁻¹' classesOver Z j T := fun y ↦ by
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective y
    rw [Local.classesOver_comp, Local.mk_mem_classesOver, SSet.mapπ₀_mk, Set.mem_preimage,
      SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, pullback.lift_fst]
  let g₂ := componentsLift _
    ((componentsSubcomplex _ (classesOver Z (j ≫ t) T)).ι ≫ G₂) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
      exact (hU₂ _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ z)
  have hg₂ : Canon.IsWeakEquivalence g₂ :=
    Canon.isWeakEquivalence_componentsLift hG₂ hU₂ (Canon.componentsLift_ι _ _ _)
  obtain ⟨e, _, he⟩ := exists_iso_componentsSubcomplex_pullback (mapSpace.precomp ρ Z)
    (mapSpace.precomp (Functor.whiskerRight r (tensorRight S)) Z) (classesOver Z j T)
  refine (Local.extendsOver_iff hZ (j ≫ t) T).2 ?_
  have key : g₂ ≫ e ≫ pullback.fst _ _ ≫ restrictOver j T = restrictOver (j ≫ t) T := by
    refine (cancel_mono (componentsSubcomplex _ T).ι).1 ?_
    simp only [Category.assoc, Local.restrictOver_ι]
    rw [reassoc_of% he, Canon.componentsLift_ι_assoc, Category.assoc, pullback.lift_fst_assoc,
      Canon.mapSpace.precomp_comp]
  exact key ▸ hg₂.comp ((Canon.IsWeakEquivalence.of_isIso e).comp hQ)

include w₁ w₂ in
/-- **Extension along a cell and a path of cells in families.**  `Z` sees `W` as `V` with the
first cell attached and `Y` as `W` with the second, `φ` reads the boundary of the second cell from
the fillers of the first up to homotopy, and over each parameter and chosen map the pairs of
fillers are contractible. -/
theorem extendsOver_of_fillers [SSet.KanComplex S] [Mono i] [Mono r] [Mono j] [Mono t]
    (hZ : IsInjectivelyFibrant Z)
    (he₁ : Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc j c w₁) Z))
    (he₂ : Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc t d w₂) Z))
    {φ : Fillers b i T ⟶ mapSpace R Z}
    (hφ : Canon.IsHomotopic
      ((mapSpace.tensorEquiv R Z S _).symm (fillerOf w₁ ≫ φ))
      ((componentsSubcomplex _ (classesOver Z j T)).ι ≫ mapSpace.precomp ρ Z))
    (hq : Canon.IsWeakEquivalence
      (pullback.fst φ (mapSpace.precomp r Z) ≫ pullback.fst (sides b T) (mapSpace.precomp i Z))) :
    ExtendsOver Z T (j ≫ t) := by
  let rS := Functor.whiskerRight r (tensorRight S)
  have : Mono (Functor.whiskerRight i (tensorRight S)) := Local.mono_whiskerRight i S
  have : Mono rS := Local.mono_whiskerRight r S
  have kan (X : J ⥤ SSet.{0}) : SSet.KanComplex (mapSpace X Z) := Canon.mapSpace.kanComplex hZ
  have kanC {X : SSet.{0}} [SSet.KanComplex X] (U : Set (SSet.π₀ X)) :
      SSet.KanComplex (componentsSubcomplex X U : SSet.{0}) :=
    have := Canon.fibration_componentsSubcomplex_ι X U
    isFibrant_of_fibration (componentsSubcomplex X U).ι
  have kanP {X M E : SSet.{0}} [SSet.KanComplex X] (f : X ⟶ M) (g : E ⟶ M) [Fibration g] :
      SSet.KanComplex (pullback f g) :=
    have := Canon.fibration_pullback_fst f g
    isFibrant_of_fibration (pullback.fst f g)
  have := Canon.mapSpace.fibration_precomp (Functor.whiskerRight i (tensorRight S)) hZ
  have hfrS := Canon.mapSpace.fibration_precomp rS hZ
  -- the maps out of the first step, over which the fillers of the second are contractible
  let aP := (mapSpace.tensorEquiv R Z S _).symm (chosenFiller b i T ≫ φ)
  have hD := isWeakEquivalence_pairs_chosen hZ φ hq
  obtain ⟨g, hg, hgv, hga⟩ := exists_chosenFillers_of_classesOver w₁ hZ he₁
  replace hga : (mapSpace.tensorEquiv R Z S _).symm (fillerOf w₁ ≫ φ) = g ≫ aP := by
    refine (mapSpace.tensorEquiv R Z S _).injective ?_
    rw [Equiv.apply_symm_apply, tensorEquiv_precompose, Equiv.apply_symm_apply, ← Category.assoc,
      hga]
  -- so are the maps out of the second, the boundary of the second cell moved by the homotopy
  let a := (componentsSubcomplex _ (classesOver Z j T)).ι ≫ mapSpace.precomp ρ Z
  have huniv {X' M' E' : SSet.{0}} (f : X' ⟶ M') (p : E' ⟶ M') :
      IsIso (CobordismLow.Local.capPairs f p Set.univ).ι :=
    Local.isIso_componentsSubcomplex_ι fun _ ↦ Set.mem_univ _
  have hQ : Canon.IsWeakEquivalence
      (pullback.fst a (mapSpace.precomp rS Z) ≫ restrictOver j T) := by
    have h₁ : Canon.IsWeakEquivalence
        ((CobordismLow.Local.capPairs aP (mapSpace.precomp rS Z) Set.univ).ι ≫
          pullback.fst _ _ ≫ chosenMap b i T) :=
      have := huniv aP (mapSpace.precomp rS Z)
      (Canon.IsWeakEquivalence.of_isIso _).comp hD
    have h₂ := CobordismLow.Local.isWeakEquivalence_components_pullback_of_map hg aP
      (mapSpace.precomp rS Z) Set.univ (ev := chosenMap b i T) h₁
    rw [hgv] at h₂
    rw [hga] at hφ
    have h₃ := CobordismLow.Local.isWeakEquivalence_components_pullback_of_isHomotopic hφ.symm
      (mapSpace.precomp rS Z) Set.univ (ev := restrictOver j T) h₂
    have := huniv a (mapSpace.precomp rS Z)
    exact (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _)).1 h₃
  exact extendsOver_of_isWeakEquivalence_pairs w₂ hZ he₂ hQ

/-! ### Extensions read from configurations -/

section Configurations

variable {Q : SSet.{0}} {β : Q ⟶ mapSpace A Z} (e : S ⊗ mapSpace V Z ⟶ Q)
  (he : e ≫ β = mapSpace.tensorEquiv A Z S _ (mapSpace.precomp b Z))

/-- The maps all of whose configurations lie in chosen components. -/
def sectionsThrough (P : Set (SSet.π₀ Q)) : Set (SSet.π₀ (mapSpace V Z)) :=
  ⋂ s : S _⦋0⦌, SSet.mapπ₀ (CartesianMonoidalCategory.lift (SSet.const s) (𝟙 _) ≫ e) ⁻¹' P

/-- The configuration with filler of a map out of the first step, at each parameter. -/
def configurationFiller : S ⊗ mapSpace W Z ⟶ pullback β (mapSpace.precomp i Z) :=
  pullback.lift (S ◁ mapSpace.precomp j Z ≫ e)
    (mapSpace.tensorEquiv B Z S _ (mapSpace.precomp c Z)) (by
      rw [Category.assoc, he, ← tensorEquiv_precompose, ← Canon.mapSpace.precomp_comp, w₁,
        Canon.mapSpace.precomp_comp, mapSpace.tensorEquiv_precomp])

/-- A value at a parameter, of a map into a space of families. -/
theorem lift_const_tensorEquiv {X : J ⥤ SSet.{0}} {L : SSet.{0}} (s : S _⦋0⦌)
    (u : L ⟶ mapSpace (X ⋙ tensorRight S) Z) :
    CartesianMonoidalCategory.lift (SSet.const s) (𝟙 L) ≫ mapSpace.tensorEquiv X Z S L u =
      u ≫ CartesianMonoidalCategory.lift (SSet.const s) (𝟙 _) ≫ Local.member X Z S := by
  rw [Local.tensorEquiv_eq_member, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ Local.member X Z S) ?_
  rw [CartesianMonoidalCategory.lift_whiskerLeft, CartesianMonoidalCategory.comp_lift,
    SSet.comp_const, Category.id_comp, Category.comp_id]

/-- Pairs of fillers trivial over a subfamily stay trivial after a change of the parameters into
it. -/
theorem isWeakEquivalence_pairs_of_base [SSet.KanComplex Q] [Mono i] [Mono r]
    (hZ : IsInjectivelyFibrant Z) {φ : pullback β (mapSpace.precomp i Z) ⟶ mapSpace R Z}
    {P : Set (SSet.π₀ Q)}
    (hP : Canon.IsWeakEquivalence (pullback.snd
      (pullback.fst φ (mapSpace.precomp r Z) ≫ pullback.fst β (mapSpace.precomp i Z))
      (componentsSubcomplex Q P).ι))
    (k : S ⊗ (componentsSubcomplex (mapSpace V Z) T : SSet.{0}) ⟶
      (componentsSubcomplex Q P : SSet.{0}))
    (hsides : sides b T = k ≫ (componentsSubcomplex Q P).ι ≫ β)
    (m : Fillers b i T ⟶ pullback β (mapSpace.precomp i Z))
    (hm₁ : m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ k ≫ (componentsSubcomplex Q P).ι)
    (hm₂ : m ≫ pullback.snd _ _ = pullback.snd _ _) :
    Canon.IsWeakEquivalence (pullback.fst (m ≫ φ) (mapSpace.precomp r Z) ≫
      pullback.fst (sides b T) (mapSpace.precomp i Z)) := by
  have := Canon.mapSpace.fibration_precomp r hZ
  have := Canon.mapSpace.fibration_precomp i hZ
  have := Canon.fibration_componentsSubcomplex_ι Q P
  have : SSet.KanComplex (componentsSubcomplex Q P : SSet.{0}) :=
    isFibrant_of_fibration (componentsSubcomplex Q P).ι
  have := Canon.fibration_pullback_fst β (mapSpace.precomp i Z)
  have := Canon.fibration_pullback_fst φ (mapSpace.precomp r Z)
  have : Fibration (pullback.snd
      (pullback.fst φ (mapSpace.precomp r Z) ≫ pullback.fst β (mapSpace.precomp i Z))
      (componentsSubcomplex Q P).ι) := Canon.fibration_pullback_snd _ _
  have hfill : IsPullback m (pullback.fst (sides b T) (mapSpace.precomp i Z))
      (pullback.fst β (mapSpace.precomp i Z)) (k ≫ (componentsSubcomplex Q P).ι) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd β (mapSpace.precomp i Z)) ?_
      hm₁ (IsPullback.of_hasPullback β (mapSpace.precomp i Z)).flip
    rw [hm₂, Category.assoc, ← hsides]
    exact (IsPullback.of_hasPullback _ _).flip
  let n : pullback (m ≫ φ) (mapSpace.precomp r Z) ⟶ pullback φ (mapSpace.precomp r Z) :=
    pullback.lift (pullback.fst _ _ ≫ m) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans pullback.condition)
  have hn : IsPullback n (pullback.fst (m ≫ φ) (mapSpace.precomp r Z))
      (pullback.fst φ (mapSpace.precomp r Z)) m := by
    refine IsPullback.of_right (h₁₂ := pullback.snd φ (mapSpace.precomp r Z)) ?_
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback φ (mapSpace.precomp r Z)).flip
    rw [pullback.lift_snd]
    exact (IsPullback.of_hasPullback _ _).flip
  let π := pullback.fst φ (mapSpace.precomp r Z) ≫ pullback.fst β (mapSpace.precomp i Z)
  let q := pullback.fst (m ≫ φ) (mapSpace.precomp r Z) ≫
    pullback.fst (sides b T) (mapSpace.precomp i Z)
  have hbig : IsPullback n q π (k ≫ (componentsSubcomplex Q P).ι) := hn.paste_vert hfill
  let l := pullback.lift (f := π) (g := (componentsSubcomplex Q P).ι) n (q ≫ k)
    (by rw [hbig.w]; simp only [Category.assoc])
  have hl : IsPullback l q (pullback.snd π (componentsSubcomplex Q P).ι) k := by
    refine IsPullback.of_right (h₁₂ := pullback.fst π (componentsSubcomplex Q P).ι) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback π _)
    rw [pullback.lift_fst]
    exact hbig
  exact Canon.IsWeakEquivalence.of_rlp
    (MorphismProperty.of_isPullback hl hP.rlp_of_fibration)

include w₂ in
/-- **Extension from configurations.**  When `φ` reads the boundary of the second cell from the
configurations with fillers and the pairs of fillers are a trivial family over `P`, the maps with
configurations in `P` extend along both steps. -/
theorem extendsOver_sectionsThrough [SSet.KanComplex S] [SSet.KanComplex Q] [Mono i] [Mono r]
    [Mono j] [Mono t] (hZ : IsInjectivelyFibrant Z)
    (he₁ : Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc j c w₁) Z))
    (he₂ : Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc t d w₂) Z))
    {φ : pullback β (mapSpace.precomp i Z) ⟶ mapSpace R Z}
    (hφ : Canon.IsHomotopic
      ((mapSpace.tensorEquiv R Z S _).symm (configurationFiller w₁ e he ≫ φ))
      (mapSpace.precomp ρ Z))
    {P : Set (SSet.π₀ Q)}
    (hP : Canon.IsWeakEquivalence (pullback.snd
      (pullback.fst φ (mapSpace.precomp r Z) ≫ pullback.fst β (mapSpace.precomp i Z))
      (componentsSubcomplex Q P).ι)) :
    ExtendsOver Z (sectionsThrough e P) (j ≫ t) := by
  have := Canon.mapSpace.kanComplex (X := V) hZ
  let T := sectionsThrough e P
  let ι := (componentsSubcomplex (mapSpace V Z) T).ι
  let k : S ⊗ (componentsSubcomplex _ T : SSet.{0}) ⟶ (componentsSubcomplex Q P : SSet.{0}) :=
    componentsLift P (S ◁ ι ≫ e) fun z ↦ by
      have h := Set.mem_iInter.1 (Canon.π₀_mk_mem_of_componentsSubcomplex T z.2) z.1
      rw [Set.mem_preimage, SSet.mapπ₀_mk, NatTrans.comp_app_apply] at h
      have hz : (CartesianMonoidalCategory.lift (SSet.const z.1) (𝟙 _)).app (op ⦋0⦌)
          (ι.app (op ⦋0⦌) z.2) = (S ◁ ι).app (op ⦋0⦌) z := by
        refine Prod.ext ?_ rfl
        change S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z.1 = z.1
        rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext m; fin_cases m; rfl,
          op_id, Functor.map_id_apply]
      rw [NatTrans.comp_app_apply]
      exact hz ▸ h
  have hk : S ◁ ι ≫ e = k ≫ (componentsSubcomplex Q P).ι := (Canon.componentsLift_ι _ _ _).symm
  have hsides : sides b T = k ≫ (componentsSubcomplex Q P).ι ≫ β := by
    rw [← Category.assoc, ← hk, Category.assoc, he, sides, tensorEquiv_precompose]
  let m : Fillers b i T ⟶ pullback β (mapSpace.precomp i Z) :=
    pullback.lift (pullback.fst _ _ ≫ k ≫ (componentsSubcomplex Q P).ι) (pullback.snd _ _)
      (by rw [Category.assoc, Category.assoc, ← hsides]; exact pullback.condition)
  refine extendsOver_of_fillers (i := i) w₁ w₂ hZ he₁ he₂ (φ := m ≫ φ) ?_ ?_
  · have e₁ : fillerOf w₁ ≫ m = S ◁ (componentsSubcomplex _ (classesOver Z j T)).ι ≫
        configurationFiller w₁ e he := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, fillerOf, pullback.lift_fst_assoc,
          configurationFiller, pullback.lift_fst, ← hk, ← MonoidalCategory.whiskerLeft_comp_assoc,
          Local.restrictOver_ι, MonoidalCategory.whiskerLeft_comp_assoc]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, fillerOf, pullback.lift_snd,
          configurationFiller, pullback.lift_snd, ← tensorEquiv_precompose]
    have e₂ : (mapSpace.tensorEquiv R Z S _).symm (fillerOf w₁ ≫ m ≫ φ) =
        (componentsSubcomplex _ (classesOver Z j T)).ι ≫
          (mapSpace.tensorEquiv R Z S _).symm (configurationFiller w₁ e he ≫ φ) := by
      refine (mapSpace.tensorEquiv R Z S _).injective ?_
      rw [Equiv.apply_symm_apply, tensorEquiv_precompose, Equiv.apply_symm_apply,
        reassoc_of% e₁]
    exact e₂ ▸ hφ.precomp _
  · exact isWeakEquivalence_pairs_of_base hZ hP k hsides m (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)

include w₂ in
/-- **Every map out of the second step has its configurations in the image of the pairs of
fillers.** -/
theorem mk_mem_classesOver_sectionsThrough [Mono r] (hZ : IsInjectivelyFibrant Z)
    {φ : pullback β (mapSpace.precomp i Z) ⟶ mapSpace R Z}
    (hφ : Canon.IsHomotopic
      ((mapSpace.tensorEquiv R Z S _).symm (configurationFiller w₁ e he ≫ φ))
      (mapSpace.precomp ρ Z))
    {P : Set (SSet.π₀ Q)}
    (hP : Set.range (SSet.mapπ₀ (pullback.fst φ (mapSpace.precomp r Z) ≫
      pullback.fst β (mapSpace.precomp i Z))) ⊆ P)
    (y : (mapSpace Y Z) _⦋0⦌) :
    SSet.π₀.mk y ∈ classesOver Z (j ≫ t) (sectionsThrough e P) := by
  refine Local.mk_mem_classesOver.2 (Set.mem_iInter.2 fun s ↦ ?_)
  have := Canon.mapSpace.kanComplex (X := R) hZ
  have := Canon.mapSpace.fibration_precomp r hZ
  let atY := CartesianMonoidalCategory.lift (SSet.const s) (𝟙 (mapSpace Y Z))
  let u : mapSpace Y Z ⟶ pullback β (mapSpace.precomp i Z) :=
    atY ≫ S ◁ mapSpace.precomp t Z ≫ configurationFiller w₁ e he
  let v : mapSpace Y Z ⟶ mapSpace D Z :=
    atY ≫ mapSpace.tensorEquiv D Z S _ (mapSpace.precomp d Z)
  have h : Canon.IsHomotopic (u ≫ φ) (v ≫ mapSpace.precomp r Z) := by
    have h' := (hφ.precomp (mapSpace.precomp t Z)).postcomp
      (CartesianMonoidalCategory.lift (SSet.const s) (𝟙 _) ≫ Local.member R Z S)
    rw [← lift_const_tensorEquiv, ← lift_const_tensorEquiv, tensorEquiv_precompose,
      Equiv.apply_symm_apply, ← Canon.mapSpace.precomp_comp, w₂, Canon.mapSpace.precomp_comp,
      mapSpace.tensorEquiv_precomp] at h'
    simpa only [u, v, atY, Category.assoc] using h'
  obtain ⟨x, hx⟩ := (mk_mem_range_mapπ₀_iff (mapSpace.precomp r Z) ((u ≫ φ).app _ y)).1
    ⟨SSet.π₀.mk (v.app _ y), by
      rw [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply]; exact (h.π₀_mk_eq y).symm⟩
  let z : (Δ[0] : SSet.{0}) ⟶ pullback φ (mapSpace.precomp r Z) :=
    pullback.lift (SSet.const (u.app _ y)) (SSet.const x) (by
      rw [SSet.const_comp, SSet.const_comp, hx]
      rfl)
  refine hP ⟨SSet.mapπ₀ z (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0)), ?_⟩
  rw [← SSet.mapπ₀_comp_apply, SSet.mapπ₀_mk, pullback.lift_fst_assoc, SSet.const_comp,
    SSet.const_app, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
  refine congrArg SSet.π₀.mk ?_
  have e₃ : u ≫ pullback.fst β (mapSpace.precomp i Z) =
      mapSpace.precomp (j ≫ t) Z ≫ CartesianMonoidalCategory.lift (SSet.const s) (𝟙 _) ≫ e := by
    simp only [u, configurationFiller, Category.assoc, pullback.lift_fst,
      Canon.mapSpace.precomp_comp]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc,
      ← Category.assoc (mapSpace.precomp t Z), ← Category.assoc (mapSpace.precomp t Z ≫ _)]
    refine congrArg (· ≫ e) ?_
    simp only [atY, CartesianMonoidalCategory.lift_whiskerLeft,
      CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.id_comp, Category.comp_id]
  rw [e₃]
  change Q.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext m; fin_cases m; rfl, op_id,
    Functor.map_id_apply]

end Configurations

end TangleGeneral.Values
