import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Collapse
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance

/-!
# Maps of diagrams over chosen components

For an injectively fibrant diagram of spaces `Z`, a map `α : X ⟶ Y` extends over a set of
components of the maps from `X` to `Z` when maps with values there extend along it, relative to any
monomorphism of parameters.  For a monomorphism this says that restriction along it is a weak
equivalence from the components over the chosen ones onto them.  It applies to targets of every
kind, complete in any of the directions, as no Segal condition is used.

The file generalises `CobordismLow.DimensionTwo.Proofs.Generation.Extension` from models of
symmetric monoidal targets to any injectively fibrant diagram.

## Main definitions

* `TangleGeneral.Local.classesOver Z α T`: the components that restrict to `T` along `α`.
* `TangleGeneral.Local.ExtendsOver Z T α`: the extension property.

## Main results

* `TangleGeneral.Local.extendsOver_iff`, `ExtendsOver.comp`, `ExtendsOver.of_isPushout`,
  `ExtendsOver.of_precomp`.
* `TangleGeneral.Local.isWeakEquivalence_eval_of_attached`: evaluation on an attached cell.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.Local

variable {J : Type} [SmallCategory J] {Z X Y W : J ⥤ SSet.{0}}

/-- The components of maps out of the target of `α` whose restriction lies in `T`. -/
def classesOver (Z : J ⥤ SSet.{0}) (α : X ⟶ Y) (T : Set (SSet.π₀ (mapSpace X Z))) :
    Set (SSet.π₀ (mapSpace Y Z)) :=
  SSet.mapπ₀ (mapSpace.precomp α Z) ⁻¹' T

/-- A vertex is over `T` when its restriction is in `T`. -/
theorem mk_mem_classesOver {α : X ⟶ Y} {T : Set (SSet.π₀ (mapSpace X Z))}
    {y : (mapSpace Y Z) _⦋0⦌} :
    SSet.π₀.mk y ∈ classesOver Z α T ↔
      SSet.π₀.mk ((mapSpace.precomp α Z).app _ y) ∈ T := by
  rw [classesOver, Set.mem_preimage, SSet.mapπ₀_mk]

/-- Components over a composite are components over components. -/
theorem classesOver_comp (α : X ⟶ Y) (β : Y ⟶ W) (T : Set (SSet.π₀ (mapSpace X Z))) :
    classesOver Z (α ≫ β) T = classesOver Z β (classesOver Z α T) := by
  ext c
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [mk_mem_classesOver, mk_mem_classesOver, mk_mem_classesOver, Canon.mapSpace.precomp_comp,
    NatTrans.comp_app_apply]

/-- Restriction as a map from the components over `T` to `T`. -/
def restrictOver (α : X ⟶ Y) (T : Set (SSet.π₀ (mapSpace X Z))) :
    (componentsSubcomplex _ (classesOver Z α T) : SSet.{0}) ⟶
      (componentsSubcomplex _ T : SSet.{0}) :=
  componentsLift T ((componentsSubcomplex _ (classesOver Z α T)).ι ≫ mapSpace.precomp α Z)
    fun y ↦ mk_mem_classesOver.1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ y)

/-- Restriction over components is restriction. -/
@[reassoc]
theorem restrictOver_ι (α : X ⟶ Y) (T : Set (SSet.π₀ (mapSpace X Z))) :
    restrictOver α T ≫ (componentsSubcomplex _ T).ι =
      (componentsSubcomplex _ (classesOver Z α T)).ι ≫ mapSpace.precomp α Z :=
  Canon.componentsLift_ι _ _ _

variable (Z) in
/-- Maps out of `X` in the components `T` extend along `α`, relative to any monomorphism of
parameters. -/
def ExtendsOver (T : Set (SSet.π₀ (mapSpace X Z))) (α : X ⟶ Y) : Prop :=
  ∀ ⦃A B : SSet.{0}⦄ (i : A ⟶ B) [Mono i] (u : A ⟶ mapSpace Y Z) (v : B ⟶ mapSpace X Z),
    u ≫ mapSpace.precomp α Z = i ≫ v → (∀ b, SSet.π₀.mk (v.app (op ⦋0⦌) b) ∈ T) →
      ∃ w : B ⟶ mapSpace Y Z, i ≫ w = u ∧ w ≫ mapSpace.precomp α Z = v

variable {T : Set (SSet.π₀ (mapSpace X Z))}

/-- Extension over components is extension over fewer. -/
theorem ExtendsOver.mono {α : X ⟶ Y} (h : ExtendsOver Z T α)
    {T₀ : Set (SSet.π₀ (mapSpace X Z))} (hT : T₀ ⊆ T) : ExtendsOver Z T₀ α :=
  fun _ _ i _ u v e hv ↦ h i u v e fun b ↦ hT (hv b)

/-- Extensions compose. -/
theorem ExtendsOver.comp {α : X ⟶ Y} {β : Y ⟶ W} (hα : ExtendsOver Z T α)
    (hβ : ExtendsOver Z (classesOver Z α T) β) : ExtendsOver Z T (α ≫ β) := by
  intro A B i _ u v e hv
  rw [Canon.mapSpace.precomp_comp, ← Category.assoc] at e
  obtain ⟨w, hw, hw'⟩ := hα i _ v e hv
  obtain ⟨w', hw₁, hw₂⟩ := hβ i u w hw.symm fun b ↦ mk_mem_classesOver.2 (by
    rw [← NatTrans.comp_app_apply, hw']
    exact hv b)
  exact ⟨w', hw₁, by rw [Canon.mapSpace.precomp_comp, ← Category.assoc, hw₂, hw']⟩

/-- A monomorphism which `Z` sees as an equivalence extends over all components. -/
theorem ExtendsOver.of_precomp (hZ : IsInjectivelyFibrant Z) {α : X ⟶ Y} [Mono α]
    (h : Canon.IsWeakEquivalence (mapSpace.precomp α Z)) : ExtendsOver Z T α := by
  intro A B i _ u v e _
  have := Canon.mapSpace.fibration_precomp α hZ
  have := Canon.mapSpace.kanComplex (X := X) hZ
  have := h.rlp_of_fibration i (inferInstanceAs (Mono i))
  exact ⟨(CommSq.mk e).lift, (CommSq.mk e).fac_left, (CommSq.mk e).fac_right⟩

/-- A cobase change extends when the map does, over the components that restrict to good ones. -/
theorem ExtendsOver.of_isPushout {P R : J ⥤ SSet.{0}} {a : P ⟶ X} {b : P ⟶ R} {c : X ⟶ Y}
    {d : R ⟶ Y} (sq : IsPushout a b c d) {T' : Set (SSet.π₀ (mapSpace P Z))}
    (hb : ExtendsOver Z T' b) (hT : T ⊆ classesOver Z a T') : ExtendsOver Z T c := by
  intro A B i _ u v e hv
  have pb := Canon.mapSpace.isPullback_precomp sq Z
  obtain ⟨w, hw, hw'⟩ := hb i (u ≫ mapSpace.precomp d Z) (v ≫ mapSpace.precomp a Z)
    (by rw [Category.assoc, ← pb.w, reassoc_of% e]) fun x ↦ by
      rw [NatTrans.comp_app_apply]
      exact mk_mem_classesOver.1 (hT (hv x))
  refine ⟨pb.lift v w hw'.symm, pb.hom_ext ?_ ?_, pb.lift_fst _ _ _⟩
  · rw [Category.assoc, pb.lift_fst, e]
  · rw [Category.assoc, pb.lift_snd, hw]

/-- A monomorphism extends over `T` exactly when restriction along it is a weak equivalence from
the components over `T` onto `T`. -/
theorem extendsOver_iff (hZ : IsInjectivelyFibrant Z) (α : X ⟶ Y) [Mono α]
    (T : Set (SSet.π₀ (mapSpace X Z))) :
    ExtendsOver Z T α ↔ Canon.IsWeakEquivalence (restrictOver α T) := by
  have hmem : ∀ {A : SSet.{0}} (u : A ⟶ mapSpace Y Z)
      (v : A ⟶ (componentsSubcomplex _ T : SSet.{0})),
      u ≫ mapSpace.precomp α Z = v ≫ (componentsSubcomplex _ T).ι →
        ∀ a, SSet.π₀.mk (u.app (op ⦋0⦌) a) ∈ classesOver Z α T := fun u v e a ↦
    mk_mem_classesOver.2 (by
      rw [← NatTrans.comp_app_apply, e, NatTrans.comp_app_apply]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex T _)
  constructor
  · intro h
    refine Canon.IsWeakEquivalence.of_rlp fun A B i hi ↦ ⟨fun {u v} sq ↦ ?_⟩
    have : Mono i := hi
    obtain ⟨w, hw, hw'⟩ := h i (u ≫ (componentsSubcomplex _ (classesOver Z α T)).ι)
      (v ≫ (componentsSubcomplex _ T).ι)
      (by rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc]; rfl)
      fun b ↦ Canon.π₀_mk_mem_of_componentsSubcomplex T _
    refine CommSq.HasLift.mk' ⟨componentsLift _ w (hmem w v hw'), ?_, ?_⟩
    · exact (cancel_mono (componentsSubcomplex _ (classesOver Z α T)).ι).1 hw
    · exact (cancel_mono (componentsSubcomplex _ T).ι).1 hw'
  · intro h A B i _ u v e hv
    have := Canon.mapSpace.fibration_precomp α hZ
    have := Canon.mapSpace.kanComplex (X := X) hZ
    have := Canon.fibration_componentsSubcomplex_ι _ (classesOver Z α T)
    have : Fibration (componentsSubcomplex _ T).ι := Canon.fibration_componentsSubcomplex_ι _ T
    have : SSet.KanComplex (componentsSubcomplex _ T : SSet.{0}) :=
      isFibrant_of_fibration (componentsSubcomplex _ T).ι
    have hr : Fibration (restrictOver α T) :=
      Canon.fibration_of_comp_mono (by rw [restrictOver_ι]; infer_instance)
    have := h.rlp_of_fibration i (inferInstanceAs (Mono i))
    let v' := componentsLift T v hv
    have sq : CommSq (componentsLift (classesOver Z α T) u (hmem u (i ≫ v') e)) i
        (restrictOver α T) v' :=
      ⟨(cancel_mono (componentsSubcomplex _ T).ι).1 e⟩
    refine ⟨sq.lift ≫ (componentsSubcomplex _ (classesOver Z α T)).ι, ?_, ?_⟩
    · exact congrArg (fun t ↦ t ≫ (componentsSubcomplex _ (classesOver Z α T)).ι) sq.fac_left
    · exact congrArg (fun t ↦ t ≫ (componentsSubcomplex _ T).ι) sq.fac_right

/-- A set of components which contains every vertex includes by an isomorphism. -/
theorem isIso_componentsSubcomplex_ι {K : SSet.{0}} {S : Set (SSet.π₀ K)}
    (h : ∀ y : K _⦋0⦌, SSet.π₀.mk y ∈ S) : IsIso (componentsSubcomplex K S).ι :=
  ⟨componentsLift S (𝟙 _) h, (cancel_mono (componentsSubcomplex K S).ι).1 rfl,
    Canon.componentsLift_ι _ _ _⟩

/-- Evaluation over the chosen components of an extension is a weak equivalence when evaluation
on them is. -/
theorem ExtendsOver.isWeakEquivalence_eval (hZ : IsInjectivelyFibrant Z) {α : X ⟶ Y} [Mono α]
    (h : ExtendsOver Z T α) {K : SSet.{0}} {ev : mapSpace X Z ⟶ K}
    (he : Canon.IsWeakEquivalence ((componentsSubcomplex _ T).ι ≫ ev)) :
    Canon.IsWeakEquivalence
      ((componentsSubcomplex _ (classesOver Z α T)).ι ≫ mapSpace.precomp α Z ≫ ev) := by
  rw [← restrictOver_ι_assoc]
  exact ((extendsOver_iff hZ α T).1 h).comp he

/-- If every map out of an extension restricts to the chosen components, evaluation on all of them
is a weak equivalence when evaluation on these components is. -/
theorem ExtendsOver.isWeakEquivalence_eval_of_forall (hZ : IsInjectivelyFibrant Z) {α : X ⟶ Y}
    [Mono α] (h : ExtendsOver Z T α)
    (hall : ∀ y : (mapSpace Y Z) _⦋0⦌, SSet.π₀.mk y ∈ classesOver Z α T) {K : SSet.{0}}
    {ev : mapSpace X Z ⟶ K} (he : Canon.IsWeakEquivalence ((componentsSubcomplex _ T).ι ≫ ev)) :
    Canon.IsWeakEquivalence (mapSpace.precomp α Z ≫ ev) :=
  have := isIso_componentsSubcomplex_ι hall
  (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso (componentsSubcomplex _ (classesOver Z α T)).ι)).1
      (h.isWeakEquivalence_eval hZ he)

variable {O B P : J ⥤ SSet.{0}} {w : O ⟶ X} {i : O ⟶ B} {a : X ⟶ P} {c : B ⟶ P} {e : P ⟶ Y}
  {K : SSet.{0}} {ev : mapSpace X Z ⟶ K}

/-- Restriction of maps out of `Y` to the pairs of a map out of `X` and a cell with the same
boundary, when the square of `j` and `d` commutes. -/
def toPairs (Z : J ⥤ SSet.{0}) {j : X ⟶ Y} {d : B ⟶ Y} (h : w ≫ j = i ≫ d) :
    mapSpace Y Z ⟶ pullback (mapSpace.precomp w Z) (mapSpace.precomp i Z) :=
  pullback.lift (mapSpace.precomp j Z) (mapSpace.precomp d Z) (by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, h])

/-- **Evaluation on an attached cell.** Let `Z` see the map from the cobase change of the cell `i`
along `w` to `Y` as an equivalence.  Evaluation on the maps out of `Y` over a set `S` of components
of the pairs of a map out of `X` and a cell with the same boundary is a weak equivalence when it is
one on `S`. -/
theorem isWeakEquivalence_eval_of_attached (hZ : IsInjectivelyFibrant Z) [Mono i] {j : X ⟶ Y}
    {d : B ⟶ Y} (h : w ≫ j = i ≫ d)
    (he : Canon.IsWeakEquivalence (mapSpace.precomp (pushout.desc j d h) Z))
    (S : Set (SSet.π₀ (pullback (mapSpace.precomp w Z) (mapSpace.precomp i Z) : SSet.{0})))
    (hS : Canon.IsWeakEquivalence ((componentsSubcomplex _ S).ι ≫ pullback.fst _ _ ≫ ev)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _ (SSet.mapπ₀ (toPairs Z h) ⁻¹' S)).ι ≫
      mapSpace.precomp j Z ≫ ev) := by
  have := Canon.mapSpace.fibration_precomp i hZ
  have := Canon.mapSpace.kanComplex (X := X) hZ
  have := Canon.mapSpace.kanComplex (X := Y) hZ
  have : Fibration (pullback.fst (mapSpace.precomp w Z) (mapSpace.precomp i Z)) :=
    Canon.fibration_pullback_fst _ _
  have : SSet.KanComplex (pullback (mapSpace.precomp w Z) (mapSpace.precomp i Z) : SSet.{0}) :=
    isFibrant_of_fibration (pullback.fst (mapSpace.precomp w Z) (mapSpace.precomp i Z))
  have pb := Canon.mapSpace.isPullback_precomp (IsPushout.of_hasPushout w i) Z
  have hg : Canon.IsWeakEquivalence (toPairs Z h) := by
    have e : toPairs Z h = mapSpace.precomp (pushout.desc j d h) Z ≫ pb.isoPullback.hom := by
      refine pullback.hom_ext ?_ ?_
      · rw [toPairs, pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst,
          ← Canon.mapSpace.precomp_comp, pushout.inl_desc]
      · rw [toPairs, pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd,
          ← Canon.mapSpace.precomp_comp, pushout.inr_desc]
    exact e ▸ he.comp (.of_isIso _)
  let g : (componentsSubcomplex _ (SSet.mapπ₀ (toPairs Z h) ⁻¹' S) : SSet.{0}) ⟶
      (componentsSubcomplex _ S : SSet.{0}) :=
    componentsLift _ ((componentsSubcomplex _ _).ι ≫ toPairs Z h) fun z ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
      exact (Canon.π₀_mk_mem_of_componentsSubcomplex
        (SSet.mapπ₀ (toPairs Z h) ⁻¹' S) z :)
  have key := (Canon.isWeakEquivalence_componentsLift hg (fun _ ↦ Iff.rfl)
    (Canon.componentsLift_ι _ _ _ : g ≫ _ = _)).comp hS
  rw [Canon.componentsLift_ι_assoc, Category.assoc] at key
  rwa [show toPairs Z h ≫ pullback.fst _ _ ≫ ev = mapSpace.precomp j Z ≫ ev from
    pullback.lift_fst_assoc _ _ _ _] at key

end TangleGeneral.Local
