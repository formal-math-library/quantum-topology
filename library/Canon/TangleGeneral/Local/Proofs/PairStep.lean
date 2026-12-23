import Canon.TangleGeneral.Local.Proofs.Closure
import Canon.TangleGeneral.Local.Proofs.Families
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Steps which attach cancelling pairs

A step attaches pairs when, up to local maps, a configuration is glued to it along old data and
the long cell of the configuration is then joined to that data by a cylinder.  Over chosen
components maps extend along such a step when they extend along the configuration, and then also
along families of configurations.

## Main definitions

* `TangleGeneral.Local.IsPairAttached`: the steps.

## Main results

* `TangleGeneral.Local.IsPairAttached.extendsOver`
* `TangleGeneral.Local.IsPairAttached.extendsOver_family`: pairs in families.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ} {Z : Diagram N} {O L B X P Y X' R Y' X'' : Diagram N}

/-- Restriction over components along a composite is a weak equivalence when both are. -/
theorem isWeakEquivalence_restrictOver_comp (α : X ⟶ X') (β : X' ⟶ Y)
    {T : Set (SSet.π₀ (mapSpace X Z))}
    (hα : Canon.IsWeakEquivalence (restrictOver α T))
    (hβ : Canon.IsWeakEquivalence (restrictOver β (classesOver Z α T))) :
    Canon.IsWeakEquivalence (restrictOver (α ≫ β) T) := by
  have key : ∀ (S : Set (SSet.π₀ (mapSpace Y Z)))
      (_ : S = classesOver Z β (classesOver Z α T))
      (a : (componentsSubcomplex _ S : SSet.{0}) ⟶ (componentsSubcomplex _ T : SSet.{0})),
      a ≫ (componentsSubcomplex _ T).ι =
          (componentsSubcomplex _ S).ι ≫ mapSpace.precomp (α ≫ β) Z →
        Canon.IsWeakEquivalence a := by
    rintro S rfl a ha
    have e : a = restrictOver β (classesOver Z α T) ≫ restrictOver α T := by
      refine (cancel_mono (componentsSubcomplex _ T).ι).1 (ha.trans ?_)
      simp only [Category.assoc, restrictOver_ι, restrictOver_ι_assoc,
        Canon.mapSpace.precomp_comp]
    exact e ▸ hβ.comp hα
  exact key _ (classesOver_comp α β T) _ (restrictOver_ι _ _)

/-- An extension after another is one when the composite is. -/
theorem ExtendsOver.of_comp (hZ : Canon.IsInjectivelyFibrant Z) {α : X ⟶ X'} {β : X' ⟶ Y}
    [Mono α] [Mono β] {T : Set (SSet.π₀ (mapSpace X Z))} (hα : ExtendsOver Z T α)
    (h : ExtendsOver Z T (α ≫ β)) : ExtendsOver Z (classesOver Z α T) β := by
  rw [extendsOver_iff hZ] at hα h ⊢
  have key : ∀ (S : Set (SSet.π₀ (mapSpace Y Z)))
      (_ : S = classesOver Z β (classesOver Z α T))
      (a : (componentsSubcomplex _ S : SSet.{0}) ⟶ (componentsSubcomplex _ T : SSet.{0})),
      a ≫ (componentsSubcomplex _ T).ι =
          (componentsSubcomplex _ S).ι ≫ mapSpace.precomp (α ≫ β) Z →
        Canon.IsWeakEquivalence a →
          Canon.IsWeakEquivalence (restrictOver β (classesOver Z α T)) := by
    rintro S rfl a ha hw
    have e : a = restrictOver β (classesOver Z α T) ≫ restrictOver α T := by
      refine (cancel_mono (componentsSubcomplex _ T).ι).1 (ha.trans ?_)
      simp only [Category.assoc, restrictOver_ι, restrictOver_ι_assoc,
        Canon.mapSpace.precomp_comp]
    exact (Canon.IsWeakEquivalence.comp_iff_left hα).1 (e ▸ hw)
  exact key _ (classesOver_comp α β T) _ (restrictOver_ι _ _) h

/-- A pushout gives a pullback of the chosen components of mapping spaces, when those chosen on
the corner restrict to those chosen at the start. -/
theorem isPullback_restrictOver {q : P ⟶ X'} {j : P ⟶ R} {c : X' ⟶ Y} {d : R ⟶ Y}
    (sq : IsPushout q j c d) {T : Set (SSet.π₀ (mapSpace P Z))}
    {T' : Set (SSet.π₀ (mapSpace R Z))}
    {g : (componentsSubcomplex _ T' : SSet.{0}) ⟶ (componentsSubcomplex _ T : SSet.{0})}
    (hg : g ≫ (componentsSubcomplex _ T).ι =
      (componentsSubcomplex _ T').ι ≫ mapSpace.precomp j Z)
    {c' : (componentsSubcomplex _ (classesOver Z d T') : SSet.{0}) ⟶
      (componentsSubcomplex _ (classesOver Z q T) : SSet.{0})}
    (hc' : c' ≫ (componentsSubcomplex _ (classesOver Z q T)).ι =
      (componentsSubcomplex _ (classesOver Z d T')).ι ≫ mapSpace.precomp c Z) :
    IsPullback (restrictOver d T') c' g (restrictOver q T) := by
  have pb := Canon.mapSpace.isPullback_precomp sq Z
  have w : ∀ s : PullbackCone g (restrictOver q T),
      (s.snd ≫ (componentsSubcomplex _ (classesOver Z q T)).ι) ≫ mapSpace.precomp q Z =
        (s.fst ≫ (componentsSubcomplex _ T').ι) ≫ mapSpace.precomp j Z := fun s ↦ by
    rw [Category.assoc, Category.assoc, ← restrictOver_ι, ← hg, ← Category.assoc,
      ← Category.assoc, s.condition]
  have hl : ∀ (s : PullbackCone g (restrictOver q T)) y,
      SSet.π₀.mk ((pb.lift _ _ (w s)).app (op ⦋0⦌) y) ∈ classesOver Z d T' := fun s y ↦
    mk_mem_classesOver.2 (by
      rw [← NatTrans.comp_app_apply, pb.lift_snd, NatTrans.comp_app_apply]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex T' _)
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ componentsLift _ _ (hl s))
    (fun s ↦ ?_) (fun s ↦ ?_) fun s m h₁ h₂ ↦ ?_⟩⟩
  · refine (cancel_mono (componentsSubcomplex _ T).ι).1 ?_
    rw [Category.assoc, Category.assoc, hg, restrictOver_ι, reassoc_of% hc',
      restrictOver_ι_assoc, pb.w]
  · refine (cancel_mono (componentsSubcomplex _ T').ι).1 ?_
    rw [Category.assoc, restrictOver_ι, Canon.componentsLift_ι_assoc, pb.lift_snd]
  · refine (cancel_mono (componentsSubcomplex _ (classesOver Z q T)).ι).1 ?_
    rw [Category.assoc, hc', Canon.componentsLift_ι_assoc, pb.lift_fst]
  · refine (cancel_mono (componentsSubcomplex _ (classesOver Z d T')).ι).1 ?_
    rw [Canon.componentsLift_ι]
    refine pb.hom_ext ?_ ?_
    · rw [pb.lift_fst, ← h₂, Category.assoc, Category.assoc, hc']
    · rw [pb.lift_snd, ← h₁, Category.assoc, Category.assoc, restrictOver_ι]

/-- A weak equivalence over components stays one after cobase change along a monomorphism. -/
theorem isWeakEquivalence_restrictOver_of_isPushout (hZ : IsTarget Z) {q : P ⟶ X'} {j : P ⟶ R}
    {c : X' ⟶ Y} {d : R ⟶ Y} (sq : IsPushout q j c d) [Mono j]
    {T : Set (SSet.π₀ (mapSpace P Z))} {T' : Set (SSet.π₀ (mapSpace R Z))}
    (hT : T' ⊆ classesOver Z j T) (h : Canon.IsWeakEquivalence (restrictOver q T)) :
    Canon.IsWeakEquivalence (restrictOver d T') := by
  have := hZ.kanComplex_mapSpace X'
  have := hZ.kanComplex_mapSpace P
  have := hZ.kanComplex_mapSpace R
  have := hZ.fibration_precomp j
  have : Fibration (componentsSubcomplex _ T).ι := Canon.fibration_componentsSubcomplex_ι _ T
  have : Fibration (componentsSubcomplex _ T').ι := Canon.fibration_componentsSubcomplex_ι _ T'
  have : SSet.KanComplex (componentsSubcomplex _ T : SSet.{0}) :=
    isFibrant_of_fibration (componentsSubcomplex _ T).ι
  have : Fibration (componentsSubcomplex _ (classesOver Z q T)).ι :=
    Canon.fibration_componentsSubcomplex_ι _ _
  have : SSet.KanComplex (componentsSubcomplex _ (classesOver Z q T) : SSet.{0}) :=
    isFibrant_of_fibration (componentsSubcomplex _ (classesOver Z q T)).ι
  let g : (componentsSubcomplex _ T' : SSet.{0}) ⟶ (componentsSubcomplex _ T : SSet.{0}) :=
    componentsLift T ((componentsSubcomplex _ T').ι ≫ mapSpace.precomp j Z) fun y ↦
      mk_mem_classesOver.1 (hT (Canon.π₀_mk_mem_of_componentsSubcomplex _ y))
  have hg : g ≫ (componentsSubcomplex _ T).ι =
      (componentsSubcomplex _ T').ι ≫ mapSpace.precomp j Z :=
    Canon.componentsLift_ι _ _ _
  have : Fibration g := Canon.fibration_of_comp_mono
    (i := (componentsSubcomplex _ T).ι) (by rw [hg]; infer_instance)
  have pb := Canon.mapSpace.isPullback_precomp sq Z
  let c' : (componentsSubcomplex _ (classesOver Z d T') : SSet.{0}) ⟶
      (componentsSubcomplex _ (classesOver Z q T) : SSet.{0}) :=
    componentsLift _ ((componentsSubcomplex _ _).ι ≫ mapSpace.precomp c Z) fun y ↦
      mk_mem_classesOver.2 (by
        rw [← NatTrans.comp_app_apply, Category.assoc, pb.w, ← Category.assoc,
          NatTrans.comp_app_apply]
        exact mk_mem_classesOver.1 (hT (mk_mem_classesOver.1
          (Canon.π₀_mk_mem_of_componentsSubcomplex (classesOver Z d T') y))))
  exact Canon.IsWeakEquivalence.of_isPullback h (p := g) (c := c')
    (isPullback_restrictOver sq hg (Canon.componentsLift_ι _ _ _))

/-- An extension followed by a map seen as an equivalence is an extension. -/
theorem ExtendsOver.comp_precomp (hZ : Canon.IsInjectivelyFibrant Z) {α : X ⟶ X'} {β : X' ⟶ Y}
    [Mono α] [Mono (α ≫ β)] {T : Set (SSet.π₀ (mapSpace X Z))} (h : ExtendsOver Z T α)
    (hβ : Canon.IsWeakEquivalence (mapSpace.precomp β Z)) : ExtendsOver Z T (α ≫ β) :=
  have := Canon.mapSpace.kanComplex (X := X') hZ
  have := Canon.mapSpace.kanComplex (X := Y) hZ
  (extendsOver_iff hZ _ _).2 (isWeakEquivalence_restrictOver_comp α β
    ((extendsOver_iff hZ α T).1 h)
    (Canon.isWeakEquivalence_componentsLift hβ (fun _ ↦ Iff.rfl) (restrictOver_ι β _)))

/-- **A cell with a witness for its composite.** When `R` joins the free composite cell to data in
`X` and is local over `X`, and restriction along the composite `q` of the cell is a weak
equivalence over components, maps extend along `k ≫ d`, from `X` to `X'` with `R` glued on. -/
theorem ExtendsOver.of_cylinder (hZ : IsTarget Z) {k : X ⟶ R} [Mono k] (hk : IsLocal k)
    {q : P ⟶ X'} {j : P ⟶ R} {c : X' ⟶ Y} {d : R ⟶ Y} (sq : IsPushout q j c d) [Mono j]
    [Mono (k ≫ d)] {T : Set (SSet.π₀ (mapSpace P Z))}
    {T₀ : Set (SSet.π₀ (mapSpace X Z))} (hT : classesOver Z k T₀ ⊆ classesOver Z j T)
    (h : Canon.IsWeakEquivalence (restrictOver q T)) : ExtendsOver Z T₀ (k ≫ d) :=
  (extendsOver_iff hZ.fibrant _ _).2 (isWeakEquivalence_restrictOver_comp k d
    ((extendsOver_iff hZ.fibrant k T₀).1 (ExtendsOver.of_precomp hZ.fibrant (hk Z hZ)))
    (isWeakEquivalence_restrictOver_of_isPushout hZ sq hT h))

/-- Over any components, restriction along a local map is a weak equivalence. -/
theorem isWeakEquivalence_restrictOver_of_isLocal (hZ : IsTarget Z) {α : X ⟶ Y} (h : IsLocal α)
    (T : Set (SSet.π₀ (mapSpace X Z))) : Canon.IsWeakEquivalence (restrictOver α T) :=
  have := hZ.kanComplex_mapSpace X
  have := hZ.kanComplex_mapSpace Y
  Canon.isWeakEquivalence_componentsLift (h Z hZ) (fun _ ↦ Iff.rfl)
    (restrictOver_ι α T)

/-- **A cell with its cancelling pairs.**  The squares are: `P` is `X` with a free long cell along
`w`, `Y` is `P` with the configuration, `Y'` is a cylinder `R` on `P` over `X` glued to `X'`
along the long cell. -/
theorem ExtendsOver.of_pair (hZ : IsTarget Z) {l : O ⟶ L} {b : L ⟶ B} [Mono b] {w : O ⟶ X}
    {T₀ : Set (SSet.π₀ (mapSpace O Z))} (hb : ExtendsOver Z (classesOver Z l T₀) b)
    {a : X ⟶ P} {w' : L ⟶ P} (hP : IsPushout w l a w')
    {b' : P ⟶ Y} {w'' : B ⟶ Y} (hY : IsPushout w' b b' w'') {e : Y ⟶ X'} (he : IsLocal e)
    {j : P ⟶ R} [Mono j] {k : X ⟶ R} [Mono k] (hk : IsLocal k)
    (hkj : a ≫ j = k) {c : X' ⟶ Y'} {d : R ⟶ Y'} (hY' : IsPushout (b' ≫ e) j c d) {f : Y' ⟶ X''}
    (hf : IsLocal f) [Mono (k ≫ d)] [Mono ((k ≫ d) ≫ f)]
    {T : Set (SSet.π₀ (mapSpace X Z))} (hT : T ⊆ classesOver Z w T₀) :
    ExtendsOver Z T ((k ≫ d) ≫ f) := by
  have : Mono b' := Adhesive.mono_of_isPushout_of_mono_right hY
  have hT' : classesOver Z a T ⊆ classesOver Z w' (classesOver Z l T₀) := by
    rw [← classesOver_comp l w', ← hP.w, classesOver_comp w a]
    exact Set.preimage_mono hT
  have hq : Canon.IsWeakEquivalence (restrictOver (b' ≫ e) (classesOver Z a T)) :=
    isWeakEquivalence_restrictOver_comp b' e
      ((extendsOver_iff hZ.fibrant b' _).1 (hb.of_isPushout hY hT'))
      (isWeakEquivalence_restrictOver_of_isLocal hZ he _)
  exact (ExtendsOver.of_cylinder hZ hk hY' (classesOver_comp a j T ▸ hkj ▸ subset_rfl)
    hq).comp_precomp hZ.fibrant (hf Z hZ)

/-- Up to local maps, `inc` attaches the configuration `b` along `w`, then joins its long cell by
a cylinder to data in `X`. -/
def IsPairAttached (w : O ⟶ X) (l : O ⟶ L) (b : L ⟶ B) (inc : X ⟶ Y) : Prop :=
  ∃ (P Q X' R Y' : Diagram N) (a : X ⟶ P) (w' : L ⟶ P) (b' : P ⟶ Q) (w'' : B ⟶ Q) (e : Q ⟶ X')
    (j : P ⟶ R) (c : X' ⟶ Y') (d : R ⟶ Y') (f : Y' ⟶ Y),
    IsPushout w l a w' ∧ IsPushout w' b b' w'' ∧ IsLocal e ∧ Mono j ∧ Mono (a ≫ j) ∧
      IsLocal (a ≫ j) ∧ IsPushout (b' ≫ e) j c d ∧ IsLocal f ∧ Mono ((a ≫ j) ≫ d) ∧
        ((a ≫ j) ≫ d) ≫ f = inc

variable {w : O ⟶ X} {inc : X ⟶ Y}

/-- Maps extend along a step of pairs when they extend along its configuration. -/
theorem IsPairAttached.extendsOver {l : O ⟶ L} {b : L ⟶ B} (h : IsPairAttached w l b inc)
    (hZ : IsTarget Z) [Mono b] [Mono inc] {T₀ : Set (SSet.π₀ (mapSpace O Z))}
    (hb : ExtendsOver Z (classesOver Z l T₀) b)
    {T : Set (SSet.π₀ (mapSpace X Z))} (hT : T ⊆ classesOver Z w T₀) :
    ExtendsOver Z T inc := by
  obtain ⟨P, Q, X', R, Y', a, w', b', w'', e, j, c, d, f, hP, hQ, he, hj, hk, hk', hY', hf, hd,
    rfl⟩ := h
  exact ExtendsOver.of_pair hZ hb hP hQ he hk' rfl hY' hf hT

/-- Pairs in families: maps extend along the step when they extend along one configuration. -/
theorem IsPairAttached.extendsOver_family {O L B : Diagram N} {l : O ⟶ L} {b : L ⟶ B}
    {S : SSet.{0}} {w : O ⋙ tensorRight S ⟶ X}
    (h : IsPairAttached w (Functor.whiskerRight l (tensorRight S))
      (Functor.whiskerRight b (tensorRight S)) inc)
    (hZ : IsTarget Z) [Mono (Functor.whiskerRight b (tensorRight S))] [Mono inc]
    {T₀ : Set (SSet.π₀ (mapSpace O Z))} (hb : ExtendsOver Z (classesOver Z l T₀) b)
    {T : Set (SSet.π₀ (mapSpace X Z))} (hT : T ⊆ classesOver Z w (pointClasses Z T₀ S)) :
    ExtendsOver Z T inc :=
  h.extendsOver hZ ((classesOver_whiskerRight_pointClasses l S T₀).symm ▸ hb.whiskerRight S) hT

end TangleGeneral.Local
