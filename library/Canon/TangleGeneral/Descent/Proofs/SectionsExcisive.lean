import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.TangleGeneral.Descent.Proofs.Fibration
import Canon.TangleGeneral.Descent.Proofs.ValueSections
import Canon.TangleGeneral.Labels.Proofs.Descent

/-!
# The presheaf of sections of values is excisive

When the theories over simplices are a fibration over the planes, sections over the singular
simplices of open sets restrict by fibrations.  The simplices of a union of two open sets are
modelled by those of one of them, and those of an increasing union lie in one of its terms, so
sections over a union amount to compatible sections over its members.

## Main results

* `TangleGeneral.Descent.isExcisive_valueSections`
* `TangleGeneral.Descent.isExcisive_valueSections_of_isTarget`: the case of a target.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
  HomotopicalAlgebra TopologicalSpace
open SSet.modelCategoryQuillen
open HigherTangle TangleGeneral.Labels TangleGeneral.Local
open TangleGeneral.Glued

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Descent

variable {r e n : ℕ} {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
  {X : Type} [TopologicalSpace X] (π : C(X, Planes r e n))

/-- The sections over an open set. -/
abbrev sectionsOn (U : Opens X) : SSet.{0} :=
  sectionSpace (pullback.snd (proj r c) (singPlanes (π.restrict (U : Set X))))

/-- Restriction of sections to a smaller open set. -/
abbrev valueSectionsMap {U V : Opens X} (h : U ≤ V) : sectionsOn c π V ⟶ sectionsOn c π U :=
  restrictSections c (openIncl h) fun _ ↦ rfl

/-- Restrictions of sections compose. -/
theorem valueSectionsMap_comp {U V W : Opens X} (h : U ≤ V) (h' : V ≤ W) :
    valueSectionsMap c π h' ≫ valueSectionsMap c π h = valueSectionsMap c π (h.trans h') :=
  restrictSections_comp c _ _ _ _

variable [Fibration (proj r c)]

/-- The values over the simplices of a space form a fibration. -/
instance fibration_valueSpace_snd {Y : Type} [TopologicalSpace Y] (π' : C(Y, Planes r e n)) :
    Fibration (pullback.snd (proj r c) (singPlanes π')) :=
  Canon.fibration_pullback_snd _ _

/-- Sections of values form Kan complexes. -/
theorem kanComplex_valueSections (U : Opens X) :
    SSet.KanComplex ((valueSections c π).obj (op U)) :=
  kanComplex_sectionSpace (pullback.snd (proj r c) (singPlanes (π.restrict (U : Set X))))

/-- Sections of values restrict by Kan fibrations. -/
theorem fibration_valueSectionsMap {U V : Opens X} (h : U ≤ V) :
    Fibration (valueSectionsMap c π h) := by
  have : Mono (TopCat.ofHom (openIncl h)) :=
    (TopCat.mono_iff_injective _).2 (Set.inclusion_injective h)
  exact fibration_sectionSpaceRestrict (π := pullback.snd (proj r c)
    (singPlanes (π.restrict (V : Set X)))) (isPullback_valueMap c (openIncl h) fun _ ↦ rfl)

variable {I : Type} {U : I → Opens X} {V : Opens X} (hU : ∀ i, U i ≤ V)

omit [Fibration (proj r c)]

/-- The values over a larger open set of a family of sections over an open set. -/
abbrev valuesIn {W : Opens X} (h : W ≤ V) {A : SSet.{0}}
    (u : A ⟶ sectionsOn c π W) :
    singularSpace (W : Set X) ⊗ A ⟶ valueSpace c (π.restrict (V : Set X)) :=
  uncurry (u ≫ sectionSpaceι _ ≫ (ihom _).map
    (valueMap c (π := π.restrict (W : Set X)) (π' := π.restrict (V : Set X)) (openIncl h)
      fun _ ↦ rfl))

/-- The values of a restricted family are the restricted values. -/
theorem valuesIn_restrictSections {U₀ W : Opens X} (h : W ≤ U₀) (h' : U₀ ≤ V) {A : SSet.{0}}
    (u : A ⟶ sectionsOn c π U₀) :
    valuesIn c π (h.trans h') (u ≫ valueSectionsMap c π h) =
      TopCat.toSSet.map (TopCat.ofHom (openIncl h)) ▷ A ≫ valuesIn c π h' u := by
  have hb : valueMap c (π := π.restrict (W : Set X)) (π' := π.restrict (U₀ : Set X)) (openIncl h)
      (fun _ ↦ rfl) ≫ valueMap c (π' := π.restrict (V : Set X)) (openIncl h') (fun _ ↦ rfl) =
        valueMap c (openIncl (h.trans h')) (fun _ ↦ rfl) := valueMap_comp c _ _ _ _
  refine (congrArg (fun w ↦ uncurry ((u ≫ valueSectionsMap c π h) ≫ sectionSpaceι _ ≫
    (ihom _).map w)) hb.symm).trans ((uncurry_comp_map _ _ _ _).trans ?_)
  refine (congrArg (· ≫ _) (uncurry_comp_sectionSpaceRestrict
    (isPullback_valueMap c (openIncl h) fun _ ↦ rfl) u)).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg (_ ≫ ·) ((uncurry_natural_right _ _).symm.trans
    (congrArg uncurry (Category.assoc _ _ _)))

/-- Families with the same restrictions to common open subsets have the same values on common
simplices. -/
theorem valuesIn_eq {i j : I} {A : SSet.{0}}
    (u : ∀ l, A ⟶ sectionsOn c π (U l))
    (hu : ∀ l l' (W : Opens X) (h : W ≤ U l) (h' : W ≤ U l'),
      u l ≫ valueSectionsMap c π h = u l' ≫ valueSectionsMap c π h')
    (L) (s : (singularSpace (U i : Set X)).obj L) (s' : (singularSpace (U j : Set X)).obj L)
    (z : A.obj L) (hs : (TopCat.toSSet.map (TopCat.ofHom (openIncl (hU i)))).app L s =
      (TopCat.toSSet.map (TopCat.ofHom (openIncl (hU j)))).app L s') :
    (valuesIn c π (hU i) (u i)).app L (show (singularSpace (U i : Set X) ⊗ A).obj L from (s, z)) =
      (valuesIn c π (hU j) (u j)).app L
        (show (singularSpace (U j : Set X) ⊗ A).obj L from (s', z)) := by
  have hsX : ∀ x, ((TopCat.of (U i : Set X)).toSSetObjEquiv L s x).1 =
      ((TopCat.of (U j : Set X)).toSSetObjEquiv L s' x).1 := fun x ↦
    congrArg Subtype.val (DFunLike.congr_fun
      (congrArg ((TopCat.of (V : Set X)).toSSetObjEquiv L) hs) x)
  let W : Opens X := U i ⊓ U j
  let s₀ := (TopCat.of (U i : Set X)).toSSetObjEquiv L s
  let s'' : (singularSpace (W : Set X)).obj L :=
    ((TopCat.of (W : Set X)).toSSetObjEquiv L).symm
      ⟨fun x ↦ ⟨(s₀ x).1, (s₀ x).2, (hsX x).symm ▸
        ((TopCat.of (U j : Set X)).toSSetObjEquiv L s' x).2⟩,
        (continuous_subtype_val.comp s₀.continuous).subtype_mk _⟩
  have hl : (TopCat.toSSet.map (TopCat.ofHom (openIncl (inf_le_left : W ≤ U i)))).app L s'' = s :=
    ((TopCat.of (U i : Set X)).toSSetObjEquiv L).injective
      (ContinuousMap.ext fun _ ↦ Subtype.ext rfl)
  have hr : (TopCat.toSSet.map (TopCat.ofHom (openIncl (inf_le_right : W ≤ U j)))).app L s'' = s' :=
    ((TopCat.of (U j : Set X)).toSSetObjEquiv L).injective
      (ContinuousMap.ext fun x ↦ Subtype.ext (hsX x))
  have e := ((valuesIn_restrictSections c π (inf_le_left : W ≤ U i) (hU i) (u i)).symm.trans
    ((congrArg (valuesIn c π ((inf_le_left : W ≤ U i).trans (hU i)))
      (hu i j W inf_le_left inf_le_right)).trans
        (valuesIn_restrictSections c π (inf_le_right : W ≤ U j) (hU j) (u j))))
  have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e L)
    (show (singularSpace (W : Set X) ⊗ A).obj L from (s'', z))
  exact ((congrArg (fun t ↦ (valuesIn c π (hU i) (u i)).app L
    (show (singularSpace (U i : Set X) ⊗ A).obj L from (t, z))) hl).symm.trans e').trans
      (congrArg (fun t ↦ (valuesIn c π (hU j) (u j)).app L
        (show (singularSpace (U j : Set X) ⊗ A).obj L from (t, z))) hr)

/-- Families with the same values on common simplices have the same restrictions. -/
theorem restrict_eq_of_values {i j : I} {A : SSet.{0}}
    (u : A ⟶ sectionsOn c π (U i)) (u' : A ⟶ sectionsOn c π (U j))
    (hu : ∀ L (s : (singularSpace (U i : Set X)).obj L) (s' : (singularSpace (U j : Set X)).obj L)
      (z : A.obj L), (TopCat.toSSet.map (TopCat.ofHom (openIncl (hU i)))).app L s =
        (TopCat.toSSet.map (TopCat.ofHom (openIncl (hU j)))).app L s' →
      (valuesIn c π (hU i) u).app L (show (singularSpace (U i : Set X) ⊗ A).obj L from (s, z)) =
        (valuesIn c π (hU j) u').app L
          (show (singularSpace (U j : Set X) ⊗ A).obj L from (s', z)))
    {W : Opens X} (h : W ≤ U i) (h' : W ≤ U j) :
    u ≫ valueSectionsMap c π h = u' ≫ valueSectionsMap c π h' := by
  have sqW := isPullback_valueMap c (π := π.restrict (W : Set X))
    (π' := π.restrict (V : Set X)) (openIncl (h.trans (hU i))) fun _ ↦ rfl
  have := mono_sectionSpaceι_map sqW
  refine (cancel_mono (sectionSpaceι _ ≫ (ihom (singularSpace (W : Set X))).map
    (valueMap c (π := π.restrict (W : Set X)) (π' := π.restrict (V : Set X))
      (openIncl (h.trans (hU i))) fun _ ↦ rfl))).1 (uncurry_injective ?_)
  refine (valuesIn_restrictSections c π h (hU i) u).trans (Eq.trans ?_
    (valuesIn_restrictSections c π h' (hU j) u').symm)
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ hu L _ _ p.2 ?_
  exact ((TopCat.of (V : Set X)).toSSetObjEquiv L).injective
    (ContinuousMap.ext fun _ ↦ Subtype.ext rfl)

/-- Sections over an open set are weakly equivalent to compatible sections over open subsets whose
simplices are weakly equivalent to all its simplices. -/
theorem isWeakEquivalence_restrictions [Fibration (proj r c)] {K : SSet.{0}}
    (k : K ⟶ singularSpace (V : Set X)) [Mono k] (hk : Canon.IsWeakEquivalence k)
    (a : ∀ i, singularSpace (U i : Set X) ⟶ K)
    (ha : ∀ i, a i ≫ k = TopCat.toSSet.map (TopCat.ofHom (openIncl (hU i))))
    (hmem : ∀ L (t : K.obj L), ∃ i, ∀ x,
      ((TopCat.of (V : Set X)).toSSetObjEquiv L (k.app L t) x).1 ∈ U i)
    {P : SSet.{0}} (g : sectionsOn c π V ⟶ P)
    (q : ∀ i, P ⟶ sectionsOn c π (U i))
    (hg : ∀ i, g ≫ q i = valueSectionsMap c π (hU i))
    (hq : ∀ i j (W : Opens X) (h : W ≤ U i) (h' : W ≤ U j),
      q i ≫ valueSectionsMap c π h = q j ≫ valueSectionsMap c π h')
    (hlim : ∀ {A : SSet.{0}} (u : ∀ i, A ⟶ sectionsOn c π (U i)),
      (∀ i j (W : Opens X) (h : W ≤ U i) (h' : W ≤ U j),
        u i ≫ valueSectionsMap c π h = u j ≫ valueSectionsMap c π h') →
      ∃! w : A ⟶ P, ∀ i, w ≫ q i = u i) :
    HigherCat.IsWeakEquivalence g := by
  have : SSet.KanComplex (singularSpace (V : Set X)) := TopCat.kanComplex_toSSet_obj _
  refine TangleGeneral.Glued.isWeakEquivalence_of_cover
    (π := pullback.snd (proj r c) (singPlanes (π.restrict (V : Set X))))
    (fun i ↦ isPullback_valueMap c (π := π.restrict (U i : Set X))
      (π' := π.restrict (V : Set X)) (openIncl (hU i)) fun _ ↦ rfl)
    k hk a ha (fun L t ↦ ?_) g q hg
    (fun i j L s s' z hs ↦ valuesIn_eq c π hU q hq L s s' z hs)
    fun u hu ↦ hlim u fun i j W h h' ↦ restrict_eq_of_values c π hU (u i) (u j)
      (fun L s s' z ↦ hu i j L s s' z) h h'
  obtain ⟨i, hi⟩ := hmem L t
  let s₀ := (TopCat.of (V : Set X)).toSSetObjEquiv L (k.app L t)
  exact ⟨i, ((TopCat.of (U i : Set X)).toSSetObjEquiv L).symm ⟨fun x ↦ ⟨(s₀ x).1, hi x⟩,
    (continuous_subtype_val.comp s₀.continuous).subtype_mk _⟩,
    ((TopCat.of (V : Set X)).toSSetObjEquiv L).injective
      (ContinuousMap.ext fun _ ↦ Subtype.ext rfl)⟩

/-- **The presheaf of sections of values is excisive.** -/
theorem isExcisive_valueSections [Fibration (proj r c)] : IsExcisive (valueSections c π) where
  kanComplex := kanComplex_valueSections c π
  fibration := fibration_valueSectionsMap c π
  sup U₁ U₂ := by
    let A : Set ((U₁ ⊔ U₂ : Opens X) : Set X) := Subtype.val ⁻¹' U₁
    let B : Set ((U₁ ⊔ U₂ : Opens X) : Set X) := Subtype.val ⁻¹' U₂
    let U : Bool → Opens X := fun i ↦ bif i then U₁ else U₂
    have hU : ∀ i, U i ≤ U₁ ⊔ U₂ := Bool.rec le_sup_right le_sup_left
    have hr : ∀ i, SSet.Subcomplex.range (TopCat.toSSet.map (TopCat.ofHom (openIncl (hU i)))) ≤
        CobordismLow.topSub A ⊔ CobordismLow.topSub B := by
      rintro (_ | _) L _ ⟨s, rfl⟩
      · exact Or.inr fun x ↦ ((TopCat.of (U₂ : Set X)).toSSetObjEquiv L s x).2
      · exact Or.inl fun x ↦ ((TopCat.of (U₁ : Set X)).toSSetObjEquiv L s x).2
    refine isWeakEquivalence_restrictions c π (U := U) hU
      (CobordismLow.topSub A ⊔ CobordismLow.topSub B).ι
      (CobordismLow.isWeakEquivalence_topSub_sup_ι A B (U₁.2.preimage continuous_subtype_val)
        (U₂.2.preimage continuous_subtype_val) (Set.eq_univ_of_forall fun y ↦ y.2))
      (fun i ↦ SSet.Subcomplex.lift _ (hr i)) (fun i ↦ SSet.Subcomplex.lift_ι _ _)
      (fun L t ↦ ?_) _
      (Bool.rec (pullback.snd _ _) (pullback.fst _ _)) ?_ ?_ fun u hu ↦ ?_
    · rcases t.2 with h | h
      exacts [⟨true, h⟩, ⟨false, h⟩]
    · exact Bool.rec (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
    · intro i j W h h'
      cases i <;> cases j <;> try rfl
      · rw [← valueSectionsMap_comp c π (le_inf h' h) inf_le_right,
          ← valueSectionsMap_comp c π (le_inf h' h) inf_le_left, ← Category.assoc,
          ← Category.assoc]
        exact congrArg (· ≫ _) pullback.condition.symm
      · rw [← valueSectionsMap_comp c π (le_inf h h') inf_le_left,
          ← valueSectionsMap_comp c π (le_inf h h') inf_le_right, ← Category.assoc,
          ← Category.assoc]
        exact congrArg (· ≫ _) pullback.condition
    · exact ⟨pullback.lift (u true) (u false) (hu true false _ inf_le_left inf_le_right),
        Bool.rec (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _), fun w hw ↦
        pullback.hom_ext ((hw true).trans (pullback.lift_fst _ _ _).symm)
          ((hw false).trans (pullback.lift_snd _ _ _).symm)⟩
  iSup {U} hU := by
    refine isWeakEquivalence_restrictions c π (U := U) (fun m ↦ le_iSup U m) (𝟙 _) (.of_isIso _)
      (fun m ↦ TopCat.toSSet.map (TopCat.ofHom (openIncl (le_iSup U m))))
      (fun m ↦ Category.comp_id _) (fun L t ↦ ?_) _
      (fun m ↦ limit.π _ (op m)) (fun m ↦ limit.lift_π _ _) ?_ fun {A'} u hu ↦ ?_
    · let s := (TopCat.of _).toSSetObjEquiv L t
      obtain ⟨m, hm⟩ := (isCompact_range (continuous_subtype_val.comp s.continuous))
        |>.elim_directed_cover (fun m ↦ (U m : Set X)) (fun m ↦ (U m).2)
          (Set.range_subset_iff.2 fun x ↦ Set.mem_iUnion.2 (Opens.mem_iSup.1 (s x).2))
          (Monotone.directed_le fun m m' hmm ↦ SetLike.coe_subset_coe.2 (hU hmm))
      exact ⟨m, fun x ↦ hm ⟨x, rfl⟩⟩
    · intro i j W h h'
      wlog hij : i ≤ j generalizing i j
      · exact (this j i h' h (le_of_not_ge hij)).symm
      · refine ((congrArg (· ≫ valueSectionsMap c π h)
          (limit.w ((openSequence hU).op ⋙ valueSections c π) (homOfLE hij).op)).symm).trans ?_
        exact (Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (valueSectionsMap_comp c π h (hU hij)))
    · let C : Cone ((openSequence hU).op ⋙ valueSections c π) :=
        { pt := A'
          π := { app := fun m ↦ u m.unop, naturality := fun m m' f ↦ by
                  refine (Category.id_comp _).trans (Eq.trans ?_
                    (hu m.unop m'.unop _ (hU f.unop.le) le_rfl).symm)
                  exact ((congrArg (u m'.unop ≫ ·) ((valueSections c π).map_id _)).trans
                    (Category.comp_id _)).symm } }
      exact ⟨limit.lift _ C, fun m ↦ limit.lift_π C (op m),
        fun w hw ↦ limit.hom_ext fun m ↦ (hw m.unop).trans (limit.lift_π C m).symm⟩

/-- For a target the presheaf of sections of values is excisive. -/
theorem isExcisive_valueSections_of_isTarget (hZ : IsTarget Z) :
    IsExcisive (valueSections c π) :=
  have := fibration_proj r c hZ
  isExcisive_valueSections c π

end TangleGeneral.Descent
