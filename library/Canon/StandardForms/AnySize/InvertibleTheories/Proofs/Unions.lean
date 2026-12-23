import Canon.CobordismProgram.DeloopingSpectrum
import Canon.CobordismProgram.SpectrumMappingSpace
import Canon.CobordismProgram.SpectrumStabilisation
import Canon.Lemmas.AlgebraicTopology.KanRealization.Maps
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Unions along a filter which is closed under small intersections

A simplicial set is the *union* of a family of simplicial sets, each mapped to it injectively, when
every simplex comes from eventually all of them.  If small intersections of events are events, loop
objects, singular complexes of realisations, colimits of sequences and spaces of coherent maps out
of small spectra keep unions.

## Main definitions

* `StandardForms.AnySize.IsSmallComplete l`: small intersections of members of `l` are members.
* `StandardForms.AnySize.IsUnionOf l g`.

## Main results

* `StandardForms.AnySize.IsUnionOf.eventually_lifts`: maps from small simplicial sets lift.
* `StandardForms.AnySize.IsUnionOf.loop`, `realisation`, `stabilisation`, `coherentMaps`.
-/

universe w v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open CobordismProgram HigherCat

noncomputable section

namespace StandardForms.AnySize

variable {I : Type v} (l : Filter I)

/-- Small intersections of members of a filter are members. -/
def IsSmallComplete : Prop :=
  ∀ (ι : Type) (p : ι → I → Prop), (∀ a, ∀ᶠ i in l, p a i) → ∀ᶠ i in l, ∀ a, p a i

variable {l}

/-- The same for families indexed by a type of any universe equivalent to a small one. -/
theorem IsSmallComplete.eventually_all (hl : IsSmallComplete l) {ι : Type*} [Small.{0} ι]
    {p : ι → I → Prop} (h : ∀ a, ∀ᶠ i in l, p a i) : ∀ᶠ i in l, ∀ a, p a i :=
  (hl (Shrink.{0} ι) (fun a => p ((equivShrink ι).symm a)) fun a => h _).mono fun i hi a => by
    simpa using hi (equivShrink ι a)

/-- Products of small simplicial sets are small. -/
instance small_tensorObj {K L : SSet.{w}} [∀ k, Small.{0} (K.obj k)] [∀ k, Small.{0} (L.obj k)]
    (k : SimplexCategoryᵒᵖ) : Small.{0} ((K ⊗ L).obj k) :=
  inferInstanceAs (Small.{0} (K.obj k × L.obj k))

/-- The simplices of a Γ-space that come from `⟨0⟩` are those that a map through `⟨0⟩` fixes. -/
theorem mem_range_fromZero_iff (A : SegalGamma ⥤ SSet.{w}) {m : SegalGamma}
    (c : @Quiver.Hom SegalGamma _ m (0 : ℕ)) {k : SimplexCategoryᵒᵖ} (x : (A.obj m).obj k) :
    x ∈ Set.range ((A.map (fromZero m)).app k) ↔
      (A.map (fromZero m)).app k ((A.map c).app k x) = x := by
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨y, rfl⟩
  have h : fromZero m ≫ c ≫ fromZero m = fromZero m := eq_fromZero _
  have := congrArg (fun φ => (A.map φ).app k y) h
  simpa using this

/-- A natural injection of Γ-spaces is injective on the simplices of the reduced Γ-spaces. -/
theorem reducedSimplices_map'_injective {A B : SegalGamma ⥤ SSet.{w}} (g : A ⟶ B)
    (hg : ∀ m k, Function.Injective ((g.app m).app k)) (p : SegalGamma × SimplexCategoryᵒᵖ) :
    Function.Injective ((reducedSimplices.map' g).app p) := by
  classical
  obtain ⟨m, k⟩ := p
  let c : @Quiver.Hom SegalGamma _ m (0 : ℕ) :=
    InducedCategory.homMk { toFun := fun _ => 0, map_point := rfl }
  have key : ∀ a, (g.app m).app k a ∈ Set.range ((B.map (fromZero m)).app k) →
      Quot.mk (CollapseRel A (m, k)) (some a) = Quot.mk _ none := fun a ha => by
    obtain ⟨x, rfl⟩ := (mem_range_fromZero_iff A c a).2 (hg m k (by
      refine Eq.trans ?_ ((mem_range_fromZero_iff B c _).1 ha)
      have h₁ := NatTrans.congr_app (g.naturality (fromZero m)) k
      have h₂ := NatTrans.congr_app (g.naturality c) k
      exact (ConcreteCategory.congr_hom h₁ ((A.map c).app k a)).trans
        (congrArg ((B.map (fromZero m)).app k) (ConcreteCategory.congr_hom h₂ a))))
    exact Quot.sound ⟨rfl, x, rfl⟩
  let φ : (reducedSimplices B).obj (m, k) → Option ((B.obj m).obj k) :=
    Quot.lift (fun a => a.filter fun z => z ∉ Set.range ((B.map (fromZero m)).app k)) (by
      rintro _ _ ⟨rfl, b, rfl⟩
      simp)
  have hφ : ∀ a, (g.app m).app k a ∉ Set.range ((B.map (fromZero m)).app k) →
      φ ((reducedSimplices.map' g).app (m, k) (Quot.mk _ (some a))) = some ((g.app m).app k a) :=
    fun a ha => Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true ha⟩
  have nf : ∀ q : (reducedSimplices A).obj (m, k), q = Quot.mk _ none ∨
      ∃ a, (g.app m).app k a ∉ Set.range ((B.map (fromZero m)).app k) ∧
        q = Quot.mk _ (some a) := by
    rintro ⟨_ | a⟩
    · exact Or.inl rfl
    · exact (em _).imp (key a) fun ha => ⟨a, ha, rfl⟩
  intro q q' h
  have h' := congrArg φ h
  obtain rfl | ⟨a, ha, rfl⟩ := nf q <;> obtain rfl | ⟨b, hb, rfl⟩ := nf q'
  · rfl
  · rw [hφ b hb] at h'
    cases h'
  · rw [hφ a ha] at h'
    cases h'
  · rw [hφ a ha, hφ b hb] at h'
    rw [hg m k (Option.some.inj h')]

variable (l) {G' : I → SSet.{w}} {G : SSet.{w}}

/-- A simplicial set as the **union** of simplicial sets mapped to it injectively: every simplex
comes from eventually all of them. -/
structure IsUnionOf (g : ∀ i, G' i ⟶ G) : Prop where
  /-- The maps are injective. -/
  mono : ∀ i, Mono (g i)
  /-- Every simplex comes from eventually all the simplicial sets. -/
  eventually_mem_range : ∀ k (x : G.obj k), ∀ᶠ i in l, x ∈ Set.range ((g i).app k)

variable {l} {g : ∀ i, G' i ⟶ G}

namespace IsUnionOf

/-- The maps of a union are injective on simplices. -/
theorem injective (hg : IsUnionOf l g) (i : I) (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((g i).app k) :=
  have := hg.mono i
  SSet.app_injective_of_mono (g i) k

/-- **Maps from small simplicial sets to a union lift** to eventually all of its pieces. -/
theorem eventually_lifts (hl : IsSmallComplete l) (hg : IsUnionOf l g) {K : SSet.{w}}
    [∀ k, Small.{0} (K.obj k)] (f : K ⟶ G) : ∀ᶠ i in l, ∃ f' : K ⟶ G' i, f' ≫ g i = f := by
  refine (hl.eventually_all (ι := Σ k, K.obj k) fun a =>
    hg.eventually_mem_range a.1 (f.app a.1 a.2)).mono fun i hi => ?_
  choose y hy using hi
  refine ⟨{ app := fun k => ↾fun x => y ⟨k, x⟩
            naturality := fun k k' θ => ConcreteCategory.hom_ext _ _ fun x => ?_ }, ?_⟩
  · refine hg.injective i k' ?_
    refine (hy ⟨k', K.map θ x⟩).trans ?_
    refine (NatTrans.naturality_apply f θ x).trans ?_
    exact (congrArg (G.map θ) (hy ⟨k, x⟩).symm).trans
      (NatTrans.naturality_apply (g i) θ (y ⟨k, x⟩)).symm
  · ext k x
    exact hy ⟨k, x⟩

/-- A union may be tested on maps from the standard simplices. -/
theorem of_lifts (h : ∀ i, Mono (g i)) (h' : ∀ (k : SimplexCategory)
    (x : SSet.stdSimplex.obj k ⟶ G), ∀ᶠ i in l, ∃ y : SSet.stdSimplex.obj k ⟶ G' i, y ≫ g i = x) :
    IsUnionOf l g where
  mono := h
  eventually_mem_range k x := (h' k.unop (SSet.yonedaEquiv.symm x)).mono fun i ⟨y, hy⟩ =>
    ⟨SSet.yonedaEquiv y, by
      rw [← SSet.yonedaEquiv_comp, hy]
      exact SSet.yonedaEquiv.apply_symm_apply x⟩

/-- **Loop objects** keep unions. -/
theorem loop (hl : IsSmallComplete l) (hg : IsUnionOf l g) {ℓ : 𝟙_ SSet.{w} ⟶ G}
    {ℓ' : ∀ i, 𝟙_ SSet.{w} ⟶ G' i} (hℓ : ∀ i, ℓ' i ≫ g i = ℓ) :
    IsUnionOf l fun i => LoopLevel.map (g i) (hℓ i) := by
  refine of_lifts (fun i => ⟨fun a b h => SSet.loopLevel_hom_ext ?_⟩) fun k x => ?_
  · have := hg.mono i
    rw [← cancel_mono (g i), ← LoopLevel.comp_map_loopEval _ _ (hℓ i), h,
      LoopLevel.comp_map_loopEval]
  · refine (hg.eventually_lifts hl ((x ▷ Δ[1]) ≫ SSet.loopEval)).mono fun i ⟨y, hy⟩ => ?_
    have := hg.mono i
    refine ⟨SSet.loopLift y ?_, SSet.loopLevel_hom_ext ?_⟩
    · rw [← cancel_mono (g i), Category.assoc, Category.assoc, hy, hℓ, LoopLevel.boundary_eval]
    · rw [LoopLevel.comp_map_loopEval, SSet.whiskerRight_loopLift_loopEval, hy]

/-- **Singular complexes of realisations** keep unions. -/
theorem realisation (hl : IsSmallComplete l) (hg : IsUnionOf l g) :
    IsUnionOf l fun i => TopCat.toSSet.map (SSet.toTop.map (g i)) := by
  have he : ∀ i, Topology.IsEmbedding (SSet.toTop.map (g i)) := fun i =>
    have := hg.mono i
    (SSet.isClosedEmbedding_toTop_map (g i)).isEmbedding
  refine ⟨fun i => ?_, fun k x => ?_⟩
  · have : Mono (SSet.toTop.map (g i)) := (TopCat.mono_iff_injective _).2 (he i).injective
    infer_instance
  · let x' := TopCat.toSSetObjEquiv _ k x
    have h : ∀ z, ∀ᶠ i in l, x' z ∈ Set.range (SSet.toTop.map (g i)) := fun z => by
      obtain ⟨m, y, t, ht⟩ := SSet.exists_toTopSimplexMap_eq (x' z)
      refine (hg.eventually_mem_range (op m) y).mono fun i ⟨y', hy'⟩ =>
        ⟨SSet.toTopSimplexMap y' t, ?_⟩
      rw [SSet.toTop_map_toTopSimplexMap, hy', ht]
    refine (hl _ _ h).mono fun i hi => ?_
    choose y hy using hi
    have hc : Continuous y := (he i).continuous_iff.2 (by
      convert x'.continuous using 1
      exact funext hy)
    refine ⟨(TopCat.toSSetObjEquiv _ k).symm ⟨y, hc⟩, (TopCat.toSSetObjEquiv _ k).injective ?_⟩
    ext z
    exact hy z

/-- **Colimits of sequences** keep unions. -/
theorem colimMap {F' : I → ℕ ⥤ SSet.{w}} {F : ℕ ⥤ SSet.{w}} {t : ∀ i, F' i ⟶ F}
    (ht : ∀ r, IsUnionOf l fun i => (t i).app r) : IsUnionOf l fun i => Limits.colimMap (t i) := by
  refine ⟨fun i => ?_, fun k x => ?_⟩
  · have := fun r => (ht r).mono i
    have : Mono (t i) := NatTrans.mono_of_mono_app _
    exact (inferInstance : Mono (colim.map (t i)))
  · obtain ⟨r, y, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj k) (colimit.isColimit F)) x
    refine ((ht r).eventually_mem_range k y).mono fun i ⟨z, hz⟩ =>
      ⟨(colimit.ι (F' i) r).app k z, ?_⟩
    subst hz
    exact ConcreteCategory.congr_hom (congr_app (ι_colimMap (t i) r) k) z

section Spectra

variable {X' : I → SSet.Spectrum.{w}} {X : SSet.Spectrum.{w}} {f : ∀ i, X' i ⟶ X}

/-- **The stabilisation** of spectra keeps levelwise unions. -/
theorem stabilisation (hl : IsSmallComplete l) (hf : ∀ m, IsUnionOf l fun i => (f i).app m)
    (m : ℕ) : IsUnionOf l fun i => (SimplicialStabilisation.map (f i)).app m := by
  have h : ∀ r m, IsUnionOf l fun i => (SimplicialStabilisation.stageMap (f i) r m).1 := fun r => by
    induction r with
    | zero => exact hf
    | succ r ih =>
      exact fun m => (ih (m + 1)).loop hl fun i =>
        (SimplicialStabilisation.stageMap (f i) r (m + 1)).2
  exact colimMap fun r => h r m

/-- **Spaces of coherent maps** out of a small spectrum keep levelwise unions. -/
theorem coherentMaps (hl : IsSmallComplete l) (hf : ∀ m, IsUnionOf l fun i => (f i).app m)
    (E : SSet.Spectrum.{w}) [∀ m k, Small.{0} ((E.X m).obj k)] :
    IsUnionOf l fun i => coherentMapsSpace.map E (f i) := by
  have hm : ∀ i m, Mono ((f i).app m) := fun i m => (hf m).mono i
  refine ⟨fun i => ?_, fun k x => ?_⟩
  · refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun k =>
      (mono_iff_injective _).2 fun a b h => ?_
    refine CoherentSpectrumMap.ext (funext fun m => ?_) (funext fun m => ?_)
    · exact (cancel_mono ((f i).app m)).1 (congrArg (fun c => c.app m) h)
    · exact (cancel_mono ((f i).app (m + 1))).1 (congrArg (fun c => c.homotopy m) h)
  · have h₁ := hl ℕ _ fun m => (hf m).eventually_lifts hl (x.app m)
    have h₂ := hl ℕ _ fun m => (hf (m + 1)).eventually_lifts hl (x.homotopy m)
    filter_upwards [h₁, h₂] with i h₁ h₂
    choose a ha using h₁
    choose c hc using h₂
    refine ⟨⟨a, fun m => ?_, c, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_⟩,
      CoherentSpectrumMap.ext (funext ha) (funext hc)⟩
    · rw [← cancel_mono ((f i).app m), Category.assoc, Category.assoc, ha, (f i).base, x.app_base]
    · rw [← cancel_mono ((f i).app (m + 1)), Category.assoc, Category.assoc, hc, ha,
        x.homotopy_zero]
    · rw [← cancel_mono ((f i).app (m + 1)), Category.assoc, Category.assoc, hc, x.homotopy_one,
        (f i).σ, ← comp_whiskerRight_assoc, ha]
    · rw [← cancel_mono ((f i).app (m + 1)), Category.assoc, Category.assoc, hc, (f i).base,
        x.homotopy_base]
    · rw [← cancel_mono ((f i).app (m + 1)), Category.assoc, Category.assoc, hc, (f i).base,
        x.homotopy_boundary]

end Spectra

/-- **The spectrum of a Γ-space** keeps levelwise unions. -/
theorem delooping {A' : I → SegalGamma ⥤ SSet.{w}} {A : SegalGamma ⥤ SSet.{w}} {g : ∀ i, A' i ⟶ A}
    (hg : ∀ m, IsUnionOf l fun i => (g i).app m) (n : ℕ) :
    IsUnionOf l fun i => (deloopingSpectrumSSet.map (g i)).app n := by
  refine ⟨fun i => ?_, fun k x => ?_⟩
  · exact @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun k => (mono_iff_injective _).2
      (reducedSimplices_map'_injective (g i) (fun m k => (hg m).injective i k) _)
  · obtain ⟨_ | a⟩ := x
    · exact Filter.Eventually.of_forall fun i => ⟨Quot.mk _ none, rfl⟩
    · exact ((hg _).eventually_mem_range k a).mono fun i ⟨b, hb⟩ =>
        ⟨Quot.mk _ (some b), congrArg (fun y => Quot.mk _ (some y)) hb⟩

end IsUnionOf

end StandardForms.AnySize
