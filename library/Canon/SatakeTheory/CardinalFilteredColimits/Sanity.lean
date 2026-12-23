import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.InfinityCat.FilteredColimits
import Canon.Lemmas.InfinityCat.CompactAdjoint
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.SatakeTheory.IndCompletion.CardinalChains
import Canon.Lemmas.SatakeTheory.IndCompletion.CardinalFunctors
import Canon.Lemmas.SatakeTheory.IndCompletion.CardinalGeneration
import Canon.Lemmas.SatakeTheory.IndCompletion.PreorderCompact
import Canon.Lemmas.SatakeTheory.IndCompletion.SpacesColimits
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.SatakeTheory.CardinalFilteredColimits
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.SingleObj
import Mathlib.SetTheory.Ordinal.Family

/-!
# Tests for small `κ`-filtered colimits in infinity-categories

Between the nerves of categories the notions are those of category theory: `κ`-filtered colimits
and `κ`-accessible functors.  So the maps out of a set are a `κ`-continuous functor exactly when
the set has fewer than `κ` elements.  The cardinal matters: the well-ordered set of order type `κ`,
for a regular cardinal `κ`, has small `μ`-filtered colimits exactly for the regular cardinals
`μ > κ`, and with a greatest element adjoined the map to `{0, 1}` that is `1` only there is
`μ`-continuous for exactly the same `μ`.  The sets with fewer than `μ` elements generate all sets
under small `κ`-filtered colimits exactly when `κ ≤ μ`.  The infinity-category of spaces has small
`κ`-filtered colimits, and so has the Ind-category, which the representable presheaves generate; its
inclusion in all presheaves is `κ`-continuous.  For `κ = ℵ₀` the notions are those of small filtered
colimits.
-/

namespace SatakeTheory

namespace CardinalFilteredColimitsSanity

universe w u v

open CategoryTheory Simplicial Opposite
open scoped Cardinal

/-! ### Small `κ`-filtered colimits -/

/-- For `κ = ℵ₀` the condition is that small filtered colimits exist. -/
theorem hasCardinalFilteredColimits_aleph0_iff (C : SSet.{u}) :
    HasCardinalFilteredColimits.{w} ℵ₀ C ↔ InfinityCat.HasFilteredColimits.{w} C :=
  Iff.rfl

/-- The nerve of a category has small `κ`-filtered colimits exactly when the category has the
`κ`-filtered colimits of category theory. -/
theorem hasCardinalFilteredColimits_nerve_iff {D : Type (max u v)} [Category.{v} D]
    {κ : Cardinal.{v}} [Fact κ.IsRegular] :
    HasCardinalFilteredColimits κ (nerve D) ↔ CategoryTheory.HasCardinalFilteredColimits D κ :=
  IndCompletion.hasCardinalFilteredColimits_nerve_iff

/-- A larger cardinal asks for fewer colimits. -/
theorem hasCardinalFilteredColimits_mono {κ μ : Cardinal.{w}} (h : κ ≤ μ) {C : SSet.{u}}
    (hC : HasCardinalFilteredColimits κ C) : HasCardinalFilteredColimits μ C :=
  fun K hK hf p => hC K hK ⟨hf.1, fun A q hA => hf.2 A q (HasCardinalLT.of_le hA h)⟩ p

/-- For a regular cardinal `κ` the well-ordered set of order type `κ` has small `μ`-filtered
colimits exactly when `κ < μ`: for `μ ≤ κ` it is itself a `μ`-filtered diagram, without an upper
bound. -/
theorem hasCardinalFilteredColimits_ord_iff {κ μ : Cardinal.{u}} (hκ : κ.IsRegular) :
    HasCardinalFilteredColimits μ (nerve κ.ord.ToType) ↔ κ < μ := by
  refine ⟨fun h => ?_, fun h K _ hK p => IndCompletion.exists_isColimitCocone_of_hasCardinalLT
    (IndCompletion.hasCardinalLT_ord h) hK p⟩
  by_contra! hle
  obtain ⟨b, hb⟩ := (SSet.NerveColimit.exists_isColimitCocone_iff (𝟙 (nerve κ.ord.ToType))).1
    (h _ (fun n => inferInstance) (IndCompletion.isCardinalFiltered_nerve_ord hκ hle) _)
  obtain ⟨c, hc⟩ := IndCompletion.exists_gt_ord hκ b
  exact hc.not_ge (hb.1 ⟨nerveEquiv.symm c, rfl⟩)

/-- Cocones are not enough: in the well-ordered set of order type `κ`, followed by the integers and
a greatest element, every diagram has an upper bound, but its first part has no least one. -/
theorem not_hasCardinalFilteredColimits_lexSum {κ : Cardinal.{0}} (hκ : κ.IsRegular) :
    ¬ HasCardinalFilteredColimits κ (nerve (WithTop (κ.ord.ToType ⊕ₗ ℤ))) := by
  intro h
  let f : κ.ord.ToType →o WithTop (κ.ord.ToType ⊕ₗ ℤ) :=
    ⟨fun a => ((Sum.inlₗ a : κ.ord.ToType ⊕ₗ ℤ) : WithTop (κ.ord.ToType ⊕ₗ ℤ)),
      fun a b h => WithTop.coe_le_coe.2 (Sum.Lex.inl_le_inl_iff.2 h)⟩
  obtain ⟨b, hb⟩ := (SSet.NerveColimit.exists_isColimitCocone_iff (nerveMap f.monotone.functor)).1
    (h _ (fun n => inferInstance) (IndCompletion.isCardinalFiltered_nerve_ord hκ le_rfl) _)
  have hz : ∀ z : ℤ, b ≤ ((Sum.inrₗ z : κ.ord.ToType ⊕ₗ ℤ) : WithTop (κ.ord.ToType ⊕ₗ ℤ)) :=
    fun z => hb.2 (by
      rintro _ ⟨a, rfl⟩
      exact WithTop.coe_le_coe.2 (Sum.Lex.inl_le_inr _ _))
  induction b with
  | top => exact WithTop.coe_ne_top (top_le_iff.1 (hz 0))
  | coe b =>
    rcases b with a | z
    · obtain ⟨c, hc⟩ := IndCompletion.exists_gt_ord hκ a
      exact hc.not_ge (Sum.Lex.inl_le_inl_iff.1
        (WithTop.coe_le_coe.1 (hb.1 ⟨nerveEquiv.symm c, rfl⟩)))
    · have := Sum.Lex.inr_le_inr_iff.1 (WithTop.coe_le_coe.1 (hz (z - 1)))
      omega

/-- Only small diagrams count: the ordinals of the first universe have the suprema of their small
sets, so their nerve has small `κ`-filtered colimits for every `κ`, although the diagram of all
ordinals has no colimit. -/
theorem hasCardinalFilteredColimits_ordinal (κ : Cardinal.{0}) :
    HasCardinalFilteredColimits κ (nerve Ordinal.{0}) ∧
      ¬ ∃ c : (SSet.coconeSpace (𝟙 (nerve Ordinal.{0}))) _⦋0⦌, SSet.IsColimitCocone c := by
  refine ⟨fun K hK _ p => (SSet.NerveColimit.exists_isColimitCocone_iff p).2 ?_, fun h => ?_⟩
  · have : Small.{0} (K _⦋0⦌) := hK _
    exact ⟨_, isLUB_csSup' Ordinal.bddAbove_of_small⟩
  · obtain ⟨b, hb⟩ := (SSet.NerveColimit.exists_isColimitCocone_iff _).1 h
    exact (Order.lt_succ b).not_ge (hb.1 ⟨nerveEquiv.symm (Order.succ b), rfl⟩)

/-! ### Functors that preserve small `κ`-filtered colimits -/

/-- For `κ = ℵ₀` the condition is that small filtered colimits are preserved. -/
theorem isCardinalContinuous_aleph0_iff {C D : SSet.{u}} (F : C ⟶ D) :
    IsCardinalContinuous.{w} ℵ₀ F ↔ InfinityCat.PreservesFilteredColimits.{w} F :=
  Iff.rfl

/-- The nerve of a functor is `κ`-continuous exactly when the functor is `κ`-accessible in the sense
of category theory. -/
theorem isCardinalContinuous_nerveMap_iff {D D' : Type (max u v)} [Category.{v} D]
    [Category.{v} D'] {κ : Cardinal.{v}} [Fact κ.IsRegular] (F : D ⥤ D') :
    IsCardinalContinuous κ (nerveMap F) ↔ F.IsCardinalAccessible κ :=
  IndCompletion.isCardinalContinuous_nerveMap_iff F

/-- The maps out of a set are a `κ`-continuous functor exactly when the set has fewer than `κ`
elements. -/
theorem isCardinalContinuous_maps_iff {κ : Cardinal.{u}} [Fact κ.IsRegular] (X : Type u) :
    IsCardinalContinuous κ (nerveMap (coyoneda.obj (op X))) ↔ HasCardinalLT X κ :=
  (isCardinalContinuous_nerveMap_iff.{u + 1} _).trans (Types.isCardinalPresentable_iff κ)

/-- A larger cardinal asks for the preservation of fewer colimits. -/
theorem isCardinalContinuous_mono {κ μ : Cardinal.{w}} (h : κ ≤ μ) {C D : SSet.{u}} {F : C ⟶ D}
    (hF : IsCardinalContinuous κ F) : IsCardinalContinuous μ F :=
  fun K hK p c hf => hF K hK p c ⟨hf.1, fun A q hA => hf.2 A q (HasCardinalLT.of_le hA h)⟩

/-- The identity is `κ`-continuous, and `κ`-continuous maps compose. -/
theorem isCardinalContinuous_id_and_comp (κ : Cardinal.{w}) {C D E : SSet.{u}} :
    IsCardinalContinuous κ (𝟙 C) ∧ ∀ (F : C ⟶ D) (G : D ⟶ E), IsCardinalContinuous κ F →
      IsCardinalContinuous κ G → IsCardinalContinuous κ (F ≫ G) := by
  refine ⟨fun K _ p c _ hc => ?_, fun F G hF hG K hK p c hf hc => ?_⟩
  · have key : ∀ G : C ⟶ C, G = 𝟙 C → SSet.MapsToColimit G c := by
      rintro G rfl
      rw [SSet.MapsToColimit, Category.comp_id]
      exact ⟨c, by simp only [NatTrans.id_app, id_apply], rfl, hc⟩
    exact key _ rfl
  · obtain ⟨c₁, h₁, h₂, h₃⟩ := hF K hK p c hf hc
    obtain ⟨c₂, h₄, h₅, h₆⟩ := hG K hK _ c₁ hf h₃
    refine ⟨c₂, h₄.trans (congrArg _ h₁), h₅.trans ((congrArg _ h₂).trans ?_), h₆⟩
    simp only [Functor.map_comp, NatTrans.comp_app]
    rfl

/-- The monotone map to `{0, 1}` that is `1` only at an adjoined greatest element. -/
def atTop (P : Type u) [Preorder P] : WithTop P →o ULift.{u} (Fin 2) where
  toFun x := ⟨WithTop.recTopCoe 1 (fun _ => 0) x⟩
  monotone' a b h := by
    induction b with
    | top => exact Fin.le_last _
    | coe b =>
      induction a with
      | top => exact absurd h (by simp)
      | coe a => exact le_rfl

/-- On the well-ordered set of order type `κ` with a greatest element adjoined, for a regular
cardinal `κ`, the map that is `1` only there is `μ`-continuous exactly when `κ < μ`. -/
theorem isCardinalContinuous_atTop_iff {κ μ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsCardinalContinuous μ (nerveMap (atTop κ.ord.ToType).toFunctor) ↔ κ < μ := by
  refine ⟨fun h => ?_, fun h K _ p c hf hc => ?_⟩
  swap
  · have hP : HasCardinalLT (WithTop κ.ord.ToType) μ :=
      (hasCardinalLT_option_iff κ.ord.ToType μ (hκ.aleph0_le.trans h.le)).2
        (IndCompletion.hasCardinalLT_ord h)
    exact IndCompletion.mapsToColimit_of_hasCardinalLT hP (atTop κ.ord.ToType) hf hc
  by_contra! hle
  obtain ⟨c, hc, hl⟩ := IndCompletion.exists_isColimitCocone_coe hκ
  have hm := (SSet.mapsToColimit_nerve_iff_isLUB _ _ c).1 (h _ (fun n => inferInstance) _ c
    (IndCompletion.isCardinalFiltered_nerve_ord hκ hle) hl)
  rw [hc] at hm
  have h0 : (ULift.up 1 : ULift.{u} (Fin 2)) ≤ ULift.up 0 := hm.2 (by
    rintro _ ⟨k, rfl⟩
    exact le_rfl)
  exact absurd h0 (by decide : ¬ (1 : Fin 2) ≤ 0)

open Classical in
/-- The functor from a partial order with a greatest element adjoined to the monoid of natural
numbers under multiplication that carries the arrows to that element from the others to `0`, and
all others to `1`. -/
noncomputable def zeroAtTop (P : Type) [PartialOrder P] : WithTop P ⥤ SingleObj ℕ where
  obj _ := SingleObj.star ℕ
  map {a b} _ := (if b = ⊤ ∧ a ≠ ⊤ then 0 else 1 : ℕ)
  map_id a := if_neg fun h => h.2 h.1
  map_comp {a b c} f g := by
    have hg : b = ⊤ → c = ⊤ := fun h => top_le_iff.1 (h ▸ leOfHom g)
    have hf : a = ⊤ → b = ⊤ := fun h => top_le_iff.1 (h ▸ leOfHom f)
    change (if c = ⊤ ∧ a ≠ ⊤ then 0 else 1 : ℕ) =
      (if c = ⊤ ∧ b ≠ ⊤ then 0 else 1) * (if b = ⊤ ∧ a ≠ ⊤ then 0 else 1)
    by_cases ha : a = ⊤ <;> by_cases hb : b = ⊤ <;> by_cases hc : c = ⊤ <;> simp_all

/-- The legs of the image cocone count, and not only its apex: on the well-ordered set of order
type `κ` with a greatest element adjoined, the functor that is `0` on the arrows to that element
carries the colimit of the set to the only object there is, but the legs to `0`. -/
theorem not_isCardinalContinuous_zeroAtTop {κ : Cardinal.{0}} (hκ : κ.IsRegular) :
    ¬ IsCardinalContinuous κ (nerveMap (zeroAtTop κ.ord.ToType)) := by
  have := Fact.mk hκ
  rw [isCardinalContinuous_nerveMap_iff.{0, 0}]
  intro h
  have := h.preservesColimitOfShape κ.ord.ToType
  let c : Limits.Cocone (WithTop.coe_mono (α := κ.ord.ToType)).functor :=
    { pt := (⊤ : WithTop κ.ord.ToType)
      ι := { app := fun _ => homOfLE le_top } }
  have hc : Limits.IsColimit c :=
    { desc := fun s => homOfLE (IndCompletion.eq_top_of_coe_le hκ fun a => leOfHom (s.ι.app a)).ge }
  have h1 := Limits.isColimitOfPreserves (zeroAtTop κ.ord.ToType) hc
  let s : Limits.Cocone ((WithTop.coe_mono (α := κ.ord.ToType)).functor ⋙ zeroAtTop κ.ord.ToType) :=
    { pt := SingleObj.star ℕ
      ι := { app := fun _ => (1 : ℕ)
             naturality := fun a b f => by
               change (1 : ℕ) * (if (b : WithTop κ.ord.ToType) = ⊤ ∧
                 (a : WithTop κ.ord.ToType) ≠ ⊤ then 0 else 1) = 1 * 1
               simp } }
  obtain ⟨a⟩ := CategoryTheory.IsCardinalFiltered.nonempty κ.ord.ToType κ
  have h2 : (show ℕ from h1.desc s) * (if (⊤ : WithTop κ.ord.ToType) = ⊤ ∧
      (a : WithTop κ.ord.ToType) ≠ ⊤ then 0 else 1) = 1 := h1.fac s a
  simp at h2

/-- The monotone map of the ordinals with a greatest element adjoined to itself that fixes that
element and is `0` on the ordinals. -/
noncomputable def collapseOrdinals : WithTop Ordinal.{0} →o WithTop Ordinal.{0} where
  toFun := WithTop.map fun _ => 0
  monotone' := (monotone_const (c := (0 : Ordinal.{0}))).withTop_map

/-- Only small diagrams count: small diagrams of ordinals are bounded, so the map that is `0` on
the ordinals and fixes `∞` is `κ`-continuous, but it does not preserve the colimit `∞` of the
diagram of all ordinals, which is `κ`-filtered but not small. -/
theorem isCardinalContinuous_collapseOrdinals {κ : Cardinal.{0}} (hκ : κ.IsRegular) :
    IsCardinalContinuous κ (nerveMap collapseOrdinals.toFunctor) ∧
      ¬ IsCardinalContinuous (Cardinal.lift.{1} κ) (nerveMap collapseOrdinals.toFunctor) := by
  have hv : ∀ (q : WithTop Ordinal.{0}), q ≠ ⊤ → collapseOrdinals q = 0 := fun q hq => by
    obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.1 hq
    rfl
  refine ⟨fun K hK p c hf hc => ?_, fun h => ?_⟩
  · rw [SSet.mapsToColimit_nerve_iff_isLUB]
    have hl := (SSet.isColimitCocone_nerve_iff_isLUB p c).1 hc
    obtain ⟨k₀⟩ := SSet.IsCardinalFiltered.nonempty_vertex hκ.aleph0_le hf
    change IsLUB (Set.range fun k : K _⦋0⦌ => collapseOrdinals (nerveEquiv (p.app _ k)))
      (collapseOrdinals (nerveEquiv (SSet.coconeApex c)))
    by_cases h : ∃ k : K _⦋0⦌, nerveEquiv (p.app _ k) = ⊤
    · obtain ⟨k, hk⟩ := h
      have ht : nerveEquiv (SSet.coconeApex c) = ⊤ := top_le_iff.1 (hk ▸ hl.1 ⟨k, rfl⟩)
      rw [ht]
      exact ⟨fun _ _ => le_top, fun b hb => (congrArg collapseOrdinals hk).ge.trans (hb ⟨k, rfl⟩)⟩
    · push Not at h
      choose f hf' using fun k => WithTop.ne_top_iff_exists.1 (h k)
      have := hK (op ⦋0⦌)
      have hb : nerveEquiv (SSet.coconeApex c) ≤ ((⨆ k, f k : Ordinal.{0}) : WithTop Ordinal.{0}) :=
        hl.2 (by
          rintro _ ⟨k, rfl⟩
          exact (hf' k).ge.trans (WithTop.coe_le_coe.2 (Ordinal.le_iSup f k)))
      rw [hv _ (hb.trans_lt (WithTop.coe_lt_top _)).ne]
      refine ⟨?_, fun b hb => (hv _ (h k₀)).ge.trans (hb ⟨k₀, rfl⟩)⟩
      rintro _ ⟨k, rfl⟩
      exact (hv _ (h k)).le
  · let p : nerve Ordinal.{0} ⟶ nerve (WithTop Ordinal.{0}) :=
      nerveMap (WithTop.coe_mono (α := Ordinal.{0})).functor
    obtain ⟨c, hc⟩ := SSet.exists_coconeApex_eq_of_upperBound p ⊤ fun _ => le_top
    have hl : SSet.IsColimitCocone c := (SSet.isColimitCocone_nerve_iff_isLUB p c).2 (by
      rw [hc]
      refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
      induction b with
      | top => exact le_rfl
      | coe a =>
        exact absurd (WithTop.coe_le_coe.1 (hb ⟨nerveEquiv.symm (Order.succ a), rfl⟩))
          (Order.lt_succ a).not_ge)
    have hm := (SSet.mapsToColimit_nerve_iff_isLUB _ p c).1 (h _ (fun _ => inferInstance) p c
      ((SSet.isCardinalFiltered_nerve_iff_bddAbove _).2 fun S hS =>
        have : Small.{0} S := ((hasCardinalLT_lift_iff _ _).1 hS).small
        Ordinal.bddAbove_of_small) hl)
    have h0 : collapseOrdinals (nerveEquiv (SSet.coconeApex c)) ≤ (0 : WithTop Ordinal.{0}) :=
      hm.2 (by
        rintro _ ⟨k, rfl⟩
        exact le_rfl)
    rw [hc] at h0
    exact absurd h0 (WithTop.coe_lt_top 0).not_ge

/-! ### The category of functors that preserve small `κ`-filtered colimits -/

/-- For `κ = ℵ₀` these are the functors that preserve small filtered colimits. -/
theorem cardinalContinuousFunctors_aleph0 (A D : SSet.{u}) :
    cardinalContinuousFunctors.{w} ℵ₀ A D = InfinityCat.filteredColimitFunctors.{w} A D :=
  rfl

/-- The objects are the `κ`-continuous functors. -/
theorem mem_cardinalContinuousFunctors_iff {κ : Cardinal.{w}} {A D : SSet.{u}} (F : A ⟶ D) :
    SSet.diagramVertex F ∈ (cardinalContinuousFunctors κ A D).obj (op ⦋0⦌) ↔
      IsCardinalContinuous κ F := by
  refine ⟨fun h => ?_, fun h f => ?_⟩
  · simpa [SSet.homOfVertex_diagramVertex_eq] using h (𝟙 _)
  · rw [Subsingleton.elim f (𝟙 _)]
    simpa [SSet.homOfVertex_diagramVertex_eq] using h

/-- The subcategory is full: a simplex of natural transformations belongs to it as soon as its
vertices do. -/
theorem mem_cardinalContinuousFunctors_of_vertices {κ : Cardinal.{w}} {A D : SSet.{u}} {n : ℕ}
    (σ : ((ihom A).obj D) _⦋n⦌)
    (h : ∀ f : ⦋0⦌ ⟶ ⦋n⦌, ((ihom A).obj D).map f.op σ ∈
      (cardinalContinuousFunctors κ A D).obj (op ⦋0⦌)) :
    σ ∈ (cardinalContinuousFunctors κ A D).obj (op ⦋n⦌) := fun f => by
  simpa using h f (𝟙 _)

/-- A larger cardinal gives a larger category of functors. -/
theorem cardinalContinuousFunctors_mono {κ μ : Cardinal.{w}} (h : κ ≤ μ) (A D : SSet.{u}) :
    cardinalContinuousFunctors κ A D ≤ cardinalContinuousFunctors μ A D :=
  fun _ _ hσ f => isCardinalContinuous_mono h (hσ f)

/-- The map that is `1` only at the greatest element adjoined to the well-ordered set of order type
`κ` is an object of the category of `μ`-continuous functors exactly when `κ < μ`. -/
theorem atTop_mem_cardinalContinuousFunctors_iff {κ μ : Cardinal.{u}} (hκ : κ.IsRegular) :
    SSet.diagramVertex (nerveMap (atTop κ.ord.ToType).toFunctor) ∈
      (cardinalContinuousFunctors μ _ _).obj (op ⦋0⦌) ↔ κ < μ :=
  (mem_cardinalContinuousFunctors_iff _).trans (isCardinalContinuous_atTop_iff hκ)

/-! ### Spaces, functors and the Ind-category -/

/-- The infinity-category of spaces has small `κ`-filtered colimits. -/
theorem hasCardinalFilteredColimits_spaces (κ : Cardinal.{w}) :
    HasCardinalFilteredColimits κ SSet.infinityCategoryOfSpaces.{w} :=
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  IndCompletion.hasCardinalFilteredColimits_iff.2 fun _ hK _ =>
    IndCompletion.hasColimitsOfShape_spaces hK

/-- Functors into an infinity-category with small `κ`-filtered colimits have them, and they are
taken value by value: evaluation at an object is `κ`-continuous. -/
theorem hasCardinalFilteredColimits_functors {κ : Cardinal.{w}} {E : SSet.{u}} [E.Quasicategory]
    (hE : HasCardinalFilteredColimits κ E) (D : SSet.{u}) :
    HasCardinalFilteredColimits κ ((ihom D).obj E) ∧
      ∀ d : D _⦋0⦌, IsCardinalContinuous κ (SSet.evalAt E d) :=
  ⟨IndCompletion.hasCardinalFilteredColimits_functors hE D,
    IndCompletion.isCardinalContinuous_evalAt hE⟩

/-- The `κ`-continuous functors into an infinity-category with small `κ`-filtered colimits have
them, and their inclusion in all functors is `κ`-continuous. -/
theorem hasCardinalFilteredColimits_cardinalContinuousFunctors {κ : Cardinal.{w}} {D E : SSet.{u}}
    [D.Quasicategory] [E.Quasicategory] (hE : HasCardinalFilteredColimits κ E) :
    HasCardinalFilteredColimits κ (cardinalContinuousFunctors κ D E : SSet.{u}) ∧
      IsCardinalContinuous κ (cardinalContinuousFunctors κ D E).ι := by
  have h := (hasCardinalFilteredColimits_functors hE D).1
  have hi : SSet.IsFullInclusion (cardinalContinuousFunctors κ D E).ι :=
    SSet.isFullInclusion_infinityCat_fullSubcomplex _
  refine ⟨IndCompletion.hasCardinalFilteredColimits_of_isFullInclusion hi h ?_,
    IndCompletion.isCardinalContinuous_of_isFullInclusion hi h ?_⟩ <;>
  exact fun K hK p c hf hc => ⟨⟨_, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
    (IndCompletion.isCardinalContinuous_coconeApex hE hK hf hc fun k =>
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (p.app _ k).2)⟩, rfl⟩

/-- The Ind-category has small `κ`-filtered colimits, and its inclusion in the presheaves is
`κ`-continuous. -/
theorem hasCardinalFilteredColimits_indCategory (C : SSet.{w + 1}) {κ : Cardinal.{w}}
    (hκ : κ.IsRegular) :
    HasCardinalFilteredColimits κ (SSet.indCategory C κ hκ : SSet.{w + 1}) ∧
      IsCardinalContinuous κ (SSet.indCategory C κ hκ).ι := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have h := (hasCardinalFilteredColimits_functors (hasCardinalFilteredColimits_spaces κ) C.op).1
  have hi : SSet.IsFullInclusion (SSet.indCategory C κ hκ).ι :=
    SSet.isFullInclusion_fullSubcomplex _
  refine ⟨IndCompletion.hasCardinalFilteredColimits_of_isFullInclusion hi h ?_,
    IndCompletion.isCardinalContinuous_of_isFullInclusion hi h ?_⟩ <;>
  exact fun K hK p c hf hc => ⟨⟨_, (SSet.vertex_mem_fullSubcomplex_iff_pred _ _).2
    fun P hP hcl => hcl K hK _ c hf hc fun k =>
      (SSet.vertex_mem_fullSubcomplex_iff_pred _ _).1 (p.app _ k).2 P hP hcl⟩, rfl⟩

/-- Left adjoints are `κ`-continuous, and a left adjoint whose right adjoint is `κ`-continuous keeps
`κ`-compact objects. -/
theorem isCardinalContinuous_of_adjunction {κ : Cardinal.{w}} {C D : SSet.QCat.{u}} {F : C ⟶ D}
    {G : D ⟶ C} (adj : InfinityCat.Adjunction F G) :
    IsCardinalContinuous κ F.hom ∧ (IsCardinalContinuous κ G.hom → ∀ x : C.obj _⦋0⦌,
      SSet.IsCardinalCompact κ x → SSet.IsCardinalCompact κ (F.hom.app _ x)) :=
  ⟨fun _ _ _ _ _ hc => adj.mapsToColimit hc, fun hG _ hx => adj.isCardinalCompact_app hG hx⟩

/-! ### Generation under small `κ`-filtered colimits -/

/-- For `κ = ℵ₀` the condition is generation under small filtered colimits. -/
theorem generates_aleph0_iff {D : SSet.{u}} (S : Set (D _⦋0⦌)) :
    GeneratesUnderCardinalFilteredColimits.{w} ℵ₀ S ↔
      InfinityCat.GeneratesUnderFilteredColimits.{w} S :=
  Iff.rfl

/-- A class of objects of a category generates its nerve exactly when no proper class of objects
that contains it is closed under the `κ`-filtered colimits of category theory. -/
theorem generates_nerve_iff {D : Type (max u v)} [Category.{v} D] {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (S : ObjectProperty D) :
    GeneratesUnderCardinalFilteredColimits κ {x : (nerve D) _⦋0⦌ | S (nerveEquiv x)} ↔
      ∀ P : ObjectProperty D, S ≤ P →
        (∀ (J : Type v) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
          P.IsClosedUnderColimitsOfShape J) → P = ⊤ :=
  IndCompletion.generatesUnderCardinalFilteredColimits_nerve_iff S

/-- The sets with fewer than `μ` elements generate the category of sets under small `κ`-filtered
colimits exactly when `κ ≤ μ`, for a regular cardinal `κ`. -/
theorem generates_sets_iff {κ μ : Cardinal.{u}} [Fact κ.IsRegular] :
    GeneratesUnderCardinalFilteredColimits κ
      {x : (nerve (Type u)) _⦋0⦌ | HasCardinalLT (nerveEquiv x : Type u) μ} ↔ κ ≤ μ := by
  refine (generates_nerve_iff.{u + 1, u} fun X : Type u => HasCardinalLT X μ).trans
    ⟨fun h => ?_, fun h P hS hP => ?_⟩
  · by_contra! hlt
    have hμ' : Cardinal.mk μ.ord.ToType = μ := by simp
    refine ((hasCardinalLT_iff_cardinal_mk_lt _ _).1
      ((h _ le_rfl fun J _ _ => ⟨?_⟩).ge μ.ord.ToType trivial)).ne hμ'
    rintro X ⟨π⟩
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    by_contra! hX
    obtain ⟨f⟩ : Nonempty (μ.ord.ToType ↪ X) := by rwa [← Cardinal.le_def, hμ']
    choose j x hx using fun a => Limits.Types.jointly_surjective_of_isColimit π.isColimit (f a)
    have hκ : HasCardinalLT μ.ord.ToType κ := by
      rwa [hasCardinalLT_iff_cardinal_mk_lt, hμ']
    refine ((hasCardinalLT_iff_cardinal_mk_lt _ _).1
      (π.prop_diag_obj (CategoryTheory.IsCardinalFiltered.max j hκ))).not_ge ?_
    refine hμ'.ge.trans (Cardinal.mk_le_of_injective
      (f := fun a => π.diag.map (CategoryTheory.IsCardinalFiltered.toMax j hκ a) (x a))
      fun a b hab => f.injective ?_)
    have hw (a : μ.ord.ToType) := ConcreteCategory.congr_hom
      (π.w (CategoryTheory.IsCardinalFiltered.toMax j hκ a)) (x a)
    exact (hx a).symm.trans ((hw a).symm.trans ((congrArg _ hab).trans ((hw b).trans (hx b))))
  · refine eq_top_iff.2 fun X _ => ?_
    have := hP (HasCardinalLT.Set X κ)
    exact P.prop_of_isColimit
      (HasCardinalLT.Set.isColimitCocone X κ (Cardinal.IsRegular.aleph0_le Fact.out))
      fun A => hS _ (HasCardinalLT.of_le A.2 h)

/-- With a greatest element adjoined to the well-ordered set of order type `κ`, the other elements
generate under small `μ`-filtered colimits exactly when `μ ≤ κ`, for regular cardinals `κ` and
`μ`. -/
theorem generates_ord_iff {κ μ : Cardinal.{u}} (hκ : κ.IsRegular) (hμ : μ.IsRegular) :
    GeneratesUnderCardinalFilteredColimits μ
      {x : (nerve (WithTop κ.ord.ToType)) _⦋0⦌ | nerveEquiv x ≠ ⊤} ↔ μ ≤ κ := by
  refine ⟨fun h => ?_, fun h P hS hP x => ?_⟩
  · by_contra! hlt
    refine h (fun x => nerveEquiv x ≠ ⊤) (fun _ hx => hx) (fun K _ p c hf hc hp => ?_)
      (nerveEquiv.symm ⊤) (Equiv.apply_symm_apply _ _)
    obtain ⟨k, hk⟩ := IndCompletion.exists_greatest_value (P := WithTop κ.ord.ToType)
      ((hasCardinalLT_option_iff _ μ hμ.aleph0_le).2 (IndCompletion.hasCardinalLT_ord hlt)) hf p
    refine ne_top_of_le_ne_top (hp k) (((SSet.isColimitCocone_nerve_iff_isLUB p c).1 hc).2 ?_)
    rintro _ ⟨l, rfl⟩
    exact hk l
  · by_cases hx : nerveEquiv x = ⊤
    · obtain ⟨c, hc, hcol⟩ := IndCompletion.exists_isColimitCocone_coe hκ
      rw [nerveEquiv.eq_symm_apply.2 hx, ← hc]
      exact hP _ (fun n => inferInstance) _ c (IndCompletion.isCardinalFiltered_nerve_ord hκ h) hcol
        fun k => hS _ WithTop.coe_ne_top
    · exact hS x hx

/-- The objects count up to isomorphism only. -/
theorem generates_isoClosure_iff {D : Type (max u v)} [Category.{v} D] {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (S : ObjectProperty D) :
    GeneratesUnderCardinalFilteredColimits κ
        {x : (nerve D) _⦋0⦌ | S.isoClosure (nerveEquiv x)} ↔
      GeneratesUnderCardinalFilteredColimits κ {x : (nerve D) _⦋0⦌ | S (nerveEquiv x)} := by
  rw [generates_nerve_iff, generates_nerve_iff]
  refine forall_congr' fun P => ⟨fun h hS hP => h ?_ hP, fun h hS => h (S.le_isoClosure.trans hS)⟩
  have : CategoryTheory.IsCardinalFiltered (Discrete PUnit.{v + 1}) κ :=
    isCardinalFiltered_of_hasTerminal _ κ
  have := hP (Discrete PUnit.{v + 1})
  have : P.IsClosedUnderIsomorphisms := ⟨fun {X Y} e hX => P.prop_of_isColimit
    (F := (Functor.const (Discrete PUnit.{v + 1})).obj X) (c := ⟨Y, ⟨fun _ => e.hom, by simp⟩⟩)
    { desc := fun s => e.inv ≫ s.ι.app ⟨⟨⟩⟩
      fac := by simp
      uniq := fun s m h => (Iso.eq_inv_comp e).2 (h ⟨⟨⟩⟩) } fun _ => hX⟩
  exact (ObjectProperty.isoClosure_le_iff _ _).2 hS

/-- The representable presheaves generate the Ind-category. -/
theorem generates_indCategory (C : SSet.{w + 1}) {κ : Cardinal.{w}} (hκ : κ.IsRegular) :
    GeneratesUnderCardinalFilteredColimits κ
      {F : (SSet.indCategory C κ hκ : SSet.{w + 1}) _⦋0⦌ | SSet.presheaves.IsRepresentable F.1} :=
  IndCompletion.generatesUnderCardinalFilteredColimits_fullSubcomplex fun _ => Iff.rfl

/-- More objects generate, and so does the same set for a smaller cardinal. -/
theorem generates_mono {κ μ : Cardinal.{w}} (h : κ ≤ μ) {D : SSet.{u}} {S T : Set (D _⦋0⦌)}
    (hST : S ⊆ T) (hS : GeneratesUnderCardinalFilteredColimits μ S) :
    GeneratesUnderCardinalFilteredColimits κ T :=
  fun P hP hcl => hS P (fun x hx => hP x (hST hx)) fun K hK p c hf =>
    hcl K hK p c ⟨hf.1, fun A q hA => hf.2 A q (HasCardinalLT.of_le hA h)⟩

/-- The empty set generates only the empty infinity-category, as `κ`-filtered diagrams are not
empty. -/
theorem not_generates_empty {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) {D : SSet.{u}} (x : D _⦋0⦌) :
    ¬ GeneratesUnderCardinalFilteredColimits κ (∅ : Set (D _⦋0⦌)) := fun h =>
  h (fun _ => False) (fun _ hy => hy) (fun K _ p c hK _ hp => by
    obtain ⟨k⟩ := SSet.IsCardinalFiltered.nonempty_vertex hκ hK
    exact hp k) x

/-- A small set of ordinals is bounded. -/
theorem exists_lt_top_of_small (A : Set (WithTop Ordinal.{0})) [Small.{0} A]
    (hA : A ⊆ Set.Iio ⊤) : ∃ b < ⊤, ∀ a ∈ A, a ≤ b := by
  choose f hf using fun a : A => WithTop.ne_top_iff_exists.1 (Set.mem_Iio.1 (hA a.2)).ne
  exact ⟨_, WithTop.coe_lt_top (⨆ a, f a), fun a ha =>
    (hf ⟨a, ha⟩).ge.trans (WithTop.coe_le_coe.2 (Ordinal.le_iSup f ⟨a, ha⟩))⟩

/-- Only small diagrams count: in the ordinals with a greatest element `∞` adjoined, the ordinals
do not generate under small `κ`-filtered colimits, although `∞` is the colimit of the `κ`-filtered
diagram of all ordinals. -/
theorem generates_ordinals {κ : Cardinal.{0}} [Fact κ.IsRegular] :
    ¬ GeneratesUnderCardinalFilteredColimits κ
        {x : (nerve (WithTop Ordinal.{0})) _⦋0⦌ | nerveEquiv x ∈ Set.Iio ⊤} ∧
      GeneratesUnderCardinalFilteredColimits (Cardinal.lift.{1} κ)
        {x : (nerve (WithTop Ordinal.{0})) _⦋0⦌ | nerveEquiv x ∈ Set.Iio ⊤} := by
  have : Fact (Cardinal.lift.{1} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  rw [generatesUnderCardinalFilteredColimits_nerve_iff_isLUB,
    generatesUnderCardinalFilteredColimits_nerve_iff_isLUB]
  refine ⟨fun h => lt_irrefl (⊤ : WithTop Ordinal.{0})
    ((h _ le_rfl fun A b _ _ hb hA => ?_).ge (Set.mem_univ ⊤)), fun T hT hcl => ?_⟩
  · obtain ⟨c, hc, h⟩ := exists_lt_top_of_small A hA
    exact (hb.2 h).trans_lt hc
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain hx | rfl := lt_or_eq_of_le (le_top (a := x))
    · exact hT hx
    · refine hcl (Set.Iio ⊤) ⊤ inferInstance (isCardinalFiltered_set_iff.2 fun S hS hκ => ?_)
        ⟨fun a ha => ha.le, fun b hb => ?_⟩ hT
      · have : Small.{0} S := ((hasCardinalLT_lift_iff _ _).1 hκ).small
        exact exists_lt_top_of_small S hS
      · by_contra! hlt
        lift b to Ordinal using hlt.ne
        exact (Order.lt_succ b).not_ge (WithTop.coe_le_coe.1 (hb (WithTop.coe_lt_top _)))

/-- The beginnings of the rows of the square of a linear order, the unions of the rows up to one
of them, and the square, ordered by inclusion. -/
def rows (α : Type u) [LinearOrder α] : Set (Set (α × α)) :=
  {s | (∃ a b, s = {a} ×ˢ Set.Iic b) ∨ (∃ a, s = Set.Iic a ×ˢ Set.univ) ∨ s = Set.univ}

/-- The beginnings of the rows. -/
def beginnings (α : Type u) [LinearOrder α] : Set (rows α) :=
  {s | ∃ a b, s.1 = {a} ×ˢ Set.Iic b}

/-- One step need not suffice: over the well-ordered set of order type `κ` the beginnings of the
rows generate under `κ`-filtered colimits, but the square is no colimit of a `κ`-filtered diagram of
them. -/
theorem generates_beginnings {κ : Cardinal.{u}} [Fact κ.IsRegular] :
    GeneratesUnderCardinalFilteredColimits κ
        {x : (nerve (rows κ.ord.ToType)) _⦋0⦌ | nerveEquiv x ∈ beginnings κ.ord.ToType} ∧
      ∀ (K : SSet.{u}) (p : K ⟶ nerve (rows κ.ord.ToType)) (c : (SSet.coconeSpace p) _⦋0⦌),
        SSet.IsCardinalFiltered κ K → SSet.IsColimitCocone c →
          (∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ∈ beginnings κ.ord.ToType) →
            (nerveEquiv (SSet.coconeApex c)).1 ≠ Set.univ := by
  have hκ : ℵ₀ ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  have := Cardinal.noMaxOrder hκ
  constructor
  · rw [generatesUnderCardinalFilteredColimits_nerve_iff_isLUB]
    intro T hT hcl
    let f (a : κ.ord.ToType) : κ.ord.ToType →o rows κ.ord.ToType :=
      ⟨fun b => ⟨{a} ×ˢ Set.Iic b, .inl ⟨a, b, rfl⟩⟩, fun b c h =>
        Set.prod_mono le_rfl (Set.Iic_subset_Iic.2 h)⟩
    let g : κ.ord.ToType →o rows κ.ord.ToType :=
      ⟨fun a => ⟨Set.Iic a ×ˢ Set.univ, .inr (.inl ⟨a, rfl⟩)⟩, fun a b h =>
        Set.prod_mono (Set.Iic_subset_Iic.2 h) le_rfl⟩
    have hg (a : κ.ord.ToType) : g a ∈ T := by
      refine hcl _ _ inferInstance (isCardinalFiltered_image (f a) isCardinalFiltered_univ_ord)
        ⟨?_, fun s hs => ?_⟩ ?_
      · rintro _ ⟨b, -, rfl⟩
        exact Set.prod_mono (by simp) (Set.subset_univ _)
      · have h (b : κ.ord.ToType) : (a, b) ∈ s.1 := hs ⟨b, trivial, rfl⟩ ⟨rfl, Set.self_mem_Iic⟩
        obtain ⟨s, ⟨c, d, rfl⟩ | ⟨c, rfl⟩ | rfl⟩ := s
        · obtain ⟨b, hb⟩ := exists_gt d
          exact absurd (h b).2 hb.not_ge
        · exact Set.prod_mono (Set.Iic_subset_Iic.2 (h a).1) le_rfl
        · exact Set.subset_univ _
      · rintro _ ⟨b, -, rfl⟩
        exact hT ⟨a, b, rfl⟩
    refine Set.eq_univ_of_forall fun s => ?_
    obtain ⟨s, ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | rfl⟩ := s
    · exact hT ⟨a, b, rfl⟩
    · exact hg a
    · refine hcl _ _ inferInstance (isCardinalFiltered_image g isCardinalFiltered_univ_ord)
        ⟨fun _ _ => Set.subset_univ _, fun s hs => ?_⟩ ?_
      · exact fun x _ => hs ⟨x.1, trivial, rfl⟩ ⟨Set.self_mem_Iic, trivial⟩
      · rintro _ ⟨a, -, rfl⟩
        exact hg a
  · intro K p c hf hc hp h
    have hl := (SSet.isColimitCocone_nerve_iff_isLUB p c).1 hc
    obtain ⟨k₀⟩ := SSet.IsCardinalFiltered.nonempty_vertex hκ hf
    obtain ⟨a, b, h₀⟩ := hp k₀
    have key (k : K _⦋0⦌) : (nerveEquiv (p.app _ k)).1 ⊆ Set.Iic a ×ˢ Set.univ := by
      obtain ⟨a', b', h'⟩ := hp k
      obtain ⟨_, ⟨l, rfl⟩, hs⟩ := isCardinalFiltered_set_iff.1 (isCardinalFiltered_range hf p)
        {nerveEquiv (p.app _ k₀), nerveEquiv (p.app _ k)} (by
          rintro _ (rfl | rfl)
          exacts [⟨k₀, rfl⟩, ⟨k, rfl⟩]) (hasCardinalLT_of_finite _ κ hκ)
      obtain ⟨c, d, hl⟩ := hp l
      have h₁ : (a, b) ∈ (nerveEquiv (p.app _ l)).1 :=
        hs _ (.inl rfl) (h₀ ▸ ⟨rfl, Set.self_mem_Iic⟩)
      have h₂ : (a', b') ∈ (nerveEquiv (p.app _ l)).1 :=
        hs _ (.inr rfl) (h' ▸ ⟨rfl, Set.self_mem_Iic⟩)
      rw [hl] at h₁ h₂
      obtain rfl : a = c := h₁.1
      obtain rfl : a' = a := h₂.1
      rw [h']
      exact Set.prod_mono (by simp) (Set.subset_univ _)
    obtain ⟨c, hc⟩ := exists_gt a
    have : (c, c) ∈ Set.Iic a ×ˢ Set.univ := hl.2 (show (⟨_, .inr (.inl ⟨a, rfl⟩)⟩ : rows _) ∈ _
      from by
        rintro _ ⟨k, rfl⟩
        exact key k) (h ▸ trivial)
    exact this.1.not_gt hc

end CardinalFilteredColimitsSanity

end SatakeTheory
