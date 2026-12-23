import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.InfinityCat.NatIndCompletion
import Canon.Lemmas.InfinityCat.RepresentableExamples
import Canon.Lemmas.SatakeTheory.IndCompletion.CardinalIdeals
import Canon.Lemmas.SatakeTheory.IndCompletion.CompletionNerve
import Canon.Lemmas.SatakeTheory.IndCompletion.GroupoidColimits
import Canon.SatakeTheory.CardinalIndCompletion
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Tests for completions under `κ`-filtered colimits

For `κ = ℵ₀` the notion is that of an Ind-completion.  The completion of a small partial order is
its poset of `κ`-ideals, the `κ`-directed lower sets.  So the ordinals up to `κ` are the completion
of the ordinals below `κ`.  The identity of the natural numbers exhibits a completion for
`κ = ℵ₁` and none for `κ = ℵ₀`, as a set of natural numbers in which any countably many elements
have an upper bound has a greatest element.  Each of the four conditions is needed for every `κ`.

For categories the notion is that of category theory.  A `κ`-accessible category is the completion
of its `κ`-presentable objects, and the category of sets is that of the sets with fewer than `κ`
elements and of no other bound.  A functor to a groupoid exhibits a completion exactly when it is
an equivalence.  Full faithfulness on homotopy categories is not enough.
-/

namespace SatakeTheory.CardinalIndCompletionSanity

universe w v u

open CategoryTheory SSet Simplicial Opposite
open scoped Cardinal

/-- For `κ = ℵ₀` the notion is the library's notion of an Ind-completion. -/
theorem isCardinalIndCompletion_aleph0_iff {C D : SSet.{u}} (f : C ⟶ D) :
    IsCardinalIndCompletion.{w} ℵ₀ f ↔ InfinityCat.IsIndCompletion.{w} f := by
  constructor
  · rintro ⟨h, h', hcol, hff, hc, hgen⟩
    exact ⟨h, h', fun K hK p hfil => hcol K hK hfil p, hff, hc,
      fun P hP => hgen P (Set.forall_mem_range.2 hP)⟩
  · rintro ⟨h, h', hcol, hff, hc, hgen⟩
    exact ⟨h, h', fun K hK hfil p => hcol K hK p hfil, hff, hc,
      fun P hP => hgen P (Set.forall_mem_range.1 hP)⟩

section Regular

variable {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- The completion of a small partial order under `κ`-filtered colimits is its poset of `κ`-ideals:
a monotone map `f : P → Q` exhibits it exactly when `Q` is isomorphic to the poset of `κ`-directed
lower sets of `P`, with `f a` going to the elements under `a`. -/
theorem isCardinalIndCompletion_iff_ideals {P Q : Type w} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) : IsCardinalIndCompletion κ (nerveMap f.toFunctor) ↔
      ∃ e : Q ≃o {I : LowerSet P // IsCardinalFiltered I κ}, ∀ a, (e (f a)).1 = LowerSet.Iic a :=
  isCardinalIndCompletion_nerveMap_iff_ideals f

/-- The ordinals up to `κ` are the completion of the ordinals below `κ`. -/
theorem isCardinalIndCompletion_ordinals :
    IsCardinalIndCompletion κ
      (nerveMap (WithTop.coeOrderHom (α := κ.ord.ToType)).toOrderHom.toFunctor) := by
  have := Cardinal.noMaxOrder (Cardinal.IsRegular.aleph0_le (Fact.out : κ.IsRegular))
  refine (isCardinalIndCompletion_nerveMap_iff
    (WithTop.coeOrderHom (α := κ.ord.ToType)).toOrderHom).2
      ⟨fun S _ => exists_isLUB_of_wellFoundedLT S, fun _ _ => WithTop.coe_le_coe.1,
        fun a _ _ => exists_le_of_hasCardinalLT_Iio (hasCardinalLT_Iio_coe_ord a), fun q => ?_⟩
  induction q with
  | top =>
    have h : {a | (WithTop.coeOrderHom (α := κ.ord.ToType)).toOrderHom a ≤ ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun _ => Set.mem_ofPred.2 le_top
    refine ⟨h ▸ isCardinalFiltered_univ_ord, fun _ _ => le_top, fun b hb => ?_⟩
    induction b with
    | top => exact le_rfl
    | coe b =>
      obtain ⟨c, hc⟩ := exists_gt b
      exact absurd (WithTop.coe_le_coe.1 (hb ⟨c, Set.mem_ofPred.2 le_top, rfl⟩)) hc.not_ge
  | coe q =>
    have hq : q ∈ {a | (WithTop.coeOrderHom (α := κ.ord.ToType)).toOrderHom a ≤ q} :=
      Set.mem_ofPred.2 le_rfl
    refine ⟨isCardinalFiltered_set_iff.2 fun T hT _ => ⟨q, hq,
      fun t ht => WithTop.coe_le_coe.1 (hT ht)⟩, ?_, fun b hb => hb ⟨q, hq, rfl⟩⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ha

/-- The identity of the ordinals below `κ` exhibits no completion under `κ`-filtered colimits: the
diagram of all of them has no colimit. -/
theorem not_isCardinalIndCompletion_id_ordinals :
    ¬ IsCardinalIndCompletion κ (𝟙 (nerve κ.ord.ToType)) := by
  have := Cardinal.noMaxOrder (Cardinal.IsRegular.aleph0_le (Fact.out : κ.IsRegular))
  intro h
  obtain ⟨b, hb⟩ := ((isCardinalIndCompletion_nerveMap_iff (OrderHom.id (α := κ.ord.ToType))).1 h).1
    Set.univ isCardinalFiltered_univ_ord
  obtain ⟨c, hc⟩ := exists_gt b
  exact (hb.1 (Set.mem_univ c)).not_gt hc

/-- The identity of the ordinals up to `κ` exhibits no completion under `κ`-filtered colimits: the
greatest one is not `κ`-compact. -/
theorem not_isCardinalIndCompletion_id_withTop :
    ¬ IsCardinalIndCompletion κ (𝟙 (nerve (WithTop κ.ord.ToType))) := by
  intro h
  obtain ⟨-, -, h₃, -⟩ := (isCardinalIndCompletion_nerveMap_iff
    (OrderHom.id (α := WithTop κ.ord.ToType))).1 h
  obtain ⟨-, -, -, h₄⟩ := (isCardinalIndCompletion_nerveMap_iff
    (WithTop.coeOrderHom (α := κ.ord.ToType)).toOrderHom).1 isCardinalIndCompletion_ordinals
  obtain ⟨_, ⟨a, -, rfl⟩, ha⟩ := h₃ ⊤ _ ⊤ (isCardinalFiltered_image _ (h₄ ⊤).1) (h₄ ⊤).2 le_rfl
  exact WithTop.coe_ne_top (top_le_iff.1 ha)

/-- The map of `0 < 1` to a point exhibits no completion: it is not fully faithful. -/
theorem not_isCardinalIndCompletion_collapse :
    ¬ IsCardinalIndCompletion κ (nerveMap (OrderHom.const (Fin 2) (0 : Fin 1)).toFunctor) :=
  fun h => absurd (((isCardinalIndCompletion_nerveMap_iff _).1 h).2.1 1 0 le_rfl) (by decide)

/-- The point `0` of `0 < 1` exhibits no completion: it does not generate `1`. -/
theorem not_isCardinalIndCompletion_point :
    ¬ IsCardinalIndCompletion κ (nerveMap (OrderHom.const (Fin 1) (0 : Fin 2)).toFunctor) :=
  fun h => absurd ((((isCardinalIndCompletion_nerveMap_iff _).1 h).2.2.2 1).2.2
    (show (0 : Fin 2) ∈ _ by rintro _ ⟨a, -, rfl⟩; exact le_rfl)) (by decide)

/-- The point `1` of `0 < 1` exhibits no completion: it generates `0` under all small colimits, `0`
being an empty one, but not under `κ`-filtered ones. -/
theorem not_isCardinalIndCompletion_one :
    ¬ IsCardinalIndCompletion κ (nerveMap (OrderHom.const (Fin 1) (1 : Fin 2)).toFunctor) :=
  fun h => by
    obtain ⟨a, ha⟩ := nonempty_of_isCardinalFiltered
      (((isCardinalIndCompletion_nerveMap_iff _).1 h).2.2.2 0).1
    exact absurd (show (1 : Fin 2) ≤ 0 from ha) (by decide)

end Regular

/-- The cardinal matters: the identity of the natural numbers exhibits a completion under
`ℵ₁`-filtered colimits, as each `ℵ₁`-directed set of natural numbers has a greatest element, and
none under `ℵ₀`-filtered ones. -/
theorem isCardinalIndCompletion_id_nat :
    IsCardinalIndCompletion (ℵ₁ : Cardinal.{w}) (𝟙 (nerve ℕ)) ∧
      ¬ IsCardinalIndCompletion (ℵ₀ : Cardinal.{w}) (𝟙 (nerve ℕ)) := by
  constructor
  · have : Fact (ℵ₁ : Cardinal.{w}).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
    have key : ∀ S : Set ℕ, IsCardinalFiltered S (ℵ₁ : Cardinal.{w}) → ∃ s, IsGreatest S s :=
      fun S hS => isCardinalFiltered_set_iff.1 hS S le_rfl (hasCardinalLT_aleph_one S)
    refine (isCardinalIndCompletion_nerveMap_iff.{w} (OrderHom.id (α := ℕ))).2
      ⟨fun S hS => (key S hS).imp fun _ h => h.isLUB, fun _ _ h => h, fun a S b hS hb hab => ?_,
        fun q => ⟨isCardinalFiltered_set_iff.2 fun T hT _ => ⟨q, Set.mem_ofPred.2 le_rfl, hT⟩,
          ?_, fun b hb => hb ⟨q, Set.mem_ofPred.2 le_rfl, rfl⟩⟩⟩
    · obtain ⟨s, hs⟩ := key S hS
      exact ⟨s, hs.1, hab.trans (hb.2 hs.2)⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact ha
  · have : Fact (ℵ₀ : Cardinal.{w}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
    intro h
    obtain ⟨b, hb⟩ := ((isCardinalIndCompletion_nerveMap_iff.{w} (OrderHom.id (α := ℕ))).1 h).1
      Set.univ isCardinalFiltered_univ_nat
    exact Nat.not_succ_le_self b (hb.1 (Set.mem_univ (b + 1)))

/-- The inclusion of the natural numbers in the extended ones. -/
def natToENat : ℕ →o ℕ∞ where
  toFun n := n
  monotone' _ _ h := ENat.natCast_le_natCast.2 h

/-- The inclusion of the natural numbers in the extended ones exhibits a completion under
`ℵ₀`-filtered colimits, and none under `ℵ₁`-filtered ones, which do not reach `⊤`. -/
theorem isCardinalIndCompletion_eNat :
    IsCardinalIndCompletion (ℵ₀ : Cardinal.{w}) (nerveMap natToENat.toFunctor) ∧
      ¬ IsCardinalIndCompletion (ℵ₁ : Cardinal.{w}) (nerveMap natToENat.toFunctor) := by
  refine ⟨(isCardinalIndCompletion_aleph0_iff _).2 InfinityCat.NatIndCompletion.isIndCompletion,
    fun h => ?_⟩
  have : Fact (ℵ₁ : Cardinal.{w}).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  obtain ⟨-, -, -, h₄⟩ := (isCardinalIndCompletion_nerveMap_iff.{w} natToENat).1 h
  obtain ⟨b, -, hb⟩ := isCardinalFiltered_set_iff.1 (h₄ ⊤).1 _ le_rfl (hasCardinalLT_aleph_one _)
  exact Nat.not_succ_le_self b (hb (b + 1) (Set.mem_ofPred.2 le_top))

section Functor

variable {κ : Cardinal.{v}} [Fact κ.IsRegular]

section

variable {C D : Type (max u v)} [Category.{v} C] [Category.{v} D]

/-- For categories the notion is that of category theory: a functor `F : C ⥤ D` exhibits a
completion exactly when `D` has `κ`-filtered colimits, `F` is fully faithful, its values are
`κ`-presentable, and no proper class of objects closed under `κ`-filtered colimits contains them. -/
theorem isCardinalIndCompletion_functor_iff (F : C ⥤ D) : IsCardinalIndCompletion κ (nerveMap F) ↔
    CategoryTheory.HasCardinalFilteredColimits D κ ∧ (F.Full ∧ F.Faithful) ∧
      (∀ X, IsCardinalPresentable (F.obj X) κ) ∧ ∀ P : ObjectProperty D, (∀ X, P (F.obj X)) →
        (∀ (J : Type v) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
          P.IsClosedUnderColimitsOfShape J) → P = ⊤ :=
  IndCompletion.isCardinalIndCompletion_nerveMap_iff_functor F

/-- A `κ`-accessible category is the completion of its `κ`-presentable objects. -/
theorem isCardinalIndCompletion_accessible [IsCardinalAccessibleCategory D κ] :
    IsCardinalIndCompletion κ (nerveMap (isCardinalPresentable D κ).ι) := by
  obtain ⟨Q, _, hQ⟩ := HasCardinalFilteredGenerator.exists_generator D κ
  refine (isCardinalIndCompletion_functor_iff.{v, u} _).2 ⟨inferInstance,
    ⟨inferInstance, inferInstance⟩, fun X => X.2, fun P hP hcl => eq_top_iff.2 fun X _ => ?_⟩
  obtain ⟨J, _, _, h⟩ := hQ.exists_colimitsOfShape X
  exact (hcl J).colimitsOfShape_le _ (ObjectProperty.colimitsOfShape_monotone J
    (fun Y hY => hP ⟨Y, hQ.le_isCardinalPresentable _ hY⟩) _ h)

end

/-- The sets with fewer than `c` elements have all sets as their completion under `κ`-filtered
colimits exactly when `c` is `κ`. -/
theorem isCardinalIndCompletion_sets_iff (c : Cardinal.{v}) :
    IsCardinalIndCompletion κ
      (nerveMap (ObjectProperty.ι fun X : Type v => HasCardinalLT X c)) ↔ c = κ := by
  have hout {a b : Cardinal.{v}} : HasCardinalLT a.out b ↔ a < b := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_out]
  constructor
  · intro h
    obtain ⟨-, -, h₃, h₄⟩ := (isCardinalIndCompletion_functor_iff.{v, v + 1} _).1 h
    refine le_antisymm (le_of_not_gt fun hc => ?_) (le_of_not_gt fun hc => ?_)
    · exact (hout.1 ((Types.isCardinalPresentable_iff κ).1 (h₃ ⟨κ.out, hout.2 hc⟩))).false
    · have := (hout.2 hc).isCardinalPresentable
      refine (hout.1 ((h₄ (fun X => HasCardinalLT X c) (fun X => X.2) fun J _ _ =>
        ⟨fun X ⟨p⟩ => ?_⟩).ge c.out trivial)).false
      by_contra hX
      rw [hasCardinalLT_iff_cardinal_mk_lt, not_lt, ← Cardinal.mk_out c] at hX
      obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hX
      obtain ⟨j, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ p.isColimit
        (TypeCat.ofHom f)
      exact (hout.1 ((p.prop_diag_obj j).of_injective g fun x y hxy => f.injective
        (((ConcreteCategory.congr_hom hg x).symm.trans (congrArg (p.ι.app j) hxy)).trans
          (ConcreteCategory.congr_hom hg y)))).false
  · rintro rfl
    rw [show (fun X : Type v => HasCardinalLT X c) = isCardinalPresentable (Type v) c from
      funext fun X => propext (Types.isCardinalPresentable_iff c).symm]
    exact isCardinalIndCompletion_accessible.{v, v + 1}

/-- A functor to a groupoid exhibits a completion exactly when it is an equivalence. -/
theorem isCardinalIndCompletion_groupoid_iff {C D : Type (max u v)} [Category.{v} C]
    [Groupoid.{v} D] (F : C ⥤ D) : IsCardinalIndCompletion κ (nerveMap F) ↔ F.IsEquivalence := by
  rw [isCardinalIndCompletion_functor_iff.{v, u}]
  constructor
  · rintro ⟨-, ⟨_, _⟩, -, h⟩
    have key := h F.essImage F.obj_mem_essImage fun J _ _ => ⟨fun X ⟨p⟩ => by
      have := isFiltered_of_isCardinalFiltered J κ
      obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
      exact F.essImage.prop_of_iso (asIso (p.ι.app j)) (p.prop_diag_obj j)⟩
    exact { essSurj := ⟨fun X => key.ge X trivial⟩ }
  · intro _
    refine ⟨⟨fun J _ _ => ?_⟩, ⟨inferInstance, inferInstance⟩,
      fun X => IndCompletion.isCardinalPresentable_groupoid κ _,
        fun P hP hcl => eq_top_iff.2 fun Y _ => ?_⟩
    · have := isFiltered_of_isCardinalFiltered J κ
      exact IndCompletion.hasColimitsOfShape_groupoid J
    · have := isCardinalFiltered_of_hasTerminal (Discrete PUnit.{v + 1}) κ
      have := isFiltered_of_isCardinalFiltered (Discrete PUnit.{v + 1}) κ
      have := hcl (Discrete PUnit.{v + 1})
      obtain ⟨h⟩ := IndCompletion.nonempty_isColimit_groupoid (J := Discrete PUnit.{v + 1})
        (F := (Functor.const _).obj (F.obj (F.objPreimage Y)))
        { pt := Y, ι := (Functor.const _).map (F.objObjPreimageIso Y).hom }
      exact P.prop_of_isColimit h fun _ => hP _

end Functor

open InfinityCat InfinityCat.RepresentableExamples in
/-- Higher homotopy counts: in the Kan complex of two-cocycles of `ℤ/2` any two objects are joined
by one morphism, but its map to a point exhibits no completion. -/
theorem not_isCardinalIndCompletion_loop (κ : Cardinal.{w}) :
    ¬ IsCardinalIndCompletion κ
      (SSet.const (nerveEquiv.symm PUnit.unit) : K.{w}.op.op ⟶ nerve PUnit.{w + 2}) := by
  rintro ⟨_, _, -, h, -⟩
  rw [FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat] at h
  let o : K.{w}.op.op _⦋0⦌ := toK.inv.app _ 0
  obtain ⟨g, hg, -⟩ := isFullyFaithful_iff.1 h o o
  set v := mapSpaceMap (SSet.const (nerveEquiv.symm PUnit.unit) : K.{w}.op.op ⟶ nerve PUnit) o o
  obtain ⟨e, -⟩ := MapSpace.exists_vertexEdge_eq (Edge.id o)
  have hv : v = SSet.const (v.app _ e) := eq_of_family_eq (by ext)
  obtain ⟨H⟩ := (MapSpace.nonempty_homotopy_iff (𝟙 _) (SSet.const (g.app _ (v.app _ e)))).2 <|
    ((MapSpace.nonempty_homotopy_iff _ _).1 hg).symm.trans <| congrArg MapSpace.cls
      ((congrArg (· ≫ g) hv).trans (const_comp ..))
  exact (isEmpty_homotopy_id_const o _).false H

end SatakeTheory.CardinalIndCompletionSanity
