import Canon.Topology.Category.DeltaGenerated.Quillen.Cells
import Mathlib.CategoryTheory.SmallObject.IsCardinalForSmallObjectArgument

universe u w

namespace DeltaGeneratedQuillen

open CategoryTheory Limits Topology MorphismProperty unitInterval

/-- In the colimit in `TopCat` of a chain of closed T1 inclusions over a linear order with a least
element whose initial segments are finite, every compact set lies in the image of one stage. -/
theorem exists_stage_of_isCompact {K : Type w} [LinearOrder K] [OrderBot K]
    (hfin : ∀ j : K, (Set.Iio j).Finite) {G : K ⥤ TopCat.{u}} {c : Cocone G} (hc : IsColimit c)
    (hG : ∀ (i k : K) (h : i ≤ k), IsClosedT1Inclusion (G.map (homOfLE h)).hom)
    {C : Set (c.pt : Type u)} (hC : IsCompact C) : ∃ k, C ⊆ Set.range (c.ι.app k).hom := by
  have hι := isClosedT1Inclusion_ι_of_chain hc hG
  obtain ⟨s⟩ := PreservesColimit.preserves (F := forget TopCat.{u}) hc
  have compat : ∀ (i k : K) (h : i ≤ k) (x : G.obj i),
      (c.ι.app k).hom ((G.map (homOfLE h)).hom x) = (c.ι.app i).hom x :=
    fun i k h x => ConcreteCategory.congr_hom (c.w (homOfLE h)) x
  have mono : ∀ i k : K, i ≤ k → Set.range (c.ι.app i).hom ⊆ Set.range (c.ι.app k).hom := by
    rintro i k h _ ⟨x, rfl⟩
    exact ⟨_, compat i k h x⟩
  have surj : ∀ p : (c.pt : Type u), ∃ k y, (c.ι.app k).hom y = p :=
    fun p => Types.jointly_surjective_of_isColimit s p
  by_contra hne
  have hex : ∀ k, ∃ x ∈ C, x ∉ Set.range (c.ι.app k).hom :=
    fun k => Set.not_subset.1 fun h => hne ⟨k, h⟩
  choose x hxC hx using hex
  have hcl : ∀ T ⊆ Set.range x, IsClosed T := by
    intro T hT
    refine (TopCat.isClosed_iff_of_isColimit _ hc T).2 fun j => ?_
    have hpre : (c.ι.app j).hom ⁻¹' T =
        ⋃ k ∈ {k | k < j ∧ x k ∈ T}, (c.ι.app j).hom ⁻¹' {x k} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        exists_prop]
      constructor
      · intro hy
        obtain ⟨k, hk⟩ := hT hy
        refine ⟨k, ⟨?_, hk ▸ hy⟩, hk.symm⟩
        by_contra hjk
        exact hx k (mono j k (not_lt.1 hjk) ⟨y, hk.symm⟩)
      · rintro ⟨k, ⟨-, hk⟩, hy⟩
        rw [hy]
        exact hk
    rw [hpre]
    refine ((hfin j).subset fun k hk => hk.1).isClosed_biUnion fun k _ => ?_
    by_cases h : x k ∈ Set.range (c.ι.app j).hom
    · obtain ⟨y, hy⟩ := h
      have hsing : (c.ι.app j).hom ⁻¹' {x k} = {y} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun hz => (hι j).1.injective (hz.trans hy.symm), fun hz => hz ▸ hy⟩
      rw [hsing]
      refine (hG ⊥ j bot_le).2 y ?_
      rintro ⟨z, hz⟩
      exact hx k (mono ⊥ k bot_le ⟨z, (compat ⊥ j bot_le z).symm.trans (hz ▸ hy)⟩)
    · have hemp : (c.ι.app j).hom ⁻¹' {x k} = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun hz => h ⟨z, hz⟩
      rw [hemp]
      exact isClosed_empty
  let t : K → Set (c.pt : Type u) := fun k => x '' Set.Ici k
  have htcl : ∀ k, IsClosed (t k) := fun k => hcl _ (Set.image_subset_range _ _)
  have htC : ∀ k, t k ⊆ C := by
    rintro k _ ⟨m, -, rfl⟩
    exact hxC m
  have hne' : (⋂ k, t k).Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
      (Antitone.directed_ge fun a b hab => Set.image_mono (Set.Ici_subset_Ici.2 hab))
      (fun k => ⟨x k, k, le_refl k, rfl⟩)
      (fun k => hC.of_isClosed_subset (htcl k) (htC k)) htcl
  obtain ⟨p, hp⟩ := hne'
  obtain ⟨j, y, hy⟩ := surj p
  obtain ⟨m, hm, hmp⟩ := Set.mem_iInter.1 hp j
  exact hx m (mono j m hm ⟨y, hy.trans hmp.symm⟩)

/-- Every initial segment of `ℵ₀.ord.ToType` is finite. -/
theorem finite_Iio_aleph0 (j : Cardinal.aleph0.{u}.ord.ToType) : (Set.Iio j).Finite :=
  Cardinal.lt_aleph0_iff_set_finite.1 (by simpa using Cardinal.mk_Iio_lt j)

/-- For a compact `A`, `Hom(A, -)` preserves the colimit of a chain of closed T1 inclusions of
`DeltaGenerated` over a linear order with a least element whose initial segments are finite. -/
theorem preservesColimit_coyoneda {K : Type u} [LinearOrder K] [OrderBot K]
    (hfin : ∀ j : K, (Set.Iio j).Finite) {F : K ⥤ DeltaGenerated.{u}}
    (hF : ∀ (i k : K) (h : i ≤ k), closedT1Inclusions (F.map (homOfLE h)))
    (A : DeltaGenerated.{u}) [CompactSpace (A : Type u)] :
    PreservesColimit F (coyoneda.obj (Opposite.op A)) := by
  refine ⟨fun {c} hc => ?_⟩
  have hcT := isColimitMapCocone hc
  have hG : ∀ (i k : K) (h : i ≤ k),
      IsClosedT1Inclusion ((F ⋙ DeltaGenerated.deltaGeneratedToTop).map (homOfLE h)).hom := hF
  have hι := isClosedT1Inclusion_ι_of_chain hcT hG
  rw [Types.isColimit_iff_coconeTypesIsColimit]
  refine ⟨⟨?_, ?_⟩⟩
  · intro a b hab
    obtain ⟨i, g, rfl⟩ := Functor.ιColimitType_jointly_surjective _ a
    obtain ⟨j, g', rfl⟩ := Functor.ιColimitType_jointly_surjective _ b
    have h' : g ≫ c.ι.app i = g' ≫ c.ι.app j := hab
    refine Functor.ιColimitType_eq_of_map_eq_map _ g g' (homOfLE (le_max_left i j))
      (homOfLE (le_max_right i j)) ?_
    change g ≫ F.map _ = g' ≫ F.map _
    refine ObjectProperty.hom_ext _ (TopCat.ext fun a => (hι (max i j)).1.injective ?_)
    have e1 : (g ≫ F.map (homOfLE (le_max_left i j))) ≫ c.ι.app (max i j) = g ≫ c.ι.app i := by
      rw [Category.assoc, c.w]
    have e2 : (g' ≫ F.map (homOfLE (le_max_right i j))) ≫ c.ι.app (max i j) =
        g' ≫ c.ι.app j := by
      rw [Category.assoc, c.w]
    exact congrArg (fun m => m.hom.hom a) (e1.trans (h'.trans e2.symm))
  · rw [Functor.CoconeTypes.descColimitType_surjective_iff]
    intro z
    obtain ⟨k, hk⟩ := exists_stage_of_isCompact hfin hcT hG (isCompact_range z.hom.hom.continuous)
    choose y hy using fun a => hk ⟨a, rfl⟩
    have hcont : Continuous y := by
      rw [(hι k).1.isInducing.continuous_iff]
      have : (c.ι.app k).hom.hom ∘ y = z.hom.hom := funext hy
      exact this ▸ z.hom.hom.continuous
    refine ⟨k, ObjectProperty.homMk (TopCat.ofHom ⟨y, hcont⟩), ?_⟩
    exact ObjectProperty.hom_ext _ (TopCat.ext fun a => hy a)

/-- A cobase change of a coproduct of closed T1 inclusions is a closed T1 inclusion. -/
theorem pushouts_coproducts_le {W : MorphismProperty DeltaGenerated.{u}}
    (hW : W ≤ closedT1Inclusions.{u}) : (coproducts.{u} W).pushouts ≤ closedT1Inclusions.{u} := by
  rw [pushouts_le_iff, coproducts_le_iff]
  exact hW

/-- In a relative cell complex whose cells are closed T1 inclusions, every transition of the chain
is a closed T1 inclusion. -/
theorem transitions_of_relativeCellComplex {W : MorphismProperty DeltaGenerated.{u}}
    (hW : W ≤ closedT1Inclusions.{u}) {K : Type w} [LinearOrder K] [OrderBot K] [SuccOrder K]
    [WellFoundedLT K] {X Y : DeltaGenerated.{u}} {f : X ⟶ Y}
    (hf : HomotopicalAlgebra.RelativeCellComplex.{u} (fun (_ : K) => W.homFamily) f)
    (i k : K) (h : i ≤ k) : closedT1Inclusions (hf.F.map (homOfLE h)) := by
  have := hf.isWellOrderContinuous
  refine transitions_of_succ (F := hf.F) (fun j hj => pushouts_coproducts_le hW _ ?_) k i h
  have := (hf.attachCells j hj).pushouts_coproducts
  rwa [ofHoms_homFamily] at this

section

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-- The fit at `ℵ₀`: a small class of closed T1 inclusions of `DeltaGenerated` with compact sources
admits `ℵ₀` as a cardinal for the small object argument. -/
theorem isCardinalForSmallObjectArgument_aleph0 (W : MorphismProperty DeltaGenerated.{u})
    [IsSmall.{u} W] (hW : W ≤ closedT1Inclusions.{u})
    (hA : ∀ {A B : DeltaGenerated.{u}} (i : A ⟶ B), W i → CompactSpace (A : Type u)) :
    IsCardinalForSmallObjectArgument.{u} W Cardinal.aleph0.{u} where
  preservesColimit {A _ _ _} i hi _ hf := by
    have := hA i hi
    exact preservesColimit_coyoneda finite_Iio_aleph0 (transitions_of_relativeCellComplex hW hf) A

/-- The generators `Iⁿ → Iⁿ × I` are closed T1 inclusions. -/
theorem isClosedT1Inclusion_cubeIncl (n : ℕ) : closedT1Inclusions.{u} (cubeIncl.{u} n) := by
  refine isClosedT1Inclusion_of_t1 ?_
  have h : IsClosedEmbedding (⇑(dHomeo.{u} ((I^(Fin n)) × I)).symm ∘ cubeZero n ∘
      ⇑(dHomeo.{u} (I^(Fin n)))) :=
    (dHomeo.{u} _).symm.isClosedEmbedding.comp
      (((cubeZero n).continuous.isClosedEmbedding fun _ _ h => congrArg Prod.fst h).comp
        (dHomeo.{u} _).isClosedEmbedding)
  exact h

/-- The generators `J` lie in the closed T1 inclusions. -/
theorem Jgen_le_closedT1Inclusions : Jgen.{u} ≤ closedT1Inclusions.{u} := by
  rintro _ _ _ ⟨n⟩
  exact isClosedT1Inclusion_cubeIncl n

/-- `ℵ₀` is a cardinal for the small object argument for `I` (sources `∂Iⁿ` are compact). -/
theorem isCardinalForSmallObjectArgument_Igen :
    IsCardinalForSmallObjectArgument.{u} Igen.{u} Cardinal.aleph0.{u} :=
  haveI : IsSmall.{u} Igen.{u} := isSmall_ofHoms _
  isCardinalForSmallObjectArgument_aleph0 _ Igen_le_closedT1Inclusions (by
    rintro _ _ _ ⟨n⟩
    infer_instance)

/-- `ℵ₀` is a cardinal for the small object argument for `J` (sources `Iⁿ` are compact). -/
theorem isCardinalForSmallObjectArgument_Jgen :
    IsCardinalForSmallObjectArgument.{u} Jgen.{u} Cardinal.aleph0.{u} :=
  haveI : IsSmall.{u} Jgen.{u} := isSmall_ofHoms _
  isCardinalForSmallObjectArgument_aleph0 _ Jgen_le_closedT1Inclusions (by
    rintro _ _ _ ⟨n⟩
    infer_instance)

end

end DeltaGeneratedQuillen
