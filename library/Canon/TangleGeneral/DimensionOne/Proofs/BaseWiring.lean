import Canon.TangleGeneral.DimensionOne.Proofs.UniversalBase
import Canon.TangleGeneral.DimensionOne.Proofs.UniversalFibre

/-!
# Pairs of a map and a family of cells, read as theories with caps

Let a map out of a diagram prescribe a section of configurations over `T` whose boundaries are
the family of maps out of the boundary of a cell that the attaching map gives.  Then the pairs of
the map and the family of cells on this boundary are the theories with caps, and they give
sections of capped configurations.  So over any part of the maps the value at a label is a weak
equivalence on the pairs with all their capped configurations in chosen components.

## Main definitions

* `TangleGeneral.DimensionOne.pairsIso`: pairs with families of cells are theories with caps.
* `TangleGeneral.DimensionOne.pairsSection`: their sections of capped configurations.

## Main results

* `TangleGeneral.DimensionOne.pairsSection_map`: naturality in the maps.
* `TangleGeneral.DimensionOne.isWeakEquivalence_value_of_values_pairs`: for values of sections of
  any kind, as in every dimension.
* `TangleGeneral.DimensionOne.isWeakEquivalence_value_of_pairs`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift IsInjectivelyFibrant)
open TangleGeneral.Glued

noncomputable section

namespace TangleGeneral.DimensionOne

variable {T : SSet.{0}}

variable {J : Type} [SmallCategory J] {Z A B : J ⥤ SSet.{0}} {i : A ⟶ B}
  {X Y : SSet.{0}} {ρ : Y ⟶ T} {v : X ⟶ sectionSpace ρ} {β : Y ⟶ mapSpace A Z}
  {f : X ⟶ mapSpace (A ⋙ tensorRight T) Z}

variable (i) in
/-- **Pairs of a map and a family of cells are theories with caps.** -/
def pairsIso (hv : v ≫ sectionSpaceι ρ ≫ (ihom T).map β = f ≫ (Local.tensorMapIso A Z T).hom) :
    pullback f (mapSpace.precomp (Functor.whiskerRight i (tensorRight T)) Z) ≅
      cappedTheories v β (mapSpace.precomp i Z) :=
  asIso (pullback.map _ _ _ _ (𝟙 X) (Local.tensorMapIso B Z T).hom (Local.tensorMapIso A Z T).hom
    (by rw [Category.id_comp, hv]) (Local.precomp_tensorMapIso i Z T))

variable (i) in
/-- The sections of capped configurations of pairs. -/
def pairsSection (hv : v ≫ sectionSpaceι ρ ≫ (ihom T).map β = f ≫ (Local.tensorMapIso A Z T).hom) :
    pullback f (mapSpace.precomp (Functor.whiskerRight i (tensorRight T)) Z) ⟶
      sectionSpace (pullback.fst β (mapSpace.precomp i Z) ≫ ρ) :=
  (pairsIso i hv).hom ≫ cappedSection v β (mapSpace.precomp i Z)

variable {X' Y' : SSet.{0}} {ρ' : Y' ⟶ T} {v' : X' ⟶ sectionSpace ρ'}
  {f' : X' ⟶ mapSpace (A ⋙ tensorRight T) Z} {ι : X' ⟶ X} {a : Y' ⟶ Y}

/-- The configurations of a capped section. -/
theorem cappedSection_ι_fst {C K : SSet.{0}} (v : X ⟶ sectionSpace ρ) (β : Y ⟶ C) (κ : K ⟶ C) :
    cappedSection v β κ ≫ sectionSpaceι _ ≫ (ihom T).map (pullback.fst β κ) =
      pullback.fst _ _ ≫ v ≫ sectionSpaceι ρ := by
  rw [← sectionSpaceMap_ι _ rfl, cappedSection_map_assoc]

/-- **Sections of capped configurations are natural** in the maps which prescribe them. -/
theorem pairsSection_map
    (hv : v ≫ sectionSpaceι ρ ≫ (ihom T).map β = f ≫ (Local.tensorMapIso A Z T).hom)
    (hv' : v' ≫ sectionSpaceι ρ' ≫ (ihom T).map (a ≫ β) = f' ≫ (Local.tensorMapIso A Z T).hom)
    (hf : ι ≫ f = f') (ha : a ≫ ρ = ρ') (hι : v' ≫ sectionSpaceMap a ha = ι ≫ v) :
    pairsSection i hv' ≫ sectionSpaceMap
      (pullback.map (a ≫ β) (mapSpace.precomp i Z) β (mapSpace.precomp i Z) a (𝟙 _) (𝟙 _)
        (by simp) (by simp)) (by simp [pullback.map, pullback.lift_fst_assoc, ha]) =
      pullback.map f' (mapSpace.precomp (Functor.whiskerRight i (tensorRight T)) Z) f
        (mapSpace.precomp (Functor.whiskerRight i (tensorRight T)) Z) ι (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, hf]) (by simp) ≫ pairsSection i hv := by
  refine (isPullback_sectionSpace (IsPullback.of_hasPullback β (mapSpace.precomp i Z))
    (ρ := ρ) rfl).hom_ext ?_ ?_
  · refine pullback.hom_ext ?_ (toUnit_unique _ _)
    simp only [pairsSection, Category.assoc, sectionSpaceMap_ι,
      sectionSpaceMap_ι_assoc, ← Functor.map_comp, pairsIso, asIso_hom, pullback.map,
      pullback.lift_fst]
    rw [(ihom T).map_comp (pullback.fst (a ≫ β) (mapSpace.precomp i Z)) a,
      reassoc_of% (cappedSection_ι_fst v' (a ≫ β) (mapSpace.precomp i Z)),
      cappedSection_ι_fst, ← sectionSpaceMap_ι a ha, reassoc_of% hι]
    simp only [pullback.lift_fst_assoc, Category.assoc, Category.id_comp]
  · simp only [pairsSection, Category.assoc, sectionSpaceMap_ι_assoc, ← Functor.map_comp,
      pullback.map, pullback.lift_snd, Category.comp_id, cappedSection_caps, pairsIso, asIso_hom,
      pullback.lift_snd_assoc]

variable {E M : SSet.{0}} {p q : Y' ⟶ E}

/-- **The value at a label on pairs with universal configurations, for values of any kind.**  Over
the part `X'` of the maps, let the values of the maps at the labels be a weak equivalence onto `M`,
compatibly with values `F` of their sections which are a trivial fibration, and let `g` be a weak
equivalence on the pairs of a point of `M` and a universal section with the same values.  Then `g`
is a weak equivalence on the pairs over `X'` in the components with all capped configurations in
`P`. -/
theorem isWeakEquivalence_value_of_values_pairs (hZ : IsInjectivelyFibrant Z) [Mono i]
    {N : SSet.{0}} [SSet.KanComplex X'] [SSet.KanComplex M] [SSet.KanComplex N]
    (P : Set (SSet.π₀ (capped β (mapSpace.precomp i Z))))
    (hv : v ≫ sectionSpaceι ρ ≫ (ihom T).map β = f ≫ (Local.tensorMapIso A Z T).hom)
    (hv' : v' ≫ sectionSpaceι ρ' ≫ (ihom T).map (a ≫ β) = f' ≫ (Local.tensorMapIso A Z T).hom)
    (hf : ι ≫ f = f') (ha : a ≫ ρ = ρ') (hι : v' ≫ sectionSpaceMap a ha = ι ≫ v)
    {F : sectionSpace ρ' ⟶ N} (hF : (MorphismProperty.monomorphisms SSet.{0}).rlp F)
    (ev : X' ⟶ M) (r : M ⟶ N) (w : v' ≫ F = ev ≫ r) (hev : Canon.IsWeakEquivalence ev)
    {g : M ⟶ E}
    (hglue : let P' := SSet.mapπ₀ (pullback.map (a ≫ β) (mapSpace.precomp i Z) β
        (mapSpace.precomp i Z) a (𝟙 _) (𝟙 _) (by simp) (by simp)) ⁻¹' P
      Canon.IsWeakEquivalence (pullback.fst r (sectionSpaceMap
        (π := familyLabel ρ' (a ≫ β) (mapSpace.precomp i Z) P') (ρ := ρ')
        ((componentsSubcomplex (capped (a ≫ β) (mapSpace.precomp i Z)) P').ι ≫
          pullback.fst _ _) (Category.assoc _ _ _) ≫ F) ≫ g)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (pullback.map f' (mapSpace.precomp (Functor.whiskerRight i (tensorRight T)) Z) f
        (mapSpace.precomp (Functor.whiskerRight i (tensorRight T)) Z) ι (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, hf]) (by simp)) ⁻¹'
          (SSet.mapπ₀ (pairsSection i hv) ⁻¹'
            sectionClasses (pullback.fst β (mapSpace.precomp i Z) ≫ ρ) P))).ι ≫
        pullback.fst _ _ ≫ ev ≫ g) := by
  have := Canon.mapSpace.fibration_precomp i hZ
  let m := pullback.map (a ≫ β) (mapSpace.precomp i Z) β (mapSpace.precomp i Z) a (𝟙 _) (𝟙 _)
    (by simp) (by simp)
  have hW := isWeakEquivalence_value_of_values_components (β := a ≫ β)
    (κ := mapSpace.precomp i Z) (SSet.mapπ₀ m ⁻¹' P) hF v' ev r w hev hglue
  let U := SSet.mapπ₀ (cappedSection v' (a ≫ β) (mapSpace.precomp i Z)) ⁻¹'
    sectionClasses (pullback.fst (a ≫ β) (mapSpace.precomp i Z) ≫ ρ') (SSet.mapπ₀ m ⁻¹' P)
  let φ := (pairsIso i hv').hom
  have := isIso_componentsLift φ U
  have h := (Canon.IsWeakEquivalence.of_isIso (componentsLift U
    ((componentsSubcomplex _ (SSet.mapπ₀ φ ⁻¹' U)).ι ≫ φ) fun x ↦ by
      rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
      exact Canon.π₀_mk_mem_of_componentsSubcomplex _ x)).comp hW
  rw [Canon.componentsLift_ι_assoc, Category.assoc] at h
  have e : φ ≫ pullback.fst _ _ = pullback.fst _ _ := by
    simp [φ, pairsIso, pullback.map, pullback.lift_fst]
  rw [reassoc_of% e] at h
  have hm : m ≫ pullback.fst β (mapSpace.precomp i Z) ≫ ρ =
      pullback.fst (a ≫ β) (mapSpace.precomp i Z) ≫ ρ' := by
    simp [m, pullback.map, pullback.lift_fst_assoc, ha]
  have hU : SSet.mapπ₀ φ ⁻¹' U = SSet.mapπ₀ (pullback.map f'
      (mapSpace.precomp (Functor.whiskerRight i (tensorRight T)) Z) f
      (mapSpace.precomp (Functor.whiskerRight i (tensorRight T)) Z) ι (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, hf]) (by simp)) ⁻¹' (SSet.mapπ₀ (pairsSection i hv) ⁻¹'
        sectionClasses (pullback.fst β (mapSpace.precomp i Z) ≫ ρ) P) := by
    ext y
    simp only [U, ← preimage_sectionClasses m hm P, Set.mem_preimage,
      ← SSet.mapπ₀_comp_apply]
    rw [← pairsSection_map hv hv' hf ha hι, pairsSection, Category.assoc]
  rwa [hU] at h


/-- **The value at a label on pairs with universal configurations.**  Over the part `X'` of the
maps, let the values of the maps at the labels be a weak equivalence compatibly with their
sections, let the values at both ends be a trivial fibration on configurations and let `g` be a
weak equivalence on glued values.  Then `g` is a weak equivalence on the pairs over `X'` in the
components with all capped configurations in `P`. -/
theorem isWeakEquivalence_value_of_pairs (hZ : IsInjectivelyFibrant Z) [Mono i]
    [SSet.KanComplex X'] [SSet.KanComplex E] [SSet.KanComplex M]
    (P : Set (SSet.π₀ (capped β (mapSpace.precomp i Z))))
    (hv : v ≫ sectionSpaceι ρ ≫ (ihom T).map β = f ≫ (Local.tensorMapIso A Z T).hom)
    (hv' : v' ≫ sectionSpaceι ρ' ≫ (ihom T).map (a ≫ β) = f' ≫ (Local.tensorMapIso A Z T).hom)
    (hf : ι ≫ f = f') (ha : a ≫ ρ = ρ') (hι : v' ≫ sectionSpaceMap a ha = ι ≫ v)
    (hY : (MorphismProperty.monomorphisms SSet.{0}).rlp (lift ρ' (lift p q)))
    (ev : X' ⟶ M) (r : M ⟶ (ihom T).obj E ⊗ (ihom T).obj E)
    (w : v' ≫ sectionValues ρ' p q = ev ≫ r) (hev : Canon.IsWeakEquivalence ev) {g : M ⟶ E}
    (hglue : let P' := SSet.mapπ₀ (pullback.map (a ≫ β) (mapSpace.precomp i Z) β
        (mapSpace.precomp i Z) a (𝟙 _) (𝟙 _) (by simp) (by simp)) ⁻¹' P
      Canon.IsWeakEquivalence (pullback.fst r (sectionValues
        (familyLabel ρ' (a ≫ β) (mapSpace.precomp i Z) P')
        (familyFst p (a ≫ β) (mapSpace.precomp i Z) P')
        (familySnd q (a ≫ β) (mapSpace.precomp i Z) P')) ≫ g)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (pullback.map f' (mapSpace.precomp (Functor.whiskerRight i (tensorRight T)) Z) f
        (mapSpace.precomp (Functor.whiskerRight i (tensorRight T)) Z) ι (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, hf]) (by simp)) ⁻¹'
          (SSet.mapπ₀ (pairsSection i hv) ⁻¹'
            sectionClasses (pullback.fst β (mapSpace.precomp i Z) ≫ ρ) P))).ι ≫
        pullback.fst _ _ ≫ ev ≫ g) := by
  have := HigherCat.kanComplex_tensor ((ihom T).obj E) ((ihom T).obj E)
  let P' := SSet.mapπ₀ (pullback.map (a ≫ β) (mapSpace.precomp i Z) β (mapSpace.precomp i Z) a
    (𝟙 _) (𝟙 _) (by simp) (by simp)) ⁻¹' P
  refine isWeakEquivalence_value_of_values_pairs hZ P hv hv' hf ha hι (rlp_sectionValues hY) ev r w
    hev ?_
  have e : sectionSpaceMap (π := familyLabel ρ' (a ≫ β) (mapSpace.precomp i Z) P') (ρ := ρ')
      ((componentsSubcomplex (capped (a ≫ β) (mapSpace.precomp i Z)) P').ι ≫ pullback.fst _ _)
        (Category.assoc _ _ _) ≫ sectionValues ρ' p q =
      sectionValues (familyLabel ρ' (a ≫ β) (mapSpace.precomp i Z) P')
        (familyFst p (a ≫ β) (mapSpace.precomp i Z) P')
        (familySnd q (a ≫ β) (mapSpace.precomp i Z) P') := by
    simp [sectionValues, sectionSpaceMap_ι_assoc, familyFst, familySnd]
  suffices h : ∀ G, G = _ → Canon.IsWeakEquivalence (pullback.fst r G ≫ g) from h _ e
  rintro G rfl
  exact hglue

end TangleGeneral.DimensionOne
