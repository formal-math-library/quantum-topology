import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationReversal

/-!
# Values around a middle under changed colours and directions

Fine-coloured slices below and above a middle may be drawn with several colours and directions of
their ends. When isomorphisms of the ends match the duality morphisms, one linear form gives the
values of all these closed graphs from the evaluations of their middles.

## Main result

* `Canon.RenormalizedInvariant.exists_linearMap_isLevelValue_turned`
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w t'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} {F : κ → C} {T : TangleEnd κ → TangleEnd C}

namespace RenormalizedInvariant

open SlicedTangle

variable [BraidedCategory C] [RibbonCategory C] {k : Type t'} [CommRing k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {I : ObjectProperty C}
  {t : ∀ P : C, I P → ((P ⟶ P) →ₗ[k] k)}

/-- Padding is linear. -/
def padEndsLinear {F : κ → C} (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)} :
    (endsObject F s ⟶ endsObject F t) →ₗ[k]
      (endsObject F (l ++ (s ++ r)) ⟶ endsObject F (l ++ (t ++ r))) where
  toFun := padEnds F l r
  map_add' f g := by
    simp [padEnds, MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight]
  map_smul' c f := by simp [padEnds]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Evaluation of turned slices between lines known up to equality. -/
theorem evalPath_turned_cast {hT : ∀ a, T a.flip = (T a).flip}
    {ι : ∀ a, endObject F a ≅ endObject id (T a)} (hι : MatchesDualities hT ι)
    {u v : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))} (h : IsPath u w v)
    {u' v' : List (TangleEnd C)} (hu : u.map T = u') (hv : v.map T = v')
    (h' : IsPath u' (w.map (Slice.turned T)) v') :
    evalPath id couponColour _ h' = eqToHom (congrArg (endsObject id) hu.symm) ≫
      (lineTurn ι u).inv ≫ evalPath F (noCouponMap F) w h ≫ (lineTurn ι v).hom ≫
        eqToHom (congrArg (endsObject id) hv) := by
  subst hu hv
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id,
    ← evalPath_turned hι h h', Iso.inv_hom_id_assoc]

/-- Fine slices around a middle: the values of all their turned closed graphs are given by one
linear form of the middles. -/
theorem exists_linearMap_isLevelValue_turned (hI : IsObjectIdeal I) (ht : IsModifiedTrace k I t)
    {b a : List (Slice κ (NoCoupon κ))} {L R E : List (TangleEnd κ)}
    (hb : IsPath [] b (L ++ R)) (ha : IsPath (L ++ (E ++ R)) a [])
    {T₀ : TangleEnd κ → TangleEnd C} (hT₀ : ∀ a, T₀ a.flip = (T₀ a).flip)
    (hfst₀ : ∀ a, (T₀ a).1 = F a.1) (ι₀ : ∀ a, endObject F a ≅ endObject id (T₀ a))
    {w₀ : List (Slice C (CouponColour C))} (hw₀ : IsPath [] w₀ (E.map T₀))
    (hc : ColoursFrom [] (E.map T₀) w₀) {d₀ : ClosedRibbonGraphDiagram C}
    (hd₀ : d₀.slices = b.map (Slice.turned T₀) ++
      (w₀.map (Slice.whisker · (L.map T₀) (R.map T₀)) ++ a.map (Slice.turned T₀)))
    {x₀ : k} (hx₀ : IsLevelValue t d₀ x₀) :
    ∃ Λ : (endsObject F [] ⟶ endsObject F E) →ₗ[k] k,
      ∀ {T : TangleEnd κ → TangleEnd C} {hT : ∀ a, T a.flip = (T a).flip},
        (∀ a, (T a).1 = F a.1) → ∀ {ι : ∀ a, endObject F a ≅ endObject id (T a)},
        MatchesDualities hT ι → ∀ {d : ClosedRibbonGraphDiagram C}
          {w : List (Slice C (CouponColour C))} (hw : IsPath [] w (E.map T)),
        d.slices = b.map (Slice.turned T) ++
          (w.map (Slice.whisker · (L.map T) (R.map T)) ++ a.map (Slice.turned T)) →
        IsLevelValue t d (Λ (evalPath id couponColour w hw ≫ (lineTurn ι E).inv)) := by
  have hcyc : ∀ {T : TangleEnd κ → TangleEnd C} (ι : ∀ a, endObject F a ≅ endObject id (T a))
      (s : List (TangleEnd κ)) (hS : I (endsObject F s)) (hS' : I (endsObject id (s.map T)))
      (X : endsObject F s ⟶ endsObject F s),
      t _ hS X = t _ hS' ((lineTurn ι s).inv ≫ X ≫ (lineTurn ι s).hom) := by
    intro T ι s hS hS' X
    rw [ht.cyclic hS' hS, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hmem : ∀ {s : List (TangleEnd κ)}, (∃ c ∈ s, I (F c.1)) →
      I (endsObject F s) ∧ ∀ {T : TangleEnd κ → TangleEnd C}, (∀ a, (T a).1 = F a.1) →
        I (endsObject id (s.map T)) ∧ ∃ c ∈ s.map T, I c.1 := by
    rintro s ⟨c, hc, hIc⟩
    have h' : ∀ {T : TangleEnd κ → TangleEnd C}, (∀ a, (T a).1 = F a.1) →
        I (endsObject id (s.map T)) ∧ ∃ c ∈ s.map T, I c.1 := fun {T} hT =>
      have h : ∃ c ∈ s.map T, I c.1 :=
        ⟨T c, List.mem_map_of_mem hc, by rw [hT]; exact hIc⟩
      ⟨hI.endsObject_mem h, h⟩
    exact ⟨hI.of_retract ⟨(lineTurn ι₀ s).hom, (lineTurn ι₀ s).inv, Iso.hom_inv_id _⟩
      (h' hfst₀).1, h'⟩
  have hu : ∀ T : TangleEnd κ → TangleEnd C, (L ++ R).map T = L.map T ++ ([] ++ R.map T) :=
    fun T => by simp
  have hv : ∀ T : TangleEnd κ → TangleEnd C,
      (L ++ (E ++ R)).map T = L.map T ++ (E.map T ++ R.map T) := fun T => by simp
  have hmid : ∀ {T : TangleEnd κ → TangleEnd C} (ι : ∀ a, endObject F a ≅ endObject id (T a))
      (g : endsObject id [] ⟶ endsObject id (E.map T)),
      (lineTurn ι (L ++ R)).hom ≫ eqToHom (congrArg (endsObject id) (hu T)) ≫
          padEnds id (L.map T) (R.map T) g ≫ eqToHom (congrArg (endsObject id) (hv T).symm) ≫
            (lineTurn ι (L ++ (E ++ R))).inv =
        padEndsLinear (k := k) (F := F) L R (s := []) (g ≫ (lineTurn ι E).inv) := by
    intro T ι g
    have h := padEnds_turned ι L R (s := []) (f := g ≫ (lineTurn ι E).inv) (f' := g)
      ((Category.id_comp g).trans ((Category.assoc _ _ _).trans
        ((congrArg (g ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id g))).symm)
    simp only [padEndsLinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← cancel_mono (lineTurn ι (L ++ (E ++ R))).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact h
  have hd₀' : IsPath [] (b.map (Slice.turned T₀)) (L.map T₀ ++ ([] ++ R.map T₀)) :=
    hu T₀ ▸ hb.turned hT₀
  have hd₀'' : IsPath (L.map T₀ ++ (E.map T₀ ++ R.map T₀)) (a.map (Slice.turned T₀)) [] :=
    hv T₀ ▸ ha.turned hT₀
  rcases exists_line_outside_middle hc hd₀' hd₀'' hd₀ (hw₀.whisker _ _) hx₀ with
    ⟨p', b₂', s', e, hp', hs⟩ | ⟨a₁', q', s', e, hq', ha₁', hs⟩
  · -- a line below the middle
    obtain ⟨p, b₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e
    obtain ⟨s, hp, hb₂⟩ := isPath_append_iff.1 hb
    obtain rfl := (hp.turned hT₀).tgt_unique hp'
    obtain ⟨c', hc', hIc⟩ := hs
    obtain ⟨c, hc₀, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨hS, hline⟩ := hmem ⟨c, hc₀, hfst₀ c ▸ hIc⟩
    refine ⟨(t _ hS) ∘ₗ (Linear.leftComp k _ (evalPath F (noCouponMap F) b₂ hb₂)) ∘ₗ
      (Linear.rightComp k _
        (evalPath F (noCouponMap F) a ha ≫ evalPath F (noCouponMap F) p hp)) ∘ₗ
      padEndsLinear L R (s := []), ?_⟩
    intro T hT hfst ι hι d w hw hd
    obtain ⟨hS', hs'⟩ := hline hfst
    have hpT := hp.turned hT
    have hb₂T : IsPath (s.map T) (b₂.map (Slice.turned T)) (L.map T ++ ([] ++ R.map T)) :=
      hu T ▸ hb₂.turned hT
    have haT : IsPath (L.map T ++ (E.map T ++ R.map T)) (a.map (Slice.turned T)) [] :=
      hv T ▸ ha.turned hT
    refine ⟨_, _, _, hpT, hb₂T.append ((hw.whisker _ _).append haT), hS', by simp [hd], hs', ?_⟩
    rw [evalPath_append id couponColour hb₂T ((hw.whisker _ _).append haT),
      evalPath_append id couponColour (hw.whisker _ _) haT,
      evalPath_whisker id couponColour _ _ hw,
      evalPath_turned_cast hι hb₂ rfl (hu T) hb₂T, evalPath_turned_cast hι ha (hv T) rfl haT,
      evalPath_turned_cast hι hp rfl rfl hpT]
    simp only [LinearMap.comp_apply, Linear.leftComp_apply, Linear.rightComp_apply, ← hmid ι]
    refine (hcyc ι s hS hS' _).trans (congrArg _ ?_)
    simp only [List.nil_append, tensorList_nil, Category.assoc, eqToHom_refl, Category.id_comp,
      lineTurn, Iso.refl_hom, Iso.refl_inv, Category.comp_id]
    erw [Category.comp_id]
    repeat erw [Category.assoc]
    erw [Category.id_comp, Category.id_comp]
  · -- a line above the middle
    obtain ⟨a₁, q, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e
    obtain ⟨s, ha₁, hq⟩ := isPath_append_iff.1 ha
    obtain rfl := (hv T₀ ▸ ha₁.turned hT₀).tgt_unique ha₁'
    obtain ⟨c', hc', hIc⟩ := hs
    obtain ⟨c, hc₀, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨hS, hline⟩ := hmem ⟨c, hc₀, hfst₀ c ▸ hIc⟩
    refine ⟨(t _ hS) ∘ₗ (Linear.leftComp k _
        (evalPath F (noCouponMap F) q hq ≫ evalPath F (noCouponMap F) b hb)) ∘ₗ
      (Linear.rightComp k _ (evalPath F (noCouponMap F) a₁ ha₁)) ∘ₗ
      padEndsLinear L R (s := []), ?_⟩
    intro T hT hfst ι hι d w hw hd
    obtain ⟨hS', hs'⟩ := hline hfst
    have hqT := hq.turned hT
    have hbT : IsPath [] (b.map (Slice.turned T)) (L.map T ++ ([] ++ R.map T)) :=
      hu T ▸ hb.turned hT
    have ha₁T : IsPath (L.map T ++ (E.map T ++ R.map T)) (a₁.map (Slice.turned T)) (s.map T) :=
      hv T ▸ ha₁.turned hT
    refine ⟨_, _, _, hbT.append ((hw.whisker _ _).append ha₁T), hqT, hS', by simp [hd], hs', ?_⟩
    rw [evalPath_append id couponColour hbT ((hw.whisker _ _).append ha₁T),
      evalPath_append id couponColour (hw.whisker _ _) ha₁T,
      evalPath_whisker id couponColour _ _ hw,
      evalPath_turned_cast hι hb rfl (hu T) hbT, evalPath_turned_cast hι ha₁ (hv T) rfl ha₁T,
      evalPath_turned_cast hι hq rfl rfl hqT]
    simp only [LinearMap.comp_apply, Linear.leftComp_apply, Linear.rightComp_apply, ← hmid ι]
    refine (hcyc ι s hS hS' _).trans (congrArg _ ?_)
    simp only [List.nil_append, tensorList_nil, Category.assoc, eqToHom_refl, Category.id_comp,
      lineTurn, Iso.refl_hom, Iso.refl_inv, Category.comp_id]
    erw [Category.comp_id]
    repeat erw [Category.assoc]
    erw [Category.id_comp, Category.id_comp]

end RenormalizedInvariant

end Canon
