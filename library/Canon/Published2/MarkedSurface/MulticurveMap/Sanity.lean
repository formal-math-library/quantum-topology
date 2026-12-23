import Canon.Published2.MarkedSurface.Iso
import Canon.Published2.MarkedSurface.MulticurveMap
import Canon.Published2.MarkedSurface.TransverseMulticurve.Sanity

/-!
# Tests for `Published2.TransverseMulticurve.map`

* The image has the images of the curves as curves, as many as before, and its drawing is the image
  of the drawing.
* The identity acts as the identity, a composite as the composite, and the inverse undoes the
  action; so the automorphisms of a marked surface act on its transverse multicurves.
* Unions have unions as images, and isotopic multicurves have isotopic images.
* Exchanging the two coordinates of a square with marked midpoints of the sides exchanges the two
  middle segments, which are different.
-/

namespace Published2.MulticurveMapSanity

noncomputable section

open Set Skein Skein.HomotopicMulticurves Skein.HomotopicMulticurvesSanity TransverseMulticurve
open TransverseMulticurveSanity
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Fact (Module.finrank ℝ E' = 2)]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S']
  [ChartedSpace H' S'] [IsManifold I' ∞ S'] {M' : Set S'}
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [Fact (Module.finrank ℝ E'' = 2)]
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {S'' : Type*} [TopologicalSpace S'']
  [ChartedSpace H'' S''] [IsManifold I'' ∞ S''] {M'' : Set S''}

/-- Transverse multicurves with the same curves are equal. -/
theorem eq_of_curves_eq {X Y : TransverseMulticurve I M} (h : X.curves = Y.curves) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

/-- **The curves of the image** are the curves `f ∘ c`, for the curves `c` of the multicurve. -/
theorem mem_curves_map (f : S ≃ₘ^∞⟮I, I'⟯ S') (hf : f '' M = M') (X : TransverseMulticurve I M)
    (d : MarkedCurve I' S' M') :
    d ∈ (map f hf X).curves ↔ ∃ c ∈ X.curves, d.toFun = f ∘ c.toFun := by
  refine Multiset.mem_map.trans (exists_congr fun c => and_congr_right fun _ => ?_)
  exact ⟨fun h => h ▸ rfl, fun h => (curve_eq_of_toFun_eq h).symm⟩

/-- The image has as many curves as the multicurve. -/
theorem card_curves_map (f : S ≃ₘ^∞⟮I, I'⟯ S') (hf : f '' M = M') (X : TransverseMulticurve I M) :
    (map f hf X).curves.card = X.curves.card :=
  Multiset.card_map _ _

/-- **The drawing of the image** is the image of the drawing. -/
theorem drawing_map (f : S ≃ₘ^∞⟮I, I'⟯ S') (hf : f '' M = M') (X : TransverseMulticurve I M) :
    (map f hf X).drawing = f '' X.drawing := by
  ext p
  simp only [drawing, mem_iUnion, exists_prop, mem_image, mem_range]
  constructor
  · rintro ⟨d, hd, t, rfl⟩
    obtain ⟨c, hc, h⟩ := (mem_curves_map f hf X d).1 hd
    exact ⟨c.toFun t, ⟨c, hc, t, rfl⟩, (congrFun h t).symm⟩
  · rintro ⟨_, ⟨c, hc, t, rfl⟩, rfl⟩
    exact ⟨mapCurve f hf c, Multiset.mem_map_of_mem _ hc, t, rfl⟩

/-- The identity acts as the identity. -/
theorem map_refl (X : TransverseMulticurve I M) :
    map (Diffeomorph.refl I S ∞) (image_id M) X = X :=
  eq_of_curves_eq ((Multiset.map_congr rfl fun _ _ => curve_eq_of_toFun_eq rfl).trans
    (Multiset.map_id' _))

/-- **A composite acts as the composite.** -/
theorem map_trans (f : S ≃ₘ^∞⟮I, I'⟯ S') (hf : f '' M = M') (g : S' ≃ₘ^∞⟮I', I''⟯ S'')
    (hg : g '' M' = M'') (hgf : f.trans g '' M = M'') (X : TransverseMulticurve I M) :
    map (f.trans g) hgf X = map g hg (map f hf X) :=
  eq_of_curves_eq ((Multiset.map_congr rfl fun _ _ => curve_eq_of_toFun_eq rfl).trans
    (Multiset.map_map (mapCurve g hg) (mapCurve f hf) X.curves).symm)

/-- The inverse undoes the action. -/
theorem map_symm_map (f : S ≃ₘ^∞⟮I, I'⟯ S') (hf : f '' M = M') (hf' : f.symm '' M' = M)
    (X : TransverseMulticurve I M) : map f.symm hf' (map f hf X) = X :=
  eq_of_curves_eq ((Multiset.map_map _ _ _).trans ((Multiset.map_congr rfl fun c _ =>
    curve_eq_of_toFun_eq (funext fun t => f.symm_apply_apply (c.toFun t))).trans
      (Multiset.map_id' _)))

/-- **The automorphisms of a marked surface act** on its transverse multicurves. -/
theorem map_iso_trans {o : Manifold.Orientation I S} (φ ψ : MarkedSurface.Iso o M o M)
    (X : TransverseMulticurve I M) :
    map (φ.trans ψ).toDiffeomorph (φ.trans ψ).image_eq X =
      map ψ.toDiffeomorph ψ.image_eq (map φ.toDiffeomorph φ.image_eq X) :=
  map_trans _ _ _ _ _ X

/-- **The image of a union** is the union of the images. -/
theorem isUnion_map_iff (f : S ≃ₘ^∞⟮I, I'⟯ S') (hf : f '' M = M')
    {X Y Z : TransverseMulticurve I M} :
    IsUnion (map f hf X) (map f hf Y) (map f hf Z) ↔ IsUnion X Y Z := by
  have hinj : Function.Injective (mapCurve f hf) := fun c d h =>
    curve_eq_of_toFun_eq (funext fun t => f.injective (congrFun (congrArg MarkedCurve.toFun h) t))
  exact ⟨fun h => Multiset.map_injective hinj (h.trans (Multiset.map_add _ _ _).symm),
    fun h => (congrArg _ h).trans (Multiset.map_add _ _ _)⟩

open Classical in
/-- **Isotopic multicurves have isotopic images.** -/
theorem isIsotopic_map (f : S ≃ₘ^∞⟮I, I'⟯ S') (hf : f '' M = M') {X Y : TransverseMulticurve I M}
    (h : X.IsIsotopic Y) : (map f hf X).IsIsotopic (map f hf Y) := by
  obtain ⟨e, F, hF, ht⟩ := h
  let a : X.curves ≃ (map f hf X).curves := X.curves.mapEquiv (mapCurve f hf)
  let b : Y.curves ≃ (map f hf Y).curves := Y.curves.mapEquiv (mapCurve f hf)
  have ha : ∀ x, (a x).1 = mapCurve f hf x.1 := X.curves.mapEquiv_apply _
  have hb : ∀ x, (b x).1 = mapCurve f hf x.1 := Y.curves.mapEquiv_apply _
  refine ⟨(a.symm.trans e).trans b, fun x s => mapCurve f hf (F (a.symm x) s), fun x => ?_,
    fun s => ?_⟩
  · obtain ⟨x, rfl⟩ := a.surjective x
    obtain ⟨⟨h₁, h₂, h₃⟩, h₀, h⟩ := hF x
    have hx : ((a.symm.trans e).trans b) (a x) = b (e x) := congrArg (b ∘ e) (a.symm_apply_apply x)
    beta_reduce
    rw [hx, hb, a.symm_apply_apply, ha, ← h₀]
    exact ⟨⟨h₁, f.contMDiff.comp_contMDiffOn h₂, fun hl s =>
      ⟨congrArg f (h₃ hl s).1, congrArg f (h₃ hl s).2⟩⟩, rfl,
      h.imp (congrArg (f ∘ ·)) (congrArg (f ∘ ·))⟩
  · have h : IsTransverseMulticurve ((Finset.univ.val.map fun x => F x s).map (mapCurve f hf)) :=
      (map f hf ⟨_, ht s⟩).transverse
    rw [← Multiset.map_univ_val_equiv a.symm, Multiset.map_map, Multiset.map_map] at h
    exact h

end General

section Square

open SquareArcModel MulticurveLinkSanity

attribute [local instance] fact_finrank_square

/-- The exchange of the two coordinates of the square permutes the midpoints of the sides. -/
theorem swap_image_sides : Diffeomorph.prodComm (𝓡∂ 1) (𝓡∂ 1) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) ∞ ''
    sides = sides := by
  ext ⟨x, y⟩
  simp only [Diffeomorph.coe_prodComm, image_swap_eq_preimage_swap, mem_preimage, sides,
    mem_insert_iff, mem_singleton_iff, Prod.swap_prod_mk, Prod.mk.injEq]
  tauto

/-- **An example.** The exchange of the two coordinates carries the horizontal middle segment to the
vertical one, which is another transverse multicurve. -/
theorem map_swap {X Y : TransverseMulticurve sqModel sides} (hX : X.curves = {middleArc true})
    (hY : Y.curves = {middleArc false}) :
    map (Diffeomorph.prodComm (𝓡∂ 1) (𝓡∂ 1) _ _ ∞) swap_image_sides X = Y ∧ X ≠ Y := by
  refine ⟨eq_of_curves_eq ?_, fun h => ?_⟩
  · have h : (map (Diffeomorph.prodComm (𝓡∂ 1) (𝓡∂ 1) _ _ ∞) swap_image_sides X).curves =
        {mapCurve _ swap_image_sides (middleArc true)} :=
      (congrArg _ hX).trans (Multiset.map_singleton _ _)
    rw [h, hY]
    exact congrArg _ (curve_eq_of_toFun_eq rfl)
  · have h' : middleArc true = middleArc false :=
      Multiset.singleton_inj.1 (hX.symm.trans ((congrArg curves h).trans hY))
    have h0 := congrArg (fun c : MarkedCurve sqModel Square sides => incl (c.toFun 0)) h'
    change incl (middle true 0) = incl (middle false 0) at h0
    rw [incl_middle _ (left_mem_Icc.2 zero_le_one), incl_middle _ (left_mem_Icc.2 zero_le_one)]
      at h0
    simp [direction] at h0

end Square

end

end Published2.MulticurveMapSanity
