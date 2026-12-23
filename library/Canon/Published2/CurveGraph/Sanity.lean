/-
Tests for the maps between curve graphs.
-/
import Canon.Published2.CurveGraph
import Canon.Surface.CurveGraph.Sanity
import Canon.Lemmas.Skein.Centre.PeripheralCentral
import Canon.Lemmas.Surface.PeripheralAroundLoop
import Canon.Lemmas.Surface.TorusSeparation

/-!
# Tests for the maps between curve graphs

The isomorphism of curve graphs induced by a homeomorphism of a surface to itself is that of
`Surface.curveGraphMap`, and the isomorphisms are compatible with composition.

The value of the forgetful map does not depend on the curve chosen in the class.  On a closed
surface every class has an image; for instance a meridian of the torus less a point goes to the same
meridian of the torus.
-/

namespace Published2.CurveGraph.Sanity

open Surface Set Topology

variable {S T U : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]

/-! ### Homeomorphisms -/

/-- The class of a curve goes to the class of its image. -/
theorem classEquiv_mk (e : S ≃ₜ T) {C : Set S} (hC : IsEssentialCurve C) :
    classEquiv e (.mk C hC) = .mk (e '' C) (hC.image e) :=
  rfl

/-- For a homeomorphism of a surface to itself the isomorphism is that of the library. -/
theorem iso_eq_curveGraphMap (e : S ≃ₜ S) : iso e = curveGraphMap S e :=
  rfl

/-- The isomorphisms are compatible with composition. -/
theorem iso_trans (e : S ≃ₜ T) (f : T ≃ₜ U) : iso (e.trans f) = (iso e).trans (iso f) := by
  refine RelIso.ext fun a => ?_
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  exact Subtype.ext (congrArg (Quot.mk _) (Subtype.ext (image_comp f e C)))

/-- Example: on the plane without `±1` and `±3` the reflection in the origin exchanges the class of
a circle around `1` and `3` with that of a circle around `-1` and `-3`. -/
theorem iso_negation :
    iso CurveGraphSanity.negation CurveGraphSanity.rightClass = CurveGraphSanity.leftClass :=
  CurveGraphSanity.curveGraphMap_negation

/-! ### Forgetting a puncture -/

/-- An isotopy of curves that avoid `z` is an isotopy of curves. -/
private theorem isotopicB_image_val {z : S} {C D : Set {x : S // x ≠ z}} (h : IsotopicB C D) :
    IsotopicB (Subtype.val '' C : Set S) (Subtype.val '' D) := by
  obtain ⟨F, hF, he, h0, h1⟩ := h
  let e := IsEmbedding.subtypeVal.homeomorphImage C
  refine ⟨fun p => F (p.1, e.symm p.2), by fun_prop, fun t =>
    IsEmbedding.subtypeVal.comp ((he t).comp e.symm.isEmbedding), fun x => ?_, ?_⟩
  · change (F (0, e.symm x) : S) = x
    rw [h0]
    exact congrArg Subtype.val (e.apply_symm_apply x)
  · rw [← h1, ← range_comp]
    exact e.symm.surjective.range_comp fun x => (F (1, x) : S)

/-- The forgetful map sends the class of any curve that stays essential to the class of this
curve. -/
theorem forget_eq {z : S} {C : Set {x : S // x ≠ z}} (hC : IsEssentialCurve C)
    (h : IsEssentialCurve (Subtype.val '' C : Set S)) :
    forget z ⟨.mk C hC, C, ⟨hC, rfl⟩, h⟩ = .mk (Subtype.val '' C) h := by
  refine (CurveGraphSanity.mk_eq_mk_iff _ _).2 (isotopicB_image_val ?_)
  generalize_proofs h1
  obtain ⟨hD, h2⟩ := h1.choose_spec.1
  exact (CurveGraphSanity.mk_eq_mk_iff _ _).1 h2

/-- On a closed surface the curves that are essential and avoid `z` are the essential curves of the
surface less `z`.  So the forgetful map is defined for all classes. -/
theorem isEssentialCurve_image_val_iff [CompactSpace S] [T2Space S] {z : S}
    {C : Set {x : S // x ≠ z}} : IsEssentialCurve (Subtype.val '' C) ↔ IsEssentialCurve C := by
  have hd : BoundsDisk C ↔ ∃ f : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' C ∧ range f ⊆ {x | x ≠ z} := boundsDisk_subtype_iff
  have hr : (range (Subtype.val : {x : S // x ≠ z} → S))ᶜ = {z} := by
    ext x
    simp
  constructor
  · rintro ⟨⟨γ, hγ, hγC⟩, h1, -⟩
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · have hz : ∀ t, γ t ≠ z := fun t h => by
        obtain ⟨x, -, hx⟩ := hγC ▸ mem_range_self t
        exact x.2 (hx.trans h)
      refine ⟨fun t => ⟨γ t, hz t⟩, hγ.codRestrict _ hz, ?_⟩
      refine Subtype.val_injective.image_injective ?_
      rw [← hγC, ← range_comp]
      rfl
    · obtain ⟨f, hf, hfC, -⟩ := hd.1 h
      exact h1 ⟨f, hf, hfC⟩
    · obtain ⟨v, -, -, f, hf, hfC, -⟩ := h.exists_isPeripheralLoopAround
        (isOpen_ne (x := z)).isOpenEmbedding_subtypeVal (hr ▸ finite_singleton z)
      exact h1 ⟨f, hf, hfC⟩
  · rintro ⟨⟨γ, hγ, rfl⟩, h1, h2⟩
    refine ⟨⟨_, IsEmbedding.subtypeVal.comp hγ, range_comp _ _⟩, fun ⟨f, hf, hfC⟩ => ?_,
      not_isPeripheralLoop_of_compactSpace _⟩
    by_cases hz : z ∈ range f
    · refine h2 (IsPeripheralLoopAround.isPeripheralLoop IsEmbedding.subtypeVal (v := z) ?_)
      rw [isPeripheralLoopAround_iff, hr]
      refine ⟨?_, f, hf, hfC, inter_eq_right.2 (singleton_subset_iff.2 hz)⟩
      rintro ⟨x, -, hx⟩
      exact x.2 hx
    · exact h1 (hd.2 ⟨f, hf, hfC, fun x hx h => hz (h ▸ hx)⟩)

/-- On a closed surface the class of every essential curve that avoids `z` is a value. -/
theorem exists_forget_eq [CompactSpace S] [T2Space S] {z : S} {C : Set S} (hC : IsEssentialCurve C)
    (hz : z ∉ C) : ∃ a, forget z a = .mk C hC := by
  obtain ⟨D, rfl⟩ : ∃ D : Set {x : S // x ≠ z}, Subtype.val '' D = C :=
    ⟨Subtype.val ⁻¹' C, image_preimage_eq_of_subset fun x hx => ⟨⟨x, fun h => hz (h ▸ hx)⟩, rfl⟩⟩
  exact ⟨_, forget_eq (isEssentialCurve_image_val_iff.1 hC) hC⟩

/-- Example: a meridian of the torus is essential. -/
theorem isEssentialCurve_torus_meridian : IsEssentialCurve {p : Circle × Circle | p.2 = 1} :=
  ⟨⟨fun t => (t, 1), isEmbedding_prodMkLeft 1, by ext ⟨a, b⟩; simp [eq_comm]⟩,
    fun h => h.not_isPreconnected_compl_torus isConnected_compl_torus_meridian.isPreconnected,
    not_isPeripheralLoop_of_compactSpace _⟩

/-- Example: the class of this meridian is the value at a class of the torus less a point. -/
theorem exists_forget_eq_torus_meridian :
    ∃ a, forget ((1, -1) : Circle × Circle) a = .mk _ isEssentialCurve_torus_meridian :=
  exists_forget_eq _ fun h => by
    have h1 : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg _ h
    norm_num at h1

end Published2.CurveGraph.Sanity
