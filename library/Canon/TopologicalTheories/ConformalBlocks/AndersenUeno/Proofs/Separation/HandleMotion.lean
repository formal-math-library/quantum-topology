/-
A family of discs moved along a glueing map to given glueing discs.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Dictionary.Gluing
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.HandleUnique.Lift
import Canon.Lemmas.Bordism.MarkedDiffeo
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.HandleTransport
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.DiscChange
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.DiscDiffeomorph

/-!
# Discs moved along a glueing map

The stages of a motion along a glueing map are diffeomorphisms of the marked surface.  Every
family of discs which fits a glueing is carried by one from a family with given glueing discs,
and then the lift of the motion carries the gluing map of one family to that of the other.

## Main results

* `FarTopology.ConformalBlocks.Skein.IsGlueingMotion.exists_stages`: the stages.
* `FarTopology.ConformalBlocks.Skein.exists_movedFamily`: the moved family.
* `FarTopology.ConformalBlocks.Skein.IsGlueingMotion.lift_gluingMap`: the gluing maps.
-/

open BordismB BordismB.MarkedSurface Filter Function Metric Set
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

/-- The plane of the charts of a surface. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {D D₀ : DiscFamily S} {D' D₀' : DiscFamily S'}
  {H : ℝ → S.surface.carrier → S.surface.carrier}

namespace IsGlueingMotion

/-- A motion fixes the marked points. -/
theorem apply_point (h : IsGlueingMotion c H) (t : ℝ) (x : S.points) : H t x = x := by
  by_cases hp : x = p
  · exact hp ▸ h.apply_left t
  by_cases hq : x = q
  · exact hq ▸ h.apply_right t
  exact (h.eventually_fix x hp hq).self_of_nhds t

/-- A motion keeps the rays of all marked points. -/
theorem exists_pos_pushAt (h : IsGlueingMotion c H) (hc : S.IsGlueingMap p q c) (t : ℝ)
    (x : S.points) {v : E₂} (hv : v ≠ 0) (he : rayOfNeZero ℝ (M := E₂) v hv = S.ray x) :
    ∃ a : ℝ, 0 < a ∧ pushAt (H t) x v = a • v := by
  obtain ⟨K, hK, hinv⟩ := h.exists_symm
  have hne : pushAt (H t) x v ≠ 0 := fun h0 => hv (by
    have e := pushAt_leftInverse (h.contMDiff_stage t) (hK.contMDiff_stage t) (h.apply_point t x)
      (fun y => (hinv t y).1) v
    rw [h0, map_zero] at e
    exact e.symm)
  suffices hs : SameRay ℝ (pushAt (H t) x v) v from hs.exists_pos_right hne hv
  by_cases hp : x = p
  · subst hp
    exact h.sameRay_left t v hv he
  by_cases hq : x = q
  · subst hq
    obtain ⟨-, A, -, -, hray⟩ := hc
    generalize hu : S.ray p = u at hray
    induction u using Module.Ray.ind with
    | h w hw =>
      obtain ⟨hw', hv', e⟩ := h.map_glueing t w v hw hv (hray.trans he.symm)
      refine (ray_eq_iff hv' hv).1 (e.symm.trans ((congrArg c ?_).trans (hray.trans he.symm)))
      exact (ray_eq_iff hw' hw).2 (h.sameRay_left t w hw hu.symm)
  have e : H t =ᶠ[𝓝 (x : S.surface.carrier)] id :=
    (h.eventually_fix x hp hq).mono fun y hy => hy t
  rw [pushAt, e.mfderiv_eq, mfderiv_id]
  exact SameRay.refl _

/-- **The stages of a motion** are diffeomorphisms of the marked surface. -/
theorem exists_stages (h : IsGlueingMotion c H) (hc : S.IsGlueingMap p q c) :
    ∃ Φ : ℝ → Morphism.MarkedDiffeo S S, ∀ t x, (Φ t).1 x = H t x := by
  obtain ⟨K, hK, hinv⟩ := h.exists_symm
  let Φ : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier := fun t =>
    { toFun := H t
      invFun := K t
      left_inv := fun x => (hinv t x).1
      right_inv := fun x => (hinv t x).2
      contMDiff_toFun := h.contMDiff_stage t
      contMDiff_invFun := hK.contMDiff_stage t }
  refine ⟨fun t => ⟨Φ t, ?_, ?_, fun x hx => ?_⟩, fun t x => rfl⟩
  · refine BordismPresentation.ModularFunctor.preserves_of_path
      (b := Homeomorph.refl S.surface.carrier) (Manifold.Orientation.homeomorphPreserves_id _)
      ⟨fun a => H ((a.1 : ℝ) * t) a.2, h.contMDiff.continuous.comp
        (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
          continuous_snd)⟩ (fun s => ?_) (fun x => ?_) fun x => ?_
    · exact bijective_iff_has_inverse.2
        ⟨K ((s : ℝ) * t), fun x => (hinv _ x).1, fun x => (hinv _ x).2⟩
    · show H (((0 : I) : ℝ) * t) x = x
      rw [Set.Icc.coe_zero, zero_mul, h.zero]
    · show H (((1 : I) : ℝ) * t) x = H t x
      rw [Set.Icc.coe_one, one_mul]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show H t x ∈ S.points
      rw [h.apply_point t ⟨x, hx⟩]
      exact hx
    · exact fun hy => ⟨y, hy, h.apply_point t ⟨y, hy⟩⟩
  · rw [show (⟨Φ t x, hx⟩ : S.points) = x from Subtype.ext (h.apply_point t x)]
    generalize hu : S.ray x = u
    induction u using Module.Ray.ind with
    | h v hv =>
      obtain ⟨a, ha, e⟩ := h.exists_pos_pushAt hc t x hv hu.symm
      rw [Module.Ray.map_apply]
      refine (ray_eq_iff _ _).2 ?_
      show SameRay ℝ (v : E₂) (pushAt (H t) x v)
      rw [e]
      exact (SameRay.refl (R := ℝ) (v : E₂)).pos_smul_right ha

/-- On the seam and off it the lift carries the gluing map of a family of discs to that of the
family carried by the motion. -/
theorem lift_gluingMap (hH : IsGlueingMotion c H) (hD₀ : IsGlueingDiscs c (D₀.disc p) (D₀.disc q))
    (hD : IsGlueingDiscs c (D.disc p) (D.disc q))
    (hdisc : ∀ x z, H 1 (D₀.disc x z) = D.disc x z) {x : S.surface.carrier}
    (hx : x ∉ D₀.disc p '' ball 0 1 ∪ D₀.disc q '' ball 0 1) :
    hH.lift G 1 (G.gluingMap (D₀.disc p) (D₀.disc q) x) =
      G.gluingMap (D.disc p) (D.disc q) (H 1 x) := by
  obtain ⟨K, -, hinv⟩ := hH.exists_symm
  have hinj : Injective (H 1) := LeftInverse.injective (g := K 1) fun y => (hinv 1 y).1
  have hseam : ∀ w ∈ Metric.sphere (0 : ℂ) 1,
      hH.lift G 1 (G.seamPoint (D₀.disc p) w) = G.seamPoint (D.disc p) w := by
    intro w hw
    have hw0 : w ≠ 0 := ne_of_mem_sphere hw one_ne_zero
    rw [Glueing.seamPoint_eq hD₀.1 hw0, Glueing.seamPoint_eq hD.1 hw0]
    obtain ⟨hv', e⟩ := hH.lift_seam G 1 (Glueing.discDiff_ne_zero hD₀.1 hw0)
    refine e.trans (congrArg G.seam ?_)
    congr 1
    have e₁ := mfderiv_comp_apply (0 : ℂ) (g := H 1) (f := D₀.disc p)
      ((hH.contMDiff_stage 1).mdifferentiableAt (by simp))
      ((hD₀.1.2.1 0).mdifferentiableAt (by simp)) w
    rw [show H 1 ∘ D₀.disc p = D.disc p from funext (hdisc p), hD₀.1.1] at e₁
    exact e₁.symm
  rcases Glueing.gluingMap_cases (G := G) hD₀ hx with
    ⟨w, hw, rfl, e⟩ | ⟨w, hw, rfl, e⟩ | hx'
  · rw [e, hdisc, Glueing.gluingMap_left hD hw, hseam w hw]
  · rw [e, hdisc, Glueing.gluingMap_right hD hw, hseam _ (Glueing.conj_mem_sphere hw)]
  obtain ⟨h₁, e₁⟩ := Glueing.gluingMap_spec (G := G) hD₀ hx'
  obtain ⟨h₂, e₂⟩ := hH.lift_of_notMem G 1 h₁
  have himage : ∀ (r : S.points) (s : Set ℂ), D.disc r '' s = H 1 '' (D₀.disc r '' s) :=
    fun r s => by rw [image_image]; exact image_congr fun z _ => (hdisc r z).symm
  refine (Glueing.gluingMap_eq_of_collapse_eq hD ?_ h₂ ?_).symm
  · rw [himage, himage, ← image_union]
    exact fun hm => hx' (hinj.mem_set_image.1 hm)
  rw [e₂, e₁]
  have hrange : ∀ r : S.points, x ∉ range (D₀.disc r) → H 1 x ∉ range (D.disc r) :=
    fun r hr ⟨z, hz⟩ => hr ⟨z, hinj ((hdisc r z).trans hz)⟩
  rcases shrinkMap_cases hD₀.1.2.2.1 hD₀.2.1.2.2.1 hD₀.2.2.1 x with
    ⟨w, rfl, e'⟩ | ⟨w, rfl, e'⟩ | ⟨hp, hq, e'⟩
  · rw [e', hdisc, hdisc, shrinkMap_left hD.1.2.2.1]
  · rw [e', hdisc, hdisc, shrinkMap_right hD.2.1.2.2.1 hD.2.2.1]
  · rw [e', shrinkMap_of_far hD.1.2.2.1 hD.2.1.2.2.1 fun hm => hm.elim
      (fun hm => hrange p hp (image_subset_range _ _ hm))
      fun hm => hrange q hq (image_subset_range _ _ hm)]

/-- The lifted motion is constant near the marked points of the glued surface. -/
theorem exists_lift_fixed (hH : IsGlueingMotion c H) (G : S.Glueing p q c S') :
    ∃ U : Set S'.surface.carrier, IsOpen U ∧ (∀ y : S'.points, (y : S'.surface.carrier) ∈ U) ∧
      ∀ t, ∀ y ∈ U, hH.lift G t y = y := by
  refine ⟨(range G.seam)ᶜ ∩ G.collapse ⁻¹' interior {a | ∀ t, H t a = a}, ?_, fun y => ?_,
    fun t y hy => ?_⟩
  · exact G.contMDiffOn_collapse.continuousOn.isOpen_inter_preimage
      G.isClosed_range_seam.isOpen_compl isOpen_interior
  · obtain ⟨hp, hq⟩ := IsGlueingFamily.keep_ne (G := G) y
    exact ⟨((G.mem_points_iff _).1 y.2).1,
      mem_interior_iff_mem_nhds.2 (hH.eventually_fix _ hp hq)⟩
  · obtain ⟨hys, e⟩ := hH.lift_of_notMem G t hy.1
    exact G.bijOn_collapse.injOn hys hy.1 (e.trans (interior_subset hy.2 t))

end IsGlueingMotion

/-- **A family with given glueing discs on the closed discs of radius `2`**, which a motion along
the glueing map carries onto a given family. -/
theorem exists_movedFamily (hD : IsGlueingFamily G D D') {P Q : ℂ → S.surface.carrier}
    (h : IsGlueingDiscs c P Q) :
    ∃ (D₀ : DiscFamily S) (D₀' : DiscFamily S') (H : ℝ → S.surface.carrier → S.surface.carrier)
      (hH : IsGlueingMotion c H), IsGlueingFamily G D₀ D₀' ∧
        (∀ z ∈ closedBall (0 : ℂ) 2, D₀.disc p z = P z ∧ D₀.disc q z = Q z) ∧
        (∀ x z, H 1 (D₀.disc x z) = D.disc x z) ∧
        ∀ y z, hH.lift G 1 (D₀'.disc y z) = D'.disc y z := by
  obtain ⟨H, hH, hH2⟩ := exists_glueingMotion h hD.discs
  obtain ⟨K, hK, hinv⟩ := hH.exists_symm
  obtain ⟨Φ, hΦ⟩ := hK.exists_stages G.isGlueingMap
  have hinj : Injective (K 1) := LeftInverse.injective (g := H 1) fun y => (hinv 1 y).2
  have himage : ∀ (x : S.points) (s : Set ℂ),
      (Φ 1).1 ∘ D.disc x '' s = K 1 '' (D.disc x '' s) := fun x s => by
    rw [← image_comp]; exact image_congr fun z _ => hΦ 1 _
  let D₀ : DiscFamily S := ⟨fun x => (Φ 1).1 ∘ D.disc x,
    fun x => (D.isMarkedDisc x).comp_markedDiffeo (Φ 1) ((hΦ 1 _).trans (hK.apply_point 1 x)),
    fun x y hxy => (disjoint_image_of_injective hinj (D.disjoint hxy)).mono (himage x _).le
      (himage y _).le⟩
  obtain ⟨D₀', hD₀'⟩ := exists_liftFamily G D₀
  have hdisc : ∀ x z, H 1 (D₀.disc x z) = D.disc x z := fun x z => by
    show H 1 ((Φ 1).1 (D.disc x z)) = _
    rw [hΦ, (hinv 1 _).2]
  have hpush : ∀ (x : S.points) (z : ℂ),
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D₀.disc x) 0 z : E₂) =
        pushAt (K 1) x (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D.disc x) 0 z) := fun x z => by
    refine ((D.isMarkedDisc x).mfderiv_comp_markedDiffeo (Φ 1) z).trans ?_
    rw [show (⇑(Φ 1).1 : S.surface.carrier → S.surface.carrier) = K 1 from funext (hΦ 1)]
    rfl
  have hD₀ : IsGlueingFamily G D₀ D₀' := by
    refine ⟨⟨D₀.isMarkedDisc p, D₀.isMarkedDisc q, ?_, fun z hP hQ => ?_⟩, fun x hp hq => ?_,
      hD₀'⟩
    · rw [← image_univ, ← image_univ, himage, himage, image_univ, image_univ]
      exact disjoint_image_of_injective hinj hD.discs.2.2.1
    · have hP₀ : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D.disc p) 0 z : E₂) ≠ 0 := fun h0 =>
        hP ((hpush p z).trans ((congrArg _ h0).trans (map_zero _)))
      have hQ₀ : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D.disc q) 0 (starRingEnd ℂ z) : E₂) ≠ 0 := fun h0 =>
        hQ ((hpush q _).trans ((congrArg _ h0).trans (map_zero _)))
      obtain ⟨hv, hw, e⟩ := hK.map_glueing 1 _ _ hP₀ hQ₀ (hD.discs.2.2.2 z hP₀ hQ₀)
      refine ((congrArg c ?_).trans e).trans ?_ <;> congr 1
      exacts [hpush p z, (hpush q _).symm]
    · rw [himage, himage, himage, ← image_union]
      exact disjoint_image_of_injective hinj (hD.far x hp hq)
  refine ⟨D₀, D₀', H, hH, hD₀, fun z hz => ?_, hdisc, fun y z => ?_⟩
  · obtain ⟨e₁, e₂⟩ := hH2 z hz
    constructor <;> refine (hΦ 1 _).trans ?_
    · rw [← e₁, (hinv 1 _).1]
    · rw [← e₂, (hinv 1 _).1]
  · obtain ⟨e₁, h₁⟩ := hD₀' y z
    obtain ⟨h₂, e₂⟩ := hH.lift_of_notMem G 1 h₁
    refine G.bijOn_collapse.injOn h₂ (hD.lift y z).2 ?_
    rw [e₂, e₁, hdisc, (hD.lift y z).1]

end FarTopology.ConformalBlocks.Skein

end
