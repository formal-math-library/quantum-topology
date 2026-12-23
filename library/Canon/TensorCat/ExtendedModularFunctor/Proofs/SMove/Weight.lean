/-
The Lagrangian subspaces and the weights of the morphisms of an S-move.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Lines
import Canon.Lemmas.FurtherTheory.SMoveTorus.Shear
import Canon.Lemmas.LinearAlgebra.MaslovEquiv
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Moves
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.Change
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Torus.Quarter
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Twist.Unique

/-!
# The weights of an S-move

On the torus of an S-move the Lagrangian subspace is that of the classes which vanish on the
glued circle.  The twist along that circle keeps it, the quarter turn takes it to the classes
vanishing on the segment and back, and the twist along the segment takes it to the line of
`dx - dy`.  Hence the weights: the word of twists `(ta tb ta)` of weight zero stays of weight
zero, and conjugating the twist along the glued circle by the quarter turn gives the twist along
the segment with the weight one.

## Main results

* `BordismPresentation.ModularFunctor.lagrangian_eq_classesVanishingOn`.
* `BordismPresentation.ModularFunctor.twistWord_eq_comp`: the word is `A ∘ B ∘ A`, of weight zero.
* `BordismPresentation.ModularFunctor.quarter_comp_twist`: `X ∘ A = (B, 1) ∘ X`.
* `BordismPresentation.ModularFunctor.halfTurn_comp_twist`: `X² ∘ A = A ∘ X²`.
-/

open scoped Manifold ContDiff
open Set Metric AlgebraicTopology
open BordismB BordismB.ParametrizedSurface Manifold.FlatTorus

noncomputable section

namespace BordismPresentation.ModularFunctor

section General

variable {S T U : ParametrizedSurface}

/-- A morphism moves subspaces as any homeomorphism of its class. -/
theorem push_eq_comap {f : Morphism S T} {h : S.surface.carrier ≃ₜ T.surface.carrier}
    (hf : f.IsRepresentedBy h)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)) :
    f.push L = L.comap (singularCohomologyB.map ℝ ℝ 1
      (h : C(S.surface.carrier, T.surface.carrier))) := by
  obtain ⟨hh, hc⟩ := hf
  rw [Morphism.push, ← hc]

/-- Morphisms carry the classes which vanish on a curve as they carry the curve. -/
theorem push_classesVanishingOn {f : Morphism S T}
    {h : S.surface.carrier ≃ₜ T.surface.carrier} (hf : f.IsRepresentedBy h)
    (c : Set S.surface.carrier) :
    f.push (classesVanishingOn c) = classesVanishingOn (h '' c) := by
  rw [push_eq_comap hf, comap_classesVanishingOn]

/-- A composite is represented by the composite. -/
theorem isRepresentedBy_comp {f : Morphism S T} {g : Morphism T U}
    {h : S.surface.carrier ≃ₜ T.surface.carrier} {k : T.surface.carrier ≃ₜ U.surface.carrier}
    (hf : f.IsRepresentedBy h) (hg : g.IsRepresentedBy k) :
    (g.comp f).IsRepresentedBy (h.trans k) := by
  obtain ⟨hh, hc⟩ := hf
  obtain ⟨hk, hc'⟩ := hg
  refine ⟨hh.trans hk, ?_⟩
  show _ = Morphism.compClass g f
  rw [Morphism.compClass, ← hc, ← hc']
  rfl

/-- A composite moves subspaces as the two morphisms one after the other. -/
theorem push_comp (g : Morphism T U) (f : Morphism S T)
    (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)) :
    (g.comp f).push L = g.push (f.push L) := by
  obtain ⟨⟨h, hh⟩, hc⟩ := Quot.exists_rep f.isotopyClass
  obtain ⟨⟨k, hk⟩, hc'⟩ := Quot.exists_rep g.isotopyClass
  rw [push_eq_comap (isRepresentedBy_comp ⟨hh, hc⟩ ⟨hk, hc'⟩), push_eq_comap ⟨hk, hc'⟩,
    push_eq_comap ⟨hh, hc⟩, ← Submodule.comap_comp, ← singularCohomologyB.map_comp]
  rfl

/-- A twist fixes the discs. -/
theorem twist_apply_disc {c : Set T.surface.carrier} {t : T.surface.carrier ≃ₜ T.surface.carrier}
    (ht : T.IsTwistAlong c t) (i : T.index) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    t (T.disc i z) = T.disc i z := by
  obtain ⟨φ, -, -, -, hmaps, -, -, hout⟩ := ht
  refine hout _ ?_
  rintro ⟨w, hw, he⟩
  exact hmaps hw (mem_iUnion.2 ⟨i, z, hz, he.symm⟩)

/-- A twist carries its curve onto itself. -/
theorem twist_image {c : Set T.surface.carrier} {t : T.surface.carrier ≃ₜ T.surface.carrier}
    (ht : T.IsTwistAlong c t) : t '' c = c := by
  obtain ⟨φ, -, -, -, -, rfl, hturn, -⟩ := ht
  have hmem : ∀ z ∈ sphere (0 : ℂ) (3 / 2), z ∈ closedBall (0 : ℂ) 2 \ ball 0 1 := fun z hz => by
    simp only [mem_sphere_zero_iff_norm] at hz
    simp [hz]
    norm_num
  have hval : ∀ z ∈ sphere (0 : ℂ) (3 / 2), t (φ z) = φ (-z) := fun z hz => by
    rw [hturn z (hmem z hz)]
    congr 1
    simp only [mem_sphere_zero_iff_norm] at hz
    rw [Surface.Planar.turn, sub_zero, zero_add, hz, Surface.Planar.profile,
      show (2 * Real.pi * max 0 (min 1 ((2 - 3 / 2) / (2 - 1))) : ℝ) = Real.pi by norm_num; ring,
      Complex.exp_pi_mul_I, mul_neg_one]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨-z, by simpa using hz, (hval z hz).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨φ (-z), ⟨-z, by simpa using hz, rfl⟩, by rw [hval _ (by simpa using hz), neg_neg]⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)

/-- The index vanishes when the outer subspaces are one isotropic subspace. -/
theorem maslovIndexB_outer [FiniteDimensional ℝ V] {L M : Submodule ℝ V}
    (hL : ∀ a ∈ L, ∀ b ∈ L, B a b = 0) :
    B.maslovIndexB L M L = 0 := by
  have h : LinearMap.BilinForm.maslovForm B L M L = 0 := by
    ext ⟨⟨a, b⟩, hab⟩
    have hab' := hab
    simp only [LinearMap.BilinForm.maslovDomain, Submodule.mem_inf, Submodule.mem_prod,
      Submodule.mem_comap, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply] at hab'
    simpa [LinearMap.BilinForm.maslovForm] using
      hL b (by simpa using L.sub_mem hab'.2 hab'.1.1) _ hab'.2
  change Goeritz.sig (LinearMap.BilinForm.maslovForm B L M L) = 0
  rw [h, Goeritz.sig_zero]

/-- The index vanishes when the first two subspaces are one isotropic subspace. -/
theorem maslovIndexB_left {L M : Submodule ℝ V} (hM : ∀ a ∈ M, ∀ b ∈ M, B a b = 0) :
    B.maslovIndexB M M L = 0 :=
  B.maslovIndexB_eq_zero_of_forall_mem hM fun _ hx _ _ _ => hx

end General

/-- The two descriptions of a coordinate line. -/
theorem range_proj_eq_coordinateLine :
    (range fun y : ℝ => proj (pt (1 / 2) y)) = coordinateLine 0 ∧
      (range fun x : ℝ => proj (pt x (1 / 2))) = coordinateLine 1 := by
  constructor <;> refine subset_antisymm (range_subset_iff.2 fun _ => rfl) fun q hq => ?_
  · obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (q 1)
    refine ⟨y, funext fun i => ?_⟩
    fin_cases i
    exacts [hq.symm, hy]
  · obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (q 0)
    refine ⟨x, funext fun i => ?_⟩
    fin_cases i
    exacts [hx, hq.symm]

section Torus

variable {S T : ParametrizedSurface} {P : StandardSphere S 3}
  {G : Gluing S (P.order 1) (P.order 2) T} {ι : T.surface.carrier ≃ₜ Manifold.FlatTorus 2}

/-- The pull-back along a chart. -/
def chartPull (ι : T.surface.carrier ≃ₜ Manifold.FlatTorus 2) :
    singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1 ≃ₗ[ℝ]
      singularCohomologyB ℝ T.surface.carrier ℝ 1 :=
  singularCohomologyB.equivOfHomotopyEquiv ℝ ℝ 1 ι.toHomotopyEquiv

/-- The classes vanishing on a curve, read in the chart. -/
theorem map_chartPull_classesVanishingOn (c : Set T.surface.carrier) :
    (classesVanishingOn (ι '' c)).map (chartPull ι).toLinearMap = classesVanishingOn c := by
  rw [← comap_classesVanishingOn]
  exact Submodule.map_comap_eq_of_surjective (chartPull ι).surjective _

variable (hc : IsTorusChart P G ι)
include hc

/-- The classes vanishing on the glued circle are the line of `dx`. -/
theorem classesVanishingOn_seamCurve :
    classesVanishingOn (seamCurve P G) =
      (ℝ ∙ windingClassOne ℝ).map (chartPull ι).toLinearMap := by
  rw [← classesVanishingOn_line_zero, ← range_proj_eq_coordinateLine.1, ← hc.image_seamCurve,
    map_chartPull_classesVanishingOn]

/-- The classes vanishing on the segment are the line of `dy`. -/
theorem classesVanishingOn_segmentCurve :
    classesVanishingOn (segmentCurve P G) =
      (ℝ ∙ windingClassTwo ℝ).map (chartPull ι).toLinearMap := by
  rw [← classesVanishingOn_line_one, ← range_proj_eq_coordinateLine.2, ← hc.image_segmentCurve,
    map_chartPull_classesVanishingOn]

/-- The form of the surface read in the chart is the period form. -/
theorem form_chartPull (a b : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) :
    T.form (chartPull ι a) (chartPull ι b) = periodForm ℝ a b := by
  obtain ⟨d, H, hbij, h0, h1, -⟩ := exists_diffeomorph_path (M := T.surface) (N := flatTorus) ι
    isCompact_empty fun x hx => absurd hx (notMem_empty x)
  have he : singularCohomologyB.map ℝ ℝ 1
      (ι : C(T.surface.carrier, Manifold.FlatTorus 2)) =
      singularCohomologyB.map ℝ ℝ 1 ⟨d, d.continuous⟩ :=
    singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 ⟨⟨H, fun x => h0 x, fun x => h1 x⟩⟩
  show T.form (singularCohomologyB.map ℝ ℝ 1 (ι : C(T.surface.carrier, Manifold.FlatTorus 2)) a)
    (singularCohomologyB.map ℝ ℝ 1 (ι : C(T.surface.carrier, Manifold.FlatTorus 2)) b) = _
  rw [he]
  exact T.isLagrangian.choose_spec.1.apply_map_map (k := 1)
    (isIntersectionForm_flatTorus_periodForm ℝ) d
    (preserves_of_path hc.preserves H hbij h0 h1) a b

/-- The index of three subspaces read in the chart. -/
theorem maslovIndexB_chartPull
    (L₁ L₂ L₃ : Submodule ℝ (singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)) :
    T.form.maslovIndexB (L₁.map (chartPull ι).toLinearMap) (L₂.map (chartPull ι).toLinearMap)
      (L₃.map (chartPull ι).toLinearMap) = (periodForm ℝ).maslovIndexB L₁ L₂ L₃ := by
  rw [← LinearMap.BilinForm.maslovIndexB_compl₁₂ T.form (chartPull ι).toLinearMap
    (chartPull ι).bijective]
  congr 1
  exact LinearMap.ext fun a => LinearMap.ext fun b => form_chartPull hc a b

/-- **The Lagrangian subspace of the glued surface** is that of the classes which vanish on the
glued circle. -/
theorem lagrangian_eq_classesVanishingOn : T.lagrangian = classesVanishingOn (seamCurve P G) := by
  have hle : T.lagrangian ≤ classesVanishingOn (seamCurve P G) := by
    rw [G.lagrangian_eq]
    rintro _ ⟨v, -, rfl⟩
    have hmem : ∀ w ∈ sphere (0 : ℂ) 1, S.disc (P.order 1) w ∈ S.body := fun w hw hmem => by
      obtain ⟨i, u, hu, he⟩ := mem_iUnion.1 hmem
      have hw' := sphere_subset_closedBall hw
      obtain rfl : i = P.order 1 := by
        by_contra hne
        exact disjoint_left.1 (S.disjoint_disc hne) ⟨u, ball_subset_closedBall hu, he⟩ ⟨w, hw', rfl⟩
      rw [S.injOn_disc _ (ball_subset_closedBall hu) hw' he, mem_ball_zero_iff] at hu
      simp [mem_sphere_zero_iff_norm.1 hw] at hu
    have hconst : G.collapse.comp (subsetIncl (seamCurve P G)) =
        ContinuousMap.const _ (S.pinch _ _ (S.disc (P.order 1) 0)) := by
      refine ContinuousMap.ext fun ⟨x, hx⟩ => ?_
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hx
      refine (G.collapse_toFun _ (hmem w hw)).trans (Quot.sound ⟨?_, ?_⟩)
      · exact Or.inl ⟨w, sphere_subset_closedBall hw, rfl⟩
      · exact Or.inl ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    rw [classesVanishingOn, LinearMap.mem_ker, ← LinearMap.comp_apply,
      ← singularCohomologyB.map_comp, hconst, singularCohomologyB.map_const ℝ ℝ one_ne_zero,
      LinearMap.zero_apply]
  refine le_antisymm hle ?_
  rw [classesVanishingOn_seamCurve hc, Submodule.map_span, image_singleton] at hle ⊢
  by_cases hbot : T.lagrangian = ⊥
  · exfalso
    set u := chartPull ι (windingClassOne ℝ)
    have hiso : ∀ a ∈ (ℝ ∙ u), ∀ b ∈ (ℝ ∙ u), T.form a b = 0 := fun a ha b hb => by
      obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 ha
      obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 hb
      simp [u, form_chartPull hc, periodForm_self]
    have hu := T.isLagrangian.choose_spec.2.2 _ hle hiso
    rw [hbot, le_bot_iff, Submodule.span_singleton_eq_bot] at hu
    replace hu := (chartPull ι).map_eq_zero_iff.1 hu
    exact windingClassOne_ne_zero ℝ hu
  · obtain ⟨v, hv, hv0⟩ := T.lagrangian.ne_bot_iff.1 hbot
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hle hv)
    rw [Submodule.span_le, singleton_subset_iff]
    have ha0 : a ≠ 0 := fun h => hv0 (by rw [← ha, h, zero_smul])
    rw [SetLike.mem_coe, ← inv_smul_smul₀ ha0 ((chartPull ι).toLinearMap (windingClassOne ℝ)), ha]
    exact T.lagrangian.smul_mem _ hv

/-- The quarter turn exchanges the two curves. -/
theorem quarter_image {h : T.surface.carrier ≃ₜ T.surface.carrier}
    (hh : ∀ x, ι (h x) = quarterTorus (ι x)) :
    h '' seamCurve P G = segmentCurve P G ∧ h '' segmentCurve P G = seamCurve P G := by
  have e : ∀ c, ι '' (h '' c) = quarterTorus '' (ι '' c) := fun c => by
    rw [image_image, image_image]
    exact image_congr fun x _ => hh x
  constructor <;> refine (image_injective.2 ι.injective) ?_
  · rw [e, hc.image_seamCurve, hc.image_segmentCurve, image_quarterTorus_lines.1]
  · rw [e, hc.image_seamCurve, hc.image_segmentCurve, image_quarterTorus_lines.2]

/-- A twist along the segment, read in the chart as the twist of a band, takes the classes
vanishing on the glued circle to the line of `dx - dy`. -/
theorem exists_modelTwist (hb : segmentCurve P G ⊆ T.openBody) :
    ∃ h : T.surface.carrier ≃ₜ T.surface.carrier, T.IsTwistAlong (segmentCurve P G) h ∧
      (classesVanishingOn (seamCurve P G)).comap (singularCohomologyB.map ℝ ℝ 1
        (h : C(T.surface.carrier, T.surface.carrier))) =
        (ℝ ∙ (windingClassOne ℝ - windingClassTwo ℝ)).map (chartPull ι).toLinearMap := by
  set K : Set (Manifold.FlatTorus 2) := ι '' ⋃ i, T.disc i '' closedBall 0 1 with hK
  have hKc : IsCompact K := (isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn (T.continuousOn_disc i)).image ι.continuous
  let dist₁ : Manifold.FlatTorus 2 → ℝ := fun q => ‖q 1 - ((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖
  have hpos : ∀ q ∈ K, 0 < dist₁ q := by
    rintro _ ⟨x, hx, rfl⟩
    refine norm_pos_iff.2 (sub_ne_zero.2 fun he => ?_)
    have : ι x ∈ ι '' segmentCurve P G :=
      (hc.image_segmentCurve.trans range_proj_eq_coordinateLine.2).symm ▸ he
    exact hb ((ι.injective.mem_set_image).1 this) hx
  obtain ⟨ρ, hρ, hρK⟩ := hKc.exists_forall_le' (f := dist₁)
    (((continuous_apply 1).sub continuous_const).norm.continuousOn) hpos
  obtain ⟨δ, hδ, hδ', hδρ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ δ < ρ :=
    ⟨min (1 / 4) (ρ / 2), lt_min (by norm_num) (half_pos hρ),
      (min_le_left _ _).trans_lt (by norm_num), (min_le_right _ _).trans_lt (half_lt_self hρ)⟩
  let h := (ι.trans (bandShear hδ hδ'.le)).trans ι.symm
  refine ⟨h, ⟨ι.symm ∘ bandAnnulus δ, ι.symm.continuous.comp_continuousOn continuousOn_bandAnnulus,
    ι.symm.injective.comp_injOn (injOn_bandAnnulus hδ hδ'), fun z hz => ?_, fun z hz hzK => ?_,
    ?_, fun z hz => ?_, fun x hx => ?_⟩, ?_⟩
  · have hz0 : z ≠ 0 := fun h => hz.2 (by simp [h])
    exact (preservesOrientationAt_bandAnnulus hδ hz0).comp_homeomorph
      (continuousAt_bandAnnulus hz0)
      (hc.preserves.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint)
  · have h1 := hρK _ ⟨_, hzK, ι.apply_symm_apply _⟩
    have h2 : dist₁ (bandAnnulus δ z) ≤ δ := by
      obtain ⟨a, b⟩ := norm_mem_of_mem_annulus hz
      show ‖((1 / 2 + δ * (2 * ‖z‖ - 3) : ℝ) : AddCircle (1 : ℝ)) -
        ((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ ≤ δ
      rw [← AddCircle.coe_sub, add_sub_cancel_left]
      refine (QuotientAddGroup.norm_mk_le_norm).trans ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    linarith
  · rw [image_comp, image_sphere_bandAnnulus,
      show {q : Manifold.FlatTorus 2 | q 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))} =
        ι '' segmentCurve P G from
        (hc.image_segmentCurve.trans range_proj_eq_coordinateLine.2).symm,
      ← image_comp, Homeomorph.symm_comp_self, image_id]
  · show ι.symm (bandShear hδ hδ'.le (ι (ι.symm _))) = _
    rw [ι.apply_symm_apply, bandShear_bandAnnulus hδ hδ' hz]
    rfl
  · show ι.symm (bandShear hδ hδ'.le (ι x)) = x
    rw [bandShear_of_notMem hδ hδ' fun ⟨w, hw, he⟩ => hx ⟨w, hw, by simp [he]⟩,
      ι.symm_apply_apply]
  · have e1 : (h : C(T.surface.carrier, T.surface.carrier)) =
        ((ι.symm : C(Manifold.FlatTorus 2, T.surface.carrier)).comp
          (bandShear hδ hδ'.le : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))).comp
          (ι : C(T.surface.carrier, Manifold.FlatTorus 2)) := rfl
    rw [e1, singularCohomologyB.map_comp, singularCohomologyB.map_comp,
      ← singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 (homotopic_bandShear hδ hδ'.le),
      Submodule.comap_comp, Submodule.comap_comp, comap_classesVanishingOn,
      hc.image_seamCurve.trans range_proj_eq_coordinateLine.1, comap_dehnTwist_line_zero,
      Submodule.map_equiv_eq_comap_symm]
    rfl

end Torus

section Weights

variable {S T : ParametrizedSurface} {P : StandardSphere S 3}
  {G : Gluing S (P.order 1) (P.order 2) T} {ι : T.surface.carrier ≃ₜ Manifold.FlatTorus 2}
  {ta tb : T.surface.carrier ≃ₜ T.surface.carrier} {A B X : Morphism T T}

/-- A morphism represented by a twist is represented by every twist about the same curve. -/
theorem isRepresentedBy_of_isTwistAlong {c : Set T.surface.carrier}
    {h h' : T.surface.carrier ≃ₜ T.surface.carrier} {f : Morphism T T}
    (h1 : T.IsTwistAlong c h) (h2 : T.IsTwistAlong c h') (hf : f.IsRepresentedBy h) :
    f.IsRepresentedBy h' := by
  let g : Morphism T T :=
    ⟨Equiv.refl _, Quot.mk _ ⟨h', isDiscHomeo_of_isTwistAlong h2⟩, f.weight⟩
  have hg : g.IsRepresentedBy h' := ⟨isDiscHomeo_of_isTwistAlong h2, rfl⟩
  rwa [morphism_eq_of_isTwistAlong h1 h2 hf hg rfl]

variable
  (hc : IsTorusChart P G ι) (hta : T.IsTwistAlong (seamCurve P G) ta)
  (htb : T.IsTwistAlong (segmentCurve P G) tb)

include hc hta in
/-- The twist along the glued circle keeps the Lagrangian subspace. -/
theorem push_lagrangian_twist (hA : A.IsRepresentedBy ta) :
    A.push T.lagrangian = T.lagrangian := by
  rw [lagrangian_eq_classesVanishingOn hc, push_classesVanishingOn hA, twist_image hta]

include hc in
/-- The quarter turn takes the Lagrangian subspace to the classes vanishing on the segment. -/
theorem push_lagrangian_quarter (hX : IsQuarter ι X) :
    X.push T.lagrangian = classesVanishingOn (segmentCurve P G) ∧
      X.push (classesVanishingOn (segmentCurve P G)) = T.lagrangian := by
  obtain ⟨-, h, hr, hh⟩ := hX
  rw [lagrangian_eq_classesVanishingOn hc, push_classesVanishingOn hr, push_classesVanishingOn hr,
    (quarter_image hc hh).1, (quarter_image hc hh).2]
  exact ⟨rfl, rfl⟩

include hc htb in
/-- The twist along the segment takes the Lagrangian subspace to the line of `dx - dy`. -/
theorem push_lagrangian_segmentTwist (hB : B.IsRepresentedBy tb) :
    B.push T.lagrangian =
      (ℝ ∙ (windingClassOne ℝ - windingClassTwo ℝ)).map (chartPull ι).toLinearMap := by
  obtain ⟨φ, -, -, -, hmaps, hcurve, -, -⟩ := id htb
  obtain ⟨h, hh, he⟩ := exists_modelTwist hc (by
    rw [← hcurve]
    exact image_subset_iff.2 fun z hz => hmaps (by
      simp only [mem_sphere_zero_iff_norm] at hz
      simp [hz]
      norm_num))
  rw [lagrangian_eq_classesVanishingOn hc,
    push_eq_comap (isRepresentedBy_of_isTwistAlong htb hh hB), he]

include hc hta htb in
/-- **The word of twists has the weight zero.** -/
theorem twistWord_eq_comp (hA : A.IsRepresentedBy ta) (hB : B.IsRepresentedBy tb)
    (hAw : A.weight = 0) (hBw : B.weight = 0) {f : Morphism T T}
    (hf : f.IsRepresentedBy ((ta.trans tb).trans ta)) (hfw : f.weight = 0) :
    f = A.comp (B.comp A) := by
  have hAL := push_lagrangian_twist hc hta hA
  have hfd : FiniteDimensional ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) T.surface.carrier
  refine morphism_eq ?_ hf (isRepresentedBy_comp (isRepresentedBy_comp hA hB) hA) ?_
  · show f.weight = A.weight + (B.weight + A.weight - _) - _
    rw [hAw, hBw, hfw, hAL, maslovIndexB_left _ (isotropic_push B),
      LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic T.form _ fun a ha b hb =>
        T.isLagrangian.choose_spec.2.apply_eq_zero ha hb]
    simp
  · ext i
    refine (Labels.perm_eq_of_center hf (j := i) ?_).trans
      (Labels.perm_eq_of_center (isRepresentedBy_comp (isRepresentedBy_comp hA hB) hA) ?_).symm <;>
    · show ta (tb (ta (T.disc i 0))) = T.disc i 0
      simp only [twist_apply_disc hta i (mem_closedBall_self zero_le_one),
        twist_apply_disc htb i (mem_closedBall_self zero_le_one)]

include hc hta htb in
/-- **The quarter turn conjugates the twist to the twist along the segment with the weight
one.** -/
theorem quarter_comp_twist (hA : A.IsRepresentedBy ta) (hB : B.IsRepresentedBy tb)
    (hAw : A.weight = 0) (hBw : B.weight = 1) (hX : IsQuarter ι X) :
    X.comp A = B.comp X := by
  obtain ⟨hXL, hXS⟩ := push_lagrangian_quarter hc hX
  have hAL := push_lagrangian_twist hc hta hA
  have hBL := push_lagrangian_segmentTwist hc htb hB
  have hBS : B.push (classesVanishingOn (segmentCurve P G)) =
      classesVanishingOn (segmentCurve P G) := by
    rw [push_classesVanishingOn hB, twist_image htb]
  obtain ⟨hXw, h, hr, hh⟩ := hX
  obtain ⟨hd, hcl⟩ := id hr
  have hconjB : B.IsRepresentedBy ((h.symm.trans ta).trans h) :=
    isRepresentedBy_of_isTwistAlong htb ((quarter_image hc hh).1 ▸ isTwistAlong_conj hd hta) hB
  have hcomp := isRepresentedBy_comp hA hr
  have hcomp' := isRepresentedBy_comp hr hconjB
  have heq : h.trans ((h.symm.trans ta).trans h) = ta.trans h := by
    ext x
    simp
  rw [heq] at hcomp'
  refine morphism_eq ?_ hcomp hcomp' ?_
  · show X.weight + A.weight - _ = B.weight + X.weight - _
    rw [hXw, hAw, hBw, hAL, maslovIndexB_left _ (isotropic_push X), hXL, hBS, hBL,
      classesVanishingOn_segmentCurve hc, lagrangian_eq_classesVanishingOn hc,
      classesVanishingOn_seamCurve hc, maslovIndexB_chartPull hc, maslovIndexB_lines_swap]
    norm_num
  · ext i
    refine (Labels.perm_eq_of_center hcomp (j := X.perm i) ?_).trans
      (Labels.perm_eq_of_center hcomp' ?_).symm <;>
    · show h (ta (T.disc i 0)) = T.disc (X.perm i) 0
      rw [twist_apply_disc hta i (mem_closedBall_self zero_le_one)]
      exact hd.2 i 0 (mem_closedBall_self zero_le_one)

include hc hta in
/-- **The square of the quarter turn commutes with the twist.** -/
theorem halfTurn_comp_twist (hA : A.IsRepresentedBy ta) (hAw : A.weight = 0)
    (hX : IsQuarter ι X) : (X.comp X).comp A = A.comp (X.comp X) := by
  obtain ⟨hXL, hXS⟩ := push_lagrangian_quarter hc hX
  have hAL := push_lagrangian_twist hc hta hA
  have hfd : FiniteDimensional ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) T.surface.carrier
  have hLiso : ∀ a ∈ T.lagrangian, ∀ b ∈ T.lagrangian, T.form a b = 0 := fun a ha b hb =>
    T.isLagrangian.choose_spec.2.apply_eq_zero ha hb
  have hXX : (X.comp X).push T.lagrangian = T.lagrangian := by rw [push_comp, hXL, hXS]
  obtain ⟨hXw, h, hr, hh⟩ := hX
  have hXXw : (X.comp X).weight = 0 := by
    show X.weight + X.weight - _ = 0
    rw [hXw, hXL, hXS, maslovIndexB_outer _ hLiso]
    simp
  have hrr := isRepresentedBy_comp hr hr
  obtain ⟨hd, hcl⟩ := id hrr
  have himg : (h.trans h) '' seamCurve P G = seamCurve P G := by
    show (fun x => h (h x)) '' _ = _
    rw [← image_image h h, (quarter_image hc hh).1, (quarter_image hc hh).2]
  have hconjA : A.IsRepresentedBy (((h.trans h).symm.trans ta).trans (h.trans h)) :=
    isRepresentedBy_of_isTwistAlong hta (by simpa only [himg] using isTwistAlong_conj hd hta) hA
  have hcomp := isRepresentedBy_comp hA hrr
  have hcomp' := isRepresentedBy_comp hrr hconjA
  have heq : (h.trans h).trans (((h.trans h).symm.trans ta).trans (h.trans h)) =
      ta.trans (h.trans h) := by
    ext x
    simp
  rw [heq] at hcomp'
  refine morphism_eq ?_ hcomp hcomp' ?_
  · show (X.comp X).weight + A.weight - _ = A.weight + (X.comp X).weight - _
    rw [hXXw, hAw, hAL, hXX, hAL]
  · ext i
    refine (Labels.perm_eq_of_center hcomp (j := (X.comp X).perm i) ?_).trans
      (Labels.perm_eq_of_center hcomp' ?_).symm <;>
    · show h (h (ta (T.disc i 0))) = T.disc ((X.comp X).perm i) 0
      rw [twist_apply_disc hta i (mem_closedBall_self zero_le_one)]
      exact hd.2 i 0 (mem_closedBall_self zero_le_one)

end Weights

end BordismPresentation.ModularFunctor

end
