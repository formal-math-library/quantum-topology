/-
Tests for the volume of a hyperbolic structure that need not be complete.
-/
import Canon.Hyperbolic.DevelopingPair.Sanity
import Canon.Lemmas.Covering.TrivialAction
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.LatticeArea
import Canon.Lemmas.Links2.DevelopedVolume.FundamentalSet
import Canon.Published2.DevelopedVolume

/-!
# Tests for the volume of a hyperbolic structure

The volume is the integral of the number of the points of any fundamental set that develop to a
point, and it depends on the charts alone. For a complete structure it is the volume of the library.
The part of a cusp above a horosphere has half of the area of its boundary as its volume, and a
structure whose developing map winds around a geodesic can have a larger volume than its developing
image.
-/

namespace Published2.DevelopedVolume.Sanity

open Hyperbolic MeasureTheory Set
open scoped ENNReal ComplexConjugate

section General

variable {X E Γ : Type*} [TopologicalSpace X] [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- For a measurable set `D` with exactly one point of every orbit, the volume is the integral over
hyperbolic space of the number of the points of `D` that develop to a point. -/
theorem developedVolume_eq_lintegral (P : DevelopingPair e) {D : Set E}
    (hDm : MeasurableSet[borel E] D) (hD : ∀ p : E, ∃! γ : Γ, γ • p ∈ D) :
    developedVolume P = ∫⁻ x, (D ∩ P.dev ⁻¹' {x}).encard :=
  developedVolume_eq_of_existsUnique P hDm hD

/-- The volume does not depend on the developing map. -/
theorem developedVolume_eq_of_atlas_eq {P Q : DevelopingPair e} (h : P.atlas = Q.atlas) :
    developedVolume P = developedVolume Q := by
  obtain ⟨g, hg⟩ := DevelopingPair.exists_isometry_dev_eq_of_atlas_eq h
  refine iSup_congr fun B => iSup_congr fun _ => ?_
  refine Eq.trans (lintegral_congr fun x => ?_)
    ((UpperHalfSpace.measurePreserving_isometryEquiv g).lintegral_comp_emb
      g.toHomeomorph.measurableEmbedding _)
  congr 3
  ext p
  simp [hg]

end General

/-- For a complete hyperbolic structure the volume is that of the library. -/
theorem developedVolume_developingPair {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) :
    developedVolume S.developingPair = S.volume := by
  refine iSup_congr fun B => iSup_congr_Prop ?_ fun hB => ?_
  · rw [← BorelSpace.measurable_eq (α := Hyperbolic.UpperHalfSpace)]
    exact and_congr_right fun _ => ⟨fun h g hg h1 => h ⟨g, hg⟩ fun h2 =>
      h1 (congrArg Subtype.val h2), fun h γ hγ => h γ γ.2 fun h1 => hγ (Subtype.ext h1)⟩
  · exact (PullbackMeasure.lintegral_encard_of_injOn volume (injOn_id B)
      ((image_id B).symm ▸ hB.1)).trans (congrArg _ (image_id B))

/-- The part of a cusp above a horosphere is a torus times a half-line with an incomplete hyperbolic
structure. Its volume is half of the area of the torus. -/
theorem exists_developedVolume_eq_area_div_two {a b : ℂ} (h : LinearIndependent ℝ ![a, b]) :
    ∃ P : DevelopingPair (cuspModel a b h).homeomorph, range P.dev = {p | 1 < p.t} ∧
      developedVolume P = ENNReal.ofReal (|(conj a * b).im| / 2) := by
  let S := cuspModel a b h
  let f : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace := fun p =>
    .mk p.z (p.t + 1) (add_pos p.t_pos one_pos)
  have hf : Topology.IsOpenEmbedding f :=
    .of_comp f UpperHalfSpace.isOpenEmbedding_coords <|
      (show UpperHalfSpace.coords ∘ f = Homeomorph.addRight ((0 : ℂ), (1 : ℝ)) ∘
        UpperHalfSpace.coords from funext fun p => Prod.ext (add_zero p.z).symm rfl) ▸
      (Homeomorph.addRight ((0 : ℂ), (1 : ℝ))).isOpenEmbedding.comp
        UpperHalfSpace.isOpenEmbedding_coords
  have hS (γ : S.Γ) : ∃ m n : ℤ, ∀ p : Hyperbolic.UpperHalfSpace,
      γ.1 p = .mk (p.z + (m * a + n * b)) p.t p.t_pos := mem_closure_pair_translation_iff.1 γ.2
  have := S.t2Space_and_secondCountableTopology.1
  have := S.t2Space_and_secondCountableTopology.2
  refine ⟨.ofDev S.homeomorph S.isQuotientCoveringMap_quotientMk inferInstance f S.Γ.subtype
    hf.isLocalHomeomorph fun γ p => ?_, ?_, ?_⟩
  · obtain ⟨m, n, hγ⟩ := hS γ
    exact (congrArg f (hγ p)).trans (hγ (f p)).symm
  · refine Subset.antisymm ?_ fun p hp => ⟨.mk p.z (p.t - 1) (sub_pos.2 hp),
      Hyperbolic.UpperHalfSpace.ext rfl (sub_add_cancel p.t 1)⟩
    rintro _ ⟨p, rfl⟩
    exact lt_add_of_pos_left 1 p.t_pos
  · obtain ⟨A, hA, hAv, hAcov, hAuniq⟩ :=
      Complex.exists_measurableSet_volume_eq_of_linearIndependent h
    have hD : MeasurableSet {p : Hyperbolic.UpperHalfSpace | p.z ∈ A} :=
      continuous_subtype_val.fst.measurable hA
    have hfD : f '' {p | p.z ∈ A} = {p | p.z ∈ A ∧ 1 < p.t} := by
      refine Subset.antisymm ?_ fun p hp => ⟨.mk p.z (p.t - 1) (sub_pos.2 hp.2), hp.1,
        Hyperbolic.UpperHalfSpace.ext rfl (sub_add_cancel p.t 1)⟩
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨hp, lt_add_of_pos_left 1 p.t_pos⟩
    rw [developedVolume_eq_lintegral _ (D := {p | p.z ∈ A})
      (BorelSpace.measurable_eq (α := Hyperbolic.UpperHalfSpace) ▸ hD) fun p => ?_]
    · refine (PullbackMeasure.lintegral_encard_of_injOn volume hf.injective.injOn
        (hf.measurableEmbedding.measurableSet_image' hD)).trans ?_
      rw [hfD, UpperHalfSpace.volume_setOf_z_mem_and_lt_t hA one_pos, hAv,
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      norm_num [div_eq_mul_inv]
    · obtain ⟨m, n, hmn⟩ := hAcov p.z
      refine ⟨⟨translation (m * a + n * b), mem_closure_pair_translation.2 ⟨m, n, rfl⟩⟩, hmn,
        fun γ hγ => ?_⟩
      obtain ⟨m', n', h'⟩ := hS γ
      have h1 : (γ.1 p).z ∈ A := hγ
      rw [h' p, UpperHalfSpace.mk_z] at h1
      have h2 := hAuniq _ hmn (m' - m) (n' - n) (by
        convert h1 using 1
        push_cast
        ring)
      obtain rfl := sub_eq_zero.1 h2.1
      obtain rfl := sub_eq_zero.1 h2.2
      exact Subtype.ext (IsometryEquiv.ext h')

/-- A developing map can wind around a geodesic, and then the volume can be larger than that of the
developing image. -/
theorem exists_volume_range_lt :
    ∃ P : DevelopingPair (Homeomorph.quotientPUnit (Metric.ball (0 : ℂ × ℝ) 10)),
      volume (range P.dev) < developedVolume P := by
  let F : ℂ × ℝ → Hyperbolic.UpperHalfSpace := fun q =>
    .mk (Complex.exp q.1) (Real.exp q.2) (Real.exp_pos _)
  have hF : IsLocalHomeomorph F := by
    refine .of_comp (g := UpperHalfSpace.coords) ?_
      UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph ?_
    · exact (Topology.IsOpenEmbedding.id.prodMap Real.isOpenEmbedding_exp).isLocalHomeomorph.comp
        isLocalHomeomorph_prodMap_cexp
    · rw [UpperHalfSpace.isOpenEmbedding_coords.continuous_iff]
      exact (Complex.continuous_exp.comp continuous_fst).prodMk
        (Real.continuous_exp.comp continuous_snd)
  have hf : IsLocalHomeomorph fun q : Metric.ball (0 : ℂ × ℝ) 10 => F q :=
    hF.comp Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hc : ContractibleSpace (Metric.ball (0 : ℂ × ℝ) 10) :=
    (convex_ball _ _).contractibleSpace ⟨0, by simp⟩
  refine ⟨.ofDev _ (isQuotientCoveringMap_quotientMk_punit _) inferInstance
    (fun q => F q) 1 hf fun _ _ => rfl, ?_⟩
  rw [developedVolume_eq_lintegral _ (D := univ) MeasurableSet.univ fun _ =>
    ⟨1, trivial, fun _ _ => Subsingleton.elim _ _⟩]
  change volume (range fun q : Metric.ball (0 : ℂ × ℝ) 10 => F q) <
    ∫⁻ x, (univ ∩ (fun q : Metric.ball (0 : ℂ × ℝ) 10 => F q) ⁻¹' {x}).encard
  have hV : IsOpen (F '' Metric.ball 0 1) := hF.isOpenMap _ Metric.isOpen_ball
  have h1 : volume (range fun q : Metric.ball (0 : ℂ × ℝ) 10 => F q) ≠ ⊤ := by
    refine ((measure_mono ?_).trans_lt
      ((isCompact_closedBall (0 : ℂ × ℝ) 10).image hF.continuous).measure_lt_top).ne
    rintro _ ⟨q, rfl⟩
    exact mem_image_of_mem F (Metric.ball_subset_closedBall q.2)
  refine (ENNReal.lt_add_right h1 (hV.measure_pos volume ⟨_, mem_image_of_mem F
    (Metric.mem_ball_self one_pos)⟩).ne').trans_le ?_
  rw [← lintegral_indicator_one hf.isOpenMap.isOpen_range.measurableSet,
    ← lintegral_indicator_one hV.measurableSet,
    ← lintegral_add_left (measurable_one.indicator hf.isOpenMap.isOpen_range.measurableSet)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ F '' Metric.ball 0 1
  · obtain ⟨q, hq, rfl⟩ := hx
    have hq' := hq
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hq'
    have h2 : ‖q.1 + 2 * Real.pi * Complex.I‖ < 10 := by
      refine (norm_add_le _ _).trans_lt ?_
      have : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by simp [Real.pi_pos.le]
      linarith [Real.pi_le_four]
    let q₁ : Metric.ball (0 : ℂ × ℝ) 10 := ⟨q, Metric.ball_subset_ball (by norm_num) hq⟩
    let q₂ : Metric.ball (0 : ℂ × ℝ) 10 := ⟨(q.1 + 2 * Real.pi * Complex.I, q.2), by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨h2, by linarith⟩⟩
    have hne : q₁ ≠ q₂ := fun h => by
      have h3 : q.1 = q.1 + 2 * Real.pi * Complex.I := congrArg (fun p => p.1.1) h
      simp at h3
    refine le_trans (add_le_add (indicator_le_self _ _ _) (indicator_le_self _ _ _)) ?_
    refine le_trans (le_of_eq ?_) (ENat.toENNReal_le.2 (encard_le_encard (s := {q₁, q₂}) ?_))
    · rw [encard_pair hne]
      norm_num
    · rintro _ (rfl | rfl)
      · exact ⟨trivial, rfl⟩
      · exact ⟨trivial, Hyperbolic.UpperHalfSpace.ext (Complex.exp_periodic q.1) rfl⟩
  · rw [indicator_of_notMem hx, add_zero]
    by_cases hr : x ∈ range fun q : Metric.ball (0 : ℂ × ℝ) 10 => F q
    · rw [indicator_of_mem hr, Pi.one_apply]
      obtain ⟨q, hq⟩ := hr
      exact ENat.toENNReal_one.symm.trans_le
        (ENat.toENNReal_le.2 (one_le_encard_iff_nonempty.2 ⟨q, trivial, hq⟩))
    · rw [indicator_of_notMem hr]
      exact bot_le

end Published2.DevelopedVolume.Sanity
