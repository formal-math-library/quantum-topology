/-
A twist move about a cut of a marking of the one-holed torus.
-/
import Canon.Surface.LegoGraph
import Canon.Surface.LegoGraph.Witnesses.SMove
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Seams
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Turns

/-!
# A twist about a cut

Let `h` be a product of twists which carries the curve of the standard marking of the one-holed
torus along the first circle.  The image of the standard marking then has no loop in its seams
which turns along the first circle, and the twist about its curve gives it one.
-/

noncomputable section

namespace Surface.TwistCutWitness

open BordismPresentation BordismPresentation.OneHoledTorus Set

/-- A loop in an arc has the class `0`. -/
theorem torusClass_of_subset_arc {s : ℝ} (hs : s = 0 ∨ s = 1) {δ : C(Circle, Body)}
    (hδ : range δ ⊆ arc s) : torusClass δ = 0 := by
  let F : C(unitInterval, Body) := ⟨fun t => chart (fill (s, (t : ℝ))),
    continuousOn_chart.comp_continuous (continuous_fill.comp (by fun_prop)) fun t => fill_mem _⟩
  have hinj : Function.Injective F := fun t u e => Subtype.ext (injOn_arc hs t.2 u.2 e)
  have hF : Topology.IsEmbedding F := (F.continuous.isClosedEmbedding hinj).isEmbedding
  have hmem : ∀ z, δ z ∈ range F := fun z => by
    obtain ⟨t, ht, e⟩ := hδ (mem_range_self z)
    exact ⟨⟨t, ht⟩, e⟩
  let u : C(Circle, unitInterval) := ⟨fun z => hF.toHomeomorph.symm ⟨δ z, hmem z⟩, by fun_prop⟩
  have hu : ∀ z, F (u z) = δ z := fun z =>
    congrArg Subtype.val (hF.toHomeomorph.apply_symm_apply ⟨δ z, hmem z⟩)
  let K : C(unitInterval × Circle, unitInterval) :=
    ⟨fun q => ⟨(1 - (q.1 : ℝ)) * (u q.2 : ℝ),
      mul_nonneg (sub_nonneg.2 q.1.2.2) (u q.2).2.1,
      mul_le_one₀ (by linarith [q.1.2.1]) (u q.2).2.1 (u q.2).2.2⟩, by fun_prop⟩
  have hh : δ.Homotopic (ContinuousMap.const Circle (F 0)) :=
    ⟨⟨F.comp K, fun z => (congrArg F (Subtype.ext (by simp [K]))).trans (hu z),
      fun z => congrArg F (Subtype.ext (by simp [K]))⟩⟩
  refine (Torus.loopClass_eq_of_homotopic (ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.refl inclusion) hh)).trans ?_
  unfold Torus.loopClass
  rw [show ContinuousMap.fst.comp (inclusion.comp (ContinuousMap.const Circle (F 0))) =
      ContinuousMap.const Circle (inclusion (F 0)).1 from rfl,
    show ContinuousMap.snd.comp (inclusion.comp (ContinuousMap.const Circle (F 0))) =
      ContinuousMap.const Circle (inclusion (F 0)).2 from rfl,
    Circle.degree_const, Circle.degree_const]
  ext i; fin_cases i <;> rfl

/-- A loop in a seam of the standard marking has no second coordinate. -/
theorem torusClass_of_subset_seams {A : Set Body} (hA : A ∈ marking.seams)
    {δ : C(Circle, Body)} (hδ : range δ ⊆ A) : torusClass δ 1 = 0 := by
  rw [seams_marking] at hA
  rcases hA with rfl | rfl | rfl
  · show Circle.degree (ContinuousMap.snd.comp (inclusion.comp δ)) = 0
    rw [show ContinuousMap.snd.comp (inclusion.comp δ) =
      ContinuousMap.const Circle (Circle.exp (Real.pi / 2)) from ContinuousMap.ext fun z =>
        Subtype.ext ((hδ (mem_range_self z) :
          (δ z : ℂ × ℂ).2 = Complex.I).trans coe_exp_pi_div_two.symm), Circle.degree_const]
  · rw [torusClass_of_subset_arc (Or.inl rfl) hδ]; rfl
  · rw [torusClass_of_subset_arc (Or.inr rfl) hδ]; rfl

/-- Some twist move about a cut gives a loop in the seams a turn along the first circle, from a
marking none of whose seams has one. -/
theorem exists_isTwistMove :
    ∃ M M' : Marking eSurface, M.IsTwistMove M' ∧
      (∀ A ∈ M.seams, ∀ δ : C(Circle, Body), range δ ⊆ A → turns δ = 0) ∧
      ∃ A ∈ M'.seams, ∃ δ : C(Circle, Body), range δ ⊆ A ∧ turns δ ≠ 0 := by
  obtain ⟨tc, tb, htc, -, hh⟩ := exists_leftTwists
  set h := tc * tb * tc
  have hm : marking.IsTwistMove (imageMarking (X := eSurface) tc marking) :=
    ⟨curve, tc, Or.inl rfl, htc, isImage_imageMarking (X := eSurface) tc marking⟩
  refine ⟨_, _, isTwistMove_imageMarking (X := eSurface) h hm, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ δ hδ
    let δ' : C(Circle, Body) := ((h : Body ≃ₜ Body).symm : C(Body, Body)).comp δ
    have e : ((h : Body ≃ₜ Body) : C(Body, Body)).comp δ' = δ :=
      ContinuousMap.ext fun z => (h : Body ≃ₜ Body).apply_symm_apply (δ z)
    have hsub : range δ' ⊆ A := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨a, ha, hae⟩ := hδ (mem_range_self z)
      show (h : Body ≃ₜ Body).symm (δ z) ∈ A
      rwa [← hae, Homeomorph.symm_apply_apply]
    rw [← e, turns_eq, hh δ']
    simp [torusClass_of_subset_seams hA hsub]
  · refine ⟨_, mem_image_of_mem _ (mem_image_of_mem _ (show seam ∈ marking.seams by
      simp [seams_marking])), ((h : Body ≃ₜ Body) : C(Body, Body)).comp
        (((tc : Body ≃ₜ Body) : C(Body, Body)).comp
          ⟨seamLoop, isEmbedding_seamLoop.continuous⟩), ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ (range_seamLoop ▸ mem_range_self z))
    · rw [turns_eq, hh, torusClass_twist_curve htc, torusClass_seamLoop]
      simp

end Surface.TwistCutWitness
