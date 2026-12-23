import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusStack
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Dilation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.EmbeddedSquare
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.PartMap
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Shear
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StarMap

/-!
# The disc round a junction in a collar

Two legs that run straight into a junction from either side in the coordinates of a collar form,
in a small disc round it, the picture of a two-valent vertex.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace Canon.StringNet

universe s v u

variable {S : Type s} [TopologicalSpace S] {o : SurfaceOrientation S} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]

/-- A junction in a collar `c` has a disc in which the graph is that junction alone: the two
half-edges run radially to it from either side, and in the middle of the collar the graph is
otherwise confined to a closed set short of the junction. -/
theorem exists_junctionSquare {U : Set S} {B : BoundaryValue S C} (D : GraphData B) {c : ℂ → S}
    (hc : ContinuousOn c closedAnnulus) (hi : InjOn c closedAnnulus)
    (hpos : ∀ z ∈ annulus, o.IsPositiveAt c z) (hU : ∀ z ∈ annulus, c z ∈ U \ range B.point)
    (u : Circle) {K : Set ℂ} (hK : IsClosed K) (hKu : annulusPoint u (3 / 8) ∉ K) {X : C}
    {v : Fin D.numVertices} (hv : D.vertex v = c (annulusPoint u (3 / 8)))
    {eG eF : Fin D.numEdges} (hhalf : D.halfEdges v = [(eG, false), (eF, false)])
    (hcG : D.colour eG = X) (hcF : D.colour eF = Xᘁ)
    (heG : ∀ t ∈ Icc (0 : ℝ) 1, ¬ t ≤ 1 / 2 → D.edge eG t = c (annulusPoint u (5 / 8 - t / 4)))
    (heF : ∀ t ∈ Icc (0 : ℝ) 1, ¬ t ≤ 1 / 2 → D.edge eF t = c (annulusPoint u (1 / 8 + t / 4)))
    (hφ : ∃ he : [(X, false), (Xᘁ, false)] = D.ends v,
      junctionColour X ≫ eqToHom (congrArg (endsObject id) he) = D.vertexColour v)
    (hedge : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ annulus, |‖z‖ - 13 / 8| < 1 / 8 →
      D.edge e t = c z → z ∈ K ∨ ∃ τ ∈ Icc (1 / 4 : ℝ) (1 / 2), z = annulusPoint u τ)
    (hvert : ∀ w, ∀ z ∈ annulus, |‖z‖ - 13 / 8| < 1 / 8 → D.vertex w = c z →
      z ∈ K ∨ z = annulusPoint u (3 / 8)) :
    ∃ h : ℂ → S, IsEmbeddedSquare o (U \ range B.point) h ∧ D.vertex v ∈ h '' unitSquare ∧
      D.Presents h (.vertex [] [] .empty (D.ends v) (D.vertexColour v)) := by
  set c₀ : ℂ := annulusPoint u (3 / 8) with hc₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl c₀ hKu
  set ε := min (1 / 20 : ℝ) (δ / 3) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε ≤ 1 / 20 := min_le_left _ _
  have hε2 : ε ≤ δ / 3 := min_le_right _ _
  let a : ℂ := (ε : ℂ) * u
  have ha : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hε0.ne') (Circle.coe_ne_zero u)
  let h : ℂ → ℂ := fun z => a * shear z + c₀
  have hh : ∀ z, h z = (u : ℂ) * (((13 / 8 : ℝ) : ℂ) + (ε : ℂ) * shear z) := fun z => by
    simp only [h, a, hc₀, annulusPoint]
    push_cast
    ring
  have hnorm : ∀ z ∈ unitSquare, h z ∈ annulus ∧ |‖h z‖ - 13 / 8| < 1 / 8 ∧ h z ∉ K :=
      fun z hz => by
    have h1 : dist (h z) c₀ ≤ 2 * ε := by
      rw [dist_eq_norm, show h z - c₀ = a * shear z by simp [h], norm_mul, norm_mul,
        Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
      have := mul_le_mul_of_nonneg_left (norm_shear_le hz) hε0.le
      linarith
    have h2 := (abs_norm_sub_norm_le (h z) c₀).trans ((dist_eq_norm _ _).symm.trans_le h1)
    rw [hc₀, norm_annulusPoint _ (by norm_num), show (2 : ℝ) - 3 / 8 = 13 / 8 by norm_num] at h2
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    exact ⟨⟨by linarith, by linarith⟩, lt_of_le_of_lt h2 (by linarith),
      hball (Metric.mem_ball.2 (by linarith))⟩
  have hsub : annulus ⊆ closedAnnulus := fun _ hz => ⟨hz.1.le, hz.2.le⟩
  have hhc : Continuous h := (continuous_const.mul continuous_shear).add continuous_const
  have hhi : Function.Injective h := fun z w e =>
    shear_injective (mul_left_cancel₀ ha (add_right_cancel e))
  have hmid : (⟨1 / 2, 1 / 4⟩ : ℂ) ∈ unitSquare :=
    ⟨by constructor <;> norm_num, by constructor <;> norm_num⟩
  have hhmid : h ⟨1 / 2, 1 / 4⟩ = c₀ := by
    simp [h, shear]
    exact Or.inr (Complex.ext (by norm_num) (by norm_num))
  refine ⟨c ∘ h, ⟨isEmbedding_comp_of_interior ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)) (hc.mono hsub) (hi.mono hsub)
      (fun z hz => (hpos z hz).1) hhc.continuousOn (fun z _ w _ e => hhi e)
      fun z hz => (hnorm z hz).1,
    fun z hz => hU _ (hnorm z hz).1, fun z hz => ?_⟩,
    ⟨_, hmid, by rw [Function.comp_apply, hhmid, hv]⟩, ?_⟩
  · have hA : IsOpen annulus := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    have hz' := (hnorm z (openUnitSquare_subset_unitSquare hz)).1
    refine (hpos _ hz').comp ((SurfaceOrientation.isPositiveAt_plane (by fun_prop)
      (isPlaneOrientationPreservingAt_affine ha c₀ (shear z))).comp
      (isPlaneOrientationPreservingAt_shear z) continuous_shear.continuousAt Filter.univ_mem
      (by fun_prop : Continuous fun w => a * w + c₀).continuousOn
      (fun _ _ _ _ e => mul_left_cancel₀ ha (add_right_cancel e))).preserves hhc.continuousAt
      (hA.mem_nhds hz') (hc.mono hsub) (hi.mono hsub)
  obtain ⟨he, hcol⟩ := hφ
  refine GraphData.presents_vertex_congr he hcol ?_
  have pt : ∀ (z : ℂ) (r : ℝ), shear z = (r : ℂ) → h z = annulusPoint u (3 / 8 - ε * r) := by
    intro z r hz
    rw [hh, hz, annulusPoint]
    push_cast
    ring
  have hsegs : (SlicedNet.vertex [] [] .empty [(X, false), (Xᘁ, false)]
      (junctionColour X)).segments =
      [⟨SlicedNet.bottomPoint 2 0, SlicedNet.eventPoint 0 0 0 2, X⟩,
        ⟨SlicedNet.bottomPoint 2 1, SlicedNet.eventPoint 0 0 0 2, Xᘁ⟩] := by
    simp [SlicedNet.segments, SlicedNet.passing, SlicedNet.outgoing, SlicedNet.endSegment,
      List.ofFn_succ]
  have hφm : StrictMono fun s : ℝ => 1 - 2 * ε / 3 * (1 - s) := fun p q hpq => by
    have := mul_lt_mul_of_pos_left hpq (show 0 < 2 * ε / 3 by linarith)
    simp only
    linarith
  have hφI : MapsTo (fun s : ℝ => 1 - 2 * ε / 3 * (1 - s)) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have hφhalf : ∀ s ∈ Icc (0 : ℝ) 1, ¬ 1 - 2 * ε / 3 * (1 - s) ≤ 1 / 2 := fun s hs => by
    nlinarith [hs.1, hs.2]
  have runG : D.RunsAlong (c ∘ h) ⟨SlicedNet.bottomPoint 2 0, SlicedNet.eventPoint 0 0 0 2, X⟩
      eG fun s => 1 - 2 * ε / 3 * (1 - s) := by
    refine ⟨hcG.symm, hφm.strictMonoOn _, by fun_prop, hφI, fun s hs => ?_⟩
    rw [heG _ (hφI hs) (hφhalf s hs), Function.comp_apply, pt _ _ (shear_path _ hs).1]
    congr 2
    ring
  have runF : D.RunsAlong (c ∘ h) ⟨SlicedNet.bottomPoint 2 1, SlicedNet.eventPoint 0 0 0 2, Xᘁ⟩
      eF fun s => 1 - 2 * ε / 3 * (1 - s) := by
    refine ⟨hcF.symm, hφm.strictMonoOn _, by fun_prop, hφI, fun s hs => ?_⟩
    rw [heF _ (hφI hs) (hφhalf s hs), Function.comp_apply, pt _ _ (shear_path _ hs).2]
    congr 2
    ring
  refine ⟨?_, fun e t ht hm => ?_, ?_, fun w hw => ?_⟩
  · rw [hsegs]
    simp only [List.forall_mem_cons]
    exact ⟨⟨_, _, runG⟩, ⟨_, _, runF⟩, fun _ hs => nomatch hs⟩
  · obtain ⟨z, hz, hze⟩ := hm
    rw [hsegs]
    obtain hK' | ⟨τ, -, hzτ⟩ := hedge e t ht _ (hnorm z hz).1 (hnorm z hz).2.1 hze.symm
    · exact absurd hK' (hnorm z hz).2.2
    rw [hh, annulusPoint, mul_comm, mul_left_inj' (Circle.coe_ne_zero u)] at hzτ
    have hre := congrArg Complex.re hzτ
    have him := congrArg Complex.im hzτ
    simp at hre him
    have h0 : (shear z).im = 0 := him.resolve_left hε0.ne'
    set r := (shear z).re with hr_def
    have hrz : shear z = (r : ℂ) := Complex.ext (by simp [r]) (by simp [h0])
    obtain ⟨hr1, hr2⟩ := abs_le.1 (abs_re_shear_le hz h0)
    rw [← hze, Function.comp_apply, pt _ _ hrz]
    rcases le_total r 0 with hr0 | hr0
    · refine ⟨_, List.mem_cons_self, 1 + 6 * r, ⟨by linarith, by linarith⟩, ?_⟩
      rw [Function.comp_apply, pt _ _ (shear_path _ ⟨by linarith, by linarith⟩).1]
      congr 2
      ring
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, 1 - 6 * r,
        ⟨by linarith, by linarith⟩, ?_⟩
      rw [Function.comp_apply, pt _ _ (shear_path _ ⟨by linarith, by linarith⟩).2]
      congr 2
      ring
  · simp only [SlicedNet.vertices, List.map_nil, List.nil_append, List.mem_singleton]
    rintro w rfl
    refine ⟨v, ?_, he.symm, ?_, fun i => ?_⟩
    · simp only [Function.comp_apply, SlicedNet.PictureVertex.point, List.length_nil,
          List.length_cons, zero_add, eventPoint_single, hv]
      exact congrArg c hhmid.symm
    · rw [← hcol, Category.assoc, eqToHom_trans]
      exact eq_of_heq (comp_eqToHom_heq _ _)
    · match i with
      | ⟨0, _⟩ =>
        refine ⟨(eG, false), fun s => 1 - 2 * ε / 3 * (1 - s), by simp [hhalf], ?_, ?_⟩
        · simpa [SlicedNet.outgoing, SlicedNet.endSegment] using runG
        · simp
      | ⟨1, _⟩ =>
        refine ⟨(eF, false), fun s => 1 - 2 * ε / 3 * (1 - s), by simp [hhalf], ?_, ?_⟩
        · simpa [SlicedNet.outgoing, SlicedNet.endSegment] using runF
        · simp
  · obtain ⟨z, hz, hze⟩ := hw
    obtain hK' | hzc := hvert w _ (hnorm z hz).1 (hnorm z hz).2.1 hze.symm
    · exact absurd hK' (hnorm z hz).2.2
    refine ⟨_, List.mem_cons_self, ?_⟩
    rw [← hze, Function.comp_apply, hzc]
    simp only [Function.comp_apply, SlicedNet.PictureVertex.point, List.length_nil,
        List.length_cons, zero_add, eventPoint_single]
    exact congrArg c hhmid.symm

end Canon.StringNet

end
