import Canon.Lemmas.Links2.MarkedDiscBoundary
import Canon.Lemmas.Links2.SimpleCurveStrands
import Canon.Published2.MarkedSurface.IdealArc
import Canon.Published2.MarkedSurface.TransversalArc
import Canon.Surface.SmoothRelMulticurve
import Mathlib.Topology.LocalAtTarget

/-!
# Tests of transversal arcs
-/

namespace Published2.MarkedSurface.TransversalArcSanity

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S} {c : MarkedCurve I S M}

/-- A transversal arc is no loop. -/
theorem loop_eq_false (h : IsTransversalArc c) : c.loop = false :=
  Bool.eq_false_iff.2 fun hl => c.2.2.2.2.2.2 0 (Or.inl hl) (h.mem_inter 0 (Or.inl rfl)).1

/-- **Velocities.** An arc is transversal exactly when its two ends lie on the boundary and its
velocities there are not tangent to the boundary. -/
theorem isTransversalArc_iff (hl : c.loop = false) :
    IsTransversalArc c ↔ ∀ t ∈ ({0, 1} : Set ℝ), c.toFun t ∈ I.boundary S ∧
      mfderivWithin 𝓘(ℝ) I c.toFun (Icc 0 1) t (1 : ℝ) ∉
        Manifold.boundaryTangentSpace I (c.toFun t) := by
  have hd : MarkedCurve.domain c.loop = Icc 0 1 := by rw [hl]; rfl
  have hout : ∀ t : ℝ, (c.outward t ∈ Manifold.boundaryTangentSpace I (c.toFun t) ↔
      mfderivWithin 𝓘(ℝ) I c.toFun (Icc 0 1) t (1 : ℝ) ∈
        Manifold.boundaryTangentSpace I (c.toFun t)) := by
    intro t
    have key : ∀ (V : Submodule ℝ E) (v : E), (if t = 1 then -v else v) ∈ V ↔ v ∈ V := by
      intro V v
      split_ifs
      exacts [V.neg_mem_iff, Iff.rfl]
    rw [MarkedCurve.outward, hd]
    exact key _ _
  have hM : ∀ t ∈ ({0, 1} : Set ℝ), c.toFun t ∈ M := by
    rintro t (rfl | rfl)
    exacts [(c.2.2.2.2.2.1 hl).1, (c.2.2.2.2.2.1 hl).2]
  exact ⟨fun h t ht => ⟨(h.mem_inter t ht).2, (hout t).not.1 (h.outward_notMem t ht)⟩,
    fun h => ⟨fun t ht => ⟨hM t ht, (h t ht).1⟩, fun t ht => (hout t).not.2 (h t ht).2⟩⟩

/-- **Entering the surface.** An arc is transversal exactly when it points into the surface at its
two ends. -/
theorem isTransversalArc_iff_pointsInto (hl : c.loop = false) : IsTransversalArc c ↔
    ∀ t ∈ ({0, 1} : Set ℝ), Manifold.PointsInto I (c.toFun t) (c.outward t) := by
  have hd : MarkedCurve.domain c.loop = Icc 0 1 := by rw [hl]; rfl
  have hc : ContMDiffOn 𝓘(ℝ) I ∞ c.toFun (Icc 0 1) := hd ▸ c.2.2.2.1
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Ico (0 : ℝ) 1) 0 :=
    (uniqueDiffOn_Ico 0 1 0 (left_mem_Ico.2 one_pos)).uniqueMDiffWithinAt
  refine ⟨fun h t ht => ⟨(h.mem_inter t ht).2, h.outward_notMem t ht, 1, one_pos, ?_⟩,
    fun h => ⟨fun t ht => ⟨?_, (h t ht).1⟩, fun t ht => (h t ht).2.1⟩⟩
  · rcases ht with rfl | rfl
    · refine ⟨c.toFun, hc.mono Ico_subset_Icc_self, rfl, ?_⟩
      rw [mfderivWithin_subset Ico_subset_Icc_self hu
        ((hc 0 (left_mem_Icc.2 zero_le_one)).mdifferentiableWithinAt (by simp)),
        MarkedCurve.outward, hd]
      exact (if_neg zero_ne_one).symm
    · have hr : MapsTo (fun s : ℝ => 1 - s) (Ico 0 1) (Icc 0 1) := fun s hs =>
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hs : ContDiff ℝ ∞ fun s : ℝ => 1 - s := contDiff_const.sub contDiff_id
      refine ⟨fun s => c.toFun (1 - s), hc.comp hs.contMDiff.contMDiffOn hr, by simp, ?_⟩
      have h1 := mfderivWithin_comp (0 : ℝ) (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (I'' := I)
        (g := c.toFun) (f := fun s : ℝ => 1 - s) (s := Ico 0 1) (u := Icc 0 1)
        ((hc _ (hr (left_mem_Ico.2 one_pos))).mdifferentiableWithinAt (by simp))
        ((hs.contMDiff 0).mdifferentiableAt (by simp)).mdifferentiableWithinAt hr hu
      have h2 : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => 1 - s) (Ico 0 1) 0 (1 : ℝ) = (-1 : ℝ) := by
        rw [mfderivWithin_eq_fderivWithin]
        exact ((hasDerivAt_id (0 : ℝ)).const_sub 1).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ico 0 1 0 (left_mem_Ico.2 one_pos))
      let D (t : ℝ) : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ) I c.toFun (Icc 0 1) t
      have h3 : c.outward 1 = -D 1 1 := by
        rw [MarkedCurve.outward, hd]
        exact if_pos rfl
      have h4 : D (1 - 0) (-1) = -D 1 1 := by rw [sub_zero, map_neg]
      exact ((congrArg (fun L : ℝ →L[ℝ] E => L 1) h1).trans (congrArg (D (1 - 0)) h2)).trans
        (h4.trans h3.symm)
  · rcases ht with rfl | rfl
    exacts [(c.2.2.2.2.2.1 hl).1, (c.2.2.2.2.2.1 hl).2]

/-- **Ideal arcs.** A transversal arc which meets neither itself nor the boundary between its ends
is, as a path, an interior ideal arc. -/
theorem isInteriorArc [T2Space S] (h : IsTransversalArc c) (hc : IsCrossingless {c})
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, c.toFun t ∉ I.boundary S) (γ : C(unitInterval, S))
    (hγ : ∀ t : unitInterval, γ t = c.toFun t) : IsInteriorArc I M γ := by
  have hinj := (isCrossingless_singleton_iff (loop_eq_false h)).1 hc
  have h0 : γ 0 ∈ M := hγ 0 ▸ (h.mem_inter 0 (Or.inl rfl)).1
  have h1 : γ 1 ∈ M := hγ 1 ▸ (h.mem_inter 1 (Or.inr rfl)).1
  have hint : ∀ t : unitInterval, t ∈ Ioo 0 1 → γ t ∉ M := fun t ht =>
    hγ t ▸ c.2.2.2.2.2.2 t (Or.inr ht)
  have hM : Ioo 0 1 = γ ⁻¹' Mᶜ := by
    refine Subset.antisymm hint fun t ht => ?_
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (show t ∈ Icc 0 1 from t.2) with rfl | rfl | h
    exacts [absurd h0 ht, absurd h1 ht, h]
  have he : Topology.IsEmbedding (Mᶜ.restrictPreimage γ) := by
    refine (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (γ.continuous.restrictPreimage) ?_
      (IsClosedMap.restrictPreimage γ.continuous.isClosedMap _)).isEmbedding
    intro t u e
    have e' : c.toFun t = c.toFun u := by
      rw [← hγ, ← hγ]
      exact congrArg Subtype.val e
    have hI : ∀ t : γ ⁻¹' Mᶜ, (t : unitInterval) ∈ Ioo (0 : unitInterval) 1 := fun t => by
      rw [hM]
      exact t.2
    exact Subtype.ext (Subtype.ext (hinj (hI t) (hI u) e'))
  refine ⟨⟨h0, h1, hint, (Topology.IsEmbedding.subtypeVal.comp he).comp
    (Homeomorph.setCongr hM).isEmbedding⟩, fun t ht => ?_⟩
  rw [← I.compl_boundary, hγ]
  exact hb t ht

end General

section HalfPlane

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {M : Set F}

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- **Properly embedded arcs.** A transversal arc without double points which meets the boundary at
its ends only is a relative multicurve with these end points. -/
theorem isSmoothRelMulticurve {c : MarkedCurve (𝓡∂ 2) F M} (h : IsTransversalArc c)
    (hc : InjOn c.toFun (Icc 0 1)) (hb : ∀ t ∈ Ioo (0 : ℝ) 1, c.toFun t ∉ (𝓡∂ 2).boundary F) :
    Surface.IsSmoothRelMulticurve {c.toFun 0, c.toFun 1} (c.toFun '' Icc 0 1) := by
  have hl := loop_eq_false h
  have hd : MarkedCurve.domain c.loop = Icc 0 1 := by rw [hl]; rfl
  refine ⟨0, 1, Fin.elim0, fun _ => c.toFun, fun i => i.elim0, fun _ =>
    ⟨hd ▸ c.2.2.2.1, hd ▸ c.2.2.2.2.1, hc, fun t ht => ⟨fun hm => ?_, ?_⟩,
      fun t ht => ((isTransversalArc_iff hl).1 h t ht).2⟩, fun i => i.elim0,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun i => i.elim0, ?_, ?_⟩
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with h0 | h0 | h0
    exacts [Or.inl h0, Or.inr h0, absurd hm (hb t h0)]
  · exact fun ht => (h.mem_inter t ht).2
  · rw [iUnion_of_empty, empty_union, iUnion_const]
  · ext x
    simp [eq_comm]

end HalfPlane

section Disc

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

open MarkedDisc

/-- **Arcs of the disc.** An arc of the unit disc is transversal exactly when its velocity is not
perpendicular to the radius at either end. -/
theorem isTransversalArc_disc_iff {c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) marked}
    (hl : c.loop = false) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, coord (c.toFun t) = f t) :
    IsTransversalArc c ↔ ∀ t ∈ ({0, 1} : Set ℝ), inner ℝ (f t) (deriv f t) ≠ 0 := by
  have hI : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    exacts [left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one]
  have hM : ∀ t ∈ ({0, 1} : Set ℝ), c.toFun t ∈ marked := by
    rintro t (rfl | rfl)
    exacts [(c.2.2.2.2.2.1 hl).1, (c.2.2.2.2.2.1 hl).2]
  have hn : ∀ t ∈ ({0, 1} : Set ℝ), ‖coord (c.toFun t)‖ = 1 := fun t ht => norm_of_mem (hM t ht)
  have ho : ∀ t ∈ ({0, 1} : Set ℝ), c.outward t ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) (c.toFun t) ↔
      inner ℝ (f t) (deriv f t) = 0 := fun t ht => by
    rw [mem_boundaryTangentSpace_iff (hn t ht), dcoord_outward hl hf h (hI t ht), h t (hI t ht),
      inner_smul_right]
    exact mul_eq_zero_iff_left (by split_ifs <;> norm_num)
  exact ⟨fun h t ht => (ho t ht).not.1 (h.outward_notMem t ht),
    fun h => ⟨fun t ht => ⟨hM t ht, (isBoundaryPoint_iff _).2 (hn t ht)⟩,
      fun t ht => (ho t ht).not.2 (h t ht)⟩⟩

/-- **Diameters.** The diameters of the unit disc are transversal arcs. -/
theorem isTransversalArc_diameter (b : Bool) : IsTransversalArc (diameter b) := by
  refine (isTransversalArc_disc_iff rfl (contDiff_diameterPath b) fun _ => coord_diameter b).2 ?_
  rintro t (rfl | rfl) <;> rw [deriv_diameterPath, Complex.inner] <;> cases b <;>
    norm_num [diameterPath]

/-- **A tangent arc.** Half of an ellipse in the disc which touches the unit circle at `1` and at
`-1` is a simple arc between these two points, but no transversal arc. -/
theorem exists_not_isTransversalArc : ∃ c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) marked,
    c.loop = false ∧ InjOn c.toFun (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, coord (c.toFun t) =
      Real.cos (Real.pi * t) + Real.sin (Real.pi * t) / 2 * Complex.I) ∧ ¬IsTransversalArc c := by
  obtain ⟨c, hl, hinj, hc, h⟩ := exists_tangentArc
  exact ⟨c, hl, hinj, hc, fun h' => h'.outward_notMem 0 (Or.inl rfl) h⟩

/-- **A crossing.** There is a transversal arc of the disc which passes twice through the point
`3 i / 8`. -/
theorem exists_isTransversalArc_crossing : ∃ c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) marked,
    IsTransversalArc c ∧ coord (c.toFun (1 / 4)) = 3 / 8 * Complex.I ∧
      coord (c.toFun (3 / 4)) = 3 / 8 * Complex.I := by
  let s : ℝ → ℝ := fun t => 2 * t - 1
  let f : ℝ → ℂ := fun t =>
    (s t * (4 * s t ^ 2 - 1) / 3 : ℝ) + ((1 - s t ^ 2) / 2 : ℝ) * Complex.I
  have hs : ContDiff ℝ ∞ s := by fun_prop
  have hf : ContDiff ℝ ∞ f := by
    refine (Complex.ofRealCLM.contDiff.comp
      (?_ : ContDiff ℝ ∞ fun t : ℝ => s t * (4 * s t ^ 2 - 1) / 3)).add
      ((Complex.ofRealCLM.contDiff.comp
        (?_ : ContDiff ℝ ∞ fun t : ℝ => (1 - s t ^ 2) / 2)).mul contDiff_const)
    all_goals fun_prop
  have hd : ∀ t, deriv f t = (8 * s t ^ 2 - 2 / 3 : ℝ) + (-2 * s t : ℝ) * Complex.I := fun t => by
    have h0 : HasDerivAt s 2 t :=
      (((hasDerivAt_id t).const_mul 2).sub_const 1).congr_deriv (mul_one 2)
    have h1 := (h0.mul (((h0.pow 2).const_mul 4).sub_const 1)).div_const 3
    have h2 := ((h0.pow 2).const_sub 1).div_const 2
    refine (h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).deriv.trans ?_
    simp only [Pi.pow_apply]
    push_cast
    ring
  have hre : ∀ t, (f t).re = s t * (4 * s t ^ 2 - 1) / 3 := fun t => by
    simp only [f, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]
    ring
  have him : ∀ t, (f t).im = (1 - s t ^ 2) / 2 := fun t => by
    simp only [f, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]
    ring
  have hn : ∀ t, 1 - ‖f t‖ ^ 2 = (1 - s t ^ 2) * (3 / 4 + 41 / 36 * s t ^ 2 + 16 / 9 * s t ^ 4) :=
    fun t => by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      ring
  have hlt : ∀ t ∈ Ioo (0 : ℝ) 1, ‖f t‖ < 1 := fun t ht => by
    have h1 : 0 < 1 - s t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [← sq_lt_one_iff₀ (norm_nonneg _), ← sub_pos, hn]
    positivity
  have h0 : f 0 = -1 := Complex.ext (by rw [hre]; norm_num [s]) (by rw [him]; norm_num [s])
  have h1 : f 1 = 1 := Complex.ext (by rw [hre]; norm_num [s]) (by rw [him]; norm_num [s])
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ 1 := fun t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    exacts [by rw [h0, norm_neg, norm_one], by rw [h1, norm_one], (hlt t h).le]
  have hd0 : ∀ t ∈ Icc (0 : ℝ) 1, deriv f t ≠ 0 := fun t _ h => by
    rw [hd] at h
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, zero_add,
      mul_one, Complex.zero_im, neg_mul, neg_eq_zero] at hi
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero, Complex.zero_re] at hr
    nlinarith
  refine ⟨arc f hf hd0 hle (by simp [h0]) (by simp [h1]) hlt,
    (isTransversalArc_disc_iff rfl hf fun t ht => coord_arc ht).2 ?_, ?_, ?_⟩
  · rintro t (rfl | rfl)
    · rw [h0, hd, Complex.inner]
      norm_num [s]
    · rw [h1, hd, Complex.inner]
      norm_num [s]
  all_goals
    rw [coord_arc (by norm_num)]
    exact Complex.ext (by rw [hre]; norm_num [s]) (by rw [him]; norm_num [s])

end Disc

end Published2.MarkedSurface.TransversalArcSanity
