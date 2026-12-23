import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.AxisChart
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Bands
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Corner
import Canon.Other.Proofs.Skein.Curves

/-!
# Transverse curves give crossing charts

Two families of disjoint simple closed curves on an oriented surface, transverse to one another,
have crossing charts at their common points.

## Main results

* `exists_axisChart`: two transverse curves are the axes of a positive chart;
* `CurveSystem.isTransverse_of_curves`: systems of transverse curves are transverse.
-/

noncomputable section

open Set Filter Function Module Metric
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : ManifoldOrientation (𝓡 2) S}

/-- The reflection of the plane in its first axis. -/
def axisFlip : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Nice.pairEquiv.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.neg ℝ))).trans Nice.pairEquiv.symm

theorem axisFlip_apply (v : EuclideanSpace ℝ (Fin 2)) :
    axisFlip v 0 = v 0 ∧ axisFlip v 1 = -v 1 := by
  simp [axisFlip]

theorem det_axisFlip : (axisFlip : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).det = -1 := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, axisFlip_apply]

/-- The reflection reverses the plane. -/
theorem preservesOrientation_axisFlip :
    PreservesOrientation (axisFlip : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap
      (-euclideanOrientation 2) (euclideanOrientation 2) := by
  have h : ¬PreservesOrientation (axisFlip : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap
      (euclideanOrientation 2) (euclideanOrientation 2) := fun h => by
    have hd := (preservesOrientation_self_iff_det_pos _ _).1 h
    rw [show LinearMap.det _ = (axisFlip : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).det from rfl,
      det_axisFlip] at hd
    norm_num at hd
  rw [← preservesOrientation_neg_iff, show -(-euclideanOrientation 2) = euclideanOrientation 2 from
    neg_neg (euclideanOrientation 2)]
  exact (preservesOrientation_or_neg axisFlip.bijective _ _).resolve_left h

/-- Two transverse curves are, near a common point, the axes of a positive chart centred there. -/
theorem exists_axisChart (o : ManifoldOrientation (𝓡 2) S) {γ δ : SimpleClosedCurve (𝓡 2) S}
    (ht : γ.IsTransverse δ) {s t : ℝ} (hst : γ s = δ t) :
    ∃ c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), IsPositiveChart o c ∧
      γ s ∈ c.source ∧ c (γ s) = 0 ∧ (∀ᶠ z in 𝓝 (γ s), z ∈ γ.range ↔ c z 1 = 0) ∧
        ∀ᶠ z in 𝓝 (γ s), z ∈ δ.range ↔ c z 0 = 0 := by
  obtain ⟨κ, ρ, hρ, hinj, hκ1, hκ2, hball⟩ := exists_cornerChart o ht hst isOpen_univ trivial
  have h00 : κ 0 = γ s := by simpa [Prod.mk_zero_zero] using hκ1 0 (by simpa using hρ)
  have : BoundarylessManifold (𝓡 2) S := inferInstance
  obtain ⟨Φ, hΦ, hκΦ⟩ := isLocalDiffeomorphAt_of_injOn (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓡 2) isOpen_ball
    (fun q hq => (hball q hq).1.contMDiffWithinAt) hinj (fun q hq => (hball q hq).2.1)
    (mem_ball_self hρ (x := (0 : ℝ × ℝ)))
  let Ψ := Φ.symm.trans Nice.pairEquiv.symm.toDiffeomorph.toPartialDiffeomorph
  have hcore : ∀ c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
      c = Ψ.toOpenPartialHomeomorph → γ s ∈ c.source ∧ c (γ s) = 0 ∧
        (∀ᶠ z in 𝓝 (γ s), z ∈ γ.range ↔ c z 1 = 0) ∧
          ∀ᶠ z in 𝓝 (γ s), z ∈ δ.range ↔ c z 0 = 0 := by
    rintro c rfl
    have hp : γ s ∈ Φ.target := h00 ▸ hκΦ hΦ ▸ Φ.map_source hΦ
    have hp0 : Φ.symm (γ s) = 0 := by
      rw [← h00, hκΦ hΦ]
      exact Φ.left_inv hΦ
    have hev : ∀ᶠ z in 𝓝 (γ s), z ∈ Φ.target ∧ Φ.symm z ∈ ball (0 : ℝ × ℝ) ρ :=
      Filter.Eventually.and (Φ.open_target.mem_nhds hp)
        ((Φ.contMDiffOn_invFun.continuousOn.continuousAt
            (Φ.open_target.mem_nhds hp)).preimage_mem_nhds
          (show ball (0 : ℝ × ℝ) ρ ∈ 𝓝 (Φ.symm (γ s)) by rw [hp0]; exact ball_mem_nhds 0 hρ))
    refine ⟨⟨hp, trivial⟩, ?_, hev.mono fun z ⟨hz, hzb⟩ => ?_, hev.mono fun z ⟨hz, hzb⟩ => ?_⟩
    · show Nice.pairEquiv.symm (Φ.symm (γ s)) = 0
      rw [hp0, map_zero]
    all_goals
      have hzκ : κ (Φ.symm z) = z := (hκΦ (Φ.map_target hz)).trans (Φ.right_inv hz)
      have habs : ∀ {x : ℝ × ℝ}, x ∈ ball (0 : ℝ × ℝ) ρ → |x.1| < ρ ∧ |x.2| < ρ := fun hx => by
        simpa [Prod.norm_def, Real.norm_eq_abs] using mem_ball_zero_iff.1 hx
    · show z ∈ γ.range ↔ Nice.pairEquiv.symm (Φ.symm z) 1 = 0
      rw [Nice.pairEquiv_symm_apply_one]
      constructor
      · rintro ⟨r, hr⟩
        exact (hball _ hzb).2.2.2.1 r (hr.trans hzκ.symm)
      · intro h
        refine ⟨s + (Φ.symm z).1, ?_⟩
        rw [← hκ1 _ (habs hzb).1]
        exact (congrArg κ (Prod.ext rfl h.symm : ((Φ.symm z).1, (0 : ℝ)) = Φ.symm z)).trans hzκ
    · show z ∈ δ.range ↔ Nice.pairEquiv.symm (Φ.symm z) 0 = 0
      rw [Nice.pairEquiv_symm_apply_zero]
      constructor
      · rintro ⟨r, hr⟩
        exact (hball _ hzb).2.2.2.2 r (hr.trans hzκ.symm)
      · intro h
        refine ⟨t + (Φ.symm z).2, ?_⟩
        rw [← hκ2 _ (habs hzb).2]
        exact (congrArg κ (Prod.ext h.symm rfl : ((0 : ℝ), (Φ.symm z).2) = Φ.symm z)).trans hzκ
  obtain ⟨hp, h0, hγ, hδ⟩ := hcore _ rfl
  set c := Ψ.toOpenPartialHomeomorph
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S :=
    c.mem_maximalAtlas_of_contMDiffOn Ψ.contMDiffOn_toFun Ψ.contMDiffOn_invFun
  have hd : ∀ z ∈ c.source, Bijective (differential (𝓡 2) (𝓡 2) c z) := fun z hz =>
    bijective_differential (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ Ψ hz) (by simp)
  have hne : ∀ {z}, z ∈ c.source → MDifferentiableAt (𝓡 2) (𝓡 2) c z := fun hz =>
    (contMDiffAt_of_mem_maximalAtlas hc hz).mdifferentiableAt (by simp)
  rcases preservesOrientationAt_or_neg (o := o) (o' := standardOrientation 2) (hd _ hp) with h | h
  · obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1
      ((h.eventually ((contMDiffAt_of_mem_maximalAtlas hc hp).of_le (by simp))).and
        (c.open_source.mem_nhds hp : ∀ᶠ z in 𝓝 (γ s), z ∈ c.source))
    refine ⟨c.restrOpen W hWo, ⟨(c.restrOpen W hWo).mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hc).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left),
      fun z hz => (hW z hz.2).1⟩, ⟨hp, hpW⟩, h0, hγ, hδ⟩
  · obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1
      ((h.eventually ((contMDiffAt_of_mem_maximalAtlas hc hp).of_le (by simp))).and
        (c.open_source.mem_nhds hp : ∀ᶠ z in 𝓝 (γ s), z ∈ c.source))
    let Ψ' := Ψ.trans axisFlip.toDiffeomorph.toPartialDiffeomorph
    set c' := Ψ'.toOpenPartialHomeomorph.restrOpen W hWo
    have hc' : c' ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S :=
      c'.mem_maximalAtlas_of_contMDiffOn (Ψ'.contMDiffOn_toFun.mono inter_subset_left)
        (Ψ'.contMDiffOn_invFun.mono inter_subset_left)
    refine ⟨c', ⟨hc', fun z hz => ?_⟩, ⟨⟨hp, trivial⟩, hpW⟩,
      show axisFlip (c (γ s)) = 0 by rw [h0, map_zero],
      hγ.mono fun z hz => hz.trans ?_, hδ.mono fun z hz => hz.trans ?_⟩
    · have hzc : z ∈ c.source := hz.1.1
      have hD : differential (𝓡 2) (𝓡 2) c' z =
          (axisFlip : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).comp (differential (𝓡 2) (𝓡 2) c z) := by
        have h1 := mfderiv_comp z (f := c) (g := axisFlip)
          axisFlip.differentiableAt.mdifferentiableAt (hne hzc)
        rw [mfderiv_eq_fderiv, axisFlip.fderiv] at h1
        exact h1
      rw [hD]
      exact PreservesOrientation.comp (hW z hz.2).1 preservesOrientation_axisFlip
    · show c z 1 = 0 ↔ axisFlip (c z) 1 = 0
      rw [(axisFlip_apply _).2, neg_eq_zero]
    · show c z 0 = 0 ↔ axisFlip (c z) 0 = 0
      rw [(axisFlip_apply _).1]

/-- A system of two families of disjoint curves, transverse to one another, is transverse. -/
theorem CurveSystem.isTransverse_of_curves (o : ManifoldOrientation (𝓡 2) S) {m k : ℕ}
    {H : CurveSystem S m k} {a b : Fin m → SimpleClosedCurve (𝓡 2) S}
    (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hA : ∀ i, H.alpha i = (a i).range) (hB : ∀ i, H.beta i = (b i).range)
    (hab : ∀ i j, (a i).IsTransverse (b j)) : H.IsTransverse o := by
  rintro p ⟨hpa, hpb⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hpa
  obtain ⟨j, hj⟩ := mem_iUnion.1 hpb
  rw [hA] at hi
  rw [hB] at hj
  obtain ⟨s, rfl⟩ := hi
  obtain ⟨t, ht⟩ := hj
  obtain ⟨c, hc, hp, h0, hγ, hδ⟩ := exists_axisChart o (hab i j) ht.symm
  refine nonempty_crossingChart hc hp h0 ?_ ?_
  · have hev : ∀ᶠ z in 𝓝 (a i s), ∀ l, l ≠ i → z ∉ (a l).range :=
      eventually_all.2 fun l => by
        by_cases hl : l = i
        · exact Eventually.of_forall fun z h => absurd hl h
        · filter_upwards [(a l).isCompact_range.isClosed.isOpen_compl.mem_nhds fun h =>
            Set.disjoint_left.1 (ha hl) h (mem_range_self s)] with z hz _
          exact hz
    filter_upwards [hγ, hev] with z hz hother
    rw [← hz, CurveSystem.alphaUnion, mem_iUnion]
    refine ⟨fun ⟨l, hl⟩ => ?_, fun h => ⟨i, (hA i).symm ▸ h⟩⟩
    rw [hA] at hl
    rcases eq_or_ne l i with rfl | hli
    exacts [hl, absurd hl (hother l hli)]
  · have hev : ∀ᶠ z in 𝓝 (a i s), ∀ l, l ≠ j → z ∉ (b l).range :=
      eventually_all.2 fun l => by
        by_cases hl : l = j
        · exact Eventually.of_forall fun z h => absurd hl h
        · filter_upwards [(b l).isCompact_range.isClosed.isOpen_compl.mem_nhds fun h =>
            Set.disjoint_left.1 (hb hl) h (ht ▸ mem_range_self t)] with z hz _
          exact hz
    filter_upwards [hδ, hev] with z hz hother
    rw [← hz, CurveSystem.betaUnion, mem_iUnion]
    refine ⟨fun ⟨l, hl⟩ => ?_, fun h => ⟨j, (hB j).symm ▸ h⟩⟩
    rw [hB] at hl
    rcases eq_or_ne l j with rfl | hlj
    exacts [hl, absurd hl (hother l hlj)]

end Canon.Floer.Heegaard

end
