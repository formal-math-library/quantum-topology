import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartBox
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Windows
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.EndZone

/-!
# Tangles in general position over the surface

If the shadow of a tangle is immersed and any two points of the tangle over one point of the
surface lie over the interior with independent velocities, then the shadow has only finitely many
double points. If moreover no three points lie over one, it crosses itself transversally.

## Main results

* `Canon.Skein.Tangle.finite_shadowCrossings`
* `Canon.Skein.Tangle.isTransverseAt_of_independent`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T : Tangle F}

/-- The shadow of a strand. -/
def strandProj (T : Tangle F) (k : Fin T.numLoops ⊕ Fin T.numArcs) (t : ℝ) : F :=
  (T.strands k t).proj.1

/-- A strand is smooth at its times. -/
lemma contMDiffOn_strandCurve (T : Tangle F) (k : Fin T.numLoops ⊕ Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun t => (T.strands k t).proj) (times k) := by
  rcases k with i | i
  exacts [(T.closedPart.contMDiff_curve i).contMDiffOn, T.contMDiffOn_arcCurve i]

/-- The shadow of a strand is smooth at its times. -/
lemma contMDiffOn_strandProj (T : Tangle F) (k : Fin T.numLoops ⊕ Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (T.strandProj k) (times k) :=
  contMDiff_fst.comp_contMDiffOn (T.contMDiffOn_strandCurve k)

/-- The shadow of a strand is smooth near inner times. -/
lemma contMDiffAt_strandProj (T : Tangle F) {k : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}
    (ht : t ∈ Skein.innerTimes k) : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ (T.strandProj k) t :=
  (T.contMDiffOn_strandProj k).contMDiffAt
    (mem_of_superset ((Skein.isOpen_innerTimes k).mem_nhds ht) (Skein.innerTimes_subset_times k))

/-- An immersed shadow is injective near each time. -/
lemma HasImmersedShadow.exists_injOn (h : T.HasImmersedShadow)
    (k : Fin T.numLoops ⊕ Fin T.numArcs) {t : ℝ} (ht : t ∈ times k) :
    ∃ U ∈ 𝓝 t, InjOn (T.strandProj k) (U ∩ times k) := by
  rcases k with i | i
  · obtain ⟨ψ, -, hψ⟩ := exists_contMDiffAt_leftInverse (γ := T.strandProj (.inl i))
      (contMDiff_fst.comp (T.closedPart.contMDiff_curve i)) (h.loop i t)
    exact ⟨_, hψ, fun a ha b hb e =>
      (ha.1.symm.trans ((congrArg ψ e).trans hb.1) :)⟩
  · obtain ⟨U, hU, hinj, -⟩ :=
      exists_injOn_of_shadowVelocity_ne_zero (T.contMDiffOn_arcShadow i) ht (h.arc i t ht)
    exact ⟨U, hU, hinj⟩

/-- Two points of a tangle with the same shadow lie over the interior and move independently. -/
def HasIndependentPairs (T : Tangle F) : Prop :=
  ∀ k l, ∀ s ∈ times k, ∀ t ∈ times l, (T.strands k s).proj ≠ (T.strands l t).proj →
    T.strandProj k s = T.strandProj l t →
      (𝓡∂ 2).IsInteriorPoint (T.strandProj k s) ∧
        LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2))
          ![curveVelocity (𝓡∂ 2) (T.strandProj k) s, curveVelocity (𝓡∂ 2) (T.strandProj l) t]

/-- Near a pair of points with independent velocities the two branches meet once. -/
lemma exists_injOn_pair [T2Space F] {k l : Fin T.numLoops ⊕ Fin T.numArcs} {s t : ℝ}
    (hs : s ∈ Skein.innerTimes k) (ht : t ∈ Skein.innerTimes l)
    (he : T.strandProj k s = T.strandProj l t)
    (hli : LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2))
      ![curveVelocity (𝓡∂ 2) (T.strandProj k) s, curveVelocity (𝓡∂ 2) (T.strandProj l) t]) :
    ∀ᶠ w in 𝓝 (s, t), T.strandProj k w.1 = T.strandProj l w.2 → w = (s, t) := by
  set φ := extChartAt (𝓡∂ 2) (T.strandProj k s)
  have hsrc : T.strandProj k s ∈ φ.source := mem_extChartAt_source _
  have hsrc' : T.strandProj l t ∈ φ.source := he ▸ hsrc
  have hk : ContDiffAt ℝ ∞ (φ ∘ T.strandProj k) s :=
    contMDiffAt_iff_contDiffAt.1 (contMDiffAt_extChartAt.comp _ (T.contMDiffAt_strandProj hs))
  have hl : ContDiffAt ℝ ∞ (φ ∘ T.strandProj l) t :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt'
      (by rwa [← extChartAt_source (𝓡∂ 2)])).comp _ (T.contMDiffAt_strandProj ht))
  set a := deriv (φ ∘ T.strandProj k) s
  set b := deriv (φ ∘ T.strandProj l) t
  have hab : LinearIndependent ℝ ![a, b] := by
    have e1 := mfderiv_extChartAt_curveVelocity
      ((T.contMDiffAt_strandProj hs).mdifferentiableAt (by simp)) hsrc
    have e2 := mfderiv_extChartAt_curveVelocity
      ((T.contMDiffAt_strandProj ht).mdifferentiableAt (by simp)) hsrc'
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2)) ![a, b]
    simp only [a, b, φ]
    rw [← e1, ← e2]
    revert hli
    generalize curveVelocity (𝓡∂ 2) (T.strandProj k) s = u
    generalize curveVelocity (𝓡∂ 2) (T.strandProj l) t = v
    revert u v
    rw [← he]
    exact fun u v h => (linearIndependent_extChartAt_pair_iff hsrc u v).2 h
  set f : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun w => φ (T.strandProj k w.1) - φ (T.strandProj l w.2)
  have hf : ContDiffAt ℝ ∞ f (s, t) :=
    (hk.comp (s, t) contDiffAt_fst).sub (hl.comp (s, t) contDiffAt_snd)
  have hd : HasFDerivAt f (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b) (s, t) :=
    ((HasFDerivAt.comp (g := φ ∘ T.strandProj k) (f := Prod.fst) (s, t)
        (hk.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
        (hasFDerivAt_fst (p := (s, t)))).sub
      (HasFDerivAt.comp (g := φ ∘ T.strandProj l) (f := Prod.snd) (s, t)
        (hl.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
        (hasFDerivAt_snd (p := (s, t))))).congr_fderiv (by ext <;> simp [a, b])
  have hbij : Bijective (fderiv ℝ f (s, t)) := by
    rw [hd.fderiv]
    set L := ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b
    have hi : Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hab w.1 (-w.2)
        (by rw [neg_smul, ← sub_eq_add_neg]; exact hw)
      exact Prod.ext h1 (neg_eq_zero.1 h2)
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hi⟩
  obtain ⟨U, hU, hinj⟩ := exists_injOn_of_bijective_fderiv hf hbij
  filter_upwards [hU] with w hw e
  exact hinj hw (mem_of_mem_nhds hU) (by simp [f, e, he])

/-- Every point of a tangle is met within the unit interval. -/
lemma exists_strand_Icc (T : Tangle F) {y : F × ℝ} (hy : y ∈ T.image) :
    ∃ k, ∃ t ∈ Icc (0 : ℝ) 1, (T.strands k t).proj = y := by
  obtain ⟨k, t, ht, rfl⟩ := (mem_image_iff_strands T).1 hy
  rcases k with i | i
  · exact ⟨.inl i, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      congrArg (·.proj) (T.isTangle_strands.eq_of_sameTime
        ⟨rfl, ⌊t⌋, (Int.fract_add_floor t).symm, fun h => by simp at h⟩).symm⟩
  · exact ⟨.inr i, t, ht, rfl⟩

/-- With immersed shadow and independent pairs the shadow has finitely many double points. -/
theorem finite_shadowCrossings [T2Space F] (himm : T.HasImmersedShadow)
    (hind : T.HasIndependentPairs) : T.shadowCrossings.Finite := by
  have htimes : ∀ (k : Fin T.numLoops ⊕ Fin T.numArcs), Icc (0 : ℝ) 1 ⊆ times k := fun k => by
    cases k
    exacts [subset_univ _, subset_rfl]
  have hloc : ∀ (k l : Fin T.numLoops ⊕ Fin T.numArcs), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ᶠ w in 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] p,
        (T.strands k w.1).proj ≠ (T.strands l w.2).proj →
          T.strandProj k w.1 = T.strandProj l w.2 → w = p := by
    rintro k l ⟨s, t⟩ ⟨(hs : s ∈ Icc (0 : ℝ) 1), (ht : t ∈ Icc (0 : ℝ) 1)⟩
    by_cases he : T.strandProj k s = T.strandProj l t
    swap
    · have hc : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1,
          ContinuousWithinAt (T.strandProj k) (Icc 0 1) u := fun k u hu =>
        (((T.contMDiffOn_strandProj k).mono (htimes k)).continuousOn u hu)
      have h := (((hc k s hs).comp (x := (s, t)) (f := Prod.fst)
          (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) continuousWithinAt_fst fun w hw => hw.1).prodMk
        ((hc l t ht).comp (x := (s, t)) (f := Prod.snd)
          (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) continuousWithinAt_snd fun w hw => hw.2) :
          ContinuousWithinAt (fun w : ℝ × ℝ => (T.strandProj k w.1, T.strandProj l w.2))
            (Icc 0 1 ×ˢ Icc 0 1) (s, t))
      filter_upwards [h.eventually (isClosed_diagonal.isOpen_compl.mem_nhds he)] with w hw _ e
      exact absurd e hw
    by_cases hp : (T.strands k s).proj = (T.strands l t).proj
    · obtain ⟨rfl, m, rfl, hm⟩ := T.isTangle_strands.sameTime_of_proj_eq (htimes k hs)
        (htimes l ht) hp
      obtain ⟨U, hU, hinj⟩ := himm.exists_injOn k (htimes k hs)
      have hshift : Tendsto (fun u : ℝ => u - m) (𝓝 (s + m)) (𝓝 s) :=
        (continuous_id.sub continuous_const).tendsto' _ _ (add_sub_cancel_right s (m : ℝ))
      filter_upwards [nhdsWithin_le_nhds (prod_mem_nhds hU (hshift hU)), self_mem_nhdsWithin]
        with w hw hw' hne e
      exfalso
      have hmem : w.2 - m ∈ times k := by
        rcases k with i | i
        · trivial
        · simpa [hm rfl, times] using hw'.2
      have hsame : T.strands k w.2 = T.strands k (w.2 - m) :=
        T.isTangle_strands.eq_of_sameTime ⟨rfl, m, by ring, hm⟩
      refine hne ?_
      rw [hsame, hinj ⟨hw.1, htimes k hw'.1⟩ (⟨hw.2, hmem⟩ : w.2 - m ∈ U ∩ times k)
        (e.trans (congrArg (fun y : FramedPoint F => y.proj.1) hsame))]
    · obtain ⟨hint, hli⟩ := hind k l s (htimes k hs) t (htimes l ht) hp he
      filter_upwards [nhdsWithin_le_nhds (exists_injOn_pair
        (T.isTangle_strands.mem_innerTimes (htimes k hs) hint)
        (T.isTangle_strands.mem_innerTimes (htimes l ht)
          (show (𝓡∂ 2).IsInteriorPoint (T.strandProj l t) from he ▸ hint)) he hli)] with w hw _
      exact hw
  have hpairs : ∀ k l : Fin T.numLoops ⊕ Fin T.numArcs, {w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 |
      (T.strands k w.1).proj ≠ (T.strands l w.2).proj ∧
        T.strandProj k w.1 = T.strandProj l w.2}.Finite := fun k l => by
    obtain ⟨S, -, hS⟩ := (isCompact_Icc.prod isCompact_Icc).elim_nhdsWithin_subcover _ (hloc k l)
    refine S.finite_toSet.subset fun w ⟨hw, hne, he⟩ => ?_
    obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.1 (hS hw)
    exact hwp hne he ▸ hp
  refine (finite_iUnion fun k => finite_iUnion fun l =>
    (hpairs k l).image fun w => T.strandProj k w.1).subset ?_
  rintro x ⟨y, hy, z, hz, hne, rfl, hzy⟩
  obtain ⟨k, s, hs, rfl⟩ := T.exists_strand_Icc hy
  obtain ⟨l, t, ht, rfl⟩ := T.exists_strand_Icc hz
  exact mem_iUnion₂.2 ⟨k, l, (s, t), ⟨⟨hs, ht⟩, hne, hzy.symm⟩, rfl⟩

/-- With independent pairs and no three points over one, double points are transverse. -/
theorem isTransverseAt_of_independent (hind : T.HasIndependentPairs)
    (hno : ∀ y ∈ T.image, ∀ z ∈ T.image, ∀ w ∈ T.image, y.1 = z.1 → y.1 = w.1 →
      y = z ∨ y = w ∨ z = w)
    {x : F} (hx : x ∈ T.shadowCrossings) : T.IsTransverseAt x := by
  have hcurve : ∀ (k : Fin T.numLoops ⊕ Fin T.numArcs), ∀ s ∈ Skein.innerTimes k,
      T.IsCurveThrough (fun u => (T.strands k (s + u)).proj) (T.strands k s).proj ∧
        shadowVelocityZero (fun u => (T.strands k (s + u)).proj) =
          curveVelocity (𝓡∂ 2) (T.strandProj k) s := fun k s hs => by
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), s + u ∈ Skein.innerTimes k :=
      (continuous_const_add s).tendsto' 0 s (add_zero s) |>.eventually
        ((Skein.isOpen_innerTimes k).mem_nhds hs)
    refine ⟨⟨hev.mono fun u hu => ?_, by simp, hev.mono fun u hu =>
      (mem_image_iff_strands T).2 ⟨k, s + u, Skein.innerTimes_subset_times k hu, rfl⟩⟩, ?_⟩
    · exact ((T.contMDiffOn_strandCurve k).contMDiffAt (mem_of_superset
        ((Skein.isOpen_innerTimes k).mem_nhds hu) (Skein.innerTimes_subset_times k))).comp u
          (f := fun u : ℝ => s + u) (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
    · have e0 : s + (0 : ℝ) = s := add_zero s
      have e := curveVelocity_comp (γ := T.strandProj k) (h := fun u => s + u) (t := (0 : ℝ))
        ((T.contMDiffAt_strandProj (show s + 0 ∈ Skein.innerTimes k by rwa [e0])
          ).mdifferentiableAt (by simp)) (differentiableAt_id.const_add s)
      rw [show deriv (fun u => s + u) (0 : ℝ) = 1 by simp, one_smul] at e
      exact e.trans (congrArg (fun r => (curveVelocity (𝓡∂ 2) (T.strandProj k) r :
        EuclideanSpace ℝ (Fin 2))) e0)
  obtain ⟨y, hy, z, hz, hne, rfl, hzy⟩ := hx
  obtain ⟨k, s, hs, rfl⟩ := (mem_image_iff_strands T).1 hy
  obtain ⟨l, t, ht, rfl⟩ := (mem_image_iff_strands T).1 hz
  have hint := (hind k l s hs t ht hne hzy.symm).1
  refine ⟨hint, fun p hp q hq r hr h1 h2 h3 => hno p hp q hq r hr (h1.trans h2.symm)
    (h1.trans h3.symm), fun p hp q hq hpq h1 h2 => ?_⟩
  obtain ⟨k', s', hs', rfl⟩ := (mem_image_iff_strands T).1 hp
  obtain ⟨l', t', ht', rfl⟩ := (mem_image_iff_strands T).1 hq
  obtain ⟨hc, ec⟩ := hcurve k' s'
    (T.isTangle_strands.mem_innerTimes hs' (show (𝓡∂ 2).IsInteriorPoint _ from h1.symm ▸ hint))
  obtain ⟨hd, ed⟩ := hcurve l' t'
    (T.isTangle_strands.mem_innerTimes ht' (show (𝓡∂ 2).IsInteriorPoint _ from h2.symm ▸ hint))
  refine ⟨_, _, hc, hd, ?_⟩
  rw [ec, ed]
  exact (hind k' l' s' hs' t' ht' hpq (h1.trans h2.symm)).2

end Canon.Skein.Tangle

end
