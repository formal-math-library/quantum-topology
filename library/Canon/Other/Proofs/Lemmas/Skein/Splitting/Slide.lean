import Canon.Other.Proofs.Lemmas.Skein.Splitting.Configuration
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.BandWithin

/-!
# Sliding a tangle inside a slot

A configuration may be replaced by one with the same curves near their ends at distance one from
the edge: every framed point of the first goes to the point of the second at the same time of the
same curve, and the other framed points stay. The strands of a tangle so moved are again bands.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Splitting

open Bigon (StripCurve coordSet IsPairPart IsStripTangle)

variable {n m : ℕ}

/-- A configuration in a slot: curves in the strip whose ends on the edge have middle heights. -/
structure IsSlotPart (loop : Fin n → StripCurve) (arc : Fin m → StripCurve) : Prop where
  isStripTangle : IsStripTangle loop arc
  edge : ∀ i b, (arc i).x (endTime b) = 0 → (arc i).z (endTime b) ∈ Ioo (1 / 4 : ℝ) (3 / 4)

/-- A configuration of two strands in the bigon is one in a slot. -/
lemma IsSlotPart.of_isPairPart {bl bt : ℝ} {loop : Fin n → StripCurve}
    {arc : Fin m → StripCurve} (h : IsPairPart bl bt loop arc) : IsSlotPart loop arc :=
  ⟨h.isStripTangle, fun i b hx => (h.arc_zone i _ (endTime_mem b)).2.1 hx⟩

/-- A replacement of a configuration: the ends keep their first coordinates, and near an end at
distance one the arcs are unchanged. -/
structure IsMove (loop : Fin n → StripCurve) (arc : Fin m → StripCurve)
    (loop' : Fin n → StripCurve) (arc' : Fin m → StripCurve) : Prop where
  source : IsSlotPart loop arc
  target : IsSlotPart loop' arc'
  ends : ∀ i b, (arc' i).x (endTime b) = (arc i).x (endTime b)
  exit : ∀ i b, (arc i).x (endTime b) = 1 → (arc' i).coord =ᶠ[𝓝[Icc 0 1] endTime b] (arc i).coord

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}

namespace Slot

variable (W : Slot o) {loop loop' : Fin n → StripCurve} {arc arc' : Fin m → StripCurve}

/-- The replacement of framed points. -/
def slide (loop : Fin n → StripCurve) (arc : Fin m → StripCurve) (loop' : Fin n → StripCurve)
    (arc' : Fin m → StripCurve) : FramedPoint F → FramedPoint F :=
  Function.extend
    (fun p : {p : (Fin n ⊕ Fin m) × ℝ // p.2 ∈ curvePeriod p.1} =>
      W.frame ((curves loop arc p.1.1).coord p.1.2))
    (fun p => W.frame ((curves loop' arc' p.1.1).coord p.1.2)) id

/-- A framed point of the slot determines its coordinates. -/
lemma frame_injOn : InjOn W.frame {q | 0 ≤ q.1} := fun _ hq _ hq' e =>
  W.point_injOn hq hq' (congrArg (fun p : FramedPoint F => p.proj) e)

variable {W}

/-- A point of the first configuration goes to the point of the second at the same time. -/
lemma slide_frame (h : IsStripTangle loop arc) (h' : IsStripTangle loop' arc')
    {k : Fin n ⊕ Fin m} {w : ℝ} (hw : w ∈ curveTimes k) :
    W.slide loop arc loop' arc' (W.frame ((curves loop arc k).coord w)) =
      W.frame ((curves loop' arc' k).coord w) := by
  rw [← Configuration.coord_reduceTime h, ← Configuration.coord_reduceTime h']
  have hinj : Injective fun p : {p : (Fin n ⊕ Fin m) × ℝ // p.2 ∈ curvePeriod p.1} =>
      W.frame ((curves loop arc p.1.1).coord p.1.2) := ?_
  · exact hinj.extend_apply _ _ ⟨(k, reduceTime k w), reduceTime_mem hw⟩
  rintro ⟨⟨j, s⟩, hs⟩ ⟨⟨j', s'⟩, hs'⟩ e
  have e' := W.frame_injOn (Configuration.x_mem h (curvePeriod_subset _ hs)).1
    (Configuration.x_mem h (curvePeriod_subset _ hs')).1 e
  obtain ⟨rfl, hr⟩ := Configuration.eq_of_coord_eq h (curvePeriod_subset _ hs)
    (curvePeriod_subset _ hs') e'
  have hred : ∀ u ∈ curvePeriod (n := n) (m := m) j, reduceTime j u = u := fun u hu => by
    rcases j with i | i
    exacts [Int.fract_eq_self.2 hu, rfl]
  rw [hred s hs, hred s' hs'] at hr
  simp only [hr]

/-- Other framed points stay. -/
lemma slide_of_notMem (h : IsStripTangle loop arc) {p : FramedPoint F}
    (hp : p ∉ W.frame '' coordSet loop arc) : W.slide loop arc loop' arc' p = p :=
  extend_apply' _ _ _ fun ⟨⟨⟨_, _⟩, hs⟩, e⟩ =>
    hp ⟨_, Configuration.coord_mem h (curvePeriod_subset _ hs), e⟩

end Slot

namespace Outlet

variable {O : Outlet o} {loop loop' : Fin n → StripCurve} {arc arc' : Fin m → StripCurve}
  {ν μ : Fin m → ℤˣ} {T : StatedTangle F} {γ : ℝ → FramedPoint F} {J : Set ℝ} {t : ℝ}
  [T2Space F]

/-- Along a curve in the tangle, near a given time either all points stay, or they are the points
of one curve of the configuration at times near one time, short of the far side. -/
lemma IsFilled.dichotomy (h : O.IsFilled loop arc ν μ T) (hm : IsMove loop arc loop' arc')
    (hγ : MapsTo γ J T.support) (ht : t ∈ J)
    (hc : ContinuousWithinAt (fun u => (γ u).proj) J t) :
    (∀ᶠ u in 𝓝[J] t, O.slide loop arc loop' arc' (γ u) = γ u) ∨
      ∃ k, ∃ w ∈ curveTimes k, (curves loop arc k).x w < 1 ∧
        γ t = O.frame ((curves loop arc k).coord w) ∧
        ∀ ε > 0, ∀ᶠ u in 𝓝[J] t, ∃ w' ∈ curveTimes k,
          |w' - w| < ε ∧ γ u = O.frame ((curves loop arc k).coord w') := by
  have hs := hm.source.isStripTangle
  by_cases hy : (γ t).proj ∈ O.point '' coordSet loop arc
  swap
  · refine .inl ?_
    filter_upwards [hc.preimage_mem_nhdsWithin
      ((O.isClosed_image_coordSet hs).isOpen_compl.mem_nhds hy)] with u hu
    exact Slot.slide_of_notMem hs fun ⟨q, hq, e⟩ =>
      hu ⟨q, hq, congrArg (fun p : FramedPoint F => p.proj) e⟩
  obtain ⟨q, hq, hqt⟩ := hy
  obtain ⟨k, w, hw, rfl⟩ := (mem_coordSet_iff_curves hs).1 hq
  have hw' := curvePeriod_subset k hw
  have hframe : ∀ {u}, u ∈ J → ∀ {w'}, w' ∈ curveTimes k →
      (γ u).proj = O.point ((curves loop arc k).coord w') →
        γ u = O.frame ((curves loop arc k).coord w') := fun hu _ hw'' e =>
    T.eq_of_mem_support (hγ hu) (h.frame_mem (Configuration.coord_mem hs hw'')) e
  have hnear : ∀ ε > 0, ∀ᶠ u in 𝓝[J] t, (γ u).proj ∈ O.point '' coordSet loop arc →
      ∃ w' ∈ curveTimes k, |w' - w| < ε ∧ γ u = O.frame ((curves loop arc k).coord w') := by
    intro ε hε
    have hev := O.eventually_near hs hw' hε
    rw [hqt] at hev
    filter_upwards [hc.eventually hev, self_mem_nhdsWithin] with u hu huJ hmem
    obtain ⟨w', hw'', hlt, e⟩ := hu hmem
    exact ⟨w', hw'', hlt, hframe huJ hw'' e⟩
  rcases eq_or_lt_of_le (Configuration.x_mem hs hw').2 with hx | hx
  · refine .inl ?_
    obtain ⟨i, b, rfl, rfl⟩ := Configuration.exists_end hs hw' (.inr hx)
    obtain ⟨ε, hε, hsame⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (hm.exit i b hx))
    filter_upwards [hnear ε hε] with u hu
    by_cases hmem : γ u ∈ O.frame '' coordSet loop arc
    swap
    · exact Slot.slide_of_notMem hs hmem
    obtain ⟨q', hq', hqu⟩ := hmem
    obtain ⟨w', hw'', hlt, e⟩ := hu ⟨q', hq', congrArg (fun p : FramedPoint F => p.proj) hqu⟩
    rw [e, Slot.slide_frame hs hm.target.isStripTangle hw'']
    exact congrArg O.frame (hsame (by rwa [Real.dist_eq]) hw'')
  · refine .inr ⟨k, w, hw', hx, hframe ht hw' hqt.symm, fun ε hε => ?_⟩
    have hin : (γ t).proj ∈ O.inner :=
      ⟨_, ⟨⟨(Configuration.x_mem hs hw').1, hx⟩, Configuration.z_mem hs hw'⟩, hqt⟩
    filter_upwards [hnear ε hε, hc.preimage_mem_nhdsWithin (O.isOpen_inner.mem_nhds hin),
      self_mem_nhdsWithin] with u hu huin huJ
    obtain ⟨q, hq, e⟩ := (h.cases (hγ huJ)).resolve_left fun hr => O.avoids _ hr huin
    exact hu ⟨q, hq, (congrArg (fun p : FramedPoint F => p.proj) e).symm⟩

/-- Short of the far side the time on the curve of the configuration is a smooth function. -/
lemma IsFilled.exists_param (h : O.IsFilled loop arc ν μ T)
    (hm : IsMove loop arc loop' arc') (hband : IsBandWithinAt γ J t)
    (hγ : MapsTo γ J T.support) (ht : t ∈ J)
    (hd : ¬ ∀ᶠ u in 𝓝[J] t, O.slide loop arc loop' arc' (γ u) = γ u) :
    ∃ (k : Fin n ⊕ Fin m) (g : ℝ → ℝ), g t ∈ curveTimes k ∧
      (curves loop arc k).x (g t) < 1 ∧ ContDiffWithinAt ℝ ∞ g J t ∧
      ∀ᶠ u in 𝓝[J] t, g u ∈ curveTimes k ∧ γ u = O.frame ((curves loop arc k).coord (g u)) := by
  have hc : ContinuousWithinAt (fun u => (γ u).proj) J t :=
    (FiberBundle.continuous_proj _ _).continuousAt.comp_continuousWithinAt
        hband.1.continuousWithinAt
  obtain ⟨k, w, hw, hx, hγt, hnear⟩ := (h.dichotomy hm hγ ht hc).resolve_left hd
  have hs := hm.source.isStripTangle
  have hv : curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) (curves loop arc k).coord w ≠ 0 := by
    rw [curveVelocity, mfderiv_eq_fderiv]
    show (fderiv ℝ (curves loop arc k).coord w : ℝ → ℝ × ℝ × ℝ) 1 ≠ 0
    rw [fderiv_apply_one_eq_deriv, (Configuration.hasDerivAt_coord hs k w).deriv]
    intro e
    obtain ⟨e1, e2, -⟩ := Prod.ext_iff.1 e |>.imp id Prod.ext_iff.1
    exact (Configuration.regular hs hw).elim (fun h => h e1) fun h => h e2
  obtain ⟨φ, hφ, hleft⟩ :=
    exists_contMDiffAt_leftInverse (Configuration.contDiff_coord hs k).contMDiff hv
  have hx0 := (Configuration.x_mem hs hw).1
  have hrange : (γ t).proj.1 ∈ range O.chart := by rw [hγt]; exact ⟨_, rfl⟩
  have hcoord : O.coord (γ t).proj = (curves loop arc k).coord w := by
    rw [hγt, Slot.proj_frame, O.coord_point hx0]
  have hproj : ContMDiffWithinAt 𝓘(ℝ) thickeningModel ∞ (fun u => (γ u).proj) J t :=
    (Bundle.contMDiff_proj _).contMDiffAt.comp_contMDiffWithinAt t hband.1
  refine ⟨k, fun u => φ (O.coord (γ u).proj), ?_, ?_, ?_, ?_⟩
  · simp only [hcoord, hleft.self_of_nhds]; exact hw
  · simp only [hcoord, hleft.self_of_nhds]; exact hx
  · rw [← contMDiffWithinAt_iff_contDiffWithinAt]
    refine ContMDiffAt.comp_contMDiffWithinAt t (g := φ) ?_
      ((O.contMDiffAt_coord hrange).comp_contMDiffWithinAt t hproj)
    rw [hcoord]; exact hφ
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hleft
    filter_upwards [hnear ε hε] with u ⟨w', hw', hlt, e⟩
    have : φ (O.coord (γ u).proj) = w' := by
      rw [e, Slot.proj_frame, O.coord_point (Configuration.x_mem hs hw').1,
        hball (by rwa [Real.dist_eq])]
    exact ⟨this.symm ▸ hw', this.symm ▸ e⟩

omit [T2Space F] in
/-- The velocity of a curve of a configuration run at the times `g`. -/
lemma hasMFDerivWithinAt_frame_comp {c : StripCurve} {d : ℝ × ℝ × ℝ} {g : ℝ → ℝ} {g' : ℝ}
    (ht : t ∈ J) (hg : HasDerivWithinAt g g' J t) (hc : HasDerivAt c.coord d (g t))
    (h0 : ∀ᶠ u in 𝓝[J] t, 0 ≤ c.x (g u))
    (he : ∀ᶠ u in 𝓝[J] t, γ u = O.frame (c.coord (g u))) :
    ∃ v : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ,
      HasMFDerivWithinAt 𝓘(ℝ) thickeningModel (fun u => (γ u).proj) J t v ∧
        v 1 = (g' • differential (𝓡∂ 2) (𝓡∂ 2) O.chart (planeCoords (c.x (g t)) (c.y (g t)))
          (!₂[d.1, d.2.1] : EuclideanSpace ℝ (Fin 2)), O.size * (g' * d.2.2)) := by
  obtain ⟨S, hS, hS'⟩ := (h0.and he).exists_mem
  have htS : t ∈ S := mem_of_mem_nhdsWithin ht hS
  have hcg : HasDerivWithinAt (fun u => c.coord (g u)) (g' • d) (J ∩ S) t :=
    hc.scomp_hasDerivWithinAt t (hg.mono inter_subset_left)
  obtain ⟨v, hv, hv1⟩ := O.hasMFDerivWithinAt_point (J := J ∩ S) ⟨ht, htS⟩ hcg
    fun u hu => (hS' u hu.2).1
  refine ⟨v, ?_, ?_⟩
  · refine (hv.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hS)).congr_of_eventuallyEq
      ?_ (congrArg (fun p : FramedPoint F => p.proj) (hS' t htS).2)
    exact he.mono fun u hu => congrArg (fun p : FramedPoint F => p.proj) hu
  · rw [hv1, ← map_smul]
    refine Prod.ext ?_ rfl
    show differential (𝓡∂ 2) (𝓡∂ 2) O.chart _ (!₂[_, _] : EuclideanSpace ℝ (Fin 2)) =
      differential (𝓡∂ 2) (𝓡∂ 2) O.chart _ (g' • (!₂[_, _] : EuclideanSpace ℝ (Fin 2)))
    refine congrArg _ (PiLp.ext fun i => ?_)
    fin_cases i <;> simp

omit [T2Space F] in
/-- The vector of a point of a slot. -/
lemma vector_frame (q : ℝ × ℝ × ℝ) :
    (O.frame q).vector = ((0 : EuclideanSpace ℝ (Fin 2)), O.size / 4) := rfl

/-- A moved strand is a band, which meets the edge transversally. -/
lemma IsFilled.isBand_slide (h : O.IsFilled loop arc ν μ T)
    (hm : IsMove loop arc loop' arc') (hband : IsBandWithinAt γ J t)
    (hγ : MapsTo γ J T.support) (ht : t ∈ J) (hJ : UniqueDiffWithinAt ℝ J t) :
    ∃ v : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ,
      IsBandWithinAt (fun u => O.slide loop arc loop' arc' (γ u)) J t ∧
      HasMFDerivWithinAt 𝓘(ℝ) thickeningModel
        (fun u => (O.slide loop arc loop' arc' (γ u)).proj) J t v ∧
      ((𝓡∂ 2).IsBoundaryPoint (γ t).proj.1 →
        (∀ w : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ,
          HasMFDerivWithinAt 𝓘(ℝ) thickeningModel (fun u => (γ u).proj) J t w → (w 1).1 0 ≠ 0) →
        (v 1).1 0 ≠ 0) := by
  by_cases hd : ∀ᶠ u in 𝓝[J] t, O.slide loop arc loop' arc' (γ u) = γ u
  · have htd := hd.self_of_nhdsWithin ht
    obtain ⟨v, hv, -⟩ := hband.2
    exact ⟨v, hband.congr hd htd, hv.congr_of_eventuallyEq
      (hd.mono fun u hu => congrArg (fun p : FramedPoint F => p.proj) hu)
      (congrArg (fun p : FramedPoint F => p.proj) htd), fun _ hw => hw v hv⟩
  obtain ⟨k, g, hgt, hx, hg, hev⟩ := h.exists_param hm hband hγ ht hd
  have hs := hm.source.isStripTangle
  have hs' := hm.target.isStripTangle
  have hg' := (hg.differentiableWithinAt (by simp)).hasDerivWithinAt
  obtain ⟨hevg, hevγ⟩ := eventually_and.1 hev
  have hγt := hevγ.self_of_nhdsWithin ht
  obtain ⟨v₀, hv₀, hv₀1⟩ := hasMFDerivWithinAt_frame_comp (O := O) ht hg'
    (Configuration.hasDerivAt_coord hs k (g t))
    (hevg.mono fun u hu => (Configuration.x_mem hs hu).1) hevγ
  obtain ⟨v, hv, hi⟩ := hband.2
  have hne : derivWithin g J t ≠ 0 := by
    intro e
    refine hi.ne_zero 0 ?_
    show v 1 = 0
    rw [(uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hJ).eq hv hv₀, hv₀1, e]
    simp
  have hnew : ∀ᶠ u in 𝓝[J] t, O.slide loop arc loop' arc' (γ u) =
      O.frame ((curves loop' arc' k).coord (g u)) :=
    hev.mono fun u hu => by rw [hu.2, Slot.slide_frame hs hs' hu.1]
  obtain ⟨v', hv', hv'1⟩ := hasMFDerivWithinAt_frame_comp (O := O)
    (γ := fun u => O.slide loop arc loop' arc' (γ u)) ht hg'
    (Configuration.hasDerivAt_coord hs' k (g t))
    (hevg.mono fun u hu => (Configuration.x_mem hs' hu).1) hnew
  refine ⟨v', ⟨?_, v', hv', ?_⟩, hv', fun hb _ => ?_⟩
  · obtain ⟨S, hS, hS'⟩ := hev.exists_mem
    have hsm : ContDiffWithinAt ℝ ∞ (fun u => (curves loop' arc' k).coord (g u)) (J ∩ S) t :=
      (Configuration.contDiff_coord hs' k).comp_contDiffWithinAt (hg.mono inter_subset_left)
    exact ((O.contMDiffWithinAt_frame (s := J ∩ S) ⟨ht, mem_of_mem_nhdsWithin ht hS⟩ hsm
      fun u hu => (Configuration.x_mem hs' (hS' u hu.2).1).1).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin hS)).congr_of_eventuallyEq hnew
          (hnew.self_of_nhdsWithin ht)
  · simp only []
    rw [hv'1, hnew.self_of_nhdsWithin ht, vector_frame]
    refine linearIndependent_vertical ?_ (div_ne_zero O.size_pos.ne' (by norm_num))
    refine smul_ne_zero hne fun e => ?_
    have := (O.positive.bijective_differential _).1 (e.trans (map_zero _).symm)
    rcases Configuration.regular hs' hgt with h' | h'
    exacts [h' (by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) this),
      h' (by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) this)]
  · have hx0 : (curves loop arc k).x (g t) = 0 := by
      rcases eq_or_lt_of_le (Configuration.x_mem hs hgt).1 with e | e
      · exact e.symm
      rw [hγt] at hb
      exact absurd hb ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (O.isInteriorPoint_surf e _))
    obtain ⟨i, b, rfl, hb'⟩ := Configuration.exists_end hs hgt (.inl hx0)
    have hx0' : (arc' i).x (g t) = 0 := by
      rw [hb', hm.ends, ← hb']; exact hx0
    rw [hv'1]
    show derivWithin g J t • (differential (𝓡∂ 2) (𝓡∂ 2) O.chart _ _ 0) ≠ 0
    refine smul_ne_zero hne (O.positive.differential_ne_zero ?_ ?_)
    · show (planeCoords ((arc' i).x (g t)) _).1 0 = 0
      rw [hx0']; exact planeCoords_zero le_rfl
    · show deriv (arc' i).x (g t) ≠ 0
      rw [hb']; exact (hs'.arcs i).transverse b

end Outlet

end Canon.Skein.Splitting

end
