import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PunctureCircle
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SectionMove
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.StrandDirections
import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Diagram

/-!
# A second section against a graph

Two diagrams in general position that run through a graph region along one section each have these
sections transverse, also at a vertex. Changing one section keeps general position as long as the
new one is transverse to the other and has the old germs at the sides.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace GraphRegion

variable {R : GraphRegion S} {g h : ℝ → ℝ} {A B D : CurveDiagram S}

/-- In a region a strand has the slope of the section. -/
lemma slope_velocity (hg : R.IsSection g) (hD : D.image ∩ R.carrier ⊆ R.graph g)
    {i : Fin D.numCurves} {t : ℝ} (ht : t ∈ innerDomain (D.isArc i))
    (hx : D.curve i t ∈ R.carrier) :
    R.coords (D.curve i t) 0 ∈ Ioo R.a R.b ∧
      R.coords (D.curve i t) 1 = g (R.coords (D.curve i t) 0) ∧
      R.coords.differential (D.curve i t)
        (curveVelocityWithin S (D.isArc i) (D.curve i) t) =
      R.coords.differential (D.curve i t)
        (curveVelocityWithin S (D.isArc i) (D.curve i) t) 0 •
        planePoint 1 (deriv g (R.coords (D.curve i t) 0)) := by
  set c := D.curve i
  set κ := R.coords
  have key : ∀ s ∈ paramDomain (D.isArc i), c s ∈ R.carrier →
      κ (c s) 0 ∈ Ioo R.a R.b ∧ κ (c s) 1 = g (κ (c s) 0) := fun s hs hc => by
    obtain ⟨u, hu, e⟩ := hD ⟨D.apply_mem_image i hs, hc⟩
    have : κ (c s) = planePoint u (g u) :=
      (congrArg κ e.symm).trans (κ.right_inv (R.bandRegion_subset_target (hg.mem_band hu)))
    simpa [this] using hu
  obtain ⟨hu, hv⟩ := key t (innerDomain_subset _ ht) hx
  refine ⟨hu, hv, ?_⟩
  have hP : paramDomain (D.isArc i) ∈ 𝓝 t :=
    mem_of_superset ((isOpen_innerDomain _).mem_nhds ht) (innerDomain_subset _)
  have hsrc : c t ∈ κ.source := (R.carrier_eq ▸ hx :).1
  have hd := (PlaneCoords.hasDerivWithinAt_comp (D.isTransverse.contMDiffOn i)
    (innerDomain_subset _ ht) hsrc).hasDerivAt hP
  set w := κ.differential (c t) (curveVelocityWithin S (D.isArc i) c t)
  have h0 : HasDerivAt (fun s => κ (c s) 0) (w 0) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hd
  have h1 : HasDerivAt (fun s => κ (c s) 1) (w 1) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hd
  have hg' : HasDerivAt g (deriv g (κ (c t) 0)) (κ (c t) 0) :=
    ((hg.1.contDiffAt (Icc_mem_nhds hu.1 hu.2)).differentiableAt (by simp)).hasDerivAt
  have hev : (fun s => κ (c s) 1) =ᶠ[𝓝 t] fun s => g (κ (c s) 0) := by
    filter_upwards [hP, ((D.isTransverse.continuousOn i).continuousAt hP).preimage_mem_nhds
      (R.isOpen_carrier.mem_nhds hx)] with s hs hc
    exact (key s hs hc).2
  have h2 : w 1 = deriv g (κ (c t) 0) * w 0 :=
    h1.unique ((hg'.comp t h0).congr_of_eventuallyEq hev)
  ext k; fin_cases k <;> simp [h2, mul_comm]

/-- Along one section there are no crossings. -/
lemma notMem_crossingPoints (hg : R.IsSection g) (hD : D.image ∩ R.carrier ⊆ R.graph g)
    {x : S.carrier} (hx : x ∈ R.carrier) : x ∉ D.crossingPoints := by
  rintro ⟨i, j, s, hs, t, ht, rfl, hjt, hne⟩
  have hli := D.isTransverse.2.2.2.2.2.1 i j s hs t ht hjt.symm hne
  obtain ⟨-, -, e1⟩ := slope_velocity hg hD hs hx
  obtain ⟨-, -, e2⟩ := slope_velocity hg hD ht (hjt ▸ hx)
  rw [hjt] at e2
  rw [PlaneCoords.linearIndependent_iff (R.carrier_eq ▸ hx :).1, e1, e2] at hli
  generalize R.coords.differential (D.curve i s)
    (curveVelocityWithin S (D.isArc i) (D.curve i) s) 0 = p at hli
  generalize R.coords.differential (D.curve i s)
    (curveVelocityWithin S (D.isArc j) (D.curve j) t) 0 = q at hli
  rcases eq_or_ne p 0 with rfl | hp
  · exact hli.ne_zero 0 (by simp)
  · exact hp (neg_eq_zero.1 (LinearIndependent.pair_iff.1 hli q (-p)
      (by rw [smul_smul, smul_smul, neg_mul, neg_smul, mul_comm, add_neg_cancel])).2)

/-- At a zero of their difference two sections of diagrams in general position are transverse. -/
lemma deriv_sub_ne_zero (hg : R.IsSection g) (hh : R.IsSection h)
    (hA : A.image ∩ R.carrier = R.graph h) (hB : B.image ∩ R.carrier = R.graph g)
    (hgp : A.IsInGeneralPosition B) {u : ℝ} (hu : u ∈ Ioo R.a R.b) (he : g u - h u = 0) :
    deriv (fun u => g u - h u) u ≠ 0 := by
  set x := R.coords.invFun (planePoint u (g u))
  have hx : x ∈ R.carrier := ⟨_, hg.mem_band hu, rfl⟩
  have hxm : x ∉ S.marked := (R.carrier_subset_freePoints hx).2
  have hxA : x ∈ A.image ∩ R.carrier := hA.ge ⟨u, hu, by simp [x, sub_eq_zero.1 he]⟩
  obtain ⟨i, s, hs, hsx⟩ := CurveDiagram.mem_image.1 hxA.1
  obtain ⟨j, t, ht, htx⟩ := CurveDiagram.mem_image.1 (hB.ge ⟨u, hu, rfl⟩ : x ∈ B.image ∩
    R.carrier).1
  have hs' := (mem_innerDomain_or_eq_endParam hs).resolve_right fun hh =>
    hxm (hsx ▸ (A.isTransverse.mem_marked_iff hs).2 hh)
  have ht' := (mem_innerDomain_or_eq_endParam ht).resolve_right fun hh =>
    hxm (htx ▸ (B.isTransverse.mem_marked_iff ht).2 hh)
  have hli := hgp.linearIndependent hs' ht' (hsx.trans htx.symm)
  obtain ⟨-, -, e1⟩ := slope_velocity hh hA.subset hs' (hsx ▸ hx)
  obtain ⟨-, -, e2⟩ := slope_velocity hg hB.subset ht' (htx ▸ hx)
  have hux : R.coords x = planePoint u (g u) :=
    R.coords.right_inv (R.bandRegion_subset_target (hg.mem_band hu))
  rw [hsx, hux] at e1; rw [htx, hux] at e2
  simp only [planePoint_apply_zero] at e1 e2
  rw [PlaneCoords.linearIndependent_iff (R.carrier_eq ▸ hx :).1, e1, e2] at hli
  have hd : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Icc R.a R.b) → DifferentiableAt ℝ f u := fun f hf =>
    (hf.contDiffAt (Icc_mem_nhds hu.1 hu.2)).differentiableAt (by simp)
  rw [deriv_fun_sub (hd _ hg.1) (hd _ hh.1), sub_ne_zero]
  intro e
  rw [e] at hli
  generalize R.coords.differential x (curveVelocityWithin S (A.isArc i) (A.curve i) s) 0 = p
    at hli
  generalize R.coords.differential x (curveVelocityWithin S (B.isArc j) (B.curve j) t) 0 = q
    at hli
  rcases eq_or_ne p 0 with rfl | hp
  · exact hli.ne_zero 0 (by simp)
  · exact hp (neg_eq_zero.1 (LinearIndependent.pair_iff.1 hli q (-p)
      (by rw [smul_smul, smul_smul, neg_mul, neg_smul, mul_comm, add_neg_cancel])).2)

/-- Some end of a diagram leaves a vertex along its section. -/
lemma exists_end_along (hg : R.IsSection g) (hD : D.image ∩ R.carrier = R.graph g)
    (hcl : R.lo R.a = R.hi R.a) :
    ∃ i β, D.isArc i = true ∧ D.curve i (endParam β) = R.vertex ∧ R.vertex ∈ R.coords.source ∧
      ∃ k : ℝ, 0 < k ∧ R.coords.differential R.vertex (endVelocity S (D.curve i) β) =
        k • planePoint 1 (derivWithin g (Icc R.a R.b) R.a) := by
  set v₀ := planePoint R.a (R.lo R.a)
  set u : ℕ → ℝ := fun n => R.a + (R.b - R.a) / (n + 2)
  have hu : ∀ n, u n ∈ Ioo R.a R.b := fun n => by
    have h1 : (0 : ℝ) < R.b - R.a := sub_pos.2 R.lt
    refine ⟨lt_add_of_pos_right _ (by positivity), ?_⟩
    have : (R.b - R.a) / (n + 2) < R.b - R.a :=
      div_lt_self h1 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    simp only [u]; linarith
  have hulim : Tendsto u atTop (𝓝 R.a) := by
    simpa using ((tendsto_const_nhds (x := R.b - R.a)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).const_add R.a
  have hpts : ∀ n, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1,
      D.curve i t = R.coords.invFun (planePoint (u n) (g (u n))) := fun n => by
    have h1 : R.coords.invFun (planePoint (u n) (g (u n))) ∈ D.image :=
      (hD.ge ⟨u n, hu n, rfl⟩).1
    rw [← D.image_toStrands] at h1
    obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 h1
    exact ⟨i, t, ht, e⟩
  obtain ⟨i, t, ht, φ, hφ, τ, hτ, hτt, hpt⟩ := exists_subseq_witness hpts
  have hat : v₀ ∈ R.closedBand := ⟨by simpa [v₀] using R.lt.le, by simp [v₀, hcl]⟩
  have hvtx : D.curve i t = R.vertex := by
    have h1 : Tendsto (fun n => D.curve i (τ n)) atTop (𝓝 (D.curve i t)) :=
      (((D.isTransverse.continuousOn i) t (D.Icc_subset_paramDomain i ht)).tendsto).comp
        (tendsto_nhdsWithin_iff.2 ⟨hτt, .of_forall fun n => D.Icc_subset_paramDomain i (hτ n)⟩)
    refine tendsto_nhds_unique h1 ?_
    simp only [hpt]
    refine ((R.coords.contMDiffOn_invFun.continuousOn v₀
      (R.closedBand_subset_target hat)).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨?_,
        .of_forall fun n => R.bandRegion_subset_target (hg.mem_band (hu _))⟩)
    have hgl : Tendsto (fun n => g (u (φ n))) atTop (𝓝 (g R.a)) :=
      ((hg.1.continuousOn R.a (left_mem_Icc.2 R.lt.le)).tendsto).comp (tendsto_nhdsWithin_iff.2
        ⟨hulim.comp hφ.tendsto_atTop, .of_forall fun n => Ioo_subset_Icc_self (hu _)⟩)
    rw [show v₀ = planePoint R.a (g R.a) by rw [(hg.2.2.2 hcl).1]]
    exact ((Canon.continuous_planePoint continuous_fst continuous_snd).tendsto
      (R.a, g R.a)).comp
      ((hulim.comp hφ.tendsto_atTop).prodMk_nhds hgl)
  have hm : D.curve i t ∈ S.marked := by
    rcases R.left_end with h | h
    · exact absurd hcl h.ne
    · exact hvtx ▸ h.2.1
  obtain ⟨hi, β, rfl⟩ :=
    (D.isTransverse.mem_marked_iff (D.Icc_subset_paramDomain i ht)).1 hm
  have hsrc : R.vertex ∈ R.coords.source := R.coords.map_target (R.closedBand_subset_target hat)
  rcases end_cases hg hD hi β with ho | ⟨-, -, d, hd, hU, hU', hev⟩
  · exfalso
    obtain ⟨n, hn⟩ := ((tendsto_nhdsWithin_iff.2
      ⟨hτt, .of_forall fun n => hτ n⟩).eventually ho).exists
    exact hn (hpt n ▸ ⟨_, hg.mem_band (hu _), rfl⟩)
  · refine ⟨i, β, hi, hvtx, hsrc, (bif β then (-1 : ℝ) else 1) * d, hd, ?_⟩
    have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (D.curve i) (paramDomain true) := by
      have := D.isTransverse.contMDiffOn i; rwa [hi] at this
    rw [← hvtx, differential_endVelocity R.coords (hsm _ (endParam_mem_paramDomain β))
      (hvtx ▸ hsrc) (v := d • planePoint 1 (derivWithin g (Icc R.a R.b) R.a)) ?_, smul_smul]
    rw [planePoint_smul, mul_one]
    exact (hasDerivWithinAt_planePoint hU hU').congr_of_eventuallyEq
      (Eventually.of_forall fun t => (GraphRegion.planePoint_eta _).symm)
      (GraphRegion.planePoint_eta _).symm

/-- At a vertex two sections of diagrams in general position have different slopes. -/
lemma slope_ne (hg : R.IsSection g) (hh : R.IsSection h)
    (hA : A.image ∩ R.carrier = R.graph h) (hB : B.image ∩ R.carrier = R.graph g)
    (hgp : A.IsInGeneralPosition B) (hcl : R.lo R.a = R.hi R.a) :
    derivWithin g (Icc R.a R.b) R.a ≠ derivWithin h (Icc R.a R.b) R.a := by
  intro e
  obtain ⟨i, α, hi, hvi, hsrc, k, hk, ei⟩ := exists_end_along hh hA hcl
  obtain ⟨j, β, hj, hvj, -, l, hl, ej⟩ := exists_end_along hg hB hcl
  have hv : (1 : ℝ) • endVelocity S (A.curve i) α = (k / l) • endVelocity S (B.curve j) β := by
    rw [one_smul, R.coords.eq_smul_iff hsrc, ei, ej, e, smul_smul, div_mul_cancel₀ _ hl.ne']
  have h1 := A.endVelocity_mem_directions hi α one_pos
  rw [hv, hvi] at h1
  exact disjoint_left.1 (hgp.disjoint_directions _) h1
    (hvj ▸ B.endVelocity_mem_directions hj β (div_pos hk hl))

/-- A section with the old germs at the sides, transverse to the section of a second diagram, is
taken by a diagram isotopic to the first and in general position with the second. -/
theorem exists_variant (hg : R.IsSection g) (hh : R.IsSection h) {g' : ℝ → ℝ}
    (hg' : R.IsSection g') (hb : g =ᶠ[𝓝[Icc R.a R.b] R.b] g')
    (ha : g =ᶠ[𝓝[Icc R.a R.b] R.a] g')
    (hA : A.image ∩ R.carrier = R.graph h) (hB : B.image ∩ R.carrier = R.graph g)
    (hgp : A.IsInGeneralPosition B) (hAc : A.IsCrossingless) (hBc : B.IsCrossingless)
    (hz : ∀ u ∈ Ioo R.a R.b, g' u - h u = 0 → deriv (fun u => g' u - h u) u ≠ 0) :
    ∃ B', B.IsIsotopic B' ∧ B'.IsCrossingless ∧ A.IsInGeneralPosition B' ∧
      B'.image ∩ R.carrier = R.graph g' ∧ B'.image \ R.carrier = B.image \ R.carrier := by
  obtain ⟨B', hiso, hin, hout⟩ := exists_isIsotopic_section hg hg' hb (fun _ => ha) hB
  -- off a compact part of the new section the new diagram lies on the old one
  obtain ⟨δb, hδb, hbb⟩ := Metric.mem_nhdsWithin_iff.1 hb
  obtain ⟨δa, hδa, hba⟩ := Metric.mem_nhdsWithin_iff.1 ha
  set T := Icc (R.a + δa / 2) (R.b - δb / 2) ∩ Icc R.a R.b
  have hT : T ⊆ Ioo R.a R.b := fun u hu => ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩
  set K := (fun u => R.coords.invFun (planePoint u (g' u))) '' T
  have hK : IsClosed K := by
    refine ((isCompact_Icc.inter_right isClosed_Icc).image_of_continuousOn ?_).isClosed
    exact R.coords.contMDiffOn_invFun.continuousOn.comp
      ((contDiffOn_planePoint contDiffOn_id hg'.1).continuousOn.mono inter_subset_right)
      fun u hu => R.bandRegion_subset_target (hg'.mem_band (hT hu))
  have hKR : K ⊆ R.carrier := by
    rintro _ ⟨u, hu, rfl⟩; exact ⟨_, hg'.mem_band (hT hu), rfl⟩
  have hold : B'.image ∩ Kᶜ ⊆ B.image := by
    rintro x ⟨hx, hxK⟩
    by_cases hc : x ∈ R.carrier
    · obtain ⟨u, hu, rfl⟩ := hin.le ⟨hx, hc⟩
      have hgu : g u = g' u := by
        by_cases h1 : u < R.a + δa / 2
        · exact hba ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hu.1)]; linarith,
            Ioo_subset_Icc_self hu⟩
        · refine hbb ⟨?_, Ioo_subset_Icc_self hu⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hu.2)]
          by_contra h2
          exact hxK ⟨u, ⟨⟨not_lt.1 h1, by linarith⟩, Ioo_subset_Icc_self hu⟩, rfl⟩
      exact (hB.ge ⟨u, hu, by simp only [hgu]⟩).1
    · exact (hout.le ⟨hx, hc⟩).1
  have hcl : B'.IsCrossingless := by
    refine CurveDiagram.crossingPoints_eq_empty_iff.1 (eq_empty_iff_forall_notMem.2 fun x hx => ?_)
    by_cases hc : x ∈ R.carrier
    · exact notMem_crossingPoints hg' hin.subset hc hx
    · exact (CurveDiagram.crossingPoints_eq_empty_iff.2 hBc).le
        (CurveDiagram.mem_crossingPoints_of_inter_subset hK.isOpen_compl (fun h => hc (hKR h))
          hold hx)
  refine ⟨B', hiso, hcl, hAc.isInGeneralPosition hcl (fun i j s hs t ht e => ?_)
    (fun i j hi hj a b e r hr hv => ?_), hin, hout⟩
  · by_cases hc : A.curve i s ∈ R.carrier
    · have hc' : B'.curve j t ∈ R.carrier := e ▸ hc
      obtain ⟨hu, h1, e1⟩ := slope_velocity hh hA.subset hs hc
      obtain ⟨-, h2, e2⟩ := slope_velocity hg' hin.subset ht hc'
      rw [← e] at h2 e2
      have hsrc : A.curve i s ∈ R.coords.source := (R.carrier_eq ▸ hc :).1
      set u := R.coords (A.curve i s) 0
      have hd : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Icc R.a R.b) → DifferentiableAt ℝ f u :=
        fun f hf => (hf.contDiffAt (Icc_mem_nhds hu.1 hu.2)).differentiableAt (by simp)
      have hne := hz u hu (by linarith [h1, h2])
      rw [deriv_fun_sub (hd _ hg'.1) (hd _ hh.1), sub_ne_zero] at hne
      rw [PlaneCoords.linearIndependent_iff hsrc]
      refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      rw [e1, e2, smul_smul, smul_smul] at hxy
      set p := R.coords.differential (A.curve i s)
        (curveVelocityWithin S (A.isArc i) (A.curve i) s) 0
      set q := R.coords.differential (A.curve i s)
        (curveVelocityWithin S (B'.isArc j) (B'.curve j) t) 0
      have k0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hxy
      have k1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hxy
      simp at k0 k1
      have k2 : y * q * (deriv g' u - deriv h u) = 0 := by linear_combination k1 - deriv h u * k0
      have k3 : y * q = 0 := (mul_eq_zero.1 k2).resolve_right (sub_ne_zero.2 hne)
      have hp : p ≠ 0 := fun hp => by
        refine A.isTransverse.2.2.1 i s (innerDomain_subset _ hs)
          (R.coords.injective_differential hsrc ?_)
        rw [map_zero]; exact e1.trans (by rw [hp, zero_smul])
      have hq : q ≠ 0 := fun hq => by
        refine B'.isTransverse.2.2.1 j t (innerDomain_subset _ ht)
          (R.coords.injective_differential hsrc ?_)
        rw [map_zero]; exact e2.trans (by rw [hq, zero_smul])
      exact ⟨(mul_eq_zero.1 (show x * p = 0 by linarith [k0])).resolve_right hp,
        (mul_eq_zero.1 k3).resolve_right hq⟩
    · obtain ⟨k, u, hu, hux, ρ, -, -, hv⟩ :=
        CurveDiagram.directions_subset_of_inter_subset hK.isOpen_compl (fun h => hc (hKR h))
          hold (show curveVelocityWithin S (B'.isArc j) (B'.curve j) t ∈
            B'.directions (A.curve i s) from ⟨j, t, innerDomain_subset _ ht, e.symm, 1,
              one_ne_zero, fun hj => by
                rw [hj] at ht
                exact ⟨fun _ => one_pos, fun e => absurd e ht.2.ne⟩, (one_smul _ _).symm⟩)
      have hu' := (mem_innerDomain_or_eq_endParam hu).resolve_right fun hb =>
        A.isTransverse.notMem_marked hs (hux ▸ (B.isTransverse.mem_marked_iff hu).2 hb)
      have hli := hgp.linearIndependent hs hu' hux.symm
      rw [hv]
      refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      rw [smul_smul] at hxy
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hli x (y * ρ) hxy
      refine ⟨h1, (mul_eq_zero.1 h2).resolve_right fun hρ => ?_⟩
      exact B'.isTransverse.2.2.1 j t (innerDomain_subset _ ht) (by rw [hv, hρ, zero_smul])
  · have hm : A.curve i (endParam a) ∈ S.marked := A.isTransverse.end_mem_marked hi a
    have hc : A.curve i (endParam a) ∉ K := fun h => (R.carrier_subset_freePoints (hKR h)).2 hm
    have h1 := A.endVelocity_mem_directions hi a one_pos
    rw [one_smul, hv] at h1
    refine disjoint_left.1 (hgp.disjoint_directions _) h1
      (CurveDiagram.directions_subset_of_inter_subset hK.isOpen_compl hc hold ?_)
    rw [e]
    exact B'.endVelocity_mem_directions hj b hr

end GraphRegion

end Canon.MarkedSurface

end
