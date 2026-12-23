import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxControl

/-!
# Controlled curves form a diagram without crossings

Controlled curves are immersed and meet only at marked points, there with different directions, so
they are the curves of a diagram without crossings, which meets a region in one graph at most.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B : CurveDiagram S} {W : BoxSystem A B}
  {c : Fin B.numCurves → ℝ → S.carrier}

namespace BoxSystem.IsControlled

variable (h : W.IsControlled c)

include h

lemma point_mem_carrier {x : B.ends ⊕ Fin W.numInner} {t : ℝ} (ht : t ∈ (W.box x).domain)
    (hu : (W.box x).point c t 0 ∈ Ioo (W.box x).region.a (W.box x).region.b) :
    c (W.box x).curve t ∈ (W.box x).region.carrier := by
  rw [GraphRegion.carrier_eq]
  exact ⟨h.source x t ht, hu, h.mem_band x t ht (Ioo_subset_Icc_self hu) fun _ => hu.1.ne'⟩

/-- An inner point is in the interior of the surface, away from the marked points. -/
lemma interior {i : Fin B.numCurves} {t : ℝ} (ht : t ∈ innerDomain (B.isArc i)) :
    (𝓡∂ 2).IsInteriorPoint (c i t) ∧ c i t ∉ S.marked := by
  obtain ⟨x, -, k, hk, -, z, hz, e⟩ := h.exists_mem_carrier i t ht
  rw [← h.shaped.apply_add hk t, ← e, ← GraphRegion.planePoint_eta z]
  exact (W.box x).region.interior _ (Ioo_subset_Icc_self hz.1) _ (Ioo_subset_Icc_self hz.2)
    fun hu => absurd hu hz.1.1.ne'

/-- Two inner parameters with one point are parameters of one place. -/
lemma same_place {i j : Fin B.numCurves} {s t : ℝ} (hs : s ∈ innerDomain (B.isArc i))
    (ht : t ∈ innerDomain (B.isArc j)) (e : c i s = c j t) :
    i = j ∧ ∃ k : ℤ, IsShift (B.isArc i) k ∧ t = s + k := by
  obtain ⟨x, hx, k, hk, hd, hcar⟩ := h.exists_mem_carrier i s hs
  have hcl : c j t ∈ (W.box x).region.closedCarrier := by
    rw [← e, ← h.shaped.apply_add hk s]
    exact image_mono (GraphRegion.bandRegion_subset_closedBand _) hcar
  rcases h.only_piece x j t (innerDomain_subset _ ht) hcl with ⟨hj, m, hm, hI⟩ | ⟨-, hj,
      ⟨b, rfl⟩, -⟩
  · subst hx hj
    have hd' : t + m ∈ (W.box x).domain :=
      ⟨Ioo_subset_Icc_self hI, add_mem_paramDomain hm (innerDomain_subset _ ht)⟩
    have := (W.box x).injOn_point h.shaped (W.uniqueDiffOn_domain x) (h.source x)
      (h.velocity_ne x) hd hd' (by
        simp only [Box.point]
        rw [h.shaped.apply_add hk, h.shaped.apply_add hm, e])
    exact ⟨rfl, k - m, fun ha => by rw [hk ha, hm ha, sub_zero], by push_cast; linarith⟩
  · rw [hj] at ht
    cases b <;> simp [innerDomain, endParam] at ht

/-- Controlled curves form a transverse multicurve. -/
theorem isTransverseMulticurve : IsTransverseMulticurve S B.isArc c := by
  refine ⟨h.shaped.periodic, h.shaped.contMDiffOn, fun i t ht => ?_, fun i hi b => ?_,
    fun i t ht => h.interior ht, fun i j s hs t ht e hne => ?_,
    fun i j k r hr s hs t ht hrs _ => ?_, fun i j hi hj a b hab hne r hr hv => ?_⟩
  · rcases mem_innerDomain_or_eq_endParam ht with hti | ⟨hi, b, rfl⟩
    · obtain ⟨x, rfl, k, hk, hd, -⟩ := h.exists_mem_carrier i t hti
      intro h0
      refine h.velocity_ne x _ hd ?_
      rw [Box.velocity, h.shaped.velocity_add hk, h0, map_zero]
      rfl
    · intro h0
      set e : B.ends := ⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      have := (h.end_slope e).1
      simp only [endVelocity, e] at this
      rw [hi] at h0
      simp [h0] at this
  · set e : B.ends := ⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    have hv : c i (endParam b) = (W.endBox e).region.vertex :=
      (h.end_eq _ e.2).trans (W.endBox_isAtEnd e).vertex_eq
    refine ⟨h.end_eq _ e.2 ▸ B.isTransverse.end_mem_marked hi b, fun hb => ?_⟩
    obtain ⟨h0, hs⟩ := h.end_slope e
    rcases (W.endBox e).region.left_end with hlt | ⟨-, -, -, hbd⟩
    · exact absurd hlt (W.endBox_isAtEnd e).closes.not_lt
    rw [hv] at hb
    set w := (W.endBox e).region.coords.differential (W.endBox e).region.vertex
      (endVelocity S (c i) b)
    have := hbd hb _ (Ioo_subset_Icc_self hs) ((w 0)⁻¹ • endVelocity S (c i) b) (by
      rw [map_smul]
      show (w 0)⁻¹ • w = _
      refine plane_ext ?_ ?_
      · simp [inv_mul_cancel₀ h0.ne']
      · simp [div_eq_inv_mul])
    intro hz
    exact this (by simp [hz])
  · obtain ⟨hij, k, -, hk⟩ := h.same_place hs ht e
    exact absurd ⟨hij, k, hk⟩ hne
  · obtain ⟨hij, m, -, hm⟩ := h.same_place hr hs hrs
    exact .inl ⟨hij, m, hm⟩
  · set e : B.ends := ⟨(i, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    set e' : B.ends := ⟨(j, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    have hee : e ≠ e' := fun he => hne (Prod.mk.inj (congrArg Subtype.val he))
    have hclose := (W.endBox_isAtEnd e).closes
    have hv' : c j (endParam b) = (W.endBox e).region.vertex :=
      hab.symm.trans ((h.end_eq _ e.2).trans (W.endBox_isAtEnd e).vertex_eq)
    have hin : endVelocity S (c j) b = r⁻¹ • endVelocity S (c i) a := by
      rw [hv, inv_smul_smul₀ hr.ne']
    obtain ⟨h0, hs⟩ := h.end_slope e
    have h1 := (W.endBox e).region.eventually_mem_carrier_of_endVelocity hclose (γ := c j) (β := b)
      (hj ▸ h.shaped.contMDiffOn j) hv'
      (by simp only [hin, map_smul]; simpa [e] using mul_pos (inv_pos.2 hr) h0)
      (by simp only [hin, map_smul]; simpa [e, mul_div_mul_left, (inv_pos.2 hr).ne'] using hs)
    obtain ⟨h0', hs'⟩ := h.end_slope e'
    have h2 := (W.endBox e').region.eventually_mem_carrier_of_endVelocity
        (W.endBox_isAtEnd e').closes
      (γ := c j) (β := b) (hj ▸ h.shaped.contMDiffOn j)
      ((h.end_eq _ e'.2).trans (W.endBox_isAtEnd e').vertex_eq) h0' hs'
    have := neBot_punctured (endParam_mem_paramDomain b)
    obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
    exact disjoint_left.1 (W.disjoint_endBox e e' hee) ht1 ht2

/-- The diagram of controlled curves. -/
def diagram : CurveDiagram S :=
  ⟨B.numCurves, B.isArc, c, h.isTransverseMulticurve⟩

/-- The diagram of controlled curves has no crossing. -/
lemma isCrossingless_diagram : h.diagram.IsCrossingless := fun _ _ _ hs _ ht e =>
  ⟨(h.same_place hs ht e).1, (h.same_place hs ht e).2.imp fun _ hk => hk.2⟩

/-- The diagram meets the region of a box in one graph at most. -/
lemma image_inter_carrier (x : B.ends ⊕ Fin W.numInner) :
    h.diagram.image ∩ (W.box x).region.carrier =
      c (W.box x).curve '' {t ∈ (W.box x).domain |
        (W.box x).point c t 0 ∈ Ioo (W.box x).region.a (W.box x).region.b} := by
  ext p
  constructor
  · rintro ⟨hp, hcar⟩
    obtain ⟨i, t, ht, rfl⟩ := mem_image.1 hp
    change t ∈ paramDomain (B.isArc i) at ht
    change c i t ∈ (W.box x).region.carrier at hcar
    have hcl := image_mono (GraphRegion.bandRegion_subset_closedBand _) hcar
    rw [GraphRegion.carrier_eq] at hcar
    rcases h.only_piece x i t ht hcl with ⟨rfl, k, hk, hI⟩ | ⟨-, -, -, hv⟩
    · refine ⟨t + k, ⟨⟨Ioo_subset_Icc_self hI, add_mem_paramDomain hk ht⟩, ?_⟩,
        h.shaped.apply_add hk t⟩
      rw [Box.point, h.shaped.apply_add hk t]
      exact hcar.2.1
    · have hlo := (W.box x).region.mem_target _ (left_mem_Icc.2 (W.box x).region.lt.le) _
        ⟨le_rfl, (W.box x).region.lo_le_hi (left_mem_Icc.2 (W.box x).region.lt.le)⟩
      have := hcar.2.1.1
      rw [hv, GraphRegion.vertex,
        show (W.box x).region.coords ((W.box x).region.coords.invFun _) = _ from
          (W.box x).region.coords.right_inv hlo] at this
      simp at this
  · rintro ⟨t, ⟨ht, hu⟩, rfl⟩
    exact ⟨mem_image.2 ⟨(W.box x).curve, t, ht.2, rfl⟩, h.point_mem_carrier ht hu⟩

end BoxSystem.IsControlled

end Canon.MarkedSurface.CurveDiagram

end
