import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxEnd
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ReplaceTransverse

/-!
# Systems of boxes exist

Along a crossingless diagram, with respect to any second one, there is a system of boxes: boxes at
the ends in neighbourhoods and cones narrow enough to keep their regions apart, and, by
compactness of the unit interval, finitely many inner boxes for the remaining parameters.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B : CurveDiagram S}

/-- The narrow cones about two ends with one point meet only at this point. -/
lemma eventually_endCoords_disjoint {e e' : B.ends} (hne : e ≠ e')
    (hp : B.endPoint e = B.endPoint e') :
    ∀ᶠ K in 𝓝[>] (0 : ℝ), ∀ y ∈ (B.endCoords e).source, B.endCoords e y ∈ axisCone K →
      B.endCoords e' y ∈ axisCone K → y = B.endPoint e := by
  set L := alignEquiv (B.endVec e) (endVec_ne_zero e) 0
  set L' := alignEquiv (B.endVec e') (endVec_ne_zero e') 0
  have h1 : L'.symm (planePoint 1 0) = B.endVec e' := by
    rw [L'.symm_apply_eq]; exact (alignEquiv_self _ _ _).symm
  have hd := eventually_axisCone_disjoint L L' fun ⟨h0, h0'⟩ => hne (eq_of_endVec hp.symm h0 <|
    L.injective (by
      rw [← h1, map_smul, show L (B.endVec e) = planePoint 1 0 from alignEquiv_self _ _ _]
      generalize L (L'.symm (planePoint 1 0)) = w at h0' ⊢
      ext i
      fin_cases i <;> simp [planePoint, h0'])).symm
  filter_upwards [hd] with K hK y hy h h'
  have hy' : y ∈ (extChartAt (𝓡∂ 2) (B.endPoint e)).source := by
    simpa [endCoords, PlaneCoords.chart] using hy
  rw [endCoords, PlaneCoords.chart_apply] at h h'
  rw [← hp] at h'
  have := hK _ h h'
  exact (extChartAt (𝓡∂ 2) (B.endPoint e)).injOn hy'
    (mem_extChartAt_source _) (sub_eq_zero.1 this)

variable (A) in
/-- Along a crossingless diagram there is a system of boxes. -/
theorem nonempty_boxSystem (hB : B.IsCrossingless) : Nonempty (BoxSystem A B) := by
  classical
  -- boxes at the ends, with disjoint regions
  obtain ⟨U, hU, hUd⟩ := S.marked.finite_toSet.t2_separation
  obtain ⟨K, hK, hKd⟩ : ∃ K, 0 < K ∧ ∀ e e' : B.ends, e ≠ e' → B.endPoint e = B.endPoint e' →
      ∀ y ∈ (B.endCoords e).source, B.endCoords e y ∈ axisCone K →
        B.endCoords e' y ∈ axisCone K → y = B.endPoint e := by
    have h : ∀ᶠ K in 𝓝[>] (0 : ℝ), ∀ p : B.ends × B.ends, p.1 ≠ p.2 →
        B.endPoint p.1 = B.endPoint p.2 → ∀ y ∈ (B.endCoords p.1).source,
          B.endCoords p.1 y ∈ axisCone K → B.endCoords p.2 y ∈ axisCone K →
            y = B.endPoint p.1 :=
      eventually_all.2 fun p => by
        by_cases hp : p.1 ≠ p.2 ∧ B.endPoint p.1 = B.endPoint p.2
        · exact (eventually_endCoords_disjoint hp.1 hp.2).mono fun _ h _ _ => h
        · exact .of_forall fun _ h h' => absurd ⟨h, h'⟩ hp
    obtain ⟨K, hK, hK'⟩ := (eventually_mem_nhdsWithin.and h).exists
    exact ⟨K, hK, fun e e' => hK' (e, e')⟩
  choose endBox hend hmem using fun e : B.ends =>
    exists_endBox (A := A) e hK ((hU (B.endPoint e)).2.mem_nhds (hU _).1)
  -- every parameter of the interval has a nearby set covered by one box
  have hloc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ N ∈ 𝓝 t,
      (∃ e : B.ends, e.1.1 = i ∧ N ∩ innerDomain (B.isArc i) ⊆ (endBox e).core) ∨
      ∃ X : Box A B, X.curve = i ∧ X.IsInner ∧ N ⊆ X.core := by
    intro i t ht
    by_cases hin : t ∈ innerDomain (B.isArc i)
    · obtain ⟨X, hX, hXI, hXc⟩ := exists_innerBox (A := A) hB i hin
      exact ⟨X.core, hXc, .inr ⟨X, hX, hXI, subset_rfl⟩⟩
    obtain ⟨hi, b, rfl⟩ :=
      (mem_innerDomain_or_eq_endParam (B.Icc_subset_paramDomain i ht)).resolve_left hin
    set e : B.ends := ⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    set X := endBox e
    obtain ⟨hc, hwin, -, -, hv, hap, -, -, hsub⟩ := hend e
    have hp : endParam b ∈ paramDomain (B.isArc i) := B.Icc_subset_paramDomain i ht
    have hsrc : B.curve i (endParam b) ∈ X.region.coords.source := by
      have := X.source (endParam b) ⟨Ioo_subset_Icc_self hwin, by rw [hc]; exact hp⟩
      rwa [hc] at this
    have hlim : ∀ᶠ s in 𝓝[paramDomain (B.isArc i)] endParam b,
        X.region.coords (B.curve i s) 0 < X.region.b := by
      refine (((PiLp.continuous_apply 2 _ (0 : Fin 2)).continuousAt.comp
        (X.region.coords.contMDiffOn_toFun.continuousOn.continuousAt
          (X.region.coords.open_source.mem_nhds hsrc))).comp_continuousWithinAt
            (B.isTransverse.continuousOn i _ hp)).eventually (eventually_lt_nhds ?_)
      show X.region.coords (B.curve i (endParam b)) 0 < X.region.b
      rw [show B.curve i (endParam b) = X.region.vertex from hv, hap]
      exact X.region.lt
    refine ⟨_, inter_mem (Icc_mem_nhds hwin.1 hwin.2) (eventually_nhdsWithin_iff.1 hlim),
      .inl ⟨e, rfl, fun s hs => hsub s ⟨hs.1.1, ?_⟩ (hs.1.2 (innerDomain_subset _ hs.2))⟩⟩
    simpa [hi] using hs.2
  choose! N hN hNc using hloc
  choose T hT using fun i => (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover (N i) (hN i)
  let ι := {p : Σ i, {t // t ∈ T i} //
    ∃ X : Box A B, X.curve = p.1 ∧ X.IsInner ∧ N p.1 p.2 ⊆ X.core}
  refine ⟨{ endBox, numInner := Fintype.card ι
            innerBox := fun m => ((Fintype.equivFin ι).symm m).2.choose
            endBox_isAtEnd := hend
            innerBox_isInner := fun m => ((Fintype.equivFin ι).symm m).2.choose_spec.2.1
            disjoint_endBox := fun e e' hne => ?_
            cover := fun i t ht => ?_ }⟩
  · refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨hyU, hyx, hys, hyK⟩ := hmem e y hy
    obtain ⟨hyU', -, -, hyK'⟩ := hmem e' y hy'
    by_cases hp : B.endPoint e = B.endPoint e'
    · exact hyx (hKd e e' hne hp y hys hyK hyK')
    · exact disjoint_left.1 (hUd (endPoint_mem_marked e) (endPoint_mem_marked e') hp) hyU hyU'
  · obtain ⟨k, hk, hkI⟩ := B.exists_shift_mem_Icc (innerDomain_subset _ ht)
    obtain ⟨s, hsT, hs⟩ := mem_iUnion₂.1 ((hT i).2 hkI)
    rcases hNc i s ((hT i).1 s hsT) with ⟨e, rfl, hsub⟩ | hX
    · have hin : t + k ∈ innerDomain (B.isArc e.1.1) := innerDomain_add hk ht
      obtain rfl : k = 0 := hk (isArc_of_mem_ends e)
      have := hsub ⟨hs, hin⟩
      exact .inl ⟨e, (hend e).curve_eq, by simpa using this⟩
    · set p : ι := ⟨⟨i, ⟨s, hsT⟩⟩, hX⟩
      have key : ∀ q : ι, q = p → q.2.choose.curve = i ∧ ∃ m : ℤ,
          (B.isArc i = true → m = 0) ∧ t + m ∈ q.2.choose.core := by
        rintro q rfl
        exact ⟨p.2.choose_spec.1, k, hk, p.2.choose_spec.2.2 hs⟩
      exact .inr ⟨Fintype.equivFin ι p, key _ ((Fintype.equivFin ι).symm_apply_apply p)⟩

end Canon.MarkedSurface.CurveDiagram

end
