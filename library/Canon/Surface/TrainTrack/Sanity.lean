import Canon.Surface.TrainTrack
import Canon.Lemmas.Surface.BranchTrack
import Canon.Lemmas.Surface.DefectiveTracks
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Separation.Hausdorff

/-!
# Tests for train tracks

The axis in the plane without the points `0` and `1` is a train track: three branches between
cusps, one of them with a switch; the double of each half-plane is the plane without two points.
The axis is no train track in the plane or in the plane without one point, and switches on a
smooth side do not help.  A half-line has a dead end, and a cusp is a puncture of the double.
The axis and half a parabola form a train track with a branching switch.  On planes with four and
with two punctures the two axes and the graph of `x ↦ √|x| - 1` satisfy the condition on the
doubles; they are no train tracks, the first for want of tangency at the origin, the second for
its dead end at the tip.
-/

namespace Surface.TrainTrackSanity

open Filter Set Topology AxisTrack
open scoped Manifold

theorem eulerCharacteristic_double_twicePunctured {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    AlgebraicTopology.eulerCharacteristic
      (TrackDouble.Double (axis {0, 1}) (half {0, 1} σ)) = -1 := by
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (doubleHomeomorph hσ subset_rfl)]
  refine eulerCharacteristic_twicePunctured zero_lt_one fun q => ⟨?_, fun h => ?_⟩
  · rintro (h | ⟨x, -, rfl⟩)
    · exact Or.inl h
    · by_cases hz : (x : Plane) 1 = 0
      · have hpt (a : ℝ) (ha : a ∈ ({0, 1} : Finset ℝ)) : (x : Plane) 0 ≠ a := fun e =>
          x.2 ⟨a, ha, by ext i; fin_cases i <;> simp [pt, e, hz]⟩
        exact Or.inr ⟨hpt 0 (by simp), hpt 1 (by simp)⟩
      · exact Or.inl hz
  · by_cases hz : q 1 = 0
    · obtain ⟨h0, h1⟩ := h.resolve_left fun h => h hz
      refine Or.inr ⟨⟨q, ?_⟩, hz, rfl⟩
      rintro ⟨a, ha, rfl⟩
      simp [pt] at ha h0 h1
      rcases ha with rfl | rfl <;> contradiction
    · exact Or.inl hz

theorem eulerCharacteristic_double_plane {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    AlgebraicTopology.eulerCharacteristic (TrackDouble.Double (axis ∅) (half ∅ σ)) = 1 := by
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (doubleHomeomorph hσ subset_rfl)]
  refine eulerCharacteristic_plane fun q => ?_
  by_cases hz : q 1 = 0
  · exact Or.inr ⟨⟨q, by rintro ⟨a, ha, -⟩; simp at ha⟩, hz, rfl⟩
  · exact Or.inl hz

theorem eulerCharacteristic_double_punctured {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    AlgebraicTopology.eulerCharacteristic (TrackDouble.Double (axis {0}) (half {0} σ)) = 0 := by
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (doubleHomeomorph hσ subset_rfl)]
  refine eulerCharacteristic_punctured fun q => ⟨?_, fun h => ?_⟩
  · rintro (h | ⟨x, -, rfl⟩)
    · exact Or.inl h
    · by_cases hz : (x : Plane) 1 = 0
      · exact Or.inr fun e => x.2 ⟨0, by simp, by ext i; fin_cases i <;> simp [pt, e, hz]⟩
      · exact Or.inl hz
  · by_cases hz : q 1 = 0
    · refine Or.inr ⟨⟨q, ?_⟩, hz, rfl⟩
      rintro ⟨a, ha, rfl⟩
      simp [pt] at ha h
      exact h ha
    · exact Or.inl hz

/-- The axis in the plane without `0` and `1`, with a switch at `2`, is a train track. -/
theorem exists_trainTrack_twicePunctured :
    ∃ τ : TrainTrack (punctured {0, 1}),
      τ.carrier = axis {0, 1} ∧ τ.switches = {x : punctured {0, 1} | (x : Plane) = pt 2} := by
  have hB : {x : punctured {0, 1} | (x : Plane) = pt 2}.Finite :=
    (finite_singleton (pt 2)).preimage Subtype.val_injective.injOn
  refine ⟨⟨axis {0, 1}, {x : punctured {0, 1} | (x : Plane) = pt 2}, fun x hx => ?_,
    ⟨isClosed_axis _, fun x hx => ?_, fun γ hγ _ =>
      exists_cusp (by simp) (by simp) γ hγ⟩,
    fun x hx => ?_⟩, rfl, rfl⟩
  · show (x : Plane) 1 = 0
    rw [show (x : Plane) = pt 2 from hx]; simp [pt]
  · obtain ⟨U, c, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_arcs hB hx
    exact ⟨U, 2, c, v, h1, h2, h3, h4, h5, h6, h7, h8, fun _ => rfl⟩
  · obtain ⟨σ, hσ, hxσ⟩ := exists_side hx
    rw [connectedComponentIn_compl_axis hσ hxσ, eulerCharacteristic_double_twicePunctured hσ]
    norm_num

/-- The axis is no train track in the plane, whatever its switches are: the double of a
half-plane is a plane, in which a switch on a smooth side is no puncture. -/
theorem carrier_ne_axis_plane (τ : TrainTrack (punctured ∅)) : τ.carrier ≠ axis ∅ := by
  intro h
  have hx : (⟨!₂[0, 1], mem_punctured_of_ne (by simp)⟩ : punctured ∅) ∈ half ∅ 1 :=
    show (0 : ℝ) < 1 * (!₂[(0 : ℝ), 1] : Plane) 1 by simp
  have hn : (⟨!₂[0, 1], mem_punctured_of_ne (by simp)⟩ : punctured ∅) ∉ τ.carrier := by
    rw [h]; simp [axis]
  have := τ.eulerCharacteristic_double_neg _ hn
  rw [h, connectedComponentIn_compl_axis (Or.inl rfl) hx,
    eulerCharacteristic_double_plane (Or.inl rfl)] at this
  norm_num at this

/-- The axis is no train track in the plane without one point: the double of a half-plane is the
plane without a point, an annulus, of Euler characteristic zero. -/
theorem carrier_ne_axis_punctured (τ : TrainTrack (punctured {0})) : τ.carrier ≠ axis {0} := by
  intro h
  have hx : (⟨!₂[0, 1], mem_punctured_of_ne (by simp)⟩ : punctured {0}) ∈ half {0} 1 :=
    show (0 : ℝ) < 1 * (!₂[(0 : ℝ), 1] : Plane) 1 by simp
  have hn : (⟨!₂[0, 1], mem_punctured_of_ne (by simp)⟩ : punctured {0}) ∉ τ.carrier := by
    rw [h]; simp [axis]
  have := τ.eulerCharacteristic_double_neg _ hn
  rw [h, connectedComponentIn_compl_axis (Or.inl rfl) hx,
    eulerCharacteristic_double_punctured (Or.inl rfl)] at this
  norm_num at this

/-- A track has no dead end: it is not a closed half-line. -/
theorem carrier_ne_halfLine (τ : TrainTrack (punctured ∅)) :
    τ.carrier ≠ {x : punctured ∅ | (x : Plane) 1 = 0 ∧ 0 ≤ (x : Plane) 0} := by
  intro h
  have h0mem : pt 0 ∈ punctured ∅ := by rintro ⟨a, ha, -⟩; simp at ha
  have hmem : (⟨pt 0, h0mem⟩ : punctured ∅) ∈ τ.carrier := by rw [h]; simp [pt]
  obtain ⟨U, n, c, v, -, -, -, -, heq, harc, -, ⟨i, j, hray⟩, -⟩ := τ.isGraph.2.1 _ hmem
  have key (k : Fin n) : (deriv (c k) 0) 1 = 0 ∧ 0 ≤ (deriv (c k) 0) 0 := by
    obtain ⟨h0, hd, -⟩ := harc k
    have hd0 := (hd.differentiable one_ne_zero 0).hasDerivAt
    have hs (l : Fin 2) : Tendsto (fun t : ℝ => t⁻¹ * ((c k t) l - (c k 0) l)) (𝓝[>] 0)
        (𝓝 ((deriv (c k) 0) l)) := by
      have := ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt 0 hd0)
      have h' := (hasDerivAt_iff_tendsto_slope.1 this).mono_left
        (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun t ht => ne_of_gt ht))
      simpa [slope_fun_def, Function.comp_def] using h'
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ (c k t) 1 = 0 ∧ 0 ≤ (c k t) 0 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      refine ⟨ht.1, ?_⟩
      have : c k t ∈ chartAt Plane (⟨pt 0, h0mem⟩ : punctured ∅) '' (τ.carrier ∩ U) := by
        rw [heq]; exact mem_insert_of_mem _ (mem_iUnion.2 ⟨k, t, ht, rfl⟩)
      obtain ⟨y, ⟨hy, -⟩, hyc⟩ := this
      rw [chartAt_apply] at hyc
      rw [h] at hy
      rw [← hyc]
      exact hy
    have hz (l : Fin 2) : (c k 0) l = 0 := by
      rw [h0, chartAt_apply]; fin_cases l <;> simp [pt]
    refine ⟨tendsto_nhds_unique ((hs 1).congr' (hpos.mono fun t ht => ?_)) tendsto_const_nhds,
      ge_of_tendsto (hs 0) (hpos.mono fun t ht => ?_)⟩
    · simp [hz 1, ht.2.1]
    · rw [hz 0, sub_zero]; exact mul_nonneg (inv_nonneg.2 ht.1.le) ht.2.2
  have hz (k : Fin n) : ∃ r : ℝ, 0 < r ∧ deriv (c k) 0 = r • (!₂[1, 0] : Plane) := by
    refine ⟨(deriv (c k) 0) 0, lt_of_le_of_ne (key k).2 fun e => (harc k).2.2.1 0 ?_, ?_⟩
    · ext l; fin_cases l <;> simp [← e, (key k).1]
    · ext l; fin_cases l <;> simp [(key k).1]
  obtain ⟨r, hr, hi⟩ := hz i
  obtain ⟨r', hr', hj⟩ := hz j
  rw [hi, hj, ← neg_smul] at hray
  have he : (!₂[1, 0] : Plane) ≠ 0 := fun e => by simpa using congrArg (fun q : Plane => q 0) e
  rcases hray with h0 | h0 | ⟨p, q, hp, hq, hpq⟩
  · exact (smul_eq_zero.1 h0).elim hr.ne' he
  · exact (smul_eq_zero.1 h0).elim (neg_ne_zero.2 hr'.ne') he
  · rw [smul_smul, smul_smul] at hpq
    have := smul_left_injective ℝ he hpq
    nlinarith [mul_pos hp hr, mul_pos hq hr']

/-- All arcs at a point are tangent to one line: a track is not the cross of the two axes, not
even where the doubles of the four quadrants have negative Euler characteristic. -/
theorem carrier_ne_cross (τ : TrainTrack (punctured {-2, -1, 1, 2})) :
    τ.carrier ≠
      {x : punctured {-2, -1, 1, 2} | (x : Plane) 0 = 0 ∨ (x : Plane) 1 = 0} := by
  intro h
  let o : punctured {-2, -1, 1, 2} := DefectiveTrack.Cross.origin
  have hmem : o ∈ τ.carrier := by rw [h]; simp [o, DefectiveTrack.Cross.origin, pt]
  obtain ⟨U, n, c, v, hU, hoU, -, -, heq, harc, -⟩ := τ.isGraph.2.1 _ hmem
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO _ hoU
  have hpts (k : Fin n) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ((c k t) 0 = 0 ∨ (c k t) 1 = 0) ∧ c k t ≠ pt 0 := by
    refine ⟨?_, fun e => ?_⟩
    · have : c k t ∈ chartAt Plane o '' (τ.carrier ∩ Subtype.val ⁻¹' O) := by
        rw [heq]; exact mem_insert_of_mem _ (mem_iUnion.2 ⟨k, t, ht, rfl⟩)
      obtain ⟨y, ⟨hy, -⟩, hyc⟩ := this
      rw [chartAt_apply] at hyc
      rw [h] at hy
      rw [← hyc]
      exact hy
    · exact ht.1.ne' ((harc k).2.2.2.1 (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩
        (e.trans (harc k).1.symm))
  -- an arc that meets an axis off the origin stays on it, so it is tangent to it
  have hline (k : Fin n) (l l' : Fin 2) (hl : l = 0 ∧ l' = 1 ∨ l = 1 ∧ l' = 0) (s : ℝ)
      (hs : s ∈ Ioo (0 : ℝ) 1) (hsl : (c k s) l ≠ 0) : (deriv (c k) 0) l' = 0 := by
    have hsep (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ((c k t) l ≠ 0 ∧ (c k t) l' = 0) ∨
        ((c k t) l = 0 ∧ (c k t) l' ≠ 0) := by
      obtain ⟨hz, hne⟩ := hpts k t ht
      have : (c k t) 0 ≠ 0 ∨ (c k t) 1 ≠ 0 := by
        by_contra hcon
        simp only [not_or, not_not] at hcon
        exact hne (by ext i; fin_cases i <;> simp [pt, hcon.1, hcon.2])
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with hz | hz <;>
        rcases this with h' | h' <;> simp_all
    have hc := (harc k).2.1.continuous
    have hcl (i : Fin 2) : Continuous fun t => (c k t) i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hc
    have hzero : ∀ t ∈ Ioo (0 : ℝ) 1, (c k t) l' = 0 := by
      intro t ht
      have := isPreconnected_Ioo.subset_left_of_subset_union
        (u := {t | (c k t) l ≠ 0} ∩ Ioo 0 1) (v := {t | (c k t) l' ≠ 0} ∩ Ioo 0 1)
        ((isOpen_ne_fun (hcl l) continuous_const).inter isOpen_Ioo)
        ((isOpen_ne_fun (hcl l') continuous_const).inter isOpen_Ioo)
        (Set.disjoint_left.2 fun a ha ha' => ?_) (fun a ha => ?_) ⟨s, hs, hsl, hs⟩ ht
      · rcases hsep t ht with h' | h'
        · exact h'.2
        · exact absurd h'.1 this.1
      · rcases hsep a ha.2 with h' | h'
        · exact ha'.1 h'.2
        · exact ha.1 h'.1
      · rcases hsep a ha with h' | h'
        · exact Or.inl ⟨h'.1, ha⟩
        · exact Or.inr ⟨h'.2, ha⟩
    have hd := ((harc k).2.1.differentiable one_ne_zero 0).hasDerivAt
    have := ((EuclideanSpace.proj (𝕜 := ℝ) l').hasFDerivAt.comp_hasDerivAt 0 hd)
    have h' := (hasDerivAt_iff_tendsto_slope.1 this).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun t ht => ne_of_gt ht))
    have h0 : (c k 0) l' = 0 := by
      rw [(harc k).1, chartAt_apply]
      rcases hl with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [o, DefectiveTrack.Cross.origin, pt]
    refine tendsto_nhds_unique h' (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    simp [slope_def_field, hzero t ht, h0]
  have hfind (l l' : Fin 2) (hl : l = 0 ∧ l' = 1 ∨ l = 1 ∧ l' = 0) :
      ∃ k, (deriv (c k) 0) l' = 0 := by
    let δ := min r 1 / 2
    have hδ : 0 < δ := by have := lt_min hr one_pos; simp only [δ]; linarith
    have hδr : δ < r := by have := min_le_left r 1; simp only [δ]; linarith
    have hδ1 : δ < 1 := by have := min_le_right r 1; simp only [δ]; linarith
    let q : Plane := δ • EuclideanSpace.single l 1
    have hq : q ∈ Metric.ball (pt 0) r := by
      rw [Metric.mem_ball, show pt 0 = 0 by ext i; fin_cases i <;> simp [pt], dist_zero_right]
      simp [q, norm_smul, abs_of_pos hδ, hδr]
    have hqm : q ∈ punctured {-2, -1, 1, 2} := by
      rintro ⟨a, ha, e⟩
      have e0 := congrArg (fun p : Plane => p 0) e
      have e1 := congrArg (fun p : Plane => p 1) e
      rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [q, pt] at e0 e1 ha
      · subst e0; rcases ha with h' | h' | h' | h' <;> linarith
      · linarith
    have hqc : q ∈ chartAt Plane o '' (τ.carrier ∩ Subtype.val ⁻¹' O) := by
      refine ⟨⟨q, hqm⟩, ⟨?_, hball hq⟩, rfl⟩
      rw [h]
      rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [q]
    rw [heq] at hqc
    rcases mem_insert_iff.1 hqc with e | e
    · have := congrArg (fun p : Plane => p l) e
      rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        simp [q, o, DefectiveTrack.Cross.origin, chartAt_apply, pt, hδ.ne'] at this
    · obtain ⟨k, t, ht, e⟩ := mem_iUnion.1 e
      refine ⟨k, hline k l l' hl t ht ?_⟩
      rw [e]
      rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [q, hδ.ne']
  obtain ⟨k, hk⟩ := hfind 0 1 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨k', hk'⟩ := hfind 1 0 (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨a, ha⟩ := (harc k).2.2.2.2
  obtain ⟨b, hb⟩ := (harc k').2.2.2.2
  have ha0 := (harc k).2.2.1 0
  have hb0 := (harc k').2.2.1 0
  rw [ha] at hk ha0
  rw [hb] at hk' hb0
  have han : a ≠ 0 := fun e => ha0 (by simp [e])
  have hbn : b ≠ 0 := fun e => hb0 (by simp [e])
  have h1 : v 1 = 0 := by simpa [han] using hk
  have h2 : v 0 = 0 := by simpa [hbn] using hk'
  exact ha0 (by ext i; fin_cases i <;> simp [h1, h2])

/-- The double of every quadrant of that cross has negative Euler characteristic, so tangency is
what the cross lacks. -/
theorem eulerCharacteristic_cross_neg (x : punctured {-2, -1, 1, 2})
    (hx : x ∉ {x : punctured {-2, -1, 1, 2} | (x : Plane) 0 = 0 ∨ (x : Plane) 1 = 0}) :
    AlgebraicTopology.eulerCharacteristic
      (TrackDouble.Double {x : punctured {-2, -1, 1, 2} | (x : Plane) 0 = 0 ∨ (x : Plane) 1 = 0}
        (connectedComponentIn
          {x : punctured {-2, -1, 1, 2} | (x : Plane) 0 = 0 ∨ (x : Plane) 1 = 0}ᶜ x)) < 0 :=
  DefectiveTrack.Cross.eulerCharacteristic_component_neg hx

/-- A track has no dead end, not even where the doubles of the two sides have negative Euler
characteristic: it is not the horn `y = √|x| - 1`, whose two arcs at the tip `(0, -1)` leave
upwards. -/
theorem carrier_ne_horn (τ : TrainTrack (punctured {-1, 1})) :
    τ.carrier ≠ {x : punctured {-1, 1} | (x : Plane) 1 = √|(x : Plane) 0| - 1} := by
  intro h
  let o : punctured {-1, 1} := DefectiveTrack.Horn.tip
  have hmem : o ∈ τ.carrier := by rw [h]; simp [o, DefectiveTrack.Horn.tip]
  obtain ⟨U, n, c, v, -, -, -, -, heq, harc, -, ⟨i, j, hray⟩, -⟩ := τ.isGraph.2.1 _ hmem
  have key (k : Fin n) : (deriv (c k) 0) 0 = 0 ∧ 0 < (deriv (c k) 0) 1 := by
    obtain ⟨h0, hd, hne, -⟩ := harc k
    have hd0 := (hd.differentiable one_ne_zero 0).hasDerivAt
    have hz : (c k 0) 0 = 0 ∧ (c k 0) 1 = -1 := by
      rw [h0, chartAt_apply]; simp [o, DefectiveTrack.Horn.tip]
    have hs (l : Fin 2) : Tendsto (fun t : ℝ => t⁻¹ * ((c k t) l - (c k 0) l)) (𝓝[>] 0)
        (𝓝 ((deriv (c k) 0) l)) := by
      have := ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt 0 hd0)
      have h' := (hasDerivAt_iff_tendsto_slope.1 this).mono_left
        (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun t ht => ne_of_gt ht))
      simpa [slope_fun_def, Function.comp_def] using h'
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ (c k t) 1 + 1 = √|(c k t) 0| := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      refine ⟨ht.1, ?_⟩
      have : c k t ∈ chartAt Plane o '' (τ.carrier ∩ U) := by
        rw [heq]; exact mem_insert_of_mem _ (mem_iUnion.2 ⟨k, t, ht, rfl⟩)
      obtain ⟨y, ⟨hy, -⟩, hyc⟩ := this
      rw [chartAt_apply] at hyc
      rw [h] at hy
      have hy' : (y : Plane) 1 = √|(y : Plane) 0| - 1 := hy
      rw [← hyc]
      linarith
    have h1 : 0 ≤ (deriv (c k) 0) 1 := ge_of_tendsto (hs 1) (hpos.mono fun t ht => by
      rw [hz.2, sub_neg_eq_add, ht.2]; exact mul_nonneg (inv_nonneg.2 ht.1.le) (Real.sqrt_nonneg _))
    -- the height over the tip is the square root of the distance from the axis
    have h2 : Tendsto (fun t : ℝ => (t⁻¹ * ((c k t) 1 - (c k 0) 1)) * ((c k t) 1 + 1))
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ => (c k t) 1 + 1) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds
        ((((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp hd.continuous).add
          continuous_const).tendsto' 0 0 (by simp [hz.2]))
      simpa using (hs 1).mul hc
    have h3 : (deriv (c k) 0) 0 = 0 := abs_eq_zero.1 (tendsto_nhds_unique (hs 0).abs
      (h2.congr' (hpos.mono fun t ht => by
        show t⁻¹ * ((c k t) 1 - (c k 0) 1) * ((c k t) 1 + 1) = |t⁻¹ * ((c k t) 0 - (c k 0) 0)|
        rw [hz.1, hz.2, sub_neg_eq_add, sub_zero, abs_mul, abs_of_pos (inv_pos.2 ht.1), ht.2,
          mul_assoc, Real.mul_self_sqrt (abs_nonneg _)])))
    refine ⟨h3, lt_of_le_of_ne h1 fun e => hne 0 ?_⟩
    ext l; fin_cases l <;> simp [h3, ← e]
  rcases hray with h0 | h0 | ⟨p, q, hp, hq, hpq⟩
  · exact (key i).2.ne' (by simp [h0])
  · exact (key j).2.ne' (by simpa using congrArg (fun w : Plane => w 1) h0)
  · have := congrArg (fun w : Plane => w 1) hpq
    simp at this
    nlinarith [mul_pos hp (key i).2, mul_pos hq (key j).2]

/-- The doubles of both sides of that horn have negative Euler characteristic, so the dead end is
what keeps the horn from being a track. -/
theorem eulerCharacteristic_horn_neg (x : punctured {-1, 1})
    (hx : x ∉ {x : punctured {-1, 1} | (x : Plane) 1 = √|(x : Plane) 0| - 1}) :
    AlgebraicTopology.eulerCharacteristic
      (TrackDouble.Double {x : punctured {-1, 1} | (x : Plane) 1 = √|(x : Plane) 0| - 1}
        (connectedComponentIn
          {x : punctured {-1, 1} | (x : Plane) 1 = √|(x : Plane) 0| - 1}ᶜ x)) < 0 :=
  DefectiveTrack.Horn.eulerCharacteristic_component_neg hx

/-- A cusp between two tangent arcs is a puncture of the double: no point of the cut open wedge
between the axis and a parabola lies over the origin. -/
theorem cutPoint_ne_cusp (τ : Set (punctured ∅))
    (p : TrackDouble.CutPoint τ
      {x : punctured ∅ | 0 < (x : Plane) 1 ∧ (x : Plane) 1 < ((x : Plane) 0) ^ 2}) :
    (p.1.1 : Plane) ≠ pt 0 :=
  fun hp => not_startsIn_cusp (fun _ hy => hy) hp p.1.2 p.2.1

/-- The axis and the half parabola `y = x ^ 2`, `0 ≤ x`, in the plane without three points of the
axis form a train track with a branching switch: three arcs leave the origin, all tangent to the
axis, two to the right and one to the left. -/
theorem exists_trainTrack_branching : ∃ τ : TrainTrack BranchTrack.space,
    τ.carrier = BranchTrack.carrier ∧ τ.switches = {BranchTrack.origin} ∧
      ∃ (U : Set BranchTrack.space) (c : Fin 3 → ℝ → Plane), IsOpen U ∧ BranchTrack.origin ∈ U ∧
        chartAt Plane BranchTrack.origin '' (τ.carrier ∩ U) =
          insert (chartAt Plane BranchTrack.origin BranchTrack.origin) (⋃ i, c i '' Ioo 0 1) ∧
        Pairwise (fun i j => Disjoint (c i '' Ioo 0 1) (c j '' Ioo 0 1)) := by
  have ho : BranchTrack.origin ∈ BranchTrack.carrier := Or.inl (by simp [BranchTrack.origin, pt])
  refine ⟨⟨BranchTrack.carrier, {BranchTrack.origin}, singleton_subset_iff.2 ho,
    ⟨BranchTrack.isClosed_carrier, fun x hx => ?_, fun γ hγ _ =>
      exists_cusp (by simp) (by simp; norm_num) γ hγ⟩,
    fun x hx => BranchTrack.eulerCharacteristic_component_neg hx⟩, rfl, rfl, ?_⟩
  · obtain ⟨U, n, c, v, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := BranchTrack.exists_arcs hx
    exact ⟨U, n, c, v, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · obtain ⟨U, n, c, v, h1, h2, -, -, h5, -, h7, -, -, hn⟩ := BranchTrack.exists_arcs ho
    obtain rfl := hn rfl
    exact ⟨U, c, h1, h2, h5, h7⟩

/-- The cusp of a region is a puncture of its double: the wedge between the axis and the parabola,
with one removed point on its boundary, doubles to the plane without two points, of Euler
characteristic `-1`; were the cusp kept, the double would be an annulus. -/
theorem eulerCharacteristic_double_cusp (τ : TrainTrack BranchTrack.space)
    (h : τ.carrier = BranchTrack.carrier) :
    AlgebraicTopology.eulerCharacteristic (TrackDouble.Double τ.carrier BranchTrack.wedge) = -1 :=
  h ▸ BranchTrack.eulerCharacteristic_wedge

/-- The switches lie on the track. -/
theorem switches_subset_axis (τ : TrainTrack (punctured {0, 1})) (h : τ.carrier = axis {0, 1}) :
    τ.switches ⊆ axis {0, 1} :=
  h ▸ τ.switches_subset

/-- The switches do not fill a branch: they are isolated. -/
theorem switches_ne_axis (τ : TrainTrack (punctured {0, 1})) (h : τ.carrier = axis {0, 1}) :
    τ.switches ≠ axis {0, 1} := by
  intro hs
  have hm (a : ℝ) (ha : 1 < a) : pt a ∈ punctured {0, 1} := by
    rintro ⟨b, hb, e⟩
    have e' : b = a := by simpa [pt] using congrArg (fun q : Plane => q 0) e
    simp [e'] at hb
    rcases hb with hb | hb <;> linarith
  have hmem : (⟨pt 2, hm 2 one_lt_two⟩ : punctured {0, 1}) ∈ τ.carrier := by
    rw [h]; simp [axis, pt]
  obtain ⟨U, n, c, v, hU, hxU, -, hUs, -⟩ := τ.isGraph.2.1 _ hmem
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO _ hxU
  have hm' : pt (2 + r / 2) ∈ punctured {0, 1} := hm _ (by linarith)
  have := hUs (a := ⟨pt (2 + r / 2), hm'⟩) ⟨hball ?_, by rw [hs]; simp [axis, pt]⟩
  · have e := congrArg (fun q : punctured {0, 1} => (q : Plane) 0) this
    simp [pt] at e
    linarith
  · rw [Metric.mem_ball, dist_eq_norm, norm_pt_sub, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    linarith

end Surface.TrainTrackSanity
