import Canon.Lemmas.Links2.MarkedDisc
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Published2.FourPointDisc
import Canon.Published2.MarkedSurface.Polygon
import Canon.Skein.MulticurveLinkRelations

/-!
# Tests of the crossing in a disc with four marked points
-/

namespace Published2.FourPointDiscSanity

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ S] {M : Set S} {D : FourPointDisc M}

omit [Fact (Module.finrank ℝ E = 2)] [IsManifold I ∞ S] [ChartedSpace H S] in
/-- **A quadrilateral.** A disc with four marked points is a polygon with four corners. -/
theorem isPolygon (D : FourPointDisc M) :
    ∃ h : M.Finite, MarkedSurface.IsPolygon h.toFinset 4 := by
  have hinj : Function.Injective fun p => (D.coord p : ℂ) :=
    Subtype.val_injective.comp D.coord.injective
  have hn : ∀ z ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ), ‖z‖ = 1 := by simp
  have hM : (fun p => (D.coord p : ℂ)) '' M = {1, Complex.I, -1, -Complex.I} := by
    refine Subset.antisymm (image_subset_iff.2 fun p hp => (D.mem_marked p).1 hp) fun z hz => ?_
    obtain ⟨p, hp⟩ := D.coord.surjective ⟨z, mem_closedBall_zero_iff.2 (hn z hz).le⟩
    exact ⟨p, (D.mem_marked p).2 (hp ▸ hz), congrArg Subtype.val hp⟩
  have h : M.Finite := Finite.of_finite_image (hM ▸ toFinite _) hinj.injOn
  refine ⟨h, ?_, D.coord, fun p hp => hn _ ((D.mem_marked p).1 (h.mem_toFinset.1 hp))⟩
  rw [← ncard_eq_toFinset_card M h, ← ncard_image_of_injective M hinj, hM]
  have h4 : ({1, Complex.I, -1, -Complex.I} : Finset ℂ).card = 4 := by
    norm_num [Finset.card_insert_of_notMem, Complex.ext_iff]
  rw [← h4, ← ncard_coe_finset]
  simp

omit [Fact (Module.finrank ℝ E = 2)] [IsManifold I ∞ S] [ChartedSpace H S] [TopologicalSpace S] in
/-- A continuous function is not injective near a local extremum. -/
theorem not_isLocalExtr_of_injOn {g : ℝ → ℝ} {t : ℝ} {V : Set ℝ} (hV : V ∈ nhds t)
    (hg : ContinuousOn g V) (hinj : InjOn g V) : ¬IsLocalExtr g t := by
  intro h
  have key : ∀ f : ℝ → ℝ, ContinuousOn f V → InjOn f V → ¬IsLocalMax f t := by
    intro f hf hfi hmax
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hmax.and hV)
    have hs : ∀ x ∈ Icc (t - ε / 2) (t + ε / 2), f x ≤ f t ∧ x ∈ V := fun x hx =>
      hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    have hm : t ∈ Icc (t - ε / 2) (t + ε / 2) := ⟨by linarith, by linarith⟩
    rcases (hf.mono fun x hx => (hs x hx).2).strictMonoOn_of_injOn_Icc' (by linarith)
      (hfi.mono fun x hx => (hs x hx).2) with h | h
    · exact (h hm (right_mem_Icc.2 (by linarith)) (by linarith)).not_ge
        (hs _ (right_mem_Icc.2 (by linarith))).1
    · exact (h (left_mem_Icc.2 (by linarith)) hm (by linarith)).not_ge
        (hs _ (left_mem_Icc.2 (by linarith))).1
  rcases h with h | h
  · exact key (-g) hg.neg (fun x hx y hy e => hinj hx hy (neg_injective e)) h.neg
  · exact key g hg hinj h

/-- A curve does not run back and forth on the real axis. -/
theorem not_isLocalExtr (D : FourPointDisc M) {c : MarkedCurve I S M}
    (h : ∀ t, (D.coord (c.toFun t) : ℂ).im = 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ¬IsLocalExtr (fun u => (D.coord (c.toFun u) : ℂ).re) t := by
  have hs : MarkedCurve.domain c.loop ∈ nhds t := by
    unfold MarkedCurve.domain
    split_ifs
    · exact Filter.univ_mem
    · exact Icc_mem_nhds ht.1 ht.2
  have hd : Function.Injective (mfderiv 𝓘(ℝ) I c.toFun t) := by
    have h0 : mfderivWithin 𝓘(ℝ) I c.toFun (MarkedCurve.domain c.loop) t ≠ 0 :=
      c.2.2.2.2.1 t (mem_of_mem_nhds hs)
    rw [mfderivWithin_of_mem_nhds hs] at h0
    have key : ∀ L : ℝ →L[ℝ] E, L ≠ 0 → Function.Injective L := fun L hL v w e => by
      have h1 : (v - w) • L 1 = 0 := by
        rw [← map_smul, smul_eq_mul, mul_one, map_sub, e, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right fun h => hL
        (ContinuousLinearMap.ext_ring h))
    exact key _ h0
  obtain ⟨U, hU, hinj⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
    ((c.2.2.2.1.contMDiffAt hs).of_le (by simp)) hd
  refine not_isLocalExtr_of_injOn (Filter.inter_mem hU hs) (Complex.continuous_re.comp_continuousOn
    (continuous_subtype_val.comp_continuousOn (D.coord.continuous.comp_continuousOn
      (c.2.2.2.1.continuousOn.mono inter_subset_right)))) fun u hu v hv e => hinj hu.1 hv.1 ?_
  exact D.coord.injective (Subtype.ext (Complex.ext e ((h u).trans (h v).symm)))

/-- **The real diameter.** A curve on the real axis is an arc that runs through the whole diameter
between the marked points `1` and `-1`. -/
theorem image_of_im_eq_zero {c : MarkedCurve I S M} (h : ∀ t, (D.coord (c.toFun t) : ℂ).im = 0) :
    c.loop = false ∧
      ({(D.coord (c.toFun 0) : ℂ), (D.coord (c.toFun 1) : ℂ)} : Set ℂ) = {1, -1} ∧
      (fun t => (D.coord (c.toFun t) : ℂ)) '' Icc 0 1 = {z | z.im = 0 ∧ ‖z‖ ≤ 1} := by
  set g : ℝ → ℝ := fun t => (D.coord (c.toFun t) : ℂ).re
  have hgc : ∀ t, (D.coord (c.toFun t) : ℂ) = g t := fun t => Complex.ext rfl (h t)
  have hcont : ContinuousOn g (Icc 0 1) := by
    refine Complex.continuous_re.comp_continuousOn (continuous_subtype_val.comp_continuousOn
      (D.coord.continuous.comp_continuousOn (c.2.2.2.1.continuousOn.mono ?_)))
    unfold MarkedCurve.domain
    split_ifs
    · exact subset_univ _
    · exact subset_rfl
  have hne : g 0 ≠ g 1 := fun he => by
    obtain ⟨t, ht, hd⟩ := exists_isLocalExtr_Ioo zero_lt_one hcont he
    exact not_isLocalExtr D h ht hd
  have hl : c.loop = false := by
    by_contra hl
    have hp : c.toFun (0 + 1) = c.toFun 0 := c.2.1 (Bool.not_eq_false _ ▸ hl) 0
    rw [zero_add] at hp
    exact hne (congrArg (fun p => (D.coord p : ℂ).re) hp.symm)
  have hend : ∀ t, t = 0 ∨ t = 1 → g t = 1 ∨ g t = -1 := fun t ht => by
    have hM : c.toFun t ∈ M := by
      rcases ht with rfl | rfl
      · exact (c.2.2.2.2.2.1 hl).1
      · exact (c.2.2.2.2.2.1 hl).2
    have h1 := (D.mem_marked _).1 hM
    rw [hgc] at h1
    simpa [Complex.ext_iff] using h1
  have hpair : (g 0 = 1 ∧ g 1 = -1) ∨ (g 0 = -1 ∧ g 1 = 1) := by
    rcases hend 0 (Or.inl rfl) with h0 | h0 <;> rcases hend 1 (Or.inr rfl) with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
    · exact absurd (h0.trans h1.symm) hne
  refine ⟨hl, ?_, ?_⟩
  · rw [hgc, hgc]
    rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
    · simp
    · rw [Set.pair_comm]
      simp
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨t, -, rfl⟩
      exact ⟨h t, mem_closedBall_zero_iff.1 (D.coord (c.toFun t)).2⟩
    · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext rfl hz.1.symm⟩
      have hx : |x| ≤ 1 := by simpa using hz.2
      have hx' : x ∈ uIcc (g 0) (g 1) := by
        rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, mem_uIcc]
        · exact Or.inr (abs_le.1 hx)
        · exact Or.inl (abs_le.1 hx)
      obtain ⟨t, ht, hgt⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le zero_le_one]) hx'
      exact ⟨t, by rwa [uIcc_of_le zero_le_one] at ht, (hgc t).trans (by rw [hgt])⟩

/-- The disc turned by a quarter: the coordinates are multiplied by `i`. -/
noncomputable def turn (D : FourPointDisc M) : FourPointDisc M where
  coord := D.coord.trans
    { toFun z := ⟨Complex.I * z, by simpa using mem_closedBall_zero_iff.1 z.2⟩
      invFun z := ⟨-Complex.I * z, by simpa using mem_closedBall_zero_iff.1 z.2⟩
      left_inv z := Subtype.ext (by simp [← mul_assoc])
      right_inv z := Subtype.ext (by simp [← mul_assoc])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  mem_marked p := by
    rw [D.mem_marked]
    simp only [mem_insert_iff, mem_singleton_iff]
    have key : ∀ z w : ℂ, Complex.I * z = w ↔ z = -Complex.I * w := fun z w =>
      ⟨fun h => by rw [← h, ← mul_assoc]; simp, fun h => by rw [h, ← mul_assoc]; simp⟩
    change _ ↔ Complex.I * (D.coord p : ℂ) = _ ∨ Complex.I * (D.coord p : ℂ) = _ ∨
      Complex.I * (D.coord p : ℂ) = _ ∨ Complex.I * (D.coord p : ℂ) = _
    simp only [key]
    simp
    tauto

theorem coord_turn (D : FourPointDisc M) (p : S) :
    ((turn D).coord p : ℂ) = Complex.I * D.coord p :=
  rfl

/-- **The imaginary diameter.** A curve on the imaginary axis is an arc that runs through the whole
diameter between the marked points `i` and `-i`. -/
theorem image_of_re_eq_zero {c : MarkedCurve I S M} (h : ∀ t, (D.coord (c.toFun t) : ℂ).re = 0) :
    c.loop = false ∧ ({(D.coord (c.toFun 0) : ℂ), (D.coord (c.toFun 1) : ℂ)} : Set ℂ) =
        {Complex.I, -Complex.I} ∧
      (fun t => (D.coord (c.toFun t) : ℂ)) '' Icc 0 1 = {z | z.re = 0 ∧ ‖z‖ ≤ 1} := by
  obtain ⟨hl, h1, h2⟩ := image_of_im_eq_zero (D := turn D) (c := c) fun t => by
    rw [coord_turn]
    simp [h]
  simp only [coord_turn] at h1 h2
  have hinj : Function.Injective (Complex.I * ·) := mul_right_injective₀ Complex.I_ne_zero
  refine ⟨hl, hinj.image_injective ?_, hinj.image_injective ?_⟩
  · rw [image_pair, image_pair]
    refine h1.trans ?_
    simp [Set.pair_comm]
  · rw [image_image]
    refine h2.trans (ext fun z => ⟨fun hz => ⟨-Complex.I * z, ?_, ?_⟩, ?_⟩)
    · simpa using hz
    · simp [← mul_assoc]
    · rintro ⟨w, hw, rfl⟩
      simpa using hw

/-! ### The crossing -/

section Crossing

open Classical

variable {L : MulticurveLink I M} {x y : L.curves}

/-- The two diameters meet at the centre. -/
theorem exists_meet (hx : ∀ t, (D.coord (x.1.toFun t) : ℂ).im = 0)
    (hy : ∀ t, (D.coord (y.1.toFun t) : ℂ).re = 0) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, x.1.toFun t = y.1.toFun u := by
  obtain ⟨t, ht, h1⟩ : (0 : ℂ) ∈ (fun t => (D.coord (x.1.toFun t) : ℂ)) '' Icc 0 1 := by
    rw [(image_of_im_eq_zero hx).2.2]
    simp
  obtain ⟨u, hu, h2⟩ : (0 : ℂ) ∈ (fun t => (D.coord (y.1.toFun t) : ℂ)) '' Icc 0 1 := by
    rw [(image_of_re_eq_zero hy).2.2]
    simp
  exact ⟨t, ht, u, hu, D.coord.injective (Subtype.ext (h1.trans h2.symm))⟩

/-- No curve lies on both axes. -/
theorem ne_of_axes (hx : ∀ t, (D.coord (x.1.toFun t) : ℂ).im = 0)
    (hy : ∀ t, (D.coord (y.1.toFun t) : ℂ).re = 0) : x ≠ y := by
  rintro rfl
  have h : (1 : ℂ) ∈ ({1, -1} : Set ℂ) := Or.inl rfl
  rw [← (image_of_im_eq_zero hx).2.1] at h
  rcases h with h | h
  · exact one_ne_zero ((congrArg Complex.re h).trans (hy 0))
  · exact one_ne_zero ((congrArg Complex.re h).trans (hy 1))

/-- Where the two diameters meet there are two strands, and the point is not marked. -/
theorem strands_of_meet (hx : ∀ t, (D.coord (x.1.toFun t) : ℂ).im = 0)
    (hy : ∀ t, (D.coord (y.1.toFun t) : ℂ).re = 0) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (h : x.1.toFun t = y.1.toFun u) :
    x.1.toFun t ∉ M ∧ (x, t) ∈ multicurveStrands L.curves (x.1.toFun t) ∧
      (y, u) ∈ multicurveStrands L.curves (x.1.toFun t) := by
  refine ⟨fun hm => ?_, ⟨?_, rfl⟩, ?_, h.symm⟩
  · have h1 := (D.mem_marked _).1 hm
    have h2 : (D.coord (x.1.toFun t) : ℂ) = 0 := Complex.ext (h ▸ hy u) (hx t)
    simp [h2, eq_comm] at h1
  · rw [MarkedCurve.params, (image_of_im_eq_zero hx).1]
    exact ht
  · rw [MarkedCurve.params, (image_of_re_eq_zero hy).1]
    exact hu

/-- At the centre exactly one of the two diameters is above the other. -/
theorem over_comm (hx : ∀ t, (D.coord (x.1.toFun t) : ℂ).im = 0)
    (hy : ∀ t, (D.coord (y.1.toFun t) : ℂ).re = 0) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (h : x.1.toFun t = y.1.toFun u) :
    L.Over (y, u) (x, t) ↔ ¬L.Over (x, t) (y, u) := by
  obtain ⟨hm, h1, h2⟩ := strands_of_meet hx hy ht hu h
  refine ⟨fun ho ho' => ne_of_axes hx hy ?_, (L.over_total _ _ h1 _ h2).resolve_left⟩
  exact congrArg Prod.fst (L.over_antisymm _ hm _ h1 _ h2 ho' ho)

end Crossing

/-- **Turning the crossing.** When the disc is turned by a quarter, the diameter which was on the
real axis is on the imaginary axis, and the crossing is the other one. -/
theorem isCrossing_turn {L : MulticurveLink I M} {top : Bool} :
    (turn D).IsCrossing (!top) L ↔ D.IsCrossing top L := by
  have him : ∀ p, ((turn D).coord p : ℂ).im = (D.coord p : ℂ).re := fun p => by simp [coord_turn]
  have hre : ∀ p, ((turn D).coord p : ℂ).re = 0 ↔ (D.coord p : ℂ).im = 0 := fun p => by
    simp [coord_turn]
  constructor
  · rintro ⟨x, y, hxy, hx, hy, h⟩
    simp only [him, hre] at hx hy
    refine ⟨y, x, fun c => (hxy c).symm, hy, hx, fun t ht u hu e => ?_⟩
    refine not_iff_not.1 ((over_comm hy hx ht hu e).symm.trans ((h u hu t ht e.symm).trans ?_))
    cases top <;> simp
  · rintro ⟨x, y, hxy, hx, hy, h⟩
    refine ⟨y, x, fun c => (hxy c).symm, fun t => (him _).trans (hy t), fun t => (hre _).2 (hx t),
      fun t ht u hu e => ?_⟩
    rw [over_comm hx hy hu ht e.symm, h u hu t ht e.symm]
    cases top <;> simp

/-- The points of the crossing are those of the two diameters. -/
theorem image_of_isCrossing {L : MulticurveLink I M} {top : Bool} (h : D.IsCrossing top L) :
    (fun p => (D.coord p : ℂ)) '' (⋃ c ∈ L.curves, c.toFun '' Icc 0 1) =
      {z | (z.im = 0 ∨ z.re = 0) ∧ ‖z‖ ≤ 1} := by
  classical
  obtain ⟨x, y, hxy, hx, hy, -⟩ := h
  have hU : (⋃ c ∈ L.curves, c.toFun '' Icc 0 1) =
      x.1.toFun '' Icc 0 1 ∪ y.1.toFun '' Icc 0 1 := by
    refine Subset.antisymm (iUnion₂_subset fun c hc => ?_) (union_subset
      (subset_iUnion₂_of_subset x.1 Multiset.coe_mem subset_rfl)
      (subset_iUnion₂_of_subset y.1 Multiset.coe_mem subset_rfl))
    obtain ⟨c, rfl⟩ := PlaneMarkedCurve.exists_coe_eq hc
    rcases hxy c with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  rw [hU, image_union, image_image, image_image, (image_of_im_eq_zero hx).2.2,
    (image_of_re_eq_zero hy).2.2]
  ext z
  simp only [mem_union, mem_ofPred_eq]
  tauto

/-- The crossing is not crossingless. -/
theorem not_isCrossingless_of_isCrossing {L : MulticurveLink I M} {top : Bool}
    (h : D.IsCrossing top L) : ¬MarkedSurface.IsCrossingless L.curves := by
  classical
  obtain ⟨x, y, -, hx, hy, -⟩ := h
  obtain ⟨t, ht, u, hu, e⟩ := exists_meet hx hy
  obtain ⟨hm, h1, h2⟩ := strands_of_meet hx hy ht hu e
  intro hc
  exact ne_of_axes hx hy (congrArg Prod.fst (hc _ hm h1 h2))

/-- **Over and under.** A link is the crossing with one diameter above only. -/
theorem top_unique {L : MulticurveLink I M} {top top' : Bool} (h : D.IsCrossing top L)
    (h' : D.IsCrossing top' L) : top = top' := by
  classical
  obtain ⟨x, y, hxy, hx, hy, h⟩ := h
  obtain ⟨x', y', hxy', hx', hy', h'⟩ := h'
  obtain rfl : x' = x := (hxy x').resolve_right fun e => ne_of_axes hx' (e ▸ hy) rfl
  obtain rfl : y' = y := (hxy y').resolve_left fun e => ne_of_axes (e ▸ hx) hy' rfl
  obtain ⟨t, ht, u, hu, e⟩ := exists_meet hx hy
  exact Bool.eq_iff_iff.2 ((h t ht u hu e).symm.trans (h' t ht u hu e))

/-! ### The smoothings -/

/-- **Turning a smoothing.** When the disc is turned by a quarter the two smoothings are
exchanged. -/
theorem isSmoothing_turn {X : Multiset (MarkedCurve I S M)} {ε : ℤˣ} :
    (turn D).IsSmoothing (-ε) X ↔ D.IsSmoothing ε X := by
  have hinj : Function.Injective (Complex.I * ·) := mul_right_injective₀ Complex.I_ne_zero
  have key : ∀ (x : MarkedCurve I S M) (a b : ℂ),
      ({((turn D).coord (x.toFun 0) : ℂ), ((turn D).coord (x.toFun 1) : ℂ)} : Set ℂ) = {a, b} ↔
      ({(D.coord (x.toFun 0) : ℂ), (D.coord (x.toFun 1) : ℂ)} : Set ℂ) =
        {-(Complex.I * a), -(Complex.I * b)} := fun x a b => by
    rw [← hinj.image_injective.eq_iff (a := {(D.coord (x.toFun 0) : ℂ), _}), image_pair, image_pair]
    simp [coord_turn, ← mul_assoc]
  refine and_congr_right fun _ => ?_
  simp only [key]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · constructor
    · rintro ⟨x, y, hX, hx, hy⟩
      refine ⟨y, x, hX.trans (Multiset.pair_comm x y), ?_, ?_⟩
      · rw [hy, pair_comm]
        simp
      · rw [hx, pair_comm]
        simp
    · rintro ⟨x, y, hX, hx, hy⟩
      refine ⟨y, x, hX.trans (Multiset.pair_comm x y), ?_, ?_⟩
      · rw [hy, pair_comm]
        simp
      · rw [hx, pair_comm]
        simp
  · refine exists₂_congr fun x y => and_congr_right fun _ => ?_
    simp [pair_comm]

/-- The points joined by the two arcs of a smoothing are four different points. -/
theorem ends_ne (ε : ℤˣ) : (1 : ℂ) ≠ ε * Complex.I ∧ (-1 : ℂ) ≠ -ε * Complex.I ∧
    Disjoint ({1, ε * Complex.I} : Set ℂ) {-1, -ε * Complex.I} := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    norm_num [Complex.ext_iff, disjoint_insert_left, disjoint_singleton_left]

/-- **The two smoothings differ.** A multicurve is the smoothing with one sign only. -/
theorem sign_unique {X : Multiset (MarkedCurve I S M)} {ε ε' : ℤˣ}
    (h : D.IsSmoothing ε X) (h' : D.IsSmoothing ε' X) : ε = ε' := by
  obtain ⟨-, x, y, hX, hx, hy⟩ := h
  obtain ⟨-, x', y', hX', hx', -⟩ := h'
  have hm : x' = x ∨ x' = y := by
    have : x' ∈ X := hX' ▸ Multiset.mem_cons_self _ _
    simpa [hX] using this
  rcases hm with rfl | rfl
  · have h1 : (ε : ℂ) * Complex.I ∈ ({1, ε' * Complex.I} : Set ℂ) :=
      hx.symm.trans hx' ▸ Or.inr rfl
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
      first | rfl | exact absurd h1 (by norm_num [Complex.ext_iff])
  · exact absurd (hx'.symm.trans hy ▸ Or.inl rfl) (disjoint_left.1 (ends_ne ε).2.2 (Or.inl rfl))

/-- An arc of a smoothing is at a marked point at one of its ends only. -/
theorem eq_end_of_mem {x : MarkedCurve I S M} {a b : ℂ} (hab : a ≠ b)
    (h : ({(D.coord (x.toFun 0) : ℂ), (D.coord (x.toFun 1) : ℂ)} : Set ℂ) = {a, b}) {t : ℝ}
    (ht : t ∈ MarkedCurve.params x.loop) (hM : x.toFun t ∈ M) :
    (t = 0 ∨ t = 1) ∧ (D.coord (x.toFun t) : ℂ) ∈ ({a, b} : Set ℂ) ∧ x.toFun 0 ≠ x.toFun 1 := by
  have hne : x.toFun 0 ≠ x.toFun 1 := fun hp => by
    rw [hp, pair_eq_singleton] at h
    have ha : a ∈ ({(D.coord (x.toFun 1) : ℂ)} : Set ℂ) := h ▸ Or.inl rfl
    have hb : b ∈ ({(D.coord (x.toFun 1) : ℂ)} : Set ℂ) := h ▸ Or.inr rfl
    exact hab (ha.trans hb.symm)
  have hl : x.loop = false := by
    by_contra hl
    have hp : x.toFun (0 + 1) = x.toFun 0 := x.2.1 (Bool.not_eq_false _ ▸ hl) 0
    rw [zero_add] at hp
    exact hne hp.symm
  have ht' : t = 0 ∨ t = 1 := by
    rw [MarkedCurve.params, hl] at ht
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hM (x.2.2.2.2.2.2 t (Or.inr h))
  refine ⟨ht', ?_, hne⟩
  rw [← h]
  exact ht'.imp (fun e => by rw [e]) fun e => by rw [e]; rfl

/-- At most one strand of a smoothing goes through a point of the disc, marked or not. -/
theorem subsingleton_strands {X : Multiset (MarkedCurve I S M)} {ε : ℤˣ}
    (h : D.IsSmoothing ε X) (p : S) : (multicurveStrands X p).Subsingleton := by
  classical
  obtain ⟨hc, x, y, rfl, hx, hy⟩ := h
  by_cases hp : p ∈ M
  · obtain ⟨h1, h2, hd⟩ := ends_ne ε
    have hxy : x ≠ y := by
      rintro rfl
      exact disjoint_left.1 hd (Or.inl rfl) (hx.symm.trans hy ▸ Or.inl rfl)
    have hs : ∀ {c : MarkedCurve I S M} {a b : ℂ}, a ≠ b →
        ({(D.coord (c.toFun 0) : ℂ), (D.coord (c.toFun 1) : ℂ)} : Set ℂ) = {a, b} →
        ∀ {t t' : ℝ}, t ∈ MarkedCurve.params c.loop → t' ∈ MarkedCurve.params c.loop →
        c.toFun t = p → c.toFun t' = p → t = t' := by
      intro c a b hab he t t' ht ht' e e'
      obtain ⟨h, -, hne⟩ := eq_end_of_mem hab he ht (e ▸ hp)
      obtain ⟨h', -⟩ := eq_end_of_mem hab he ht' (e' ▸ hp)
      rcases h with rfl | rfl <;> rcases h' with rfl | rfl
      · rfl
      · exact absurd (e.trans e'.symm) hne
      · exact absurd (e'.trans e.symm) hne
      · rfl
    have hd' : ∀ {t t' : ℝ}, t ∈ MarkedCurve.params x.loop → t' ∈ MarkedCurve.params y.loop →
        x.toFun t = p → y.toFun t' = p → False := fun ht ht' e e' =>
      disjoint_left.1 hd (e ▸ (eq_end_of_mem h1 hx ht (e ▸ hp)).2.1)
        (e' ▸ (eq_end_of_mem h2 hy ht' (e' ▸ hp)).2.1)
    have hinj := PlaneMarkedCurve.coe_injective_of_nodup (m := {x, y}) (by simp [hxy])
    rintro s ⟨ht, e⟩ s' ⟨ht', e'⟩
    rcases CrossArcs.eq_or_eq_of_pair s.1 with h | h <;>
      rcases CrossArcs.eq_or_eq_of_pair s'.1 with h' | h' <;> rw [h] at ht e <;> rw [h'] at ht' e'
    · exact Prod.ext (hinj (h.trans h'.symm)) (hs h1 hx ht ht' e e')
    · exact (hd' ht ht' e e').elim
    · exact (hd' ht' ht e' e).elim
    · exact Prod.ext (hinj (h.trans h'.symm)) (hs h2 hy ht ht' e e')
  · exact hc p hp

/-- **A smoothing is a link.** There is exactly one link whose multicurve is a given smoothing of
the crossing: nothing is to be chosen, as no two strands meet. -/
theorem existsUnique_link {X : Multiset (MarkedCurve I S M)} {ε : ℤˣ}
    (h : D.IsSmoothing ε X) : ∃! L : MulticurveLink I M, L.curves = X := by
  classical
  have hs := subsingleton_strands h
  refine ⟨⟨X, fun p => ⟨fun s hs₁ s' hs₂ hne => absurd (hs p hs₁ hs₂) hne, fun _ => ?_⟩,
    fun a b => ∃ p, a ∈ multicurveStrands X p ∧ b ∈ multicurveStrands X p, fun _ _ h => h,
    fun p a ha b hb => Or.inl ⟨p, ha, hb⟩, ?_, fun p _ a ha b hb _ _ => hs p ha hb⟩, rfl, ?_⟩
  · exact (encard_le_one_iff_subsingleton.2 (hs p)).trans one_le_two
  · rintro a b c ⟨p, ha, hb⟩ ⟨q, hb', hc⟩
    exact ⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hc⟩
  · rintro ⟨Y, hY, O, h1, h2, h3, h4⟩ rfl
    congr 1
    funext a b
    refine propext ⟨h1 a b, ?_⟩
    rintro ⟨p, ha, hb⟩
    exact (h2 p a ha b hb).elim id fun ho => hs p ha hb ▸ hs p hb ha ▸ ho

/-! ### The skein relation -/

/-- **Turning the disc.** The skein relations stay the same when the disc is turned by a quarter. -/
theorem kauffmanRelations_turn :
    (turn D).kauffmanRelations (I := I) = D.kauffmanRelations := by
  have hb : ∀ ε : ℤˣ, decide (-ε = 1) = !decide (ε = 1) := by decide
  ext x
  constructor
  · rintro ⟨ε, L, X, Y, hL, hX, hY, rfl⟩
    refine ⟨-ε, L, X, Y, isCrossing_turn.1 ?_, isSmoothing_turn.1 ?_, isSmoothing_turn.1 ?_, rfl⟩
    · rwa [hb, Bool.not_not]
    · rwa [neg_neg]
    · rwa [neg_neg]
  · rintro ⟨ε, L, X, Y, hL, hX, hY, rfl⟩
    exact ⟨-ε, L, X, Y, hb ε ▸ isCrossing_turn.2 hL, isSmoothing_turn.2 hX, isSmoothing_turn.2 hY,
      rfl⟩

/-- **The coefficients.** The coefficients `q` and `q⁻¹` cannot be exchanged in a skein relation. -/
theorem notMem_kauffmanRelations_inv {ε : ℤˣ} {L X Y : MulticurveLink I M}
    (hL : D.IsCrossing (ε = 1) L) (hX : D.IsSmoothing (-ε) X.curves)
    (hY : D.IsSmoothing ε Y.curves) :
    .single L 1 - (.single X (.T (-2)) + .single Y (.T 2)) ∉ D.kauffmanRelations := by
  classical
  have hne : ∀ {L X : MulticurveLink I M} {b : Bool} {ε : ℤˣ}, D.IsCrossing b L →
      D.IsSmoothing ε X.curves → L ≠ X := by
    rintro L _ b ε hL hX rfl
    exact not_isCrossingless_of_isCrossing hL hX.1
  have hsign : ∀ {X Y : MulticurveLink I M} {ε ε' : ℤˣ}, ε ≠ ε' → D.IsSmoothing ε X.curves →
      D.IsSmoothing ε' Y.curves → X ≠ Y := by
    rintro X _ ε ε' h hX hY rfl
    exact h (sign_unique hX hY)
  rintro ⟨ε', L', X', Y', hL', hX', hY', h⟩
  have h1 := DFunLike.congr_fun h L
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, if_true,
    if_neg (hne hL hX).symm, if_neg (hne hL hY).symm, if_neg (hne hL hX').symm,
    if_neg (hne hL hY').symm, add_zero, sub_zero] at h1
  have hLL : L' = L := by
    by_contra hn
    rw [if_neg hn] at h1
    exact one_ne_zero h1
  subst hLL
  have hε : ε = ε' := (by decide : ∀ a b : ℤˣ, decide (a = 1) = decide (b = 1) → a = b) _ _
    (top_unique hL hL')
  subst hε
  have hn : -ε ≠ ε := (by decide : ∀ a : ℤˣ, -a ≠ a) ε
  have h2 := DFunLike.congr_fun h X
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, if_true,
    if_neg (hne hL hX), if_neg (hsign hn hX hY).symm, if_neg (hsign hn hX hY').symm, add_zero,
    zero_sub, neg_inj] at h2
  split_ifs at h2 with h3
  · have h4 := congrArg LaurentPolynomial.degree h2
    rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h4
    exact absurd (WithBot.coe_injective h4) (by decide)
  · exact (LaurentPolynomial.isUnit_T (-2)).ne_zero h2

end General

/-! ### The closed unit disc -/

section Model

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

open MarkedDisc

/-- The closed unit disc as a disc with four marked points. -/
noncomputable def disc : FourPointDisc marked where
  coord := homeo
  mem_marked _ := Iff.rfl

/-- **The two crossings** in the closed unit disc. -/
theorem isCrossing_model (b : Bool) :
    ∃ D : FourPointDisc marked, D.coord = homeo ∧ D.IsCrossing b (crossing b) := by
  classical
  refine ⟨disc, rfl, ?_⟩
  have hm : ∀ b', diameter b' ∈ ({diameter b, diameter !b} : Multiset _) := fun b' => by
    cases b <;> cases b' <;> simp
  obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq (hm true)
  obtain ⟨y, hy⟩ := PlaneMarkedCurve.exists_coe_eq (hm false)
  have hinj := PlaneMarkedCurve.coe_injective_of_nodup (m := {diameter b, diameter !b})
    (by simp [diameter_ne])
  have hc : ∀ b' t, (disc.coord ((diameter b').toFun t) : ℂ) =
      diameterPath b' (projIcc 0 1 zero_le_one t) :=
    fun b' t => coord_point _ (norm_diameterPath_le b' (projIcc 0 1 zero_le_one t).2)
  refine ⟨x, y, fun c => ?_, fun t => ?_, fun t => ?_, fun t ht u hu e => ?_⟩
  · have hc : c.1 = diameter true ∨ c.1 = diameter false := by
      have := CrossArcs.eq_or_eq_of_pair c
      cases b
      exacts [this.symm, this]
    exact hc.imp (fun h => hinj (h.trans hx.symm)) fun h => hinj (h.trans hy.symm)
  · rw [hx, hc]
    simp [diameterPath]
  · rw [hy, hc]
    simp [diameterPath]
  · have hne : diameter false ≠ diameter true := diameter_ne false
    have ho : (crossing b).Over (x, t) (y, u) ↔ (y.1 = diameter b → x.1 = diameter b) := by
      refine and_iff_right ⟨x.1.toFun t, ⟨?_, rfl⟩, ?_, e.symm⟩
      · rw [hx]
        exact ht
      · rw [hy]
        exact hu
    rw [ho, hx, hy]
    cases b <;> simp [hne, hne.symm]

/-- **The two smoothings** in the closed unit disc.  The arcs along which the library resolves a
crossing whose upper strand is on the real axis are, shrunk to the disc, those of the smoothing with
the sign `-1` for the `A`-resolution and `1` for the `B`-resolution. -/
theorem isSmoothing_model (isA : Bool) (r : Fin 2 → ℝ → ℂ)
    (hr : r = if isA then MulticurveLink.resolutionA else MulticurveLink.resolutionB) :
    ∃ (D : FourPointDisc marked) (x y : MarkedCurve (𝓡∂ 2) (ClosedBall 2) marked),
      D.coord = homeo ∧ D.IsSmoothing (if isA then -1 else 1) {x, y} ∧
      (∀ t ∈ Icc (0 : ℝ) 1, coord (x.toFun t) = r 0 (6 * t - 3) / 3) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, coord (y.toFun t) = r 1 (6 * t - 3) / 3 := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, (disc.coord ((smoothArc isA 1 (Or.inl rfl)).toFun t) : ℂ) =
      smoothPath isA 1 t := fun t ht => coord_arc ht
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, (disc.coord ((smoothArc isA (-1) (Or.inr rfl)).toFun t) : ℂ) =
      smoothPath isA (-1) t := fun t ht => coord_arc ht
  have e : ∀ t, smoothPath isA 1 t = r 0 (6 * t - 3) / 3 ∧
      smoothPath isA (-1) t = r 1 (6 * t - 3) / 3 := by
    intro t
    subst hr
    cases isA <;> simp [smoothPath, CrossingModel.resPath, CrossingModel.param,
      MulticurveLink.resolutionA, MulticurveLink.resolutionB, sub_eq_add_neg]
  have h3 : SurfaceDiagram.roundedAbs 3 = 3 ∧ SurfaceDiagram.roundedAbs (-3) = 3 := by
    constructor <;> rw [SurfaceDiagram.roundedAbs_eq_abs (by norm_num)] <;> norm_num
  have hends : ∀ isA τ, smoothPath isA τ 0 = (if isA then ⟨(-1 - τ) / 2, (-1 + τ) / 2⟩
      else ⟨(τ + 1) / 2, (τ - 1) / 2⟩ : ℂ) ∧ smoothPath isA τ 1 =
        (if isA then ⟨(1 - τ) / 2, (1 + τ) / 2⟩ else ⟨(τ - 1) / 2, (τ + 1) / 2⟩ : ℂ) := by
    intro isA τ
    have hp : CrossingModel.param 0 = -3 ∧ CrossingModel.param 1 = 3 := by
      norm_num [CrossingModel.param]
    rw [smoothPath, smoothPath, hp.1, hp.2, CrossingModel.resPath, CrossingModel.resPath, h3.1,
      h3.2]
    cases isA <;> constructor <;> refine Complex.ext ?_ ?_ <;> simp <;> ring
  have hc : MarkedSurface.IsCrossingless
      {smoothArc isA 1 (Or.inl rfl), smoothArc isA (-1) (Or.inr rfl)} := by
    classical
    intro p _ s hs s' hs'
    refine CrossArcs.injOn_strands_pair rfl rfl (fun e => ?_)
      injOn_smoothArc injOn_smoothArc p hs hs' ?_
    · exact smoothArc_disjoint (left_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) (by rw [e])
    · obtain ⟨ht, e⟩ := hs
      obtain ⟨ht', e'⟩ := hs'
      rcases CrossArcs.eq_or_eq_of_pair s.1 with h | h <;>
        rcases CrossArcs.eq_or_eq_of_pair s'.1 with h' | h'
      · exact h.trans h'.symm
      · rw [h] at ht e
        rw [h'] at ht' e'
        exact absurd (e.trans e'.symm) (smoothArc_disjoint ht ht')
      · rw [h] at ht e
        rw [h'] at ht' e'
        exact absurd (e'.trans e.symm) (smoothArc_disjoint ht' ht)
      · exact h.trans h'.symm
  refine ⟨disc, _, _, rfl, ⟨hc, ?_⟩, fun t ht => (h1 t ht).trans (e t).1,
    fun t ht => (h2 t ht).trans (e t).2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hpair : ∀ {a b c d : ℂ}, a.re = c.re ∧ a.im = c.im → b.re = d.re ∧ b.im = d.im →
      ({a, b} : Set ℂ) = {c, d} := fun h h' => by
    rw [Complex.ext h.1 h.2, Complex.ext h'.1 h'.2]
  cases isA
  · refine ⟨_, _, rfl, ?_, ?_⟩
    · rw [h1 0 h0, h1 1 h1', (hends _ _).1, (hends _ _).2]
      exact hpair (by norm_num) (by norm_num)
    · rw [h2 0 h0, h2 1 h1', (hends _ _).1, (hends _ _).2, pair_comm]
      exact hpair (by norm_num) (by norm_num)
  · refine ⟨_, _, Multiset.pair_comm _ _, ?_, ?_⟩
    · rw [h2 0 h0, h2 1 h1', (hends _ _).1, (hends _ _).2, pair_comm]
      exact hpair (by norm_num) (by norm_num)
    · rw [h1 0 h0, h1 1 h1', (hends _ _).1, (hends _ _).2]
      exact hpair (by norm_num) (by norm_num)

/-- **The skein relation in the closed unit disc.** When the diameter on the real axis is above, the
arcs of the library's `A`-resolution have the coefficient `q`, and those of its `B`-resolution have
the coefficient `q⁻¹`. -/
theorem mem_kauffmanRelations_model :
    ∃ (D : FourPointDisc marked) (X Y : MulticurveLink (𝓡∂ 2) marked)
      (x y x' y' : MarkedCurve (𝓡∂ 2) (ClosedBall 2) marked), D.coord = homeo ∧
      .single (crossing true) 1 - (.single X (.T 2) + .single Y (.T (-2))) ∈ D.kauffmanRelations ∧
      X.curves = {x, y} ∧ Y.curves = {x', y'} ∧
      ∀ t ∈ Icc (0 : ℝ) 1, coord (x.toFun t) = MulticurveLink.resolutionA 0 (6 * t - 3) / 3 ∧
        coord (y.toFun t) = MulticurveLink.resolutionA 1 (6 * t - 3) / 3 ∧
        coord (x'.toFun t) = MulticurveLink.resolutionB 0 (6 * t - 3) / 3 ∧
        coord (y'.toFun t) = MulticurveLink.resolutionB 1 (6 * t - 3) / 3 := by
  obtain ⟨⟨_, _⟩, hD, hL⟩ := isCrossing_model true
  obtain ⟨⟨_, _⟩, x, y, hD₁, hX, hx, hy⟩ := isSmoothing_model true _ rfl
  obtain ⟨⟨_, _⟩, x', y', hD₂, hY, hx', hy'⟩ := isSmoothing_model false _ rfl
  obtain rfl := hD
  obtain rfl := hD₁
  obtain rfl := hD₂
  obtain ⟨X, hX', -⟩ := existsUnique_link hX
  obtain ⟨Y, hY', -⟩ := existsUnique_link hY
  exact ⟨_, X, Y, x, y, x', y', rfl, ⟨1, _, X, Y, hL, hX' ▸ hX, hY' ▸ hY, rfl⟩, hX', hY',
    fun t ht => ⟨hx t ht, hy t ht, hx' t ht, hy' t ht⟩⟩

end Model

end Published2.FourPointDiscSanity
