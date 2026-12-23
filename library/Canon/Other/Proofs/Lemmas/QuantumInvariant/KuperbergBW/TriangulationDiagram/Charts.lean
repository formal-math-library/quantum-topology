import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.CornerModel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.FlagSign

/-!
# Charts of the middle level at the corners of its quarters

At each corner of a quarter the quarters meeting there fill a disc, which the plane coordinate of
the corner carries onto the unit disc. In each quarter this chart is a rotation of the germ of
the corner model in the oriented coordinate of the quarter.

## Main definitions

* `ChartIndex T`: the corners of the middle level;
* `cornerChart i`: the chart at a corner.

## Main results

* `exists_cornerChart_eq`: the chart in a quarter;
* `exists_mem_cornerChart_source`: the charts cover the middle level.
-/

noncomputable section

open Set Function Metric

namespace Canon.Kuperberg.TriangulationDiagram

open Corner

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- A corner of a quarter as a point of the middle level. -/
def cornerPointOf (F : Flag T) (κ : Corner) : Surface T :=
  surfacePoint F ⟨κ.point, κ.point_mem⟩

/-- The corners of the middle level, each with its kind. -/
abbrev ChartIndex (T : OrientedSingularManifold V) : Type :=
  Σ κ : Corner, range fun F : Flag T => cornerPointOf F κ

/-- A flag of a quarter with the given corner. -/
def baseFlag (i : ChartIndex T) : Flag T := i.2.2.choose

theorem cornerPointOf_baseFlag (i : ChartIndex T) : cornerPointOf (baseFlag i) i.1 = i.2.1 :=
  i.2.2.choose_spec

theorem degenerates_point {κ : Corner} {q : ℝ × ℝ} (hq : q ∈ box) (hn : ‖foldPoint κ q‖ < 1) :
    Degenerates (weights (3 / 4) q) (weights (3 / 4) κ.point) := by
  have h1 : |q.1 - κ.point.1| < 1 := lt_of_le_of_lt
    (by simpa [foldPoint] using Complex.abs_re_le_norm (foldPoint κ q)) hn
  have h2 : |q.2 - κ.point.2| < 1 := lt_of_le_of_lt
    (by simpa [foldPoint] using Complex.abs_im_le_norm (foldPoint κ q)) hn
  refine degenerates_weights three_quarters_mem hq ?_ ?_ ?_ ?_ <;> intro h <;>
    cases κ <;> simp [Corner.point, h] at h1 h2 ⊢

/-- The disc about a corner. -/
def cornerDomain (i : ChartIndex T) : Set (Surface T) :=
  {x | ∃ F q, surfacePoint F q = x ∧ ‖foldPoint i.1 q.1‖ < 1 ∧ cornerPointOf F i.1 = i.2.1}

theorem surfacePoint_mem_cornerDomain {i : ChartIndex T} {F : Flag T} {q : box} :
    surfacePoint F q ∈ cornerDomain i ↔
      ‖foldPoint i.1 q.1‖ < 1 ∧ cornerPointOf F i.1 = i.2.1 := by
  constructor
  · rintro ⟨F', q', h, hn, hP⟩
    obtain rfl := eq_of_surfacePoint_eq h
    exact ⟨hn, (surfacePoint_congr h (q' := ⟨_, i.1.point_mem⟩)
      (degenerates_point q'.2 hn)).symm.trans hP⟩
  · exact fun h => ⟨F, q, rfl, h⟩

theorem continuous_foldPoint (κ : Corner) : Continuous fun q : box => foldPoint κ q.1 := by
  have h : (fun q : box => foldPoint κ q.1) = fun q : box =>
      ((|q.1.1 - κ.point.1| : ℝ) : ℂ) + ((|q.1.2 - κ.point.2| : ℝ) : ℂ) * Complex.I :=
    funext fun q => (Complex.re_add_im (foldPoint κ q.1)).symm
  rw [h]
  fun_prop

theorem isOpen_cornerDomain (i : ChartIndex T) : IsOpen (cornerDomain i) := by
  have : cornerDomain i = (⋃ F : Flag T, surfacePoint F ''
      {q : box | 1 ≤ ‖foldPoint i.1 q.1‖ ∨ cornerPointOf F i.1 ≠ i.2.1})ᶜ := by
    ext x
    obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
    rw [mem_compl_iff, mem_iUnion, not_exists, surfacePoint_mem_cornerDomain]
    constructor
    · rintro h F' ⟨q', hq', e⟩
      obtain rfl := eq_of_surfacePoint_eq e
      rcases hq' with hn | hP
      · exact absurd h.1 hn.not_gt
      · exact hP ((surfacePoint_mem_cornerDomain.1
          (e.symm ▸ surfacePoint_mem_cornerDomain.2 h :)).2)
    · intro h
      have := mt (mem_image_of_mem (surfacePoint F)) (h F)
      simp only [mem_ofPred_eq, not_or, not_le, not_not] at this
      exact this
  rw [this]
  refine (isClosed_iUnion_of_finite fun F => IsCompact.isClosed ?_).isOpen_compl
  refine IsCompact.image ?_ (continuous_surfacePoint F)
  have : CompactSpace box := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  exact ((isClosed_le continuous_const (continuous_foldPoint i.1).norm).union
    isClosed_const).isCompact

/-- The weights read at the base flag of a corner, with the weight across the triangle taken off
the last at a corner on the circle of a triangle. -/
def cornerReading (i : ChartIndex T) (x : V → ℝ) : Fin 4 → ℝ := fun k =>
  x (vertexAt (baseFlag i) k) -
    if k = 3 ∧ i.1.OnLower then x (vertexAt (across (baseFlag i)) 3) else 0

/-- The sign making a chart positive. -/
def chartSign (i : ChartIndex T) : ℤˣ := -flagSign (baseFlag i) * i.1.foldSign

/-- The plane coordinate at a corner. -/
def chartValue (i : ChartIndex T) (x : Surface T) : ℂ :=
  orientConj (chartSign i) (proj i.1 (cornerReading i
    (transfer T (fun f => chartWeights i.1 (chamber i.1 (coords f))) x.1)))

/-- The flag of the quarter reached from the base flag by a symmetry. -/
def starFlag (i : ChartIndex T) (h : Equiv.Perm (Fin 4)) (b : Bool) : Flag T :=
  permute (bif b then across (baseFlag i) else baseFlag i) h

theorem base_comp_symm {κ : Corner} {h : Equiv.Perm (Fin 4)} {b : Bool} (hs : IsSymmetry κ h b) :
    κ.base ∘ h.symm = κ.base := funext fun k => by
  have := congrFun ((κ.base_comp_eq_iff h).2 hs.1) (h.symm k)
  rw [comp_apply, Equiv.apply_symm_apply] at this
  exact this.symm

theorem cornerPointOf_starFlag {i : ChartIndex T} {h : Equiv.Perm (Fin 4)} {b : Bool}
    (hs : IsSymmetry i.1 h b) : cornerPointOf (starFlag i h b) i.1 = i.2.1 := by
  rw [← cornerPointOf_baseFlag i]
  refine Subtype.ext ?_
  show place _ (weights (3 / 4) i.1.point) = place _ (weights (3 / 4) i.1.point)
  rw [i.1.weights_point, starFlag, place_permute, base_comp_symm hs]
  cases b
  · rfl
  · exact place_across_of_eq_zero _ ((i.1.base_three_eq_zero_iff).2 (hs.2 rfl))

theorem exists_starFlag {i : ChartIndex T} {F : Flag T} (hP : cornerPointOf F i.1 = i.2.1) :
    ∃ h b, IsSymmetry i.1 h b ∧ F = starFlag i h b := by
  have h : place (baseFlag i) i.1.base = place F i.1.base := by
    rw [← i.1.weights_point]
    exact congrArg Subtype.val ((cornerPointOf_baseFlag i).trans hP.symm)
  by_cases hl : i.1.OnLower
  · obtain ⟨p, -, hp, hF | hF⟩ := exists_permute_of_place_eq_of_zero
      (fun k hk => i.1.base_ne_zero (.inl hk)) ((i.1.base_three_eq_zero_iff).2 hl) h
    · exact ⟨p, false, ⟨(i.1.base_comp_eq_iff p).1 hp, nofun⟩, hF⟩
    · exact ⟨p, true, ⟨(i.1.base_comp_eq_iff p).1 hp, fun _ => hl⟩, hF⟩
  · obtain ⟨p, hF, hp⟩ := exists_permute_of_place_eq
      (fun k => i.1.base_ne_zero (.inr hl)) h
    exact ⟨p, false, ⟨(i.1.base_comp_eq_iff p).1 hp, nofun⟩, hF⟩

theorem cornerReading_place {i : ChartIndex T} {b : Bool}
    (hb : b = true → i.1.OnLower) (u : Fin 4 → ℝ) :
    cornerReading i (place (bif b then across (baseFlag i) else baseFlag i) u) = adjust b u := by
  funext k
  have hacross : ∀ k, vertexAt (baseFlag i) k ≠ vertexAt (across (baseFlag i)) 3 := fun k => by
    rcases eq_or_ne k 3 with rfl | hk
    · exact vertexAt_three_ne_across _ 3
    · rw [← vertexAt_across _ hk]
      exact fun e => hk (vertexAt_injective _ e)
  cases b
  · simp only [cornerReading, cond_false, place_vertexAt, adjust]
    rw [place_apply_of_ne hacross, ite_self, sub_zero]
  · simp only [cornerReading, cond_true, adjust]
    rcases eq_or_ne k 3 with rfl | hk
    · rw [place_apply_of_ne fun l e => vertexAt_three_ne_across _ l e.symm, if_pos ⟨rfl, hb rfl⟩,
        place_vertexAt, zero_sub]
      rfl
    · rw [← vertexAt_across _ hk, place_vertexAt, if_neg fun h => hk h.1, sub_zero]
      fin_cases k <;> simp at hk ⊢

theorem chartValue_surfacePoint {i : ChartIndex T} {h : Equiv.Perm (Fin 4)} {b : Bool}
    (hs : IsSymmetry i.1 h b) {q : box} (hn : ‖foldPoint i.1 q.1‖ < 1) :
    chartValue i (surfacePoint (starFlag i h b) q) = orientConj (chartSign i)
      (proj i.1 (adjust b (chartWeights i.1 (chamber i.1 q.1) ∘ h.symm))) := by
  obtain ⟨-, -, hsort, hw⟩ := place_weights_mem_band (starFlag i h b) three_quarters_mem q.2
  rw [chartValue, show (surfacePoint (starFlag i h b) q).1 =
      place (starFlag i h b) (weights (3 / 4) q.1) from rfl,
    transfer_eq hsort (by
      rw [hw, coords_weights three_quarters_mem q.2]
      exact (degenerates_chartWeights q.2 hn).1),
    hw, coords_weights three_quarters_mem q.2]
  conv_lhs => rw [starFlag, place_permute, cornerReading_place hs.2]

theorem norm_chartValue {i : ChartIndex T} {F : Flag T} {q : box}
    (h : surfacePoint F q ∈ cornerDomain i) :
    ‖chartValue i (surfacePoint F q)‖ = ‖foldPoint i.1 q.1‖ ^ i.1.exponent := by
  obtain ⟨hn, hP⟩ := surfacePoint_mem_cornerDomain.1 h
  obtain ⟨p, b, hs, rfl⟩ := exists_starFlag hP
  obtain ⟨α, hα, -, H⟩ := exists_rotation hs
  rw [chartValue_surfacePoint hs hn, (H _).1, norm_orientConj, norm_mul, hα, one_mul,
    norm_orientConj, norm_chamber]

theorem mapsTo_chartValue (i : ChartIndex T) :
    MapsTo (chartValue i) (cornerDomain i) (ball 0 1) := fun x hx => by
  obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
  rw [mem_ball_zero_iff, norm_chartValue hx]
  exact Real.rpow_lt_one (norm_nonneg _) (surfacePoint_mem_cornerDomain.1 hx).1
    i.1.exponent_pos

theorem injOn_chartValue (i : ChartIndex T) : InjOn (chartValue i) (cornerDomain i) := by
  intro x hx y hy hxy
  obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
  obtain ⟨F', q', rfl⟩ := surjective_surfacePoint y
  obtain ⟨hn, hP⟩ := surfacePoint_mem_cornerDomain.1 hx
  obtain ⟨hn', hP'⟩ := surfacePoint_mem_cornerDomain.1 hy
  obtain ⟨p, b, hs, rfl⟩ := exists_starFlag hP
  obtain ⟨p', b', hs', rfl⟩ := exists_starFlag hP'
  rw [chartValue_surfacePoint hs hn, chartValue_surfacePoint hs' hn'] at hxy
  have hproj := congrArg (orientConj (chartSign i)) hxy
  simp only [orientConj_orientConj, Int.units_mul_self, orientConj_one] at hproj
  obtain ⟨α, -, -, H⟩ := exists_rotation hs
  obtain ⟨α', -, -, H'⟩ := exists_rotation hs'
  set u := chartWeights i.1 (chamber i.1 q.1) ∘ p.symm with hu
  set u' := chartWeights i.1 (chamber i.1 q'.1) ∘ p'.symm with hu'
  have hw : adjust b u = adjust b' u' := by
    rw [(H _).1, (H' _).1] at hproj
    rw [hu, hu', (H _).2, (H' _).2, hproj]
  have hn1 : ∀ {r : box}, ‖foldPoint i.1 r.1‖ < 1 → ‖chamber i.1 r.1‖ ≤ 1 := fun hr => by
    rw [norm_chamber]
    exact Real.rpow_le_one (norm_nonneg _) hr.le i.1.exponent_pos.le
  obtain ⟨ha, hpos⟩ := antitone_chartWeights (inChamber_chamber i.1 q.1) (hn1 hn)
  obtain ⟨ha', hpos'⟩ := antitone_chartWeights (inChamber_chamber i.1 q'.1) (hn1 hn')
  have h3 : 0 ≤ u 3 := hpos _
  have h3' : 0 ≤ u' 3 := hpos' _
  -- the same weights are placed
  have hplace : place (starFlag i p b) (chartWeights i.1 (chamber i.1 q.1)) =
      place (starFlag i p' b') (chartWeights i.1 (chamber i.1 q'.1)) := by
    rw [starFlag, starFlag, place_permute, place_permute, ← hu, ← hu']
    cases b <;> cases b' <;> simp only [adjust, cond_false, cond_true] at hw ⊢
    · rw [hw]
    · have e3 : u 3 = -u' 3 := congrFun hw 3
      have hu0 : u' 3 = 0 := by linarith
      have hu0' : u 3 = 0 := by linarith
      rw [place_across_of_eq_zero _ hu0]
      congr 1
      funext k
      have hk := congrFun hw k
      fin_cases k <;> simp at hk ⊢ <;> linarith
    · have e3 : -u 3 = u' 3 := congrFun hw 3
      have hu0 : u' 3 = 0 := by linarith
      have hu0' : u 3 = 0 := by linarith
      rw [place_across_of_eq_zero _ hu0']
      congr 1
      funext k
      have hk := congrFun hw k
      fin_cases k <;> simp at hk ⊢ <;> linarith
    · congr 1
      funext k
      have hk := congrFun hw k
      fin_cases k <;> simp at hk ⊢ <;> linarith
  have hg := eq_of_place_eq ha ha' hpos hpos' hplace
  have hq : q = q' := Subtype.ext (chamber_injective q.2 q'.2 (by
    rw [← proj_chartWeights i.1 (chamber i.1 q.1), hg, proj_chartWeights]))
  subst hq
  exact Subtype.ext (place_eq_place hplace (degenerates_chartWeights q.2 hn).2)

theorem surjOn_chartValue (i : ChartIndex T) :
    SurjOn (chartValue i) (cornerDomain i) (ball 0 1) := fun z hz => by
  obtain ⟨p, b, w, hs, hw, hnw, he⟩ :=
    exists_symmetry_chamber i.1 (orientConj (chartSign i) z)
  rw [norm_orientConj] at hnw
  obtain ⟨q, hq, hn, rfl⟩ := exists_chamber_eq hw (hnw.trans_lt (mem_ball_zero_iff.1 hz))
  refine ⟨surfacePoint (starFlag i p b) ⟨q, hq⟩,
    surfacePoint_mem_cornerDomain.2 ⟨hn, cornerPointOf_starFlag hs⟩, ?_⟩
  rw [chartValue_surfacePoint hs (q := ⟨q, hq⟩) hn, he, orientConj_orientConj,
    Int.units_mul_self, orientConj_one]

theorem continuousOn_coords :
    ContinuousOn coords {f : Fin 4 → ℝ | ∃ q ∈ box, weights (3 / 4) q = f} := by
  unfold coords
  refine (ContinuousOn.div (by fun_prop) (by fun_prop) ?_).prodMk
    (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) <;> rintro f ⟨q, hq, rfl⟩
  · have := halfWidth_pos three_quarters_mem (mem_prod.1 hq).2
    simp only [weights_zero, weights_one, weights_two, halfWidth] at this ⊢
    linarith
  · simp only [weights_zero, weights_one]
    linarith

theorem continuousOn_chartValue (i : ChartIndex T) :
    ContinuousOn (chartValue i) (cornerDomain i) := by
  have hread : Continuous (cornerReading i) := continuous_pi fun k => by
    unfold cornerReading
    split_ifs <;> fun_prop
  refine ((continuous_orientConj _).comp ((continuous_proj _).comp hread)).comp_continuousOn ?_
  refine ContinuousOn.comp (t := Subtype.val '' cornerDomain i)
    (g := transfer T fun f => chartWeights i.1 (chamber i.1 (coords f))) ?_
    continuous_subtype_val.continuousOn fun x hx => mem_image_of_mem _ hx
  refine continuousOn_transfer
    (D := {f | ∃ q ∈ box, ‖foldPoint i.1 q‖ < 1 ∧ weights (3 / 4) q = f}) ?_ ?_ ?_ ?_
  · rintro _ ⟨x, -, rfl⟩
    exact exists_isSorted_of_mem_band (Surface.mem_band x)
  · rintro _ ⟨x, hx, rfl⟩ F hF
    obtain ⟨hq, hw⟩ := hF.weights_coords_eq (Surface.mem_band x)
    rw [x.2.2] at hw
    refine ⟨_, hq, ?_, hw⟩
    have hx' : surfacePoint F ⟨_, hq⟩ = x :=
      Subtype.ext (show place F _ = x.1 by rw [hw, ← hF.eq_place])
    exact (surfacePoint_mem_cornerDomain.1 (hx'.symm ▸ hx)).1
  · exact ((continuous_chartWeights _).comp (continuous_chamber _)).comp_continuousOn
      (continuousOn_coords.mono fun f ⟨q, hq, _, h⟩ => ⟨q, hq, h⟩)
  · rintro f ⟨q, hq, hn, rfl⟩
    rw [coords_weights three_quarters_mem hq]
    exact (degenerates_chartWeights hq hn).1

theorem image_chartValue (i : ChartIndex T) : chartValue i '' cornerDomain i = ball 0 1 :=
  (mapsTo_chartValue i).image_subset.antisymm (surjOn_chartValue i)

/-- The part of the disc about a corner at distance at most `r`. -/
theorem isCompact_setOf_norm_chartValue_le (i : ChartIndex T) {r : ℝ} (hr : r < 1) :
    IsCompact {x ∈ cornerDomain i | ‖chartValue i x‖ ≤ r} := by
  have : CompactSpace box := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have heq : {x ∈ cornerDomain i | ‖chartValue i x‖ ≤ r} =
      ⋃ F : {F : Flag T // cornerPointOf F i.1 = i.2.1},
        surfacePoint F.1 '' {q : box | ‖foldPoint i.1 q.1‖ ^ i.1.exponent ≤ r} := by
    ext x
    simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hle⟩
      obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
      exact ⟨⟨F, (surfacePoint_mem_cornerDomain.1 hx).2⟩, q, norm_chartValue hx ▸ hle, rfl⟩
    · rintro ⟨⟨F, hP⟩, q, hle, rfl⟩
      have hn : ‖foldPoint i.1 q.1‖ < 1 := by
        by_contra h
        linarith [Real.one_le_rpow (not_lt.1 h) i.1.exponent_pos.le]
      have hx := surfacePoint_mem_cornerDomain.2 ⟨hn, hP⟩
      exact ⟨hx, (norm_chartValue hx).trans_le hle⟩
  rw [heq]
  refine isCompact_iUnion fun F => IsCompact.image ?_ (continuous_surfacePoint F.1)
  exact (isClosed_le ((continuous_foldPoint i.1).norm.rpow_const
    fun _ => .inr i.1.exponent_pos.le) continuous_const).isCompact

theorem continuousOn_invFunOn_chartValue (i : ChartIndex T) [Nonempty (Surface T)] :
    ContinuousOn (invFunOn (chartValue i) (cornerDomain i)) (ball 0 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  obtain ⟨r, hzr, hr⟩ := exists_between hz1
  set K := {x ∈ cornerDomain i | ‖chartValue i x‖ ≤ r} with hKdef
  have hK : IsCompact K := isCompact_setOf_norm_chartValue_le i hr
  have himg : chartValue i '' K = closedBall 0 r := by
    refine Subset.antisymm
      (image_subset_iff.2 fun x (hx : x ∈ K) => mem_closedBall_zero_iff.2 hx.2) fun w hw => ?_
    have hw' := mem_closedBall_zero_iff.1 hw
    obtain ⟨x, hx, rfl⟩ := surjOn_chartValue i (mem_ball_zero_iff.2 (hw'.trans_lt hr))
    exact ⟨x, ⟨hx, hw'⟩, rfl⟩
  have hc : ContinuousOn (invFunOn (chartValue i) (cornerDomain i)) (closedBall 0 r) := by
    refine continuousOn_iff_isClosed.2 fun t ht =>
      ⟨chartValue i '' (K ∩ t), ((hK.inter_right ht).image_of_continuousOn
        ((continuousOn_chartValue i).mono fun x hx => hx.1.1)).isClosed, ?_⟩
    ext w
    constructor
    · rintro ⟨hwt, hw⟩
      obtain ⟨x, hx, rfl⟩ := himg.ge hw
      rw [mem_preimage, (injOn_chartValue i).leftInvOn_invFunOn hx.1] at hwt
      exact ⟨mem_image_of_mem _ ⟨hx, hwt⟩, hw⟩
    · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, hw⟩
      refine ⟨?_, hw⟩
      rw [mem_preimage, (injOn_chartValue i).leftInvOn_invFunOn hx.1]
      exact hxt
  exact (hc.continuousAt (Filter.mem_of_superset (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.2 hzr)) ball_subset_closedBall)).continuousWithinAt

/-- The chart at a corner. -/
def cornerChart (i : ChartIndex T) : OpenPartialHomeomorph (Surface T) ℂ :=
  haveI : Nonempty (Surface T) := ⟨i.2.1⟩
  { toPartialEquiv := (injOn_chartValue i).toPartialEquiv (chartValue i) (cornerDomain i)
    open_source := isOpen_cornerDomain i
    open_target := by
      show IsOpen (chartValue i '' cornerDomain i)
      rw [image_chartValue]
      exact isOpen_ball
    continuousOn_toFun := continuousOn_chartValue i
    continuousOn_invFun := by
      show ContinuousOn (invFunOn (chartValue i) (cornerDomain i))
        (chartValue i '' cornerDomain i)
      rw [image_chartValue]
      exact continuousOn_invFunOn_chartValue i }

theorem cornerChart_apply (i : ChartIndex T) (x : Surface T) : cornerChart i x = chartValue i x :=
  rfl

/-- In a quarter a chart is a rotation of the germ of its corner in the oriented coordinate. -/
theorem exists_cornerChart_eq {i : ChartIndex T} {F : Flag T}
    (hP : cornerPointOf F i.1 = i.2.1) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ (i.1 ≠ .centre → α = 1 ∨ α = -1) ∧
      ∀ q : box, ‖foldPoint i.1 q.1‖ < 1 →
        cornerChart i (surfacePoint F q) = α * germ i.1 (flagSign F) (zCoord (flagSign F) q.1) := by
  obtain ⟨p, b, hs, rfl⟩ := exists_starFlag hP
  obtain ⟨α, hα, hα', H⟩ := exists_rotation hs
  refine ⟨orientConj (chartSign i) α, by rw [norm_orientConj, hα], fun hc => ?_, fun q hn => ?_⟩
  · rcases hα' hc with rfl | rfl <;> rcases Int.units_eq_one_or (chartSign i) with e | e <;>
      simp [e]
  · rw [cornerChart_apply, chartValue_surfacePoint hs hn, (H _).1, orientConj_mul,
      orientConj_orientConj, germ_zCoord _ q.2]
    congr 2
    rw [starFlag, flagSign_permute, chartSign, symmetrySign]
    cases b <;> simp only [cond_false, cond_true, flagSign_across] <;>
      rcases Int.units_eq_one_or (flagSign (baseFlag i)) with e | e <;> rw [e] <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e' | e' <;> rw [e'] <;>
      rcases Int.units_eq_one_or i.1.foldSign with e'' | e'' <;> rw [e''] <;> decide

theorem exists_foldPoint_lt_one {q : ℝ × ℝ} (hq : q ∈ box) : ∃ κ, ‖foldPoint κ q‖ < 1 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := mem_prod.1 hq
  have key : ∀ κ : Corner, |q.1 - κ.point.1| ≤ 1 / 2 → |q.2 - κ.point.2| ≤ 1 / 2 →
      ‖foldPoint κ q‖ < 1 := fun κ h1 h2 => by
    refine (le_abs_self _).trans_lt (abs_lt_of_sq_lt_sq ?_ zero_le_one)
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [foldPoint]
    nlinarith [abs_nonneg (q.1 - κ.point.1), abs_nonneg (q.2 - κ.point.2)]
  rcases le_total q.1 (1 / 2) with h | h <;> rcases le_total q.2 (1 / 2) with h' | h'
  on_goal 1 => refine ⟨.crossing, key _ ?_ ?_⟩
  on_goal 3 => refine ⟨.upperSide, key _ ?_ ?_⟩
  on_goal 5 => refine ⟨.lowerSide, key _ ?_ ?_⟩
  on_goal 7 => refine ⟨.centre, key _ ?_ ?_⟩
  all_goals simp only [Corner.point]; rw [abs_le]; constructor <;> linarith

/-- The charts at the corners cover the middle level. -/
theorem exists_mem_cornerChart_source (x : Surface T) :
    ∃ i : ChartIndex T, x ∈ (cornerChart i).source := by
  obtain ⟨F, q, rfl⟩ := surjective_surfacePoint x
  obtain ⟨κ, hκ⟩ := exists_foldPoint_lt_one q.2
  exact ⟨⟨κ, cornerPointOf F κ, F, rfl⟩, surfacePoint_mem_cornerDomain.2 ⟨hκ, rfl⟩⟩

end Canon.Kuperberg.TriangulationDiagram

end
