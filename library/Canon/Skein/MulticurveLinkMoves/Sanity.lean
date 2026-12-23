import Canon.Lemmas.Skein.KinkModel
import Canon.Lemmas.Skein.MoveModels
import Canon.Lemmas.Skein.StripExchange
import Canon.Lemmas.Skein.StripKinks
import Canon.Skein.MulticurveLinkMoves
import Canon.Skein.MulticurveLinkRelations.Sanity

/-!
# Tests for the Reidemeister moves of links

* A move may be made in either direction.
* A strand with loops at the parameters `0, 1/2` and `1, 3/2` is a pair of opposite kinks, and it
  is none when it is bent again outside the disc.
* Where the strands of the third move cross.
* Two strands of the plane crossing twice, the same one on top, and the two without crossing.
* Two strands from a boundary point of the half-plane crossing once, and the two reversed in
  order without crossing.
* A strand with two opposite kinks and the straight one; three strands on either side of a
  crossing.
* One side of a move has two crossings, so resolving a crossing or removing a single kink is not
  a move; and a move keeps the marked points which the link reaches.
* Removing two kinks is a move exactly when they turn alike and their writhes are opposite.
* Two strands each once on top are not separated, and strands do not change their order of
  heights in the third and in the marked move.
-/

namespace Skein.MulticurveLinkMovesSanity

open Set
open scoped Manifold ContDiff Topology

open HomotopicMulticurves MulticurveLink MoveModels KinkModel MulticurveLinkRelationsSanity

noncomputable section

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- **A move may be made in either direction.** -/
theorem isReidemeisterMove_symm {o : Manifold.Orientation I S} {L L' : MulticurveLink I M}
    (h : IsReidemeisterMove o L L') : IsReidemeisterMove o L' L :=
  let ⟨X, Y, hXY, h⟩ := h
  ⟨X, Y, hXY.symm, h⟩

open Classical in
/-- Two links of arcs agree outside a set when there each point lies on one strand and the
strands of the two leave it alike. -/
theorem agreeOff_of_strands {L L' : MulticurveLink I M} {U : Set S}
    (hl : ∀ c ∈ L.curves, c.loop = false) (hl' : ∀ c ∈ L'.curves, c.loop = false)
    (hs : ∀ p ∉ U, (multicurveStrands L.curves p).Subsingleton)
    (hs' : ∀ p ∉ U, (multicurveStrands L'.curves p).Subsingleton)
    (h : ∀ p ∉ U, ∀ a ∈ multicurveStrands L.curves p, ∃ a' ∈ multicurveStrands L'.curves p,
      a'.1.1.outward a'.2 = a.1.1.outward a.2)
    (h' : ∀ p ∉ U, ∀ a ∈ multicurveStrands L'.curves p, ∃ a' ∈ multicurveStrands L.curves p,
      a'.1.1.outward a'.2 = a.1.1.outward a.2) :
    L.AgreeOff L' U := by
  have key : ∀ {L L' : MulticurveLink I M}, (∀ c ∈ L.curves, c.loop = false) →
      (∀ p ∉ U, (multicurveStrands L.curves p).Subsingleton) →
      (∀ p ∉ U, ∀ a ∈ multicurveStrands L.curves p, ∃ a' ∈ multicurveStrands L'.curves p,
        a'.1.1.outward a'.2 = a.1.1.outward a.2) →
      L.carrier \ U ⊆ L'.carrier \ U ∧ ∀ p ∉ U, ∀ v w, L.Above p v w → L'.Above p v w := by
    intro L L' hl hs h
    refine ⟨fun p ⟨hp, hpU⟩ => ⟨?_, hpU⟩, fun p hp v w ⟨a, b, ha, hb, _⟩ => ?_⟩
    · obtain ⟨c, hc, t, ht⟩ := mem_iUnion₂.1 hp
      obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq hc
      have hmem : (x, (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) ∈ multicurveStrands L.curves p := by
        refine ⟨?_, ?_⟩
        · rw [hx, hl c hc]; exact (projIcc (0 : ℝ) 1 zero_le_one t).2
        · rw [hx]; exact (c.2.2.1 (hl c hc) t).symm.trans ht
      obtain ⟨a', ha', -⟩ := h p hpU _ hmem
      exact mem_iUnion₂.2 ⟨_, Multiset.coe_mem, a'.2, ha'.2⟩
    · obtain rfl := hs p hp ha.1 hb.1
      obtain ⟨a', ha', e⟩ := h p hp a ha.1
      obtain ⟨-, hv, hv'⟩ := ha
      obtain ⟨-, hw, hw'⟩ := hb
      exact ⟨a', a', ⟨ha', hv, e.symm ▸ hv'⟩, ⟨ha', hw, e.symm ▸ hw'⟩,
        or_self_iff.1 (L'.over_total p _ ha' _ ha')⟩
  obtain ⟨h1, h2⟩ := key hl hs h
  obtain ⟨h3, h4⟩ := key hl' hs' h'
  exact ⟨Subset.antisymm h1 h3, fun p hp v w => ⟨h2 p hp v w, h4 p hp v w⟩⟩

variable {c d : MarkedCurve I S M}

open Classical in
/-- In the link on a pair, of two strands one is at or above the other as the rule says. -/
theorem above_pairLink {htr : IsTransverseMulticurve ({c, d} : Multiset (MarkedCurve I S M))}
    {hinj : ∀ p, InjOn (fun a : ({c, d} : Multiset (MarkedCurve I S M)) × ℝ => a.1.1)
      (multicurveStrands {c, d} p)} (hcd : c ≠ d) {p : S} {v w : E}
    {a b : (pairLink htr hinj).curves × ℝ} {i j : Fin 2}
    (ha : (pairLink htr hinj).HasDirection p a v) (hb : (pairLink htr hinj).HasDirection p b w)
    (hai : a.1.1 = if i = 0 then c else d) (hbj : b.1.1 = if j = 0 then c else d) :
    (pairLink htr hinj).Above p v w ↔
      (if j = 0 then (1 : ℝ) else 0) ≤ if i = 0 then 1 else 0 := by
  rw [above_iff ha hb]
  refine (and_iff_right ⟨p, ha.1, hb.1⟩).trans ?_
  rw [hai, hbj]
  fin_cases i <;> fin_cases j <;> simp [hcd.symm]

end General

section Pictures

/-- **An example of the curled strand**: two loops curling one way, the first closing at the
parameters `0` and `1 / 2` and the second at `1` and `3 / 2`, with opposite writhes. -/
theorem isOppositeKinkPair_kinkPath {h : ℝ → ℝ} (hh : (h 0 - h (1 / 2)) * (h 1 - h (3 / 2)) < 0) :
    IsOppositeKinkPair (kinkPath 0) h :=
  ⟨contDiff_kinkPath 0, deriv_kinkPath_ne_zero 0, fun _ => kinkPath_zero_far,
    fun _ => norm_kinkPath_le, 0, 1 / 2, 1, 3 / 2, by norm_num, by norm_num, by norm_num,
    (kinkPath_eq_iff (by norm_num)).2 (Or.inl ⟨rfl, rfl⟩),
    (kinkPath_eq_iff (by norm_num)).2 (Or.inr ⟨rfl, rfl⟩),
    fun _ _ htu => (kinkPath_eq_iff htu).1, turn_pos, hh⟩

/-- Bent again outside the disc of radius `2` it is no pair of kinks. -/
theorem not_isOppositeKinkPair_kinkPath (h : ℝ → ℝ) : ¬IsOppositeKinkPair (kinkPath 1) h := by
  rintro ⟨-, -, hax, -⟩
  have h0 := congrArg Complex.im (hax (5 / 2) (by norm_num))
  rw [im_kinkPath, kinkIm, kinkBump_eq_zero (by norm_num), kinkBump_eq_zero (by norm_num),
    Complex.ofReal_im] at h0
  have := kinkBump_pos (s := 5 / 2 - 5 / 2) (by norm_num)
  linarith

/-- The third strand crosses the two diagonals at half a unit from their crossing, above it or
below it. -/
theorem threeStrands_crossings :
    threeStrands true 2 (1 / 2) = threeStrands true 0 (1 / 2) ∧
      threeStrands true 2 (-1 / 2) = threeStrands true 1 (-1 / 2) ∧
      threeStrands false 2 (-1 / 2) = threeStrands false 0 (-1 / 2) ∧
      threeStrands false 2 (1 / 2) = threeStrands false 1 (1 / 2) := by
  have hb : ∀ t : ℝ, t = 1 / 2 ∨ t = -1 / 2 → moveBump t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by rcases ht with rfl | rfl <;> norm_num)
  simp only [threeStrands, hb (1 / 2) (Or.inl rfl), hb (-1 / 2) (Or.inr rfl)]
  norm_num [Complex.ext_iff, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

/-- The first coordinate of a strand of the third move. -/
theorem re_threeStrands (up : Bool) (i : Fin 3) (t : ℝ) : (threeStrands up i t).re = t := by
  unfold threeStrands
  split_ifs <;> rfl

/-- The slope of a strand of the third move. -/
def threeSlope (up : Bool) (i : Fin 3) (t : ℝ) : ℝ :=
  if i = 0 then 1 else if i = 1 then -1 else (if up then 1 / 2 else -1 / 2) * deriv moveBump t

/-- The velocity of a strand of the third move. -/
theorem hasDerivAt_threeStrands (up : Bool) (i : Fin 3) (t : ℝ) :
    HasDerivAt (threeStrands up i) (1 + (threeSlope up i t : ℂ) * Complex.I) t := by
  have hb : ContDiff ℝ ∞ moveBump :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))
  have key : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' t →
      HasDerivAt (fun t : ℝ => (⟨t, g t⟩ : ℂ)) (1 + (g' : ℂ) * Complex.I) t := by
    intro g g' hg
    simp only [CrossingModel.mk_eq]
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    exact h1.add (hg.ofReal_comp.mul_const Complex.I)
  unfold threeSlope threeStrands
  split_ifs
  exacts [key (hasDerivAt_id' t), key (hasDerivAt_neg t),
    key (((hb.differentiable (by simp) t).hasDerivAt).const_mul _),
    key (((hb.differentiable (by simp) t).hasDerivAt).const_mul _)]

/-- Where two strands of the third move meet: at `0` or `± 1 / 2`, with different slopes. -/
theorem threeStrands_meet (up : Bool) {i j : Fin 3} (hij : i ≠ j) {t : ℝ}
    (h : threeStrands up i t = threeStrands up j t) :
    |t| < 3 ∧ threeSlope up i t ≠ threeSlope up j t := by
  have him := congrArg Complex.im h
  have h0 : 0 ≤ moveBump t := Real.smoothTransition.nonneg _
  have h1 : moveBump t ≤ 1 := Real.smoothTransition.le_one _
  have hflat : |t| < 1 → deriv moveBump t = 0 := fun ht => by
    have hev : moveBump =ᶠ[nhds t] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with v hv
      exact Real.smoothTransition.one_of_one_le
        (by nlinarith [abs_lt.1 (show |v| < 1 from hv)])
    rw [hev.deriv_eq, deriv_const]
  fin_cases i <;> fin_cases j <;> cases up <;>
    first
    | exact absurd rfl hij
    | (simp [threeStrands] at him
       have ht : |t| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
       refine ⟨ht.trans (by norm_num), ?_⟩
       simp [threeSlope, hflat ht]
       try norm_num)

/-- No three of them meet at one point. -/
theorem not_threeStrands_triple (up : Bool) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) {t : ℝ} (h1 : threeStrands up i t = threeStrands up j t)
    (h2 : threeStrands up j t = threeStrands up k t) : False := by
  have key : threeStrands up 0 t = threeStrands up 1 t ∧
      threeStrands up 0 t = threeStrands up 2 t := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik |
        exact ⟨h1, h1.trans h2⟩ | exact ⟨h1.trans h2, h1⟩ | exact ⟨h1.symm, h2⟩ |
        exact ⟨h2, h1.symm⟩ | exact ⟨h2.symm.trans h1.symm, h2.symm⟩ |
        exact ⟨h2.symm, h2.symm.trans h1.symm⟩
  have e1 := congrArg Complex.im key.1
  have e2 := congrArg Complex.im key.2
  simp [threeStrands] at e1 e2
  obtain rfl : t = 0 := by linarith
  rw [show moveBump 0 = 1 from Real.smoothTransition.one_of_one_le (by norm_num)] at e2
  cases up <;> norm_num at e2

end Pictures

section Plane

attribute [local instance] Complex.finrank_real_complex_fact

/-- The coordinate on the strip between the two pairs of marked points. -/
def stripChart : PartialEquiv ℂ ℂ := PartialEquiv.ofSet {z | |z.re| < 3}

/-- Far out the bend does not move. -/
theorem deriv_bend_far (crossed : Bool) {u : ℝ} (hu : 2 < u * u) : deriv (bend crossed) u = 0 := by
  have h : bend crossed =ᶠ[𝓝 u] fun _ => 1 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_id.mul continuous_id)).mem_nhds hu]
      with v hv using bend_eq_one crossed (le_of_lt hv)
  rw [h.deriv_eq, deriv_const]

/-- The pictures of the second move are the strands of the model. -/
theorem twoPictures_eq :
    twoCrossed = (fun i => planePath true (decide (i = 0))) ∧
      twoParallel = fun i => planePath false (decide (i = 0)) := by
  refine ⟨?_, ?_⟩ <;> funext i t <;> fin_cases i <;>
    simp [twoCrossed, twoParallel, planePath, bend, side, MoveModels.bump, moveBump]

open Classical in
/-- Inside the strip the link on the two strands is their picture. -/
theorem planeLink_picture (crossed : Bool) :
    (planeLink crossed).HasPicture stripChart (fun _ => univ)
      (fun i : Fin 2 => planePath crossed (decide (i = 0)))
      (fun i _ => if i = 0 then 1 else 0) := by
  have hcs : ∀ i : Fin 2, (if i = 0 then planeArc crossed true else planeArc crossed false) =
      planeArc crossed (decide (i = 0)) := fun i => by fin_cases i <;> simp
  have hopen : IsOpen {z : ℂ | |z.re| < 3} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hdom : ∀ u : ℝ, |u| < 3 → (u + 3) / 6 ∈ Ioo (0 : ℝ) 1 ∧
      CrossingModel.param ((u + 3) / 6) = u := fun u hu => param_inside hu
  refine ⟨?_, fun i j t _ u _ he ht => ?_⟩
  · show id '' ((planeLink crossed).carrier ∩ {z | |z.re| < 3}) = _
    rw [image_id]
    ext z
    simp only [MulticurveLink.carrier, mem_inter_iff, mem_iUnion, mem_image, mem_univ, true_and,
      mem_ofPred_eq]
    refine and_congr_left fun (hz : |z.re| < 3) => ⟨?_, ?_⟩
    · rintro ⟨c, hc, hzc⟩
      have : ∃ i : Fin 2, c = planeArc crossed (decide (i = 0)) := by
        rcases Multiset.mem_cons.1
          (show c ∈ planeArc crossed true ::ₘ {planeArc crossed false} from hc) with h | h
        · exact ⟨0, by simpa using h⟩
        · exact ⟨1, by simpa using Multiset.mem_singleton.1 h⟩
      obtain ⟨i, rfl⟩ := this
      rw [PlaneMarkedCurve.range_toFun_of_arc_eq rfl (fun _ => planeArc_apply _ _)] at hzc
      obtain ⟨s, -, rfl⟩ := hzc
      exact ⟨i, _, rfl⟩
    · rintro ⟨i, u, rfl⟩
      obtain ⟨h1, h2⟩ := hdom u (by simpa [planePath] using hz)
      refine ⟨planeArc crossed (decide (i = 0)), ?_, _,
        (planeArc_apply _ _ (Ioo_subset_Icc_self h1)).trans (by rw [h2])⟩
      fin_cases i <;> simp [planeLink, pairLink]
  · have hz : planePath crossed (decide (i = 0)) t ∈ {z : ℂ | |z.re| < 3} := ht
    have hdir : ∀ k : Fin 2, ∀ s : ℝ,
        planePath crossed (decide (k = 0)) s = planePath crossed (decide (i = 0)) t →
        ∃ a : (planeLink crossed).curves × ℝ,
          a.1.1 = (if k = 0 then planeArc crossed true else planeArc crossed false) ∧
          (planeLink crossed).HasDirection (planePath crossed (decide (i = 0)) t) a
            (deriv (planePath crossed (decide (k = 0))) s) := by
      intro k s hks
      obtain ⟨h1, h2⟩ := hdom s (by have h := hz; rw [← hks] at h; exact h)
      obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq
        (show planeArc crossed (decide (k = 0)) ∈ (planeLink crossed).curves by
          fin_cases k <;> simp [planeLink, pairLink])
      refine ⟨(x, (s + 3) / 6), hx.trans (hcs k).symm, ⟨?_, ?_⟩, ?_, Or.inl ?_⟩
      · rw [hx]; exact Ioo_subset_Icc_self h1
      · rw [hx, planeArc_apply _ _ (Ioo_subset_Icc_self h1), h2, hks]
      · rw [deriv_planePath]; exact fun h => one_ne_zero (congrArg Complex.re h)
      · rw [hx, CrossingModel.outward_of_path rfl (fun _ => planeArc_apply _ _)
          (contDiff_planePath _ _) (Ioo_subset_Icc_self h1), h2, if_neg h1.2.ne]
        exact SameRay.sameRay_pos_smul_right _ (by norm_num)
    obtain ⟨a, hai, ha⟩ := hdir i t rfl
    obtain ⟨b, hbj, hb⟩ := hdir j u he.symm
    have hD : ∀ v : ℂ, mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) stripChart.symm stripChart.target
        (planePath crossed (decide (i = 0)) t) v = v := fun v => by
      show mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id {z : ℂ | |z.re| < 3} _ v = v
      rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_isOpen hopen hz, fderiv_id]
      rfl
    exact (iff_of_eq (congrArg₂ ((planeLink crossed).Above (planePath crossed (decide (i = 0)) t))
      ((hD _).trans (congrFun (derivWithin_univ (f := planePath crossed (decide (i = 0)))) t))
      ((hD _).trans
        (congrFun (derivWithin_univ (f := planePath crossed (decide (j = 0)))) u)))).trans
        (above_pairLink (planeArc_ne crossed) ha hb hai hbj)

open Classical in
/-- **An example of the second move**: two strands which cross twice, the same one on top, and
two parallel strands. -/
theorem isReidemeisterTwo_planeLink :
    IsReidemeisterTwo PlanarDomain.planeOrientation (planeLink true) (planeLink false) := by
  refine ⟨stripChart, ?_, ?_, ?_, ?_, ?_⟩
  · have hopen : IsOpen {z : ℂ | |z.re| < 3} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
    refine ⟨hopen, ⟨_, hopen, (univ_inter _).symm⟩, fun z hz => ?_, contMDiffOn_id,
      contMDiffOn_id, fun z hz => ?_⟩
    · exact (Complex.abs_re_le_norm z).trans_lt
        ((mem_closedBall_zero_iff.1 hz.1).trans_lt (by norm_num))
    · have hD : ∀ v : ℂ, mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) stripChart.symm stripChart.target z v =
          v := fun v => by
        show mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id {z : ℂ | |z.re| < 3} z v = v
        rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_isOpen hopen hz, fderiv_id]
        rfl
      rw [hD, hD, isPositivePair_plane_iff]
      simp
  · exact disjoint_left.2 fun z (hz : |z.re| < 3) hm => absurd hm.1 hz.ne
  · have hend : ∀ crossed, ∀ p ∉ stripChart.source,
        ∀ a ∈ multicurveStrands (planeLink crossed).curves p, a.2 = 0 ∨ a.2 = 1 := by
      intro crossed p hp a ha
      have ha1 := ha.1
      have ha2 := ha.2
      rcases CrossArcs.eq_or_eq_of_pair a.1 with e | e <;> rw [e] at ha1 ha2 <;>
        rw [planeArc_apply _ _ ha1] at ha2 <;> subst ha2 <;>
        by_contra hne <;> rw [not_or] at hne <;>
        refine hp (show |CrossingModel.param a.2| < 3 from abs_lt.2 ⟨?_, ?_⟩) <;>
        simp [CrossingModel.param] <;>
        linarith [lt_of_le_of_ne ha1.1 (Ne.symm hne.1), lt_of_le_of_ne ha1.2 hne.2]
    have hmatch : ∀ x y, ∀ p ∉ stripChart.source,
        ∀ a ∈ multicurveStrands (planeLink x).curves p,
          ∃ a' ∈ multicurveStrands (planeLink y).curves p,
            a'.1.1.outward a'.2 = a.1.1.outward a.2 := by
      intro x y p hp a ha
      have ht := hend x p hp a ha
      have ha1 := ha.1
      have ha2 := ha.2
      obtain ⟨first, e⟩ : ∃ first, a.1.1 = planeArc x first :=
        (CrossArcs.eq_or_eq_of_pair a.1).elim (fun e => ⟨true, e⟩) fun e => ⟨false, e⟩
      obtain ⟨b, hb⟩ := PlaneMarkedCurve.exists_coe_eq
        (show planeArc y first ∈ (planeLink y).curves by
          cases first <;> simp [planeLink, pairLink])
      rw [e] at ha1 ha2
      rw [planeArc_apply _ _ ha1] at ha2
      have hu : 2 < CrossingModel.param a.2 * CrossingModel.param a.2 := by
        rcases ht with h | h <;> norm_num [h, CrossingModel.param]
      refine ⟨(b, a.2), ⟨?_, ?_⟩, ?_⟩
      · rw [hb]; exact ha1
      · rw [hb, planeArc_apply _ _ ha1, ← ha2]
        simp [planePath, bend_eq_one _ hu.le]
      · rw [hb, e, CrossingModel.outward_of_path rfl (fun _ => planeArc_apply _ _)
            (contDiff_planePath _ _) ha1, CrossingModel.outward_of_path rfl
            (fun _ => planeArc_apply _ _) (contDiff_planePath _ _) ha1, deriv_planePath,
          deriv_planePath, deriv_bend_far _ hu, deriv_bend_far _ hu]
    have hsub : ∀ x, ∀ p ∉ stripChart.source,
        (multicurveStrands (planeLink x).curves p).Subsingleton := by
      intro x p hp a ha b hb
      refine CrossArcs.injOn_strands_pair rfl rfl (planeArc_ne x) (injOn_planeArc _ _)
        (injOn_planeArc _ _) p ha hb ?_
      have key : ∀ {c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ planeMarked} {t u : ℝ},
          c = planeArc x true → d = planeArc x false → t = 0 ∨ t = 1 → u = 0 ∨ u = 1 →
          c.toFun t = d.toFun u → False := by
        intro c d t u hc hd ht hu he
        subst hc hd
        have h3 : bend x (3 : ℝ) = 1 ∧ bend x (-3) = 1 :=
          ⟨bend_eq_one x (by norm_num), bend_eq_one x (by norm_num)⟩
        have him := congrArg Complex.im he
        rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;>
          simp [planeArc_apply, planePath, CrossingModel.param, side] at him <;>
          norm_num [h3.1, h3.2] at him
      have hta := hend x p hp a ha
      have htb := hend x p hp b hb
      rcases CrossArcs.eq_or_eq_of_pair a.1 with e | e <;>
        rcases CrossArcs.eq_or_eq_of_pair b.1 with e' | e'
      · exact e.trans e'.symm
      · exact (key e e' hta htb (ha.2.trans hb.2.symm)).elim
      · exact (key e' e htb hta (hb.2.trans ha.2.symm)).elim
      · exact e.trans e'.symm
    have hloop : ∀ x, ∀ c ∈ (planeLink x).curves, c.loop = false := fun x c hc => by
      rcases Multiset.mem_cons.1
        (show c ∈ planeArc x true ::ₘ {planeArc x false} from hc) with h | h
      · rw [h]; rfl
      · rw [Multiset.mem_singleton.1 h]; rfl
    exact agreeOff_of_strands (hloop _) (hloop _) (hsub _) (hsub _) (hmatch _ _) (hmatch _ _)
  · rw [twoPictures_eq.1]; exact planeLink_picture true
  · rw [twoPictures_eq.2]; exact planeLink_picture false

/-- The second move, in the direction which makes the two crossings. -/
theorem isReidemeisterMove_two :
    IsReidemeisterMove PlanarDomain.planeOrientation (planeLink false) (planeLink true) :=
  ⟨_, _, Or.inr ⟨rfl, rfl⟩, Or.inr (Or.inl isReidemeisterTwo_planeLink)⟩

end Plane

section HalfPlane

attribute [local instance] MoveModels.fact_finrank

/-- Coordinates on the part of the half-plane before `x 0 = 3`: the half-plane turned so that
its boundary is the real line and its inside the upper half-plane. -/
def turnChart : PartialEquiv (EuclideanHalfSpace 2) ℂ where
  toFun x := ⟨-(x.val 1), x.val 0⟩
  invFun z := ⟨!₂[max z.im 0, -z.re], by simp⟩
  source := {x | x.val 0 < 3}
  target := {z | 0 ≤ z.im ∧ z.im < 3}
  map_source' x hx := ⟨x.2, hx⟩
  map_target' z hz := by simpa [max_eq_left hz.1] using hz.2
  left_inv' x _ := by
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp [max_eq_left x.2]
  right_inv' z hz := by simp [max_eq_left hz.1]

/-- The turn of the plane inverse to the coordinates. -/
def turnBack : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.imCLM.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) -
    Complex.reCLM.smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- The turn in coordinates. -/
theorem turnBack_apply (z : ℂ) : turnBack z = !₂[z.im, -z.re] := by
  ext i
  fin_cases i <;> simp [turnBack]

/-- The inverse of the coordinates is the turn. -/
theorem turnChart_symm_val {z : ℂ} (hz : z ∈ turnChart.target) :
    (turnChart.symm z).val = turnBack z := by
  rw [turnBack_apply]
  show (!₂[max z.im 0, -z.re] : EuclideanSpace ℝ (Fin 2)) = _
  rw [max_eq_left hz.1]

/-- The differential of the inverse of the coordinates is the turn. -/
theorem mfderivWithin_turnChart {z : ℂ} (hz : z ∈ turnChart.target) (v : ℂ) :
    mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) turnChart.symm turnChart.target z v = turnBack v := by
  have h' : HasFDerivWithinAt (fun w => (turnChart.symm w).val) turnBack turnChart.target z :=
    turnBack.hasFDerivWithinAt.congr (fun w hw => turnChart_symm_val hw) (turnChart_symm_val hz)
  have hc : ContinuousOn turnChart.symm turnChart.target :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.2
      (turnBack.continuous.continuousOn.congr fun w hw => turnChart_symm_val hw)
  have hm : HasMFDerivWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) turnChart.symm turnChart.target z turnBack :=
    ⟨hc z hz, h'.mono fun w hw => hw.1⟩
  have hu : UniqueDiffWithinAt ℝ turnChart.target z := by
    refine uniqueDiffOn_convex ?_ ?_ z hz
    · exact (convex_halfSpace_ge Complex.imLm.isLinear 0).inter
        (convex_halfSpace_lt Complex.imLm.isLinear 3)
    · refine ⟨Complex.I, mem_interior.2 ⟨{w | 0 < w.im ∧ w.im < 3}, fun w hw => ⟨hw.1.le, hw.2⟩,
        (isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const), by simp⟩⟩
  rw [hm.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)]
  rfl

/-- The turn is a positive chart of a half-disc. -/
theorem isDiscChart_turnChart :
    IsDiscChart HalfPlaneBand.halfPlaneOrientation {z | 0 ≤ z.im} turnChart := by
  refine ⟨?_, ⟨{z | z.im < 3}, isOpen_lt Complex.continuous_im continuous_const, rfl⟩, ?_, ?_, ?_,
    fun z hz => ?_⟩
  · exact isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val)
      continuous_const
  · rintro z ⟨hz, hz'⟩
    exact ⟨hz', ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans_lt
      ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num))⟩
  · have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => (⟨-(x 1), x 0⟩ : ℂ) := by
      simp only [CrossingModel.mk_eq]
      exact (Complex.ofRealCLM.contDiff.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg).add
        ((Complex.ofRealCLM.contDiff.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul contDiff_const)
    exact (h.contMDiff.comp (ModelWithCorners.contMDiff (𝓡∂ 2))).contMDiffOn
  · refine (((𝓡∂ 2).contMDiffOn_symm).comp turnBack.contDiff.contMDiff.contMDiffOn
      fun z hz => ⟨turnChart.symm z, turnChart_symm_val hz⟩).congr fun z hz => ?_
    show turnChart.symm z = (𝓡∂ 2).symm (turnBack z)
    rw [← turnChart_symm_val hz]
    exact ((𝓡∂ 2).left_inv (turnChart.symm z)).symm
  · rw [mfderivWithin_turnChart hz, mfderivWithin_turnChart hz]
    refine (EndOrder.exists_basis_halfPlaneOrientation_iff _ _ _).2 ?_
    simp [turnBack_apply]

/-- The picture of a strand in the coordinates. -/
def halfPicture (crossed first : Bool) (s : ℝ) : ℂ := ⟨side first * (s * bend crossed s), s⟩

/-- The pictures of the marked move are the strands of the model. -/
theorem markedPictures_eq (crossed : Bool) :
    markedStrands crossed Fin.elim0 = fun i : Fin 2 => halfPicture crossed (decide (i = 0)) := by
  funext i t
  fin_cases i <;> cases crossed <;>
    simp [markedStrands, Fin.append, Fin.addCases, halfPicture, side, bend, MoveModels.bump,
      moveBump]

/-- The velocity of a picture. -/
theorem hasDerivAt_halfPicture (crossed first : Bool) (s : ℝ) :
    HasDerivAt (halfPicture crossed first)
      (⟨side first * (bend crossed s + s * deriv (bend crossed) s), 1⟩ : ℂ) s := by
  have hb := ((contDiff_bend crossed).differentiable (by simp) s).hasDerivAt
  have h1 : HasDerivAt (fun s => side first * (s * bend crossed s))
      (side first * (bend crossed s + s * deriv (bend crossed) s)) s :=
    (((hasDerivAt_id' s).mul hb).const_mul (side first)).congr_deriv (by ring)
  have h := h1.ofReal_comp.add (((hasDerivAt_id' s).ofReal_comp).mul_const Complex.I)
  rw [show halfPicture crossed first = fun s => ((side first * (s * bend crossed s) : ℝ) : ℂ) +
    (s : ℂ) * Complex.I by funext v; simp [halfPicture, Complex.ext_iff]]
  exact h.congr_deriv (by simp [Complex.ext_iff])

/-- A point of a picture comes from the point of the strand. -/
theorem turnBack_halfPicture (crossed first : Bool) (s : ℝ) :
    turnBack (halfPicture crossed first s) = halfPath crossed first s ∧
      turnBack ⟨side first * (bend crossed s + s * deriv (bend crossed) s), 1⟩ =
        halfVel crossed first s := by
  simp [turnBack_apply, halfPicture, halfPath, halfVel]

open Classical in
/-- In the coordinates the link on the two strands is their picture. -/
theorem halfLink_picture (crossed : Bool) :
    (halfLink crossed).HasPicture turnChart (fun _ : Fin 2 => Ici 0)
      (fun i : Fin 2 => halfPicture crossed (decide (i = 0)))
      (fun i _ => if i = 0 then 1 else 0) := by
  have hmemc : ∀ k : Fin 2, halfArc crossed (decide (k = 0)) ∈ (halfLink crossed).curves :=
    fun k => by fin_cases k <;> simp [halfLink, pairLink]
  refine ⟨?_, fun i j t ht0 u hu0 he ht => ?_⟩
  · ext z
    simp only [mem_inter_iff, mem_image, mem_iUnion, MulticurveLink.carrier]
    constructor
    · rintro ⟨x, ⟨⟨c, hc, hxc⟩, hx⟩, rfl⟩
      refine ⟨?_, turnChart.map_source hx⟩
      have : ∃ i : Fin 2, c = halfArc crossed (decide (i = 0)) := by
        rcases Multiset.mem_cons.1
          (show c ∈ halfArc crossed true ::ₘ {halfArc crossed false} from hc) with h | h
        · exact ⟨0, by simpa using h⟩
        · exact ⟨1, by simpa using Multiset.mem_singleton.1 h⟩
      obtain ⟨i, rfl⟩ := this
      obtain ⟨t, rfl⟩ := hxc
      refine ⟨i, halfParam t, mul_nonneg (by norm_num) (projIcc (0 : ℝ) 1 zero_le_one t).2.1, ?_⟩
      show halfPicture crossed _ (halfParam t) =
        (⟨-((halfPath crossed (decide (i = 0)) (halfParam t)) 1),
          (halfPath crossed (decide (i = 0)) (halfParam t)) 0⟩ : ℂ)
      simp [halfPicture, halfPath]
    · rintro ⟨⟨i, s, hs, rfl⟩, hz⟩
      have hs3 : s < 3 := hz.2
      have hmem : s / 3 ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs (by norm_num), by linarith [show (0 : ℝ) ≤ s from hs]⟩
      refine ⟨(halfArc crossed (decide (i = 0))).toFun (s / 3),
        ⟨⟨_, hmemc i, _, rfl⟩, ?_⟩, ?_⟩
      · show ((halfArc crossed (decide (i = 0))).toFun (s / 3)).val 0 < 3
        rw [halfArc_apply _ _ hmem, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
        simpa [halfPath] using hs3
      · show (⟨-(((halfArc crossed (decide (i = 0))).toFun (s / 3)).val 1),
          ((halfArc crossed (decide (i = 0))).toFun (s / 3)).val 0⟩ : ℂ) = _
        rw [halfArc_apply _ _ hmem, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
        simp [halfPath, halfPicture]
  · have hz : halfPicture crossed (decide (i = 0)) t ∈ turnChart.target := ht
    have hdir : ∀ k : Fin 2, ∀ s : ℝ, 0 ≤ s →
        halfPicture crossed (decide (k = 0)) s = halfPicture crossed (decide (i = 0)) t →
        ∃ a : (halfLink crossed).curves × ℝ,
          a.1.1 = (if k = 0 then halfArc crossed true else halfArc crossed false) ∧
          (halfLink crossed).HasDirection
            (turnChart.symm (halfPicture crossed (decide (i = 0)) t)) a
            (halfVel crossed (decide (k = 0)) s) := by
      intro k s hs hks
      have hs3 : s < 3 := by
        have h := hz
        rw [← hks] at h
        exact h.2
      have hmem : s / 3 ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs (by norm_num), by linarith⟩
      have h3 : 3 * (s / 3) = s := mul_div_cancel₀ _ (by norm_num)
      obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq (hmemc k)
      refine ⟨(x, s / 3), hx.trans (by fin_cases k <;> simp), ⟨?_, ?_⟩, ?_, Or.inl ?_⟩
      · rw [hx]; exact hmem
      · rw [hx]
        refine Subtype.ext ?_
        rw [halfArc_apply _ _ hmem, h3, turnChart_symm_val hz, ← hks,
          (turnBack_halfPicture _ _ _).1]
      · exact fun h => one_ne_zero
          (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h : (1 : ℝ) = 0)
      · rw [hx, outward_halfArc _ _ hmem, h3,
          if_neg (by linarith : s / 3 ≠ 1)]
        exact SameRay.sameRay_pos_smul_right _ (by norm_num)
    obtain ⟨a, hai, ha⟩ := hdir i t ht0 rfl
    obtain ⟨b, hbj, hb⟩ := hdir j u hu0 he.symm
    have hd : ∀ (k : Fin 2) (s : ℝ), 0 ≤ s →
        mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) turnChart.symm turnChart.target
          (halfPicture crossed (decide (i = 0)) t)
          (derivWithin (halfPicture crossed (decide (k = 0))) (Ici 0) s) =
        halfVel crossed (decide (k = 0)) s := fun k s hs =>
      (mfderivWithin_turnChart hz _).trans
        ((congrArg turnBack ((hasDerivAt_halfPicture _ _ s).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici 0 s hs))).trans (turnBack_halfPicture _ _ _).2)
    exact (iff_of_eq (congrArg₂ ((halfLink crossed).Above
      (turnChart.symm (halfPicture crossed (decide (i = 0)) t))) (hd i t ht0) (hd j u hu0))).trans
        (above_pairLink (halfArc_ne crossed) ha hb hai hbj)

open Classical in
/-- **An example of the marked move**: two strands from a boundary point crossing once, and the
two in the reverse order without crossing, at the same heights. -/
theorem isMarkedReidemeisterTwo_halfLink :
    IsMarkedReidemeisterTwo HalfPlaneBand.halfPlaneOrientation (halfLink true)
      (halfLink false) := by
  refine ⟨turnChart, 0, Fin.elim0, fun i => if i = 0 then 1 else 0, isDiscChart_turnChart, ?_, ?_,
    fun j => j.elim0, fun j => j.elim0, by simp, ?_, ?_⟩
  · have h0 : turnChart.symm 0 = (⟨0, by simp⟩ : EuclideanHalfSpace 2) :=
      Subtype.ext ((turnChart_symm_val (⟨le_rfl, by norm_num⟩ : (0 : ℂ) ∈ turnChart.target)).trans
        (map_zero _))
    rw [h0]
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx, h | h | h⟩
      · exact Subtype.ext h
      all_goals
        have hx' : x.val 0 < 3 := hx
        rw [h] at hx'
        simp at hx'
    · rintro rfl
      exact ⟨show (0 : ℝ) < 3 by norm_num, Or.inl rfl⟩
  · have hloop : ∀ x, ∀ c ∈ (halfLink x).curves, c.loop = false := fun x c hc => by
      rcases Multiset.mem_cons.1
        (show c ∈ halfArc x true ::ₘ {halfArc x false} from hc) with h | h
      · rw [h]; rfl
      · rw [Multiset.mem_singleton.1 h]; rfl
    have hend : ∀ x, ∀ p ∉ turnChart.source,
        ∀ a ∈ multicurveStrands (halfLink x).curves p, a.2 = 1 := by
      intro x p hp a ha
      obtain ⟨first, e⟩ : ∃ first, a.1.1 = halfArc x first :=
        (CrossArcs.eq_or_eq_of_pair a.1).elim (fun e => ⟨true, e⟩) fun e => ⟨false, e⟩
      have ha1 := ha.1
      have ha2 := ha.2
      rw [e] at ha1 ha2
      by_contra hne
      refine hp (show p.val 0 < 3 from ?_)
      rw [← ha2, halfArc_apply _ _ ha1]
      simp [halfPath]
      linarith [lt_of_le_of_ne ha1.2 hne]
    have hmatch : ∀ x y, ∀ p ∉ turnChart.source,
        ∀ a ∈ multicurveStrands (halfLink x).curves p,
          ∃ a' ∈ multicurveStrands (halfLink y).curves p,
            a'.1.1.outward a'.2 = a.1.1.outward a.2 := by
      intro x y p hp a ha
      have ht := hend x p hp a ha
      obtain ⟨first, e⟩ : ∃ first, a.1.1 = halfArc x first :=
        (CrossArcs.eq_or_eq_of_pair a.1).elim (fun e => ⟨true, e⟩) fun e => ⟨false, e⟩
      obtain ⟨b, hb⟩ := PlaneMarkedCurve.exists_coe_eq
        (show halfArc y first ∈ (halfLink y).curves by cases first <;> simp [halfLink, pairLink])
      have ha1 := ha.1
      have ha2 := ha.2
      rw [e, ht] at ha1 ha2
      refine ⟨(b, 1), ⟨?_, ?_⟩, ?_⟩
      · rw [hb]; exact ha1
      · rw [hb, ← ha2]
        refine Subtype.ext ?_
        rw [halfArc_apply _ _ ha1, halfArc_apply _ _ ha1]
        simp [halfPath, bend_eq_one _ (show 2 ≤ (3 : ℝ) * 3 by norm_num)]
      · rw [hb, e, ht, outward_halfArc _ _ ha1, outward_halfArc _ _ ha1]
        have h9 : (2 : ℝ) < 3 * 1 * (3 * 1) := by norm_num
        simp only [halfVel, bend_eq_one _ h9.le, deriv_bend_far _ h9]
    have hsub : ∀ x, ∀ p ∉ turnChart.source,
        (multicurveStrands (halfLink x).curves p).Subsingleton := by
      intro x p hp a ha b hb
      refine CrossArcs.injOn_strands_pair rfl rfl (halfArc_ne x) (injOn_halfArc _ _)
        (injOn_halfArc _ _) p ha hb ?_
      have key : ∀ {c d : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) halfMarked} {t u : ℝ},
          c = halfArc x true → d = halfArc x false → t = 1 → u = 1 →
          c.toFun t = d.toFun u → False := by
        intro c d t u hc hd ht hu he
        subst hc hd ht hu
        have h := congrArg (fun q : EuclideanHalfSpace 2 => q.val 1) he
        simp [halfArc_apply, halfPath, side,
          bend_eq_one x (show 2 ≤ (3 : ℝ) * 3 by norm_num)] at h
        linarith
      rcases CrossArcs.eq_or_eq_of_pair a.1 with e | e <;>
        rcases CrossArcs.eq_or_eq_of_pair b.1 with e' | e'
      · exact e.trans e'.symm
      · exact (key e e' (hend x p hp a ha) (hend x p hp b hb) (ha.2.trans hb.2.symm)).elim
      · exact (key e' e (hend x p hp b hb) (hend x p hp a ha) (hb.2.trans ha.2.symm)).elim
      · exact e.trans e'.symm
    exact agreeOff_of_strands (hloop _) (hloop _) (hsub _) (hsub _) (hmatch _ _) (hmatch _ _)
  · rw [markedPictures_eq]; exact halfLink_picture true
  · rw [markedPictures_eq]; exact halfLink_picture false

/-- The marked move is one of the moves. -/
theorem isReidemeisterMove_marked :
    IsReidemeisterMove HalfPlaneBand.halfPlaneOrientation (halfLink true) (halfLink false) :=
  ⟨_, _, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl isMarkedReidemeisterTwo_halfLink))⟩

open Classical in
/-- The two strands without crossing, the other one on top. -/
def halfLinkLower : MulticurveLink (𝓡∂ 2) (halfMarked) :=
  pairLink (c := halfArc false false) (d := halfArc false true)
    (Multiset.pair_comm (halfArc false true) _ ▸ transverse_half false)
    fun p => CrossArcs.injOn_strands_pair rfl rfl (halfArc_ne false).symm (injOn_halfArc _ _)
      (injOn_halfArc _ _) p

open Classical in
/-- In both of `halfLink true` and `halfLinkLower` the higher end at a marked point leaves along
`(1, 1)` and the lower along `(1, -1)`. -/
theorem ends_of_exchanged {Z : MulticurveLink (𝓡∂ 2) halfMarked}
    (hZ : Z = halfLink true ∨ Z = halfLinkLower) {p : EuclideanHalfSpace 2} (hp : p ∈ halfMarked)
    {a b : Z.curves × ℝ} (ha : a ∈ multicurveStrands Z.curves p)
    (hb : b ∈ multicurveStrands Z.curves p) (hab : ¬Z.Over b a) :
    (∃ r : ℝ, 0 < r ∧ a.1.1.outward a.2 = r • !₂[1, 1]) ∧
      ∃ r : ℝ, 0 < r ∧ b.1.1.outward b.2 = r • !₂[1, -1] := by
  have h1 : Real.smoothTransition 2 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hv : ∀ x f, (halfArc x f).outward 0 =
      (3 : ℝ) • !₂[1, -(side f * if x then -1 else 1)] := by
    intro x f
    rw [outward_halfArc _ _ (left_mem_Icc.2 zero_le_one), if_neg (zero_ne_one' ℝ)]
    congr 1
    cases x <;> norm_num [halfVel, bend, MoveModels.bump, h1]
  have key : ∀ {c d : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) halfMarked} {x y : ℝ}
      (cr : Bool), c = halfArc cr true → d = halfArc cr false → x ∈ MarkedCurve.params c.loop →
      y ∈ MarkedCurve.params d.loop → c.toFun x = p → d.toFun y = p → x = 0 ∧ y = 0 := by
    intro c d x y cr hc hd hx hy hcx hdy
    subst hc hd
    have he := congrArg Subtype.val (hcx.trans hdy.symm)
    rw [halfArc_apply _ _ hx, halfArc_apply _ _ hy] at he
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he
    have hy1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) he
    simp [halfPath, side] at h0 hy1
    subst h0
    refine ⟨?_, ?_⟩ <;>
    · by_contra hne
      have hm := hp
      rw [← hcx] at hm
      have hz : ((halfArc cr true).toFun x).val 0 = 3 * x := by
        rw [halfArc_apply _ _ hx]; simp [halfPath]
      rcases hm with h | h | h <;> rw [h] at hz <;> simp at hz
      · exact hne hz
      all_goals
        obtain rfl : x = 1 := by linarith
        rw [bend_eq_one cr (show 2 ≤ (3 : ℝ) * 1 * (3 * 1) by norm_num)] at hy1
        norm_num at hy1
  rcases hZ with rfl | rfl
  · have hbb : b.1.1 = halfArc true false := (CrossArcs.eq_or_eq_of_pair b.1).resolve_left
      fun e => hab ⟨⟨p, hb, ha⟩, fun _ => e⟩
    have haa : a.1.1 = halfArc true true := (CrossArcs.eq_or_eq_of_pair a.1).resolve_right
      fun e => hab ⟨⟨p, hb, ha⟩, fun h => absurd (h.symm.trans e) (halfArc_ne true)⟩
    obtain ⟨e1, e2⟩ := key true haa hbb ha.1 hb.1 ha.2 hb.2
    rw [haa, hbb, e1, e2, hv, hv]
    constructor <;> exact ⟨3, by norm_num, by norm_num [side]⟩
  · have hbb : b.1.1 = halfArc false true := (CrossArcs.eq_or_eq_of_pair b.1).resolve_left
      fun e => hab ⟨⟨p, hb, ha⟩, fun _ => e⟩
    have haa : a.1.1 = halfArc false false := (CrossArcs.eq_or_eq_of_pair a.1).resolve_right
      fun e => hab ⟨⟨p, hb, ha⟩, fun h => absurd (e.symm.trans h) (halfArc_ne false)⟩
    obtain ⟨e1, e2⟩ := key false hbb haa hb.1 ha.1 hb.2 ha.2
    rw [haa, hbb, e1, e2, hv, hv]
    constructor <;> exact ⟨3, by norm_num, by norm_num [side]⟩

open Classical in
/-- **The two ends keep their heights in the marked move**: when the upper one becomes the lower
one it is no move. -/
theorem not_isMarkedReidemeisterTwo_exchanged {X Y : MulticurveLink (𝓡∂ 2) halfMarked}
    (hX : X = halfLink true ∨ X = halfLinkLower) (hY : Y = halfLink true ∨ Y = halfLinkLower) :
    ¬IsMarkedReidemeisterTwo HalfPlaneBand.halfPlaneOrientation X Y := by
  rintro ⟨e, k, d, h, he, hM, -, -, -, hne, hPX, hPY⟩
  have h0 : (0 : ℂ) ∈ e.target := he.2.2.1 ⟨by simp, by simp⟩
  have hp : e.symm 0 ∈ halfMarked := (hM ▸ rfl : e.symm 0 ∈ e.source ∩ halfMarked).2
  set D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) e.symm e.target 0 with hDdef
  have hpos : 0 < (D (1 : ℂ)) 0 * (D Complex.I) 1 - (D (1 : ℂ)) 1 * (D Complex.I) 0 :=
    (EndOrder.exists_basis_halfPlaneOrientation_iff _ _ _).1 (he.2.2.2.2.2 0 h0)
  set w : Bool → Fin 2 → ℂ := fun b i =>
    ⟨(if i = 0 then 1 else -1) * (if b then -1 else 1), 1⟩ with hw
  have hlin : ∀ b i, D (w b i) = (w b i).re • D (1 : ℂ) + (w b i).im • D Complex.I := fun b i => by
    conv_lhs => rw [show w b i = (w b i).re • (1 : ℂ) + (w b i).im • Complex.I by simp]
    exact (map_add D _ _).trans (congrArg₂ _ (map_smul D _ _) (map_smul D _ _))
  have hz : ∀ b i, markedStrands b d (Fin.castAdd k i) 0 = 0 ∧
      derivWithin (markedStrands b d (Fin.castAdd k i)) (Ici 0) 0 = w b i := by
    intro b i
    have hfun : markedStrands b d (Fin.castAdd k i) = halfPicture b (decide (i = 0)) := by
      funext t
      fin_cases i <;> cases b <;>
        simp [markedStrands, halfPicture, side, bend, MoveModels.bump, moveBump]
    refine ⟨by simp [markedStrands, Complex.ext_iff], ?_⟩
    rw [hfun, (hasDerivAt_halfPicture b _ 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 0 (mem_Ici.2 le_rfl))]
    have h1 : Real.smoothTransition 2 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    fin_cases i <;> cases b <;> norm_num [hw, side, bend, MoveModels.bump, h1]
  -- on either side the two rays turn as the higher and the lower end do
  have turn : ∀ {Z : MulticurveLink (𝓡∂ 2) halfMarked} {b : Bool},
      (Z = halfLink true ∨ Z = halfLinkLower) →
      Z.HasPicture e (fun _ => Ici 0) (markedStrands b d) (fun i _ => h i) →
      ∀ i j : Fin 2, h (Fin.castAdd k j) < h (Fin.castAdd k i) →
        (w b i).re * (w b j).im - (w b i).im * (w b j).re < 0 := by
    intro Z b hZ hP i j hlt
    have hkey : ∀ i j : Fin 2, (Z.Above (e.symm 0) (D (w b i)) (D (w b j)) ↔
        h (Fin.castAdd k j) ≤ h (Fin.castAdd k i)) := fun i j => by
      have h3 := hP.2 (Fin.castAdd k i) (Fin.castAdd k j) 0 (mem_Ici.2 le_rfl) 0
        (mem_Ici.2 le_rfl) ((hz b i).1.trans (hz b j).1.symm) (by rw [(hz b i).1]; exact h0)
      rw [(hz b i).1] at h3
      exact (iff_of_eq (congrArg₂ (fun x y => Z.Above (e.symm 0) (D x) (D y))
        (hz b i).2.symm (hz b j).2.symm)).trans h3
    obtain ⟨a, c, ha, hc, -⟩ := (hkey i j).2 hlt.le
    have hca : ¬Z.Over c a := fun h' => absurd ((hkey j i).1 ⟨c, a, hc, ha, h'⟩) (not_le.2 hlt)
    obtain ⟨⟨r, hr, ea⟩, r', hr', ec⟩ := ends_of_exchanged hZ hp ha.1 hc.1 hca
    have pos : ∀ {z : Z.curves × ℝ} {v u : EuclideanSpace ℝ (Fin 2)} {r : ℝ}, u ≠ 0 → 0 < r →
        Z.HasDirection (e.symm 0) z v → z.1.1.outward z.2 = r • u → ∃ s : ℝ, 0 < s ∧ v = s • u := by
      intro z v u r hu hr hv hz'
      have hray := hv.2.2.resolve_right fun h => h.1 hp
      rw [hz'] at hray
      obtain ⟨s, hs, e'⟩ := hray.symm.exists_pos_left (smul_ne_zero hr.ne' hu) hv.2.1
      exact ⟨s * r, mul_pos hs hr, by rw [← e', smul_smul]⟩
    have hne0 : ∀ x : ℝ, (!₂[1, x] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun x h =>
      one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h)
    obtain ⟨s, hs, e1⟩ := pos (hne0 _) hr ha ea
    obtain ⟨s', hs', e2⟩ := pos (hne0 _) hr' hc ec
    have h5 : ((w b i).re * (w b j).im - (w b i).im * (w b j).re) *
        ((D (1 : ℂ)) 0 * (D Complex.I) 1 - (D (1 : ℂ)) 1 * (D Complex.I) 0) = -2 * (s * s') := by
      rw [hlin] at e1 e2
      have a0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e1
      have a1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e1
      have b0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e2
      have b1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e2
      simp at a0 a1 b0 b1
      linear_combination ((w b j).re * (D (1 : ℂ)) 1 + (w b j).im * (D Complex.I) 1) * a0 -
        ((w b j).re * (D (1 : ℂ)) 0 + (w b j).im * (D Complex.I) 0) * a1 + s * b1 - s * b0
    nlinarith [mul_pos hs hs']
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have x := turn hX hPX 1 0 hlt
    norm_num [hw] at x
  · have x := turn hX hPX 0 1 hlt
    have y := turn hY hPY 0 1 hlt
    norm_num [hw] at x y

end HalfPlane

section Failing

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

open Classical in
/-- Two passages through one point of a picture, at different heights. -/
theorem exists_strict {o : Manifold.Orientation I S} {R : Set ℂ}
    {M : Set S} {X : MulticurveLink I M} {e : PartialEquiv S ℂ}
    (he : IsDiscChart o R e) {n : ℕ} {D : Fin n → Set ℝ} {γ : Fin n → ℝ → ℂ}
    {h : Fin n → ℝ → ℝ} (hX : X.HasPicture e D γ h) {i j : Fin n} {t u : ℝ} (ht : t ∈ D i)
    (hu : u ∈ D j) (heq : γ i t = γ j u) (hz : γ i t ∈ Metric.closedBall 0 2 ∩ R)
    (hne : h i t ≠ h j u) :
    ∃ a ∈ multicurveStrands X.curves (e.symm (γ i t)),
      ∃ b ∈ multicurveStrands X.curves (e.symm (γ i t)), ¬X.Over b a := by
  have key : ∀ {i j : Fin n} {t u : ℝ}, t ∈ D i → u ∈ D j → γ i t = γ j u →
      γ i t ∈ Metric.closedBall 0 2 ∩ R → h j u < h i t →
      ∃ a ∈ multicurveStrands X.curves (e.symm (γ i t)),
        ∃ b ∈ multicurveStrands X.curves (e.symm (γ i t)), ¬X.Over b a := by
    intro i j t u ht hu heq hz hlt
    have hzt := he.2.2.1 hz
    obtain ⟨a, b, ha, hb, -⟩ := (hX.2 i j t ht u hu heq hzt).2 hlt.le
    refine ⟨a, ha.1, b, hb.1, fun hba => ?_⟩
    have := (hX.2 j i u hu t ht heq.symm (heq ▸ hzt)).1 ?_
    · exact absurd this (not_le.2 hlt)
    · rw [← heq]
      exact ⟨b, a, hb, ha, hba⟩
  rcases lt_or_gt_of_ne hne with h' | h'
  · rw [heq]
    exact key hu ht heq.symm (heq ▸ hz) h'
  · exact key ht hu heq hz h'

open Classical in
/-- The link has a crossing or an ordered marked point at `p`: two strands there, one strictly
above the other. -/
def IsStrictAt {M : Set S} (X : MulticurveLink I M) (p : S) : Prop :=
  ∃ a ∈ multicurveStrands X.curves p, ∃ c ∈ multicurveStrands X.curves p, ¬X.Over c a

/-- **Two crossings.** The side of a move which is to be simplified has two points at each of
which one strand is strictly above another. -/
theorem exists_two_crossings_left {o : Manifold.Orientation I S} {M : Set S}
    {X Y : MulticurveLink I M}
    (hmove : IsModifiedReidemeisterOne o X Y ∨ IsReidemeisterTwo o X Y ∨
      IsMarkedReidemeisterTwo o X Y ∨ IsReidemeisterThree o X Y) :
    ∃ p p', p ≠ p' ∧ IsStrictAt X p ∧ IsStrictAt X p' ∧
      (¬IsMarkedReidemeisterTwo o X Y → p ∉ M ∧ p' ∉ M) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q * q = 3 / 2 ∧ moveBump q = 1 / 2 ∧ 0 < q := by
    have h : Real.sqrt (3 / 2) * Real.sqrt (3 / 2) = 3 / 2 := Real.mul_self_sqrt (by norm_num)
    exact ⟨_, h, by rw [moveBump, h]; norm_num; exact smoothTransition_half,
      Real.sqrt_pos.2 (by norm_num)⟩
  have hball : ∀ {z : ℂ}, |z.re| ≤ 1 + 1 / 4 → |z.im| ≤ 1 + 1 / 4 →
      z ∈ Metric.closedBall (0 : ℂ) 2 := fun {z} h1 h2 => by
    rw [mem_closedBall_zero_iff]
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z, abs_le.1 h1, abs_le.1 h2, mul_self_le_mul_self (abs_nonneg _) h1,
      mul_self_le_mul_self (abs_nonneg _) h2, abs_mul_abs_self z.re, abs_mul_abs_self z.im]
  have hq1 : q ≤ 1 + 1 / 4 := by nlinarith
  have hfin : ∀ {R : Set ℂ} {e : PartialEquiv S ℂ} {z w : ℂ},
      Metric.closedBall 0 2 ∩ R ⊆ e.target → z ∈ Metric.closedBall 0 2 ∩ R →
      w ∈ Metric.closedBall 0 2 ∩ R → e.symm z = e.symm w → z = w := by
    intro R e z w hsub hz hw h
    exact e.symm.injOn (hsub hz) (hsub hw) h
  have hoff : ∀ {e : PartialEquiv S ℂ} {z : ℂ}, IsDiscChart o univ e → Disjoint e.source M →
      z ∈ Metric.closedBall (0 : ℂ) 2 ∩ univ → e.symm z ∉ M := fun {e z} he hd hz h =>
    disjoint_left.1 hd (e.map_target (he.2.2.1 hz)) h
  rcases hmove with ⟨e, γ, h, he, hd, -, hk, hX, -⟩ | ⟨e, he, hd, -, hX, -⟩ |
    hmk | ⟨e, h, he, hd, -, hinj, hX, -⟩
  · obtain ⟨-, -, hax, hin, a, a', b, b', h1, h2, h3, hza, hzb, honly, -, hh⟩ := hk
    have hsmall : ∀ {t u : ℝ}, t ≠ u → γ t = γ u → γ t ∈ Metric.closedBall (0 : ℂ) 2 ∩ univ := by
      intro t u htu he
      refine ⟨?_, mem_univ _⟩
      rw [mem_closedBall_zero_iff]
      rcases le_or_gt |t| 2 with ht | ht
      · exact hin t ht
      · rcases le_or_gt |u| 2 with hu | hu
        · rw [he]; exact hin u hu
        · rw [hax t ht.le, hax u hu.le] at he
          exact absurd (Complex.ofReal_inj.1 he) htu
    have hna : h a ≠ h a' := fun e => by rw [e, sub_self, zero_mul] at hh; exact lt_irrefl _ hh
    have hnb : h b ≠ h b' := fun e => by
      rw [e, sub_self, mul_zero] at hh; exact lt_irrefl _ hh
    refine ⟨_, _, fun hpp => ?_,
      exists_strict he hX (i := 0) (j := 0) (mem_univ a) (mem_univ a') hza (hsmall h1.ne hza) hna,
      exists_strict he hX (i := 0) (j := 0) (mem_univ b) (mem_univ b') hzb (hsmall h3.ne hzb) hnb,
      fun _ => ⟨hoff he hd (hsmall h1.ne hza), hoff he hd (hsmall h3.ne hzb)⟩⟩
    have hab := hfin he.2.2.1 (hsmall h1.ne hza) (hsmall h3.ne hzb) hpp
    rcases honly a b (h1.trans h2) hab with ⟨-, h⟩ | ⟨h, -⟩
    · linarith
    · linarith
  · have hm : ∀ s : ℝ, moveBump (-s) = moveBump s := fun s => by simp [moveBump]
    have hz : ∀ s : ℝ, s = q ∨ s = -q → twoCrossed 0 s = twoCrossed 1 s ∧
        twoCrossed 0 s ∈ Metric.closedBall (0 : ℂ) 2 ∩ univ := by
      intro s hs
      have hb : moveBump s = 1 / 2 := by
        rcases hs with rfl | rfl
        · exact hq.2.1
        · rw [hm]; exact hq.2.1
      refine ⟨by simp [twoCrossed, hb], hball ?_ ?_, mem_univ _⟩
      · rcases hs with rfl | rfl <;> simp [twoCrossed, abs_of_pos hq.2.2] <;> linarith
      · simp [twoCrossed, hb]; norm_num
    refine ⟨_, _, fun hpp => ?_,
      exists_strict he hX (i := 0) (j := 1) (mem_univ q) (mem_univ q) (hz q (Or.inl rfl)).1
        (hz q (Or.inl rfl)).2 (by simp),
      exists_strict he hX (i := 0) (j := 1) (mem_univ (-q)) (mem_univ (-q))
        (hz _ (Or.inr rfl)).1 (hz _ (Or.inr rfl)).2 (by simp),
      fun _ => ⟨hoff he hd (hz q (Or.inl rfl)).2, hoff he hd (hz _ (Or.inr rfl)).2⟩⟩
    have := congrArg Complex.re
      (hfin he.2.2.1 (hz q (Or.inl rfl)).2 (hz _ (Or.inr rfl)).2 hpp)
    simp [twoCrossed] at this
    linarith [hq.2.2]
  · obtain ⟨e, k, d, h, he, hM, hag, hd1, hd2, hne, hX, hY⟩ := id hmk
    have hz : ∀ s : ℝ, s = 0 ∨ s = q →
        markedStrands true d (Fin.castAdd k 0) s = markedStrands true d (Fin.castAdd k 1) s ∧
        markedStrands true d (Fin.castAdd k 0) s ∈
          Metric.closedBall (0 : ℂ) 2 ∩ {z | 0 ≤ z.im} := by
      intro s hs
      have hb : s * (1 - 2 * moveBump s) = 0 := by
        rcases hs with rfl | rfl
        · simp
        · simp [hq.2.1]
      have hs' : 0 ≤ s ∧ s ≤ 1 + 1 / 4 := by
        rcases hs with rfl | rfl <;> constructor <;> linarith [hq.2.2]
      refine ⟨by simp [markedStrands, hb], hball ?_ ?_, ?_⟩
      · simp [markedStrands, hb]; norm_num
      · simpa [markedStrands, abs_of_nonneg hs'.1] using hs'.2
      · simpa [markedStrands] using hs'.1
    refine ⟨_, _, fun hpp => ?_,
      exists_strict he hX (mem_Ici.2 le_rfl : (0 : ℝ) ∈ Ici 0)
        (mem_Ici.2 le_rfl : (0 : ℝ) ∈ Ici 0) (hz 0 (Or.inl rfl)).1 (hz 0 (Or.inl rfl)).2 hne,
      exists_strict he hX (mem_Ici.2 hq.2.2.le : q ∈ Ici (0 : ℝ))
        (mem_Ici.2 hq.2.2.le : q ∈ Ici (0 : ℝ)) (hz q (Or.inr rfl)).1 (hz q (Or.inr rfl)).2 hne,
      fun h => absurd hmk h⟩
    have := congrArg Complex.im
      (hfin he.2.2.1 (hz 0 (Or.inl rfl)).2 (hz q (Or.inr rfl)).2 hpp)
    simp [markedStrands] at this
    linarith [hq.2.2]
  · have hb : moveBump (1 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have e1 : threeStrands true 0 0 = threeStrands true 1 0 := by
      simp [threeStrands]
    have e2 : threeStrands true 0 (1 / 2) = threeStrands true 2 (1 / 2) := by
      norm_num [threeStrands, Complex.ext_iff, hb, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide]
    have m1 : threeStrands true 0 0 ∈ Metric.closedBall (0 : ℂ) 2 ∩ univ :=
      ⟨hball (by norm_num [threeStrands]) (by norm_num [threeStrands]), mem_univ _⟩
    have m2 : threeStrands true 0 (1 / 2) ∈ Metric.closedBall (0 : ℂ) 2 ∩ univ :=
      ⟨hball (by norm_num [threeStrands]) (by norm_num [threeStrands]), mem_univ _⟩
    refine ⟨_, _, fun hpp => ?_,
      exists_strict he hX (mem_univ (0 : ℝ)) (mem_univ (0 : ℝ)) e1 m1
        fun h => absurd (hinj h) (by decide),
      exists_strict he hX (mem_univ (1 / 2 : ℝ)) (mem_univ (1 / 2 : ℝ)) e2 m2
        fun h => absurd (hinj h) (by decide),
      fun _ => ⟨hoff he hd m1, hoff he hd m2⟩⟩
    have := congrArg Complex.re (hfin he.2.2.1 m1 m2 hpp)
    norm_num [threeStrands] at this

open Classical in
/-- One side of a move has two crossings. -/
theorem exists_two_crossings {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ} {M : Set ℂ}
    {L L' : MulticurveLink 𝓘(ℝ, ℂ) M} (hL : IsReidemeisterMove o L L') :
    ∃ X, (X = L ∨ X = L') ∧ ∃ p p', p ≠ p' ∧ IsStrictAt X p ∧ IsStrictAt X p' := by
  obtain ⟨X, Y, hXY, hmove⟩ := hL
  obtain ⟨p, p', h1, h2, h3, -⟩ := exists_two_crossings_left hmove
  exact ⟨X, hXY.imp And.left And.left, p, p', h1, h2, h3⟩

/-- **Resolving a crossing is not a move.** -/
theorem not_isReidemeisterMove_resolution (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (b : Bool) :
    ¬IsReidemeisterMove o CrossingModel.crossLink (CrossingModel.resLink b) := by
  classical
  intro h
  obtain ⟨X, hX, p, p', hne, ⟨a, ha, c, hc, hca⟩, ⟨a', ha', c', hc', hca'⟩⟩ :=
    exists_two_crossings h
  rcases hX with rfl | rfl
  · exact hne ((CrossingModel.crossing_eq ha hc hca).1.trans
      (CrossingModel.crossing_eq ha' hc' hca').1.symm)
  · exact absurd ⟨p, hc, ha⟩ hca

end Failing

section Exchanged

attribute [local instance] MoveModels.fact_finrank

open Classical in
/-- **The two ends keep their heights in any move**: the crossed strands are not turned into the
uncrossed ones with the other on top. -/
theorem not_isReidemeisterMove_exchanged :
    ¬IsReidemeisterMove HalfPlaneBand.halfPlaneOrientation (halfLink true) halfLinkLower := by
  rintro ⟨X, Y, hXY, hmove⟩
  have hX : X = halfLink true ∨ X = halfLinkLower := hXY.imp And.left And.left
  have hY : Y = halfLink true ∨ Y = halfLinkLower :=
    hXY.symm.imp (fun h => h.2) fun h => h.2
  obtain ⟨p, p', hne, hp, hp', hoff⟩ := exists_two_crossings_left hmove
  obtain ⟨hpM, hpM'⟩ := hoff (not_isMarkedReidemeisterTwo_exchanged hX hY)
  -- the two strands cross at one point only, and only if they are bent
  have key : ∀ {x : Bool} {c d : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) halfMarked} {t u : ℝ}
      {p : EuclideanHalfSpace 2}, c = halfArc x true → d = halfArc x false →
      t ∈ MarkedCurve.params c.loop → u ∈ MarkedCurve.params d.loop → c.toFun t = p →
      d.toFun u = p → p ∉ halfMarked →
      x = true ∧ p.val 0 * p.val 0 = 3 / 2 ∧ 0 ≤ p.val 0 ∧ p.val 1 = 0 := by
    intro x c d t u p hc hd ht hu hcp hdp hpm
    subst hc hd
    have he := congrArg Subtype.val (hcp.trans hdp.symm)
    rw [halfArc_apply _ _ ht, halfArc_apply _ _ hu] at he
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) he
    simp [halfPath, side] at h0 h1
    subst h0
    rw [← hcp, halfArc_apply _ _ ht]
    have h2 : t * bend x (3 * t) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with rfl | h2
    · exact absurd (Or.inl (by rw [← hcp, halfArc_apply _ _ ht]; simp [halfPath])) hpm
    · refine ⟨by cases x <;> simp_all [bend], ?_, ?_, ?_⟩ <;> simp [halfPath, h2]
      · linarith [(deriv_bend h2).1]
      · linarith [(show t ∈ Icc (0 : ℝ) 1 from ht).1]
  have strict : ∀ {Z : MulticurveLink (𝓡∂ 2) halfMarked} {p : EuclideanHalfSpace 2},
      (Z = halfLink true ∨ Z = halfLinkLower) → IsStrictAt Z p → p ∉ halfMarked →
      p.val 0 * p.val 0 = 3 / 2 ∧ 0 ≤ p.val 0 ∧ p.val 1 = 0 := by
    rintro Z p (rfl | rfl) ⟨a, ha, b, hb, hab⟩ hpm
    · have hbb : b.1.1 = halfArc true false := (CrossArcs.eq_or_eq_of_pair b.1).resolve_left
        fun e => hab ⟨⟨p, hb, ha⟩, fun _ => e⟩
      have haa : a.1.1 = halfArc true true := (CrossArcs.eq_or_eq_of_pair a.1).resolve_right
        fun e => hab ⟨⟨p, hb, ha⟩, fun h => absurd (h.symm.trans e) (halfArc_ne true)⟩
      exact (key haa hbb ha.1 hb.1 ha.2 hb.2 hpm).2
    · have hbb : b.1.1 = halfArc false true := (CrossArcs.eq_or_eq_of_pair b.1).resolve_left
        fun e => hab ⟨⟨p, hb, ha⟩, fun _ => e⟩
      have haa : a.1.1 = halfArc false false := (CrossArcs.eq_or_eq_of_pair a.1).resolve_right
        fun e => hab ⟨⟨p, hb, ha⟩, fun h => absurd (e.symm.trans h) (halfArc_ne false)⟩
      exact absurd (key hbb haa hb.1 ha.1 hb.2 ha.2 hpm).1 Bool.false_ne_true
  obtain ⟨a1, a2, a3⟩ := strict hX hp hpM
  obtain ⟨b1, b2, b3⟩ := strict hX hp' hpM'
  refine hne (Subtype.ext ?_)
  ext i
  fin_cases i
  · exact (mul_self_inj a2 b2).1 (a1.trans b1.symm)
  · exact a3.trans b3.symm

end Exchanged

section Strip

open StripModel CrossingModel

attribute [local instance] Complex.finrank_real_complex_fact

/-- The strip is a positive chart. -/
theorem isDiscChart_stripChart :
    IsDiscChart PlanarDomain.planeOrientation univ stripChart := by
  have hopen : IsOpen {z : ℂ | |z.re| < 3} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  refine ⟨hopen, ⟨_, hopen, (univ_inter _).symm⟩, fun z hz => ?_, contMDiffOn_id,
    contMDiffOn_id, fun z hz => ?_⟩
  · exact (Complex.abs_re_le_norm z).trans_lt
      ((mem_closedBall_zero_iff.1 hz.1).trans_lt (by norm_num))
  · have hD : ∀ v : ℂ, mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) stripChart.symm stripChart.target z v =
        v := fun v => by
      show mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id {z : ℂ | |z.re| < 3} z v = v
      rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_isOpen hopen hz, fderiv_id]
      rfl
    rw [hD, hD, isPositivePair_plane_iff]
    simp

open Classical in
/-- Inside the strip the link of the paths is their picture. -/
theorem stripLink_picture {n : ℕ} (P : StripPaths n) :
    P.link.HasPicture stripChart (fun _ => univ) P.path P.height := by
  have hopen : IsOpen {z : ℂ | |z.re| < 3} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hdom : ∀ u : ℝ, |u| < 3 → (u + 3) / 6 ∈ Ioo (0 : ℝ) 1 ∧ param ((u + 3) / 6) = u :=
    fun u hu => param_inside hu
  refine ⟨?_, fun i j t _ u _ he ht => ?_⟩
  · show id '' (P.link.carrier ∩ {z | |z.re| < 3}) = _
    rw [image_id]
    ext z
    simp only [MulticurveLink.carrier, mem_inter_iff, mem_iUnion, mem_image, mem_univ, true_and,
      mem_ofPred_eq]
    refine and_congr_left fun (hz : |z.re| < 3) => ⟨?_, ?_⟩
    · rintro ⟨c, hc, hzc⟩
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (show c ∈ P.curves from hc)
      rw [PlaneMarkedCurve.range_toFun_of_arc_eq rfl (fun _ => P.arc_apply _)] at hzc
      obtain ⟨s, -, rfl⟩ := hzc
      exact ⟨i, _, rfl⟩
    · rintro ⟨i, u, rfl⟩
      obtain ⟨h1, h2⟩ := hdom u ((P.strip i u).1 hz)
      exact ⟨P.arc i, P.arc_mem i, _,
        (P.arc_apply _ (Ioo_subset_Icc_self h1)).trans (by rw [h2])⟩
  · have hz : P.path i t ∈ {z : ℂ | |z.re| < 3} := ht
    have hdir : ∀ k : Fin n, ∀ s : ℝ, P.path k s = P.path i t →
        ∃ a : P.link.curves × ℝ, P.index a.1 = k ∧ param a.2 = s ∧
          P.link.HasDirection (P.path i t) a (deriv (P.path k) s) := by
      intro k s hks
      obtain ⟨h1, h2⟩ := hdom s ((P.strip k s).1 (by rw [hks]; exact hz))
      obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq (P.arc_mem k)
      refine ⟨(x, (s + 3) / 6), P.arc_injective ((P.arc_index x).trans hx), h2, ⟨?_, ?_⟩,
        P.immersed k s, Or.inl ?_⟩
      · rw [hx]; exact Ioo_subset_Icc_self h1
      · rw [hx, P.arc_apply _ (Ioo_subset_Icc_self h1), h2, hks]
      · rw [hx, P.outward_arc _ (Ioo_subset_Icc_self h1), h2, if_neg h1.2.ne]
        exact SameRay.sameRay_pos_smul_right _ (by norm_num)
    obtain ⟨a, hai, hat, ha⟩ := hdir i t rfl
    obtain ⟨b, hbj, hbt, hb⟩ := hdir j u he.symm
    have hD : ∀ v : ℂ, mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) stripChart.symm stripChart.target
        (P.path i t) v = v := fun v => by
      show mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id {z : ℂ | |z.re| < 3} _ v = v
      rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_isOpen hopen hz, fderiv_id]
      rfl
    refine (iff_of_eq (congrArg₂ (P.link.Above (P.path i t))
      ((hD _).trans (congrFun (derivWithin_univ (f := P.path i)) t))
      ((hD _).trans (congrFun (derivWithin_univ (f := P.path j)) u)))).trans ?_
    refine (above_iff ha hb).trans ((and_iff_right ⟨_, ha.1, hb.1⟩).trans ?_)
    rw [hai, hat, hbj, hbt]

open Classical in
/-- Two links of paths with the same ends leaving alike agree outside the strip. -/
theorem stripLink_agreeOff {n : ℕ} (P Q : StripPaths n)
    (h : ∀ i u, |u| = 3 → P.path i u = Q.path i u ∧ deriv (P.path i) u = deriv (Q.path i) u) :
    P.link.AgreeOff Q.link stripChart.source := by
  have hend : ∀ (R : StripPaths n), ∀ p ∉ stripChart.source,
      ∀ a ∈ multicurveStrands R.curves p,
        a.2 ∈ Icc (0 : ℝ) 1 ∧ |param a.2| = 3 ∧ R.path (R.index a.1) (param a.2) = p := by
    intro R p hp a ha
    obtain ⟨h1, h2⟩ := R.mem_strands ha
    refine ⟨h1, le_antisymm (abs_param_le h1) (not_lt.1 fun h => hp ?_), h2⟩
    show |p.re| < 3
    rw [← h2]
    exact (R.strip _ _).2 h
  have hsub : ∀ (R : StripPaths n), ∀ p ∉ stripChart.source,
      (multicurveStrands R.link.curves p).Subsingleton := by
    intro R p hp a ha b hb
    by_contra hab
    exact (R.meet_strands ha hb hab).1.ne (hend R p hp a ha).2.1
  have hloop : ∀ (R : StripPaths n), ∀ c ∈ R.link.curves, c.loop = false := by
    intro R c hc
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (show c ∈ R.curves from hc)
    rfl
  have hmatch : ∀ (R T : StripPaths n),
      (∀ i u, |u| = 3 → R.path i u = T.path i u ∧ deriv (R.path i) u = deriv (T.path i) u) →
      ∀ p ∉ stripChart.source, ∀ a ∈ multicurveStrands R.curves p,
        ∃ a' ∈ multicurveStrands T.curves p, a'.1.1.outward a'.2 = a.1.1.outward a.2 := by
    intro R T hRT p hp a ha
    obtain ⟨h1, h2, h3⟩ := hend R p hp a ha
    obtain ⟨e1, e2⟩ := hRT (R.index a.1) _ h2
    obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq (T.arc_mem (R.index a.1))
    refine ⟨(x, a.2), ⟨by rw [hx]; exact h1, ?_⟩, ?_⟩
    · rw [hx, T.arc_apply _ h1, ← e1, h3]
    · rw [hx, ← R.arc_index a.1, T.outward_arc _ h1, R.outward_arc _ h1, e2]
  exact agreeOff_of_strands (hloop P) (hloop Q) (hsub P) (hsub Q) (hmatch P Q h)
    (hmatch Q P fun i u hu => ⟨(h i u hu).1.symm, (h i u hu).2.symm⟩)

/-- Heights of two opposite kinks. -/
def kinkHeight (t : ℝ) : ℝ := if t = 0 ∨ t = 3 / 2 then 1 else 0

/-- A strand across the strip with the double points `0, 1 / 2` and `1, 3 / 2`. -/
def twoKinkStrip (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (himm : ∀ t, deriv γ t ≠ 0)
    (hin : ∀ t, |t| ≤ 2 → ‖γ t‖ ≤ 2) (hfar : ∀ t : ℝ, 2 ≤ |t| → γ t = (t : ℂ))
    (hdouble : ∀ {t u}, t < u → (γ t = γ u ↔ (t = 0 ∧ u = 1 / 2) ∨ (t = 1 ∧ u = 3 / 2)))
    (hturn : (starRingEnd ℂ (deriv γ 0) * deriv γ (1 / 2)).im *
      (starRingEnd ℂ (deriv γ 1) * deriv γ (3 / 2)).im ≠ 0)
    (H : ℝ → ℝ) (hH0 : H 0 ≠ H (1 / 2)) (hH1 : H 1 ≠ H (3 / 2)) : StripPaths 1 where
  path _ := γ
  height _ := H
  smooth _ := hγ
  immersed _ := himm
  strip _ u := by
    rcases le_or_gt |u| 2 with h | h
    · refine iff_of_true ?_ (h.trans_lt (by norm_num))
      exact (Complex.abs_re_le_norm _).trans_lt ((hin u h).trans_lt (by norm_num))
    · rw [hfar u h.le, Complex.ofReal_re]
  ends _ u hu := by rw [hfar u (by rw [hu]; norm_num), Complex.ofReal_re, hu]
  meet i j t u _ _ he hne := by
    have hne' : t ≠ u := fun h => hne (Prod.ext (Subsingleton.elim i j) h)
    have hq : ∀ z : ℂ × ℂ, (starRingEnd ℂ z.2 * z.1).im = -(starRingEnd ℂ z.1 * z.2).im :=
      fun z => by simp; ring
    have h0 := left_ne_zero_of_mul hturn
    have h1 := right_ne_zero_of_mul hturn
    rcases lt_or_gt_of_ne hne' with h | h
    · rcases (hdouble h).1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by norm_num, hH0, h0⟩
      · exact ⟨by norm_num, hH1, h1⟩
    · rcases (hdouble h).1 he.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by norm_num, hH0.symm, by rw [hq (_, _)]; exact neg_ne_zero.2 h0⟩
      · exact ⟨by norm_num [abs_lt], hH1.symm, by rw [hq (_, _)]; exact neg_ne_zero.2 h1⟩
  two i j k t u v _ _ _ h1 h2 := by
    rcases eq_or_ne t u with rfl | htu
    · exact Or.inl (Prod.ext (Subsingleton.elim i j) rfl)
    rcases eq_or_ne u v with rfl | huv
    · exact Or.inr (Or.inl (Prod.ext (Subsingleton.elim j k) rfl))
    rcases eq_or_ne t v with rfl | htv
    · exact Or.inr (Or.inr (Prod.ext (Subsingleton.elim i k) rfl))
    exfalso
    have key : ∀ {x y : ℝ}, x ≠ y → γ x = γ y →
        ((x = 0 ∧ y = 1 / 2) ∨ (x = 1 / 2 ∧ y = 0)) ∨
          ((x = 1 ∧ y = 3 / 2) ∨ (x = 3 / 2 ∧ y = 1)) := by
      intro x y hxy he
      rcases lt_or_gt_of_ne hxy with h | h
      · rcases (hdouble h).1 he with e | e
        exacts [Or.inl (Or.inl e), Or.inr (Or.inl e)]
      · rcases (hdouble h).1 he.symm with e | e
        exacts [Or.inl (Or.inr e.symm), Or.inr (Or.inr e.symm)]
    rcases key htu h1 with (⟨a, b⟩ | ⟨a, b⟩) | (⟨a, b⟩ | ⟨a, b⟩) <;>
      rcases key huv h2 with (⟨c, d⟩ | ⟨c, d⟩) | (⟨c, d⟩ | ⟨c, d⟩) <;>
        first | linarith | exact htv (by linarith)

/-- The strand with two kinks curling one way, at given heights. -/
def kinkPairStrip (H : ℝ → ℝ) (hH0 : H 0 ≠ H (1 / 2)) (hH1 : H 1 ≠ H (3 / 2)) : StripPaths 1 :=
  twoKinkStrip (kinkPath 0) (contDiff_kinkPath 0) (deriv_kinkPath_ne_zero 0)
    (fun _ => norm_kinkPath_le) (fun _ => kinkPath_zero_far) kinkPath_eq_iff turn_pos.ne' H hH0 hH1

/-- The strand with two opposite kinks, across the strip. -/
def kinkStrip : StripPaths 1 :=
  kinkPairStrip kinkHeight (by norm_num [kinkHeight]) (by norm_num [kinkHeight])

/-- The straight strand across the strip. -/
def axisStrip : StripPaths 1 where
  path := axisPicture
  height _ _ := 0
  smooth _ := contDiff_mk contDiff_id contDiff_const
  immersed i u h := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hd : deriv (axisPicture 0) u = 1 := by
      rw [show axisPicture 0 = fun t : ℝ => (t : ℂ) from
        funext fun t => by simp [axisPicture, Complex.ext_iff]]
      simpa using (hasDerivAt_id u).ofReal_comp.deriv
    rw [hd] at h
    exact one_ne_zero h
  strip _ _ := Iff.rfl
  ends _ _ h := h
  meet i j t u _ _ he hne := absurd (Prod.ext (Subsingleton.elim i j) (congrArg Complex.re he)) hne
  two i j _ t u _ _ _ _ h1 _ :=
    Or.inl (Prod.ext (Subsingleton.elim i j) (congrArg Complex.re h1))

open Classical in
/-- **An example of the modified first move.** -/
theorem isReidemeisterMove_one {H : ℝ → ℝ} (hH0 : H 0 ≠ H (1 / 2)) (hH1 : H 1 ≠ H (3 / 2))
    (hH : (H 0 - H (1 / 2)) * (H 1 - H (3 / 2)) < 0) :
    IsReidemeisterMove PlanarDomain.planeOrientation (kinkPairStrip H hH0 hH1).link
      axisStrip.link := by
  refine ⟨_, _, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨stripChart, kinkPath 0, H,
    isDiscChart_stripChart, disjoint_left.2 fun z (hz : |z.re| < 3) hm => hz.ne hm,
    stripLink_agreeOff _ _ fun i u hu => ⟨?_, ?_⟩,
    isOppositeKinkPair_kinkPath hH,
    stripLink_picture (kinkPairStrip H hH0 hH1), stripLink_picture axisStrip⟩⟩
  · show kinkPath 0 u = axisPicture i u
    rw [kinkPath_zero_far (by rw [hu]; norm_num)]
    rfl
  · show deriv (kinkPath 0) u = deriv (axisPicture i) u
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
      (show 2 < |u| by rw [hu]; norm_num)] with v hv
    exact (kinkPath_zero_far (le_of_lt hv)).trans rfl

/-- The two opposite kinks of `kinkStrip` may be removed. -/
theorem isReidemeisterMove_kinkStrip :
    IsReidemeisterMove PlanarDomain.planeOrientation kinkStrip.link axisStrip.link :=
  isReidemeisterMove_one _ _ (by norm_num [kinkHeight])

/-- The strand with a single kink, across the strip. -/
def singleKinkStrip : StripPaths 1 where
  path _ := singleKink
  height _ := kinkHeight
  smooth _ := contDiff_singleKink
  immersed _ := deriv_singleKink_ne_zero
  strip _ u := by
    rcases le_or_gt 1 (4 * (u - 1 / 4) * (u - 1 / 4)) with h | h
    · simp only [singleKink, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, kinkBump_eq_zero h]
      simp
    · obtain ⟨h1, h2⟩ := abs_lt_half h
      obtain ⟨h3, h4⟩ := kink_re_mem h
      refine iff_of_true (abs_lt.2 ⟨?_, ?_⟩) (abs_lt.2 ⟨by linarith, by linarith⟩) <;>
        simp [singleKink] <;> linarith
  ends _ u hu := by
    have h : 1 ≤ 4 * (u - 1 / 4) * (u - 1 / 4) := by
      rcases (abs_eq (by norm_num)).1 hu with rfl | rfl <;> norm_num
    simp only [singleKink, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, kinkBump_eq_zero h]
    simp [hu]
  meet i j t u _ _ he hne := by
    have hne' : t ≠ u := fun h => hne (Prod.ext (Subsingleton.elim i j) h)
    have hq : ∀ z : ℂ × ℂ, (starRingEnd ℂ z.2 * z.1).im = -(starRingEnd ℂ z.1 * z.2).im :=
      fun z => by simp; ring
    rcases lt_or_gt_of_ne hne' with h | h
    · obtain ⟨rfl, rfl⟩ := (singleKink_eq_iff h).1 he
      exact ⟨by norm_num, by norm_num [kinkHeight], singleKink_turn_ne⟩
    · obtain ⟨rfl, rfl⟩ := (singleKink_eq_iff h).1 he.symm
      exact ⟨by norm_num, by norm_num [kinkHeight],
        by rw [hq (_, _)]; exact neg_ne_zero.2 singleKink_turn_ne⟩
  two i j k t u v _ _ _ h1 h2 := by
    rcases eq_or_ne t u with rfl | htu
    · exact Or.inl (Prod.ext (Subsingleton.elim i j) rfl)
    rcases eq_or_ne u v with rfl | huv
    · exact Or.inr (Or.inl (Prod.ext (Subsingleton.elim j k) rfl))
    rcases eq_or_ne t v with rfl | htv
    · exact Or.inr (Or.inr (Prod.ext (Subsingleton.elim i k) rfl))
    exfalso
    rcases lt_or_gt_of_ne htu with h | h <;> rcases lt_or_gt_of_ne huv with h' | h'
    · linarith [((singleKink_eq_iff h).1 h1).2, ((singleKink_eq_iff h').1 h2).1]
    · exact htv (((singleKink_eq_iff h).1 h1).1.trans ((singleKink_eq_iff h').1 h2.symm).1.symm)
    · exact htv (((singleKink_eq_iff h).1 h1.symm).2.trans ((singleKink_eq_iff h').1 h2).2.symm)
    · linarith [((singleKink_eq_iff h).1 h1.symm).1, ((singleKink_eq_iff h').1 h2.symm).2]

open Classical in
/-- **Removing a single kink is not a move.** -/
theorem not_isReidemeisterMove_singleKink (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    ¬IsReidemeisterMove o singleKinkStrip.link axisStrip.link := by
  intro h
  obtain ⟨X, hX, p, p', hne, hp, hp'⟩ := exists_two_crossings h
  rcases hX with rfl | rfl
  · have key : ∀ p, IsStrictAt singleKinkStrip.link p → p = singleKink 0 := by
      rintro p ⟨a, ha, c, hc, hca⟩
      obtain ⟨h1, h2⟩ := singleKinkStrip.mem_strands ha
      obtain ⟨h3, h4⟩ := singleKinkStrip.mem_strands hc
      have hne : param a.2 ≠ param c.2 := fun e => hca (by
        obtain rfl : a = c := singleKinkStrip.ext_of_index (Prod.ext (Subsingleton.elim _ _) e)
        exact or_self_iff.1 (singleKinkStrip.link.over_total _ _ ha _ ha))
      rcases lt_or_gt_of_ne hne with h | h
      · rw [← h2, ((singleKink_eq_iff h).1 (h2.trans h4.symm)).1]
        rfl
      · rw [← h4, ((singleKink_eq_iff h).1 (h4.trans h2.symm)).1]
        rfl
    exact hne ((key p hp).trans (key p' hp').symm)
  · obtain ⟨a, ha, c, hc, hca⟩ := hp
    exact hca ⟨⟨p, hc, ha⟩, le_rfl⟩

open Classical in
/-- Where the strand has a crossing. -/
theorem isStrictAt_strip {P : StripPaths 1}
    (hP : ∀ t u, t < u → P.path 0 t = P.path 0 u → (t = 0 ∧ u = 1 / 2) ∨ (t = 1 ∧ u = 3 / 2))
    {p : ℂ} (h : IsStrictAt P.link p) : p = P.path 0 0 ∨ p = P.path 0 1 := by
  obtain ⟨a, ha, c, hc, hca⟩ := h
  obtain ⟨-, h2⟩ := P.mem_strands ha
  obtain ⟨-, h4⟩ := P.mem_strands hc
  rw [Subsingleton.elim (P.index a.1) 0] at h2
  rw [Subsingleton.elim (P.index c.1) 0] at h4
  have hne : param a.2 ≠ param c.2 := fun e => hca (by
    obtain rfl : a = c := P.ext_of_index (Prod.ext (Subsingleton.elim _ _) e)
    exact or_self_iff.1 (P.link.over_total _ _ ha _ ha))
  rcases lt_or_gt_of_ne hne with h | h
  · rcases hP _ _ h (h2.trans h4.symm) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [← h2, e] <;> simp
  · rcases hP _ _ h (h4.trans h2.symm) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [← h4, e] <;> simp

open Classical in
/-- The side of the third move has three crossings. -/
theorem exists_three_crossings {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ} {M : Set ℂ}
    {X Y : MulticurveLink 𝓘(ℝ, ℂ) M} (hm : IsReidemeisterThree o X Y) :
    ∃ f : Fin 3 → ℂ, Function.Injective f ∧ ∀ i, IsStrictAt X (f i) := by
  obtain ⟨e, h, he, -, -, hinj, hX, -⟩ := hm
  have hb : moveBump (1 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hb' : moveBump (-(1 / 2)) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hball : ∀ {z : ℂ}, |z.re| ≤ 1 / 2 → |z.im| ≤ 1 / 2 →
      z ∈ Metric.closedBall (0 : ℂ) 2 ∩ univ := fun {z} h1 h2 =>
    ⟨mem_closedBall_zero_iff.2
      ((Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)), mem_univ _⟩
  set s : Fin 3 → ℝ := ![0, 1 / 2, -(1 / 2)]
  set a : Fin 3 → Fin 3 := ![0, 0, 1]
  set b : Fin 3 → Fin 3 := ![1, 2, 2]
  have hz : ∀ i, threeStrands true (a i) (s i) ∈ Metric.closedBall (0 : ℂ) 2 ∩ univ ∧
      threeStrands true (a i) (s i) = threeStrands true (b i) (s i) := by
    intro i
    fin_cases i
    · exact ⟨hball (by norm_num [s, a, threeStrands]) (by norm_num [s, a, threeStrands]),
        by norm_num [s, a, b, threeStrands]⟩
    all_goals
      exact ⟨hball (by norm_num [s, a, threeStrands]) (by norm_num [s, a, threeStrands]),
        by norm_num [s, a, b, threeStrands, Complex.ext_iff, hb, hb', Fin.ext_iff]⟩
  have hab : ∀ i, a i ≠ b i := by decide
  refine ⟨fun i => e.symm (threeStrands true (a i) (s i)), fun i j hij => ?_, fun i =>
    exists_strict he hX (mem_univ _) (mem_univ _) (hz i).2 (hz i).1 fun h => hab i (hinj h)⟩
  have h := congrArg Complex.re
    (e.symm.injOn (he.2.2.1 (hz i).1) (he.2.2.1 (hz j).1) hij)
  rw [re_threeStrands, re_threeStrands] at h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [s] at h)

/-- A chart positive for the plane multiplies determinants by a positive number. -/
theorem det_carried_pos {R : Set ℂ} {e : PartialEquiv ℂ ℂ}
    (he : IsDiscChart PlanarDomain.planeOrientation R e) {z : ℂ} (hz : z ∈ e.target) :
    0 < (starRingEnd ℂ (StripPaths.carried e z 1) * StripPaths.carried e z Complex.I).im := by
  have h := (isPositivePair_plane_iff _ _ _).1 (he.2.2.2.2.2 z hz)
  rw [show ∀ a b : ℂ, (starRingEnd ℂ a * b).im = a.re * b.im - a.im * b.re from
    fun a b => by simp; ring]
  exact h

open Classical in
/-- Removing two kinks from the strand is a move only if they turn alike and are of opposite
writhe. -/
theorem kinks_of_move {P : StripPaths 1}
    (hP : ∀ t u, t < u → P.path 0 t = P.path 0 u → (t = 0 ∧ u = 1 / 2) ∨ (t = 1 ∧ u = 3 / 2))
    (hm : IsReidemeisterMove PlanarDomain.planeOrientation P.link axisStrip.link) :
    0 < turn P 0 (1 / 2) * turn P 1 (3 / 2) ∧
      (P.height 0 0 - P.height 0 (1 / 2)) * (P.height 0 1 - P.height 0 (3 / 2)) < 0 := by
  obtain ⟨X, Y, hXY, hmove⟩ := hm
  obtain ⟨rfl, rfl⟩ : X = P.link ∧ Y = axisStrip.link := by
    rcases hXY with h | ⟨rfl, -⟩
    · exact h
    · obtain ⟨p, -, -, ⟨a, ha, c, hc, hca⟩, -⟩ := exists_two_crossings_left hmove
      exact absurd ⟨⟨p, hc, ha⟩, le_rfl⟩ hca
  rcases hmove with h | h | h | h
  · exact kinks_of_first_move hP (fun e he z hz => det_carried_pos he hz) h
  · exact absurd h (not_isReidemeisterTwo_strip hP fun e he z hz => det_carried_pos he hz)
  · exact absurd h not_isMarkedReidemeisterTwo_strip
  · obtain ⟨f, hf, hs⟩ := exists_three_crossings h
    rcases isStrictAt_strip hP (hs 0) with a | a <;>
      rcases isStrictAt_strip hP (hs 1) with b | b <;>
        rcases isStrictAt_strip hP (hs 2) with c | c <;>
          first
            | exact absurd (hf (a.trans b.symm)) (by decide)
            | exact absurd (hf (a.trans c.symm)) (by decide)
            | exact absurd (hf (b.trans c.symm)) (by decide)

/-- **Kinks of equal writhe are no move**: two kinks curling one way may be removed exactly when
at one the earlier passage is higher and at the other the later one. -/
theorem isReidemeisterMove_kinkPair_iff (H : ℝ → ℝ) (hH0 : H 0 ≠ H (1 / 2))
    (hH1 : H 1 ≠ H (3 / 2)) :
    IsReidemeisterMove PlanarDomain.planeOrientation (kinkPairStrip H hH0 hH1).link
      axisStrip.link ↔ (H 0 - H (1 / 2)) * (H 1 - H (3 / 2)) < 0 :=
  ⟨fun h => (kinks_of_move (fun _ _ htu => (kinkPath_eq_iff htu).1) h).2,
    fun hh => isReidemeisterMove_one hH0 hH1 hh⟩

/-- **Kinks curling opposite ways are no move**, whatever the heights. -/
theorem not_isReidemeisterMove_mirror (H : ℝ → ℝ) (hH0 : H 0 ≠ H (1 / 2))
    (hH1 : H 1 ≠ H (3 / 2)) :
    ¬IsReidemeisterMove PlanarDomain.planeOrientation
      (twoKinkStrip mirrorPath contDiff_mirrorPath deriv_mirrorPath_ne_zero
        (fun _ => norm_mirrorPath_le) (fun _ => mirrorPath_far) mirrorPath_eq_iff
        mirror_turn_neg.ne H hH0 hH1).link axisStrip.link :=
  fun h => lt_asymm mirror_turn_neg
    (kinks_of_move (fun _ _ htu => (mirrorPath_eq_iff htu).1) h).1

/-- The three strands of the third move, across the strip. -/
def threeStrip (up : Bool) : StripPaths 3 where
  path := threeStrands up
  height i _ := (i : ℕ)
  smooth i := by
    have hb : ContDiff ℝ ∞ moveBump :=
      Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))
    unfold threeStrands
    split_ifs
    exacts [contDiff_mk contDiff_id contDiff_id, contDiff_mk contDiff_id contDiff_id.neg,
      contDiff_mk contDiff_id (contDiff_const.mul hb),
      contDiff_mk contDiff_id (contDiff_const.mul hb)]
  immersed i u h := by
    have := congrArg Complex.re h
    rw [(hasDerivAt_threeStrands up i u).deriv] at this
    simp at this
  strip i u := by rw [re_threeStrands]
  ends i u hu := by rw [re_threeStrands, hu]
  meet i j t u _ _ he hne := by
    obtain rfl : t = u := by simpa [re_threeStrands] using congrArg Complex.re he
    have hij : i ≠ j := fun h => hne (by rw [h])
    refine ⟨(threeStrands_meet up hij he).1, fun h => hij (Fin.ext (by simpa using h)), ?_⟩
    rw [(hasDerivAt_threeStrands up i t).deriv, (hasDerivAt_threeStrands up j t).deriv]
    simpa [add_neg_eq_zero] using (threeStrands_meet up hij he).2.symm
  two i j k t u v _ _ _ h1 h2 := by
    obtain rfl : t = u := by simpa [re_threeStrands] using congrArg Complex.re h1
    obtain rfl : t = v := by simpa [re_threeStrands] using congrArg Complex.re h2
    by_contra hc
    simp only [Prod.mk.injEq, and_true, not_or] at hc
    exact not_threeStrands_triple up hc.1 hc.2.1 hc.2.2 h1 h2

open Classical in
/-- **An example of the third move.** -/
theorem isReidemeisterMove_three :
    IsReidemeisterMove PlanarDomain.planeOrientation (threeStrip true).link
      (threeStrip false).link := by
  refine ⟨_, _, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inr ⟨stripChart, fun i => (i : ℕ),
    isDiscChart_stripChart, disjoint_left.2 fun z (hz : |z.re| < 3) hm => hz.ne hm,
    stripLink_agreeOff _ _ fun i u hu => ?_, fun i j h => Fin.ext (by simpa using h),
    stripLink_picture (threeStrip true), stripLink_picture (threeStrip false)⟩))⟩
  have h9 : 2 < u * u := by rw [← abs_mul_abs_self u, hu]; norm_num
  have hev : threeStrands true i =ᶠ[nhds u] threeStrands false i := by
    filter_upwards [(isOpen_lt continuous_const (continuous_id.mul continuous_id)).mem_nhds h9]
      with v hv
    have hb : moveBump v = 0 := Real.smoothTransition.zero_of_nonpos (by
      have : (2 : ℝ) < v * v := hv
      linarith)
    simp [threeStrands, hb]
  exact ⟨hev.self_of_nhds, hev.deriv_eq⟩

/-- The three strands across the strip at the heights `f`. -/
def threeStripAt (up : Bool) (f : Fin 3 → ℝ) (hf : Function.Injective f) : StripPaths 3 :=
  { threeStrip up with
    height := fun i _ => f i
    meet := fun i j t u ht hu he hne => by
      obtain ⟨h1, -, h3⟩ := (threeStrip up).meet i j t u ht hu he hne
      refine ⟨h1, fun h => ?_, h3⟩
      obtain rfl : i = j := hf h
      refine hne (Prod.ext rfl ?_)
      simpa [threeStrip, re_threeStrands] using congrArg Complex.re he }

/-- Two of the three strands meet once. -/
theorem threeStrands_meet_once (up : Bool) {i j : Fin 3} (hij : i ≠ j) {t t' : ℝ}
    (h : threeStrands up i t = threeStrands up j t)
    (h' : threeStrands up i t' = threeStrands up j t') : t = t' := by
  have e := congrArg Complex.im h
  have e' := congrArg Complex.im h'
  have hb : ∀ s : ℝ, 0 ≤ moveBump s ∧ moveBump s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hone : ∀ s : ℝ, |s| ≤ 1 → moveBump s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by nlinarith [abs_le.1 hs])
  fin_cases i <;> fin_cases j <;> cases up <;>
    first
    | exact absurd rfl hij
    | (simp [threeStrands] at e e'
       first
       | linarith
       | (rw [hone t (abs_le.2 ⟨by linarith [hb t], by linarith [hb t]⟩)] at e
          rw [hone t' (abs_le.2 ⟨by linarith [hb t'], by linarith [hb t']⟩)] at e'
          linarith))

open Classical in
/-- **The strands keep their order of heights in the third move**: pushed to the other side of the
crossing at the reversed heights they are no move. -/
theorem not_isReidemeisterMove_three_reversed {f g : Fin 3 → ℝ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hrev : ∀ i j, f i ≤ f j ↔ g j ≤ g i) (hid : ∀ i, f i = (i : ℕ))
    (up : Bool) :
    ¬IsReidemeisterMove PlanarDomain.planeOrientation (threeStripAt up f hf).link
      (threeStripAt (!up) g hg).link := by
  set R : Bool → Bool → StripPaths 3 := fun x first =>
    if first then threeStripAt x f hf else threeStripAt x g hg
  have hpath : ∀ x first k, (R x first).path k = threeStrands x k := fun x first k => by
    cases first <;> rfl
  have hre : ∀ x first k u, ((R x first).path k u).re = u := fun x first k u => by
    rw [hpath, re_threeStrands]
  have hslope : ∀ x first k l u, k ≠ l → (R x first).path k u = (R x first).path l u →
      deriv ((R x first).path k) u = ⟨1, crossSlope k⟩ := by
    intro x first k l u hkl h
    rw [hpath, hpath] at h
    have hu : |u| < 1 := by
      have e := congrArg Complex.im h
      have h0 : 0 ≤ moveBump u := Real.smoothTransition.nonneg _
      have h1 : moveBump u ≤ 1 := Real.smoothTransition.le_one _
      fin_cases k <;> fin_cases l <;> cases x <;>
        first
        | exact absurd rfl hkl
        | (simp [threeStrands] at e
           exact abs_lt.2 ⟨by linarith, by linarith⟩)
    have hev : moveBump =ᶠ[nhds u] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu] with v hv
      exact Real.smoothTransition.one_of_one_le
        (by nlinarith [abs_lt.1 (show |v| < 1 from hv)])
    rw [hpath, (hasDerivAt_threeStrands x k u).deriv]
    fin_cases k <;> simp [threeSlope, crossSlope, hev.deriv_eq, Complex.ext_iff]
  intro hm
  obtain ⟨X, Y, hXY, hmove⟩ := hm
  obtain ⟨x, y, first, rfl, rfl⟩ :
      ∃ x y first, X = (R x first).link ∧ Y = (R y (!first)).link := by
    rcases hXY with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨up, !up, true, h1, h2⟩
    · exact ⟨!up, up, false, h1, h2⟩
  have hD : ∀ e : PartialEquiv ℂ ℂ, IsDiscChart PlanarDomain.planeOrientation univ e →
      ∀ z ∈ e.target,
        0 < (starRingEnd ℂ (StripPaths.carried e z 1) * StripPaths.carried e z Complex.I).im :=
    fun e he z hz => det_carried_pos he hz
  rcases hmove with h | h | h | ⟨e, h, he, -, -, hinj, hX, hY⟩
  · exact not_isModifiedReidemeisterOne_graphs (hre x first) hD h
  · obtain ⟨k, l, t, t', hkl, htt, h1, h2, -⟩ := two_crossings_of_second_move (hre x first) hD h
    rw [hpath, hpath] at h1 h2
    exact htt (threeStrands_meet_once x hkl h1 h2)
  · exact not_isMarkedReidemeisterTwo_strip h
  · obtain ⟨a, ha, hoa, hsa⟩ := exists_order_of_third_move he (fun z hz => det_carried_pos he hz)
      hinj hX (hre x first) (f := if first then f else g)
      (fun k u => by cases first <;> rfl) (hslope x first)
    obtain ⟨b, hb, hob, hsb⟩ := exists_order_of_third_move he (fun z hz => det_carried_pos he hz)
      hinj hY (hre y (!first)) (f := if !first then f else g)
      (fun k u => by cases first <;> rfl) (hslope y (!first))
    have hle : ∀ i j, f i ≤ f j ↔ i ≤ j := fun i j => by rw [hid, hid, Nat.cast_le, Fin.le_def]
    have hab : ∀ i j, a j ≤ a i ↔ b i ≤ b j := by
      intro i j
      cases first <;> simp only [Bool.not_true, Bool.not_false, if_true, if_false,
        Bool.false_eq_true] at hoa hob
      · rw [← hle, ← hle, hrev (a j), ← hoa, ← hob]
      · rw [← hle, ← hle, ← hoa, hrev (b i), ← hob]
    nlinarith [turnSense_reversed ha hb hab, mul_pos hsa hsb, mul_self_nonneg (turnSense id)]

open Classical in
/-- Three strands pushed across a crossing with their order of heights reversed are no move. -/
theorem not_isReidemeisterMove_three_exchanged :
    ¬IsReidemeisterMove PlanarDomain.planeOrientation
      (threeStripAt true (fun i => (i : ℕ)) fun i j h => Fin.ext (by simpa using h)).link
      (threeStripAt false (fun i => -((i : ℕ) : ℝ)) fun i j h => Fin.ext (by simpa using h)).link :=
  not_isReidemeisterMove_three_reversed _ _ (fun _ _ => neg_le_neg_iff.symm) (fun _ => rfl) true

/-- The two strands of the second move, each on top at one crossing. -/
def claspStrip : StripPaths 2 where
  path i u := ⟨u, if i = 0 then 1 - 2 * moveBump u else 2 * moveBump u - 1⟩
  height i u := if i = 0 then u else -u
  smooth i := by
    have hb : ContDiff ℝ ∞ moveBump :=
      Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
      exact contDiff_mk contDiff_id (by simp; fun_prop)
  immersed i u h := by
    have hd : deriv (fun v : ℝ => planePath true (decide (i = 0)) v) u = 0 := by
      rw [← h]
      congr 1
      funext v
      fin_cases i <;> simp [planePath, bend, side, MoveModels.bump, moveBump]
    rw [deriv_planePath] at hd
    exact one_ne_zero (congrArg Complex.re hd)
  strip _ _ := Iff.rfl
  ends _ _ h := h
  meet i j t u _ _ he hne := by
    obtain rfl : t = u := congrArg Complex.re he
    have hij : i ≠ j := fun h => hne (by rw [h])
    have him := congrArg Complex.im he
    have hb : moveBump t = 1 / 2 := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at him; linarith)
    have hsq : t * t = 3 / 2 := Skein.sq_of_bump_eq_half hb
    have hd : ∀ k : Fin 2,
        deriv (fun v : ℝ => (⟨v, if k = 0 then 1 - 2 * moveBump v else 2 * moveBump v - 1⟩ : ℂ))
          t = ⟨1, (if k = 0 then 1 else -1) * (8 * t)⟩ := by
      intro k
      have hfun : (fun v : ℝ => (⟨v, if k = 0 then 1 - 2 * moveBump v else 2 * moveBump v - 1⟩ : ℂ))
          = planePath true (decide (k = 0)) := by
        funext v
        fin_cases k <;> simp [planePath, bend, side, MoveModels.bump, moveBump]
      have hb0 : bend true t = 0 := by
        show 1 - 2 * moveBump t = 0
        rw [hb]; norm_num
      rw [hfun, deriv_planePath, (deriv_bend hb0).2]
      fin_cases k <;> simp [side]
    refine ⟨abs_lt.2 ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
        (simp; intro h; nlinarith)
    · simp only [hd]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
        (simp; intro h; nlinarith)
  two i j k t u v _ _ _ h1 h2 := by
    obtain rfl : t = u := congrArg Complex.re h1
    obtain rfl : t = v := congrArg Complex.re h2
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- The two strands without a crossing. -/
def parallelStrip : StripPaths 2 where
  path i u := ⟨u, if i = 0 then 1 else -1⟩
  height i _ := if i = 0 then 1 else 0
  smooth _ := contDiff_mk contDiff_id contDiff_const
  immersed i u h := by
    rw [show (fun u : ℝ => (⟨u, if i = 0 then 1 else -1⟩ : ℂ)) = fun u : ℝ =>
      (u : ℂ) + ((if i = 0 then 1 else -1 : ℝ) : ℂ) * Complex.I by
        funext v; simp [Complex.ext_iff],
      (((hasDerivAt_id' u).ofReal_comp).add_const _).deriv] at h
    simp at h
  strip _ _ := Iff.rfl
  ends _ _ h := h
  meet i j t u _ _ he hne := absurd (Prod.ext (by
    have := congrArg Complex.im he
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at this)) (congrArg Complex.re he)) hne
  two i j _ t u _ _ _ _ h1 _ := Or.inl (Prod.ext (by
    have := congrArg Complex.im h1
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at this)) (congrArg Complex.re h1))

open Classical in
/-- **A clasp is not separated by a move**: the second move needs the same strand on top at both
crossings. -/
theorem not_isReidemeisterMove_clasp :
    ¬IsReidemeisterMove PlanarDomain.planeOrientation claspStrip.link parallelStrip.link := by
  intro hm
  have hpar : ∀ p, ¬IsStrictAt parallelStrip.link p := by
    rintro p ⟨a, ha, c, hc, hca⟩
    obtain rfl : a = c := by
      by_contra hne
      obtain ⟨-, h2⟩ := parallelStrip.mem_strands ha
      obtain ⟨-, h4⟩ := parallelStrip.mem_strands hc
      have him := congrArg Complex.im (h2.trans h4.symm)
      have hre := congrArg Complex.re (h2.trans h4.symm)
      refine hne (parallelStrip.ext_of_index (Prod.ext ?_ hre))
      revert him
      generalize parallelStrip.index a.1 = i
      generalize parallelStrip.index c.1 = j
      fin_cases i <;> fin_cases j <;> norm_num [parallelStrip]
    exact hca (or_self_iff.1 (parallelStrip.link.over_total _ _ ha _ ha))
  obtain ⟨X, Y, hXY, hmove⟩ := hm
  obtain ⟨rfl, rfl⟩ : X = claspStrip.link ∧ Y = parallelStrip.link := by
    rcases hXY with h | ⟨rfl, -⟩
    · exact h
    · obtain ⟨p, -, -, hp, -⟩ := exists_two_crossings_left hmove
      exact absurd hp (hpar p)
  -- the crossings are at the parameters with square `3 / 2`, strand `0` on top at the positive
  have hsq : ∀ {i j : Fin 2} {t : ℝ}, i ≠ j → claspStrip.path i t = claspStrip.path j t →
      t * t = 3 / 2 := by
    intro i j t hij h
    have him := congrArg Complex.im h
    refine Skein.sq_of_bump_eq_half ?_
    show moveBump t = 1 / 2
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (simp [claspStrip] at him; linarith)
  have hD : ∀ e : PartialEquiv ℂ ℂ, IsDiscChart PlanarDomain.planeOrientation univ e →
      ∀ z ∈ e.target,
        0 < (starRingEnd ℂ (StripPaths.carried e z 1) * StripPaths.carried e z Complex.I).im :=
    fun e he z hz => det_carried_pos he hz
  rcases hmove with h | h | h | h
  · exact not_isModifiedReidemeisterOne_graphs (fun _ _ => rfl) hD h
  · obtain ⟨k, l, t, t', hkl, htt, h1, h2, l1, l2⟩ :=
      two_crossings_of_second_move (fun _ _ => rfl) hD h
    have e : t = -t' := ((mul_self_eq_mul_self_iff.1
      ((hsq hkl h1).trans (hsq hkl h2).symm))).resolve_left htt
    subst e
    fin_cases k <;> fin_cases l <;> first | exact hkl rfl |
      (simp [claspStrip] at l1 l2; linarith)
  · exact not_isMarkedReidemeisterTwo_strip h
  · obtain ⟨f, hf, hs⟩ := exists_three_crossings h
    have key : ∀ i, (f i).re * (f i).re = 3 / 2 ∧ (f i).im = 0 := by
      intro i
      obtain ⟨a, ha, c, hc, hca⟩ := hs i
      obtain ⟨-, h2⟩ := claspStrip.mem_strands ha
      obtain ⟨-, h4⟩ := claspStrip.mem_strands hc
      have hre : param a.2 = param c.2 := congrArg Complex.re (h2.trans h4.symm)
      have hne : claspStrip.index a.1 ≠ claspStrip.index c.1 := fun e => hca (by
        obtain rfl : a = c := claspStrip.ext_of_index (Prod.ext e hre)
        exact or_self_iff.1 (claspStrip.link.over_total _ _ ha _ ha))
      rw [← hre] at h4
      have hq := hsq hne (h2.trans h4.symm)
      refine ⟨by rw [← h2]; exact hq, ?_⟩
      have him := congrArg Complex.im (h2.trans h4.symm)
      rw [← h2]
      revert him hne
      generalize claspStrip.index a.1 = i
      generalize claspStrip.index c.1 = j
      fin_cases i <;> fin_cases j <;> simp [claspStrip] <;> intro him <;> linarith
    have h01 : ∀ i j, i ≠ j → (f i).re = -(f j).re := fun i j hij =>
      (mul_self_eq_mul_self_iff.1 ((key i).1.trans (key j).1.symm)).resolve_left fun e =>
        hij (hf (Complex.ext e ((key i).2.trans (key j).2.symm)))
    nlinarith [h01 0 1 (by decide), h01 1 2 (by decide), h01 0 2 (by decide), (key 0).1]

/-- **Nothing changes outside the disc**: a move keeps the marked points which the link
reaches. -/
theorem mem_carrier_iff_of_move {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ} {M : Set ℂ}
    {L L' : MulticurveLink 𝓘(ℝ, ℂ) M} (h : IsReidemeisterMove o L L') {p : ℂ} (hp : p ∈ M) :
    p ∈ L.carrier ↔ p ∈ L'.carrier := by
  classical
  have key : ∀ {X Y : MulticurveLink 𝓘(ℝ, ℂ) M},
      IsModifiedReidemeisterOne o X Y ∨ IsReidemeisterTwo o X Y ∨
        IsMarkedReidemeisterTwo o X Y ∨ IsReidemeisterThree o X Y →
      (p ∈ X.carrier ↔ p ∈ Y.carrier) := by
    have hout : ∀ {X Y : MulticurveLink 𝓘(ℝ, ℂ) M} {U : Set ℂ},
        p ∉ U → X.AgreeOff Y U → (p ∈ X.carrier ↔ p ∈ Y.carrier) := by
      intro X Y U hU h
      have := Set.ext_iff.1 h.1 p
      simpa [hU] using this
    rintro X Y (⟨e, _, _, -, hd, hag, -⟩ | ⟨e, -, hd, hag, -⟩ |
      ⟨e, k, d, h, he, hM, hag, -, -, -, hX, hY⟩ | ⟨e, _, -, hd, hag, -⟩)
    · exact hout (fun h => disjoint_left.1 hd h hp) hag
    · exact hout (fun h => disjoint_left.1 hd h hp) hag
    · by_cases hpe : p ∈ e.source
      · obtain rfl : p = e.symm 0 := by
          have := (Set.ext_iff.1 hM p).1 ⟨hpe, hp⟩
          exact this
        have h0 : (0 : ℂ) ∈ e.target := he.2.2.1 ⟨by simp, by simp⟩
        have hmem : ∀ {Z : MulticurveLink 𝓘(ℝ, ℂ) M} {b : Bool},
            Z.HasPicture e (fun _ => Ici 0) (markedStrands b d) (fun i _ => h i) →
            e.symm 0 ∈ Z.carrier := by
          intro Z b hZ
          have hz : markedStrands b d (Fin.castAdd k 0) 0 = 0 := by
            simp [markedStrands, Complex.ext_iff]
          obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ : (0 : ℂ) ∈ e '' (Z.carrier ∩ e.source) := by
            rw [hZ.1]
            exact ⟨mem_iUnion.2 ⟨_, 0, mem_Ici.2 le_rfl, hz⟩, h0⟩
          rw [← hz3, e.left_inv hz2]
          exact hz1
        exact iff_of_true (hmem hX) (hmem hY)
      · exact hout hpe hag
    · exact hout (fun h => disjoint_left.1 hd h hp) hag
  obtain ⟨X, Y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hm⟩ := h
  exacts [key hm, (key hm).symm]

open Classical in
/-- **A change outside the disc is not a move**: the third move is none when the result lacks
the strands. -/
theorem not_isReidemeisterMove_empty (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    ¬IsReidemeisterMove o (threeStrip true).link
      (ofSimple 0 SimpleMulticurveClassSanity.isSimpleMulticurve_zero) := by
  intro h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hp : ((threeStrip true).arc 0).toFun 0 ∈ stripMarked :=
    ((threeStrip true).arc 0).2.2.2.2.2.1 rfl |>.1
  have := (mem_carrier_iff_of_move h hp).1
    (mem_iUnion₂.2 ⟨_, (threeStrip true).arc_mem 0, 0, rfl⟩)
  simp [MulticurveLink.carrier, ofSimple] at this

end Strip

end

end Skein.MulticurveLinkMovesSanity
