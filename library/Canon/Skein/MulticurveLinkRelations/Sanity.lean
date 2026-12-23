import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.Skein.CrossedRoundArc
import Canon.Lemmas.Skein.PlaneCrossing
import Canon.Lemmas.Skein.HalfPlaneArcs
import Canon.Lemmas.Skein.Stated.TwoStrands
import Canon.Skein.MulticurveLinkRelations
import Canon.Skein.SimpleMulticurveClass.Sanity
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests for the skein relations of links given by multicurves

* The points of a link are those of its strands.
* A crossing in the plane between four marked points, with the two resolutions.
* The resolutions cannot be exchanged: the `A`-resolution is fixed by the orientation.
* Two ends at a boundary point of the half-plane: the clockwise end on top gives `q ^ (1 / 2)`
  and the counterclockwise one on top `q ^ (-1 / 2)`, and no other exponent.
* A round circle is an unknot that may be removed, unless it surrounds a marked point; a round
  arc at a marked point is a free contractible arc, unless another curve crosses it.
* Over `ℤ[q ^ (1 / 2), q ^ (-1 / 2)]` the empty link is not killed, on any marked surface and so
  on the square with marked points on its sides; a crossing does not resolve with one coefficient
  twice, and an unknot is not worth `+(q ^ 2 + q ^ (-2))`.
-/

namespace Skein.MulticurveLinkRelationsSanity

open Set
open scoped Manifold ContDiff

open HomotopicMulticurves MulticurveLink CrossingModel SurfaceDiagram MullerSkein

noncomputable section

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

open Classical in
/-- The points of a link are the points of its strands: an arc has none beyond its two ends, since
outside `[0, 1]` its parametrisation is constant. -/
theorem mem_carrier_iff {L : MulticurveLink I M} {p : S} :
    p ∈ L.carrier ↔ (multicurveStrands L.curves p).Nonempty := by
  refine ⟨fun hp => ?_, fun ⟨a, _, ha⟩ => mem_iUnion₂.2 ⟨_, Multiset.coe_mem, a.2, ha⟩⟩
  obtain ⟨c, hc, t, rfl⟩ := mem_iUnion₂.1 hp
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ MarkedCurve.params c.loop, c.toFun s = c.toFun t := by
    unfold MarkedCurve.params
    cases hl : c.loop
    · exact ⟨projIcc 0 1 zero_le_one t, (projIcc 0 1 zero_le_one t).2, (c.2.2.1 hl t).symm⟩
    · exact ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
        (congrArg (fun r => c.toFun (t - r)) (mul_one (⌊t⌋ : ℝ))).symm.trans
          ((c.2.1 hl).sub_int_mul_eq ⌊t⌋)⟩
  exact ⟨(⟨c, ⟨0, Multiset.count_pos.2 hc⟩⟩, s), hs, hst⟩

open Classical in
/-- A direction at a point belongs to one strand. -/
theorem hasDirection_unique {L : MulticurveLink I M} {p : S} {v : E}
    {a b : L.curves × ℝ} (ha : L.HasDirection p a v) (hb : L.HasDirection p b v) : a = b := by
  obtain ⟨ha, hv, ha'⟩ := ha
  obtain ⟨hb, -, hb'⟩ := hb
  by_contra hne
  obtain ⟨h1, h2⟩ := (L.transverse p).1 a ha b hb hne
  by_cases hp : p ∈ M
  · exact h1 hp ((ha'.resolve_right fun h => h.1 hp).symm.trans
      (hb'.resolve_right fun h => h.1 hp) fun h => absurd h hv)
  · refine h2 hp ?_
    have key : ∀ {x : E}, (SameRay ℝ v x ∨ (p ∉ M ∧ SameRay ℝ v (-x))) → x ≠ 0 →
        Submodule.span ℝ {v} = Submodule.span ℝ {x} := by
      intro x hx hx0
      rcases hx with h | ⟨-, h⟩
      · obtain ⟨r, hr, rfl⟩ := h.exists_pos_left hv hx0
        exact (Submodule.span_singleton_smul_eq hr.ne'.isUnit v).symm
      · obtain ⟨r, hr, e⟩ := h.exists_pos_left hv (neg_ne_zero.2 hx0)
        rw [neg_eq_iff_eq_neg.1 e.symm, ← neg_smul]
        exact (Submodule.span_singleton_smul_eq (neg_ne_zero.2 hr.ne').isUnit v).symm
    have hne0 : ∀ x : L.curves × ℝ, x ∈ multicurveStrands L.curves p →
        x.1.1.outward x.2 ≠ 0 := by
      intro x hx h0
      have hx1 : x.2 ∈ MarkedCurve.domain x.1.1.loop := by
        have := hx.1
        unfold MarkedCurve.params at this
        unfold MarkedCurve.domain
        cases hl : x.1.1.loop <;> simp_all
      refine x.1.1.2.2.2.2.1 x.2 hx1 (ContinuousLinearMap.ext_ring ?_)
      have key : ∀ w : E, -w = 0 → w = 0 := fun w h => neg_eq_zero.1 h
      by_cases h2 : x.2 = 1
      · exact key _ ((if_pos h2).symm.trans h0)
      · exact (if_neg h2).symm.trans h0
    exact (key ha' (hne0 a ha)).symm.trans (key hb' (hne0 b hb))

open Classical in
/-- Two directions are at or above each other as their strands are. -/
theorem above_iff {L : MulticurveLink I M} {p : S} {v w : E} {a b : L.curves × ℝ}
    (ha : L.HasDirection p a v) (hb : L.HasDirection p b w) :
    L.Above p v w ↔ L.Over a b := by
  refine ⟨fun ⟨a', b', ha', hb', h⟩ => ?_, fun h => ⟨a, b, ha, hb, h⟩⟩
  rwa [hasDirection_unique ha ha', hasDirection_unique hb hb']

end General

section Plane

attribute [local instance] Complex.finrank_real_complex_fact

/-- A pair of vectors of the plane is positive exactly when its determinant is. -/
theorem isPositivePair_plane_iff (z a b : ℂ) :
    IsQuantumBracelet.IsPositivePair (PlanarDomain.planeOrientation.toFun z) a b ↔
      0 < a.re * b.im - a.im * b.re := by
  have key : ∀ (n : ℕ) (hn : 2 = n), IsQuantumBracelet.IsPositivePair
      (Complex.basisOneI.reindex (finCongr hn)).orientation a b ↔
        0 < a.re * b.im - a.im * b.re := by
    intro n hn
    subst hn
    have hdet : ∀ f : Fin 2 → ℂ,
        Complex.basisOneI.det f = (f 0).re * (f 1).im - (f 0).im * (f 1).re := fun f => by
      rw [PlanarDomain.basisOneI_det]; simp; ring
    simp only [finCongr_refl, Module.Basis.reindex_refl]
    constructor
    · rintro ⟨e, β, hw, rfl, rfl⟩
      obtain rfl : e = OrderIso.refl (Fin 2) := Subsingleton.elim _ _
      have h := (Module.Basis.orientation_eq_iff_det_pos Complex.basisOneI β).1 hw.symm
      rw [hdet] at h
      exact h
    · intro h
      have hli : LinearIndependent ℝ ![a, b] :=
        ((Module.Basis.is_basis_iff_det Complex.basisOneI).2
          (isUnit_iff_ne_zero.2 (by rw [hdet]; simpa using h.ne'))).1
      refine ⟨OrderIso.refl _, basisOfLinearIndependentOfCardEqFinrank hli
        (by simp [Complex.finrank_real_complex]), ?_, by simp, by simp⟩
      rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos, hdet]
      simpa using h
  rw [PlanarDomain.planeOrientation_toFun]
  exact key _ _

/-- The open disc of radius `3`, in the coordinate of the plane. -/
def ballChart : PartialEquiv ℂ ℂ :=
  PartialEquiv.ofSet (Metric.ball 0 3)

/-- The differential of the inverse of that coordinate is the identity. -/
theorem mfderivWithin_ballChart {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 3) (v : ℂ) :
    mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ballChart.symm ballChart.target z v = v := by
  show mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id (Metric.ball (0 : ℂ) 3) z v = v
  rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_isOpen Metric.isOpen_ball hz, fderiv_id]
  rfl

/-- It is a positive disc chart. -/
theorem isDiscChart_ballChart :
    IsDiscChart PlanarDomain.planeOrientation univ ballChart := by
  refine ⟨Metric.isOpen_ball, ⟨_, Metric.isOpen_ball, (univ_inter _).symm⟩,
    inter_subset_left.trans (Metric.closedBall_subset_ball (by norm_num)),
    contMDiffOn_id, contMDiffOn_id, fun z hz => ?_⟩
  rw [mfderivWithin_ballChart hz, mfderivWithin_ballChart hz, isPositivePair_plane_iff]
  simp

/-- A point `u` of a path inside the disc is the point of its arc at the parameter `(u + 3) / 6`,
where the arc leaves along the velocity of the path. -/
theorem param_inside {u : ℝ} (hu : |u| < 3) :
    (u + 3) / 6 ∈ Ioo (0 : ℝ) 1 ∧ param ((u + 3) / 6) = u := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  unfold param
  ring

open Classical in
/-- A link of arcs along two paths is, inside the disc, the picture of the two paths. -/
theorem hasPicture_ball {L : MulticurveLink 𝓘(ℝ, ℂ) marked}
    (cs : Fin 2 → MarkedCurve 𝓘(ℝ, ℂ) ℂ marked) (f : Fin 2 → ℝ → ℂ) (h : Fin 2 → ℝ)
    (hl : ∀ i, (cs i).loop = false)
    (happly : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (cs i).toFun t = f i (param t))
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hne : ∀ i u, deriv (f i) u ≠ 0)
    (hnorm : ∀ i u, ‖f i u‖ < 3 ↔ |u| < 3)
    (hmem : ∀ i, cs i ∈ L.curves) (hcov : ∀ c ∈ L.curves, ∃ i, c = cs i)
    (hover : ∀ i j t u, f i t = f j u → |t| < 3 → |u| < 3 → ∀ a b : L.curves × ℝ,
      a.1.1 = cs i → b.1.1 = cs j → a.2 = (t + 3) / 6 → b.2 = (u + 3) / 6 →
        (L.Over a b ↔ h j ≤ h i)) :
    L.HasPicture ballChart (fun _ => univ) f (fun i _ => h i) := by
  refine ⟨?_, fun i j t _ u _ he ht => ?_⟩
  · show id '' (L.carrier ∩ Metric.ball 0 3) = (⋃ i, f i '' univ) ∩ Metric.ball 0 3
    rw [image_id]
    ext z
    simp only [MulticurveLink.carrier, mem_inter_iff, mem_iUnion, mem_image, mem_univ, true_and,
      mem_ball_zero_iff]
    refine and_congr_left fun hz => ⟨?_, ?_⟩
    · rintro ⟨c, hc, hzc⟩
      obtain ⟨i, rfl⟩ := hcov c hc
      rw [PlaneMarkedCurve.range_toFun_of_arc_eq (hl i) (happly i)] at hzc
      obtain ⟨t, -, rfl⟩ := hzc
      exact ⟨i, param t, rfl⟩
    · rintro ⟨i, u, rfl⟩
      obtain ⟨h1, h2⟩ := param_inside ((hnorm i u).1 hz)
      exact ⟨cs i, hmem i, _, (happly i _ (Ioo_subset_Icc_self h1)).trans (by rw [h2])⟩
  · have hz : f i t ∈ Metric.ball (0 : ℂ) 3 := ht
    have ht3 := (hnorm i t).1 (mem_ball_zero_iff.1 hz)
    have hu3 := (hnorm j u).1 (mem_ball_zero_iff.1 (he ▸ hz))
    suffices key : L.Above (f i t) (deriv (f i) t) (deriv (f j) u) ↔ h j ≤ h i by
      exact (iff_of_eq (congrArg₂ (L.Above (f i t))
        ((mfderivWithin_ballChart hz _).trans (congrFun (derivWithin_univ (f := f i)) t))
        ((mfderivWithin_ballChart hz _).trans
          (congrFun (derivWithin_univ (f := f j)) u)))).trans key
    have hdir : ∀ k s, |s| < 3 → f k s = f i t → ∃ a : L.curves × ℝ, a.1.1 = cs k ∧
        a.2 = (s + 3) / 6 ∧ L.HasDirection (f i t) a (deriv (f k) s) := by
      intro k s hs hks
      obtain ⟨h1, h2⟩ := param_inside hs
      obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq (hmem k)
      refine ⟨(x, (s + 3) / 6), hx, rfl, ⟨?_, ?_⟩, hne k s, Or.inl ?_⟩
      · rw [hx, hl k]; exact Ioo_subset_Icc_self h1
      · rw [hx, happly k _ (Ioo_subset_Icc_self h1), h2, hks]
      · rw [hx, outward_of_path (hl k) (happly k) (hf k) (Ioo_subset_Icc_self h1), h2,
          if_neg h1.2.ne]
        exact SameRay.sameRay_pos_smul_right _ (by norm_num)
    obtain ⟨a, ha, ha2, had⟩ := hdir i t ht3 rfl
    obtain ⟨b, hb, hb2, hbd⟩ := hdir j u hu3 he.symm
    rw [above_iff had hbd]
    exact hover i j t u he ht3 hu3 a b ha hb ha2 hb2

/-- The velocity of a path which is linear near `u`. -/
theorem deriv_of_linear_near {f : ℝ → ℂ} {u : ℝ} {w : ℂ}
    (h : f =ᶠ[nhds u] fun v => v • w) : deriv f u = w := by
  rw [h.deriv_eq]
  simpa using ((hasDerivAt_id u).smul_const w).deriv

/-- Near the marked points the paths are straight, towards the centre. -/
theorem deriv_ends (isA : Bool) (τ : ℝ) {u : ℝ} (hu : u = 3 ∨ u = -3) :
    deriv (resPath isA τ) u = u⁻¹ • resPath isA τ u := by
  have hu0 : u ≠ 0 := by rcases hu with rfl | rfl <;> norm_num
  refine deriv_of_linear_near ?_
  have h2 : ∀ᶠ v in nhds u, 2 ≤ v * v ∧ |v| = v / u * |u| := by
    rcases hu with rfl | rfl
    · filter_upwards [Ioi_mem_nhds (show (2 : ℝ) < 3 by norm_num)] with v (hv : 2 < v)
      refine ⟨by nlinarith, ?_⟩
      rw [abs_of_pos (by linarith : 0 < v), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      ring
    · filter_upwards [Iio_mem_nhds (show (-3 : ℝ) < -2 by norm_num)] with v (hv : v < -2)
      refine ⟨by nlinarith, ?_⟩
      rw [abs_of_neg (by linarith : v < 0), abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      ring
  filter_upwards [h2] with v hv
  have h3 : roundedAbs u = |u| := roundedAbs_eq_abs (by rcases hu with rfl | rfl <;> norm_num)
  simp only [resPath, roundedAbs_eq_abs hv.1, h3, hv.2]
  cases isA <;> apply Complex.ext <;> simp <;> field_simp

/-- The same for a segment. -/
theorem deriv_axisPath_ends (b : Bool) {u : ℝ} (hu : u ≠ 0) :
    deriv (axisPath b) u = u⁻¹ • axisPath b u := by
  refine deriv_of_linear_near (Filter.Eventually.of_forall fun v => ?_)
  cases b <;> simp [axisPath, Complex.ext_iff, hu]

open Classical in
/-- A link of arcs which reach each marked point and leave it towards the centre, and are
otherwise inside the disc. -/
structure IsRadial (L : MulticurveLink 𝓘(ℝ, ℂ) marked) : Prop where
  /-- Outside the disc the link has the marked points only. -/
  carrier_eq : L.carrier \ Metric.ball 0 3 = marked
  /-- At a marked point the strands leave towards the centre. -/
  outward_eq : ∀ p ∈ marked, ∀ a ∈ multicurveStrands L.curves p,
    a.1.1.outward a.2 = (-2 : ℝ) • p

open Classical in
/-- Two such links agree outside the disc. -/
theorem IsRadial.agreeOff {L L' : MulticurveLink 𝓘(ℝ, ℂ) marked} (hL : IsRadial L)
    (hL' : IsRadial L') : L.AgreeOff L' (Metric.ball 0 3) := by
  refine ⟨hL.carrier_eq.trans hL'.carrier_eq.symm, fun p hp v w => ?_⟩
  have key : ∀ {L L' : MulticurveLink 𝓘(ℝ, ℂ) marked}, IsRadial L → IsRadial L' →
      L.Above p v w → L'.Above p v w := by
    intro L L' hL hL' ⟨a, b, ⟨ha, hv, ha'⟩, ⟨hb, hw, hb'⟩, _⟩
    have hpM : p ∈ marked := hL.carrier_eq ▸ ⟨mem_iUnion₂.2 ⟨_, Multiset.coe_mem, a.2, ha.2⟩, hp⟩
    obtain ⟨c, hc, t, ht⟩ := mem_iUnion₂.1 (hL'.carrier_eq.symm ▸ hpM : p ∈ L'.carrier \ _).1
    obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq hc
    have hl : c.loop = false := by
      by_contra h
      exact c.2.2.2.2.2.2 t (Or.inl (Bool.not_eq_false _ ▸ h : c.loop = true))
        (show c.toFun t ∈ marked from ht.symm ▸ hpM)
    have hx' : (x, (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) ∈ multicurveStrands L'.curves p := by
      refine ⟨?_, ?_⟩
      · rw [hx, hl]; exact (projIcc (0 : ℝ) 1 zero_le_one t).2
      · rw [hx]; exact (c.2.2.1 hl t).symm.trans ht
    have e1 := hL'.outward_eq p hpM _ hx'
    have e2 := hL.outward_eq p hpM a ha
    have e3 := hL.outward_eq p hpM b hb
    refine (above_iff ⟨hx', hv, Or.inl ?_⟩ ⟨hx', hw, Or.inl ?_⟩).2
      (or_self_iff.1 (L'.over_total p _ hx' _ hx'))
    · rw [e1, ← e2]; exact ha'.resolve_right fun h => h.1 hpM
    · rw [e1, ← e3]; exact hb'.resolve_right fun h => h.1 hpM
  exact ⟨key hL hL', key hL' hL⟩

open Classical in
/-- A link of two arcs along paths which are straight near their ends is radial. -/
theorem isRadial_of_paths {L : MulticurveLink 𝓘(ℝ, ℂ) marked}
    (cs : Fin 2 → MarkedCurve 𝓘(ℝ, ℂ) ℂ marked) (f : Fin 2 → ℝ → ℂ)
    (hl : ∀ i, (cs i).loop = false)
    (happly : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (cs i).toFun t = f i (param t))
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hnorm : ∀ i u, ‖f i u‖ < 3 ↔ |u| < 3)
    (hends : ∀ i u, u = 3 ∨ u = -3 → deriv (f i) u = u⁻¹ • f i u)
    (hall : ∀ p ∈ marked, ∃ i u, (u = 3 ∨ u = -3) ∧ f i u = p)
    (hmem : ∀ i, cs i ∈ L.curves) (hcov : ∀ c ∈ L.curves, ∃ i, c = cs i) : IsRadial L := by
  have hend : ∀ i t, t ∈ Icc (0 : ℝ) 1 → 3 ≤ ‖f i (param t)‖ → t = 0 ∨ t = 1 := by
    intro i t ht h
    by_contra hne
    rw [not_or] at hne
    have := (hnorm i (param t)).2 (abs_lt.2
      ⟨by unfold param; linarith [lt_of_le_of_ne ht.1 (Ne.symm hne.1)],
        by unfold param; linarith [lt_of_le_of_ne ht.2 hne.2]⟩)
    linarith
  refine ⟨?_, fun p hp a ha => ?_⟩
  · ext z
    simp only [MulticurveLink.carrier, mem_sdiff, mem_iUnion, mem_ball_zero_iff]
    constructor
    · rintro ⟨⟨c, hc, hzc⟩, hz⟩
      obtain ⟨i, rfl⟩ := hcov c hc
      rw [PlaneMarkedCurve.range_toFun_of_arc_eq (hl i) (happly i)] at hzc
      obtain ⟨t, ht, rfl⟩ := hzc
      show f i (param t) ∈ marked
      rw [← happly i t ht]
      rcases hend i t ht (not_lt.1 hz) with rfl | rfl
      · exact ((cs i).2.2.2.2.2.1 (hl i)).1
      · exact ((cs i).2.2.2.2.2.1 (hl i)).2
    · intro hz
      obtain ⟨i, u, hu, rfl⟩ := hall z hz
      refine ⟨⟨cs i, hmem i, (u + 3) / 6, ?_⟩, (norm_of_mem_marked hz).symm ▸ lt_irrefl _⟩
      rw [happly i _ (by rcases hu with rfl | rfl <;> norm_num)]
      unfold param
      ring_nf
  · obtain ⟨i, hi⟩ := hcov _ (Multiset.coe_mem (x := a.1))
    have ha1 := ha.1
    have ha2 := ha.2
    rw [hi] at ha1 ha2 ⊢
    rw [hl i] at ha1
    rw [happly i _ ha1] at ha2
    subst ha2
    rcases hend i _ ha1 (norm_of_mem_marked hp).ge with h | h <;>
      rw [h, outward_of_path (hl i) (happly i) (hf i) (by norm_num),
        hends i _ (by norm_num [param]), smul_smul] <;>
      congr 1 <;> norm_num [param]

/-- The two curves of `crossLink`, the upper one first. -/
def crossCurves (i : Fin 2) : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked :=
  if i = 0 then lineArc true else lineArc false

/-- The two curves of a resolution, the side `τ = 1` first. -/
def resCurves (isA : Bool) (i : Fin 2) : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked :=
  if i = 0 then resArc isA 1 (Or.inl rfl) else resArc isA (-1) (Or.inr rfl)

/-- The paths of a resolution. -/
def resPaths (isA : Bool) (i : Fin 2) : ℝ → ℂ :=
  if i = 0 then resPath isA 1 else resPath isA (-1)

/-- The paths of the local pictures are those of the model. -/
theorem resolution_eq : resolutionA = resPaths true ∧ resolutionB = resPaths false ∧
    crossingPath = fun i => axisPath (decide (i = 0)) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i t <;> fin_cases i <;>
    simp [resolutionA, resolutionB, crossingPath, resPaths, resPath, axisPath, sub_eq_add_neg]

/-- The picture and the ends of the link on the segments. -/
theorem crossLink_picture :
    crossLink.HasPicture ballChart (fun _ => univ) crossingPath
      (fun i _ => if i = 0 then 1 else 0) ∧ IsRadial crossLink := by
  classical
  rw [resolution_eq.2.2]
  have happly : ∀ i : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1,
      (crossCurves i).toFun t = axisPath (decide (i = 0)) (param t) := by
    intro i t ht
    fin_cases i <;> simp [crossCurves, lineArc_apply ht]
  have hmem : ∀ i, crossCurves i ∈ crossLink.curves := fun i => by
    fin_cases i <;> simp [crossCurves, crossLink]
  have hcov : ∀ c ∈ crossLink.curves, ∃ i, c = crossCurves i := by
    intro c hc
    rcases Multiset.mem_cons.1 (show c ∈ lineArc true ::ₘ {lineArc false} from hc) with h | h
    · exact ⟨0, by simp [crossCurves, h]⟩
    · exact ⟨1, by simp [crossCurves, Multiset.mem_singleton.1 h]⟩
  have hl : ∀ i, (crossCurves i).loop = false := fun i => by fin_cases i <;> rfl
  have hnorm : ∀ (i : Fin 2) u, ‖axisPath (decide (i = 0)) u‖ < 3 ↔ |u| < 3 := fun i u => by
    rw [norm_axisPath]
  refine ⟨hasPicture_ball crossCurves _ (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) hl happly
      (fun _ => contDiff_axisPath _) (fun i u => ?_) hnorm hmem hcov ?_,
    isRadial_of_paths crossCurves _ hl happly (fun _ => contDiff_axisPath _) hnorm
      (fun i u hu => deriv_axisPath_ends _ (by rcases hu with rfl | rfl <;> norm_num)) ?_
      hmem hcov⟩
  · rw [deriv_axisPath]; split_ifs <;> simp
  · intro i j t u he ht hu a b ha hb ha2 hb2
    have hst : ∀ {x : crossLink.curves × ℝ} {k : Fin 2} {s : ℝ}, x.1.1 = crossCurves k → |s| < 3 →
        x.2 = (s + 3) / 6 →
        x ∈ multicurveStrands crossLink.curves (axisPath (decide (k = 0)) s) := by
      intro x k s hx hs hx2
      obtain ⟨h1, h2⟩ := param_inside hs
      refine ⟨?_, ?_⟩
      · rw [hx, hl k, hx2]; exact Ioo_subset_Icc_self h1
      · rw [hx, hx2, happly k _ (Ioo_subset_Icc_self h1), h2]
    have hp : ∃ p, a ∈ multicurveStrands crossLink.curves p ∧
        b ∈ multicurveStrands crossLink.curves p := ⟨_, hst ha ht ha2, he ▸ hst hb hu hb2⟩
    show _ ∧ (b.1.1 = lineArc true → a.1.1 = lineArc true) ↔ _
    rw [ha, hb]
    refine (and_iff_right hp).trans ?_
    fin_cases i <;> fin_cases j <;> simp [crossCurves, lineArc_ne.symm]
  · intro p hp
    simp only [marked, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨0, 3, Or.inl rfl, by simp [axisPath, Complex.ext_iff]⟩
    · exact ⟨0, -3, Or.inr rfl, by simp [axisPath, Complex.ext_iff]⟩
    · exact ⟨1, 3, Or.inl rfl, by simp [axisPath, Complex.ext_iff]⟩
    · exact ⟨1, -3, Or.inr rfl, by simp [axisPath, Complex.ext_iff]⟩

/-- **Over is higher.** The link on the segments is the picture of the crossing in which the
first axis has the greater height. -/
theorem crossLink_hasPicture :
    crossLink.HasPicture ballChart (fun _ => univ) crossingPath
      (fun i _ => if i = 0 then 1 else 0) :=
  crossLink_picture.1

/-- The picture and the ends of a resolution. -/
theorem resLink_picture (isA : Bool) :
    (resLink isA).HasPicture ballChart (fun _ => univ) (resPaths isA) (fun _ _ => 0) ∧
      IsRadial (resLink isA) := by
  classical
  have happly : ∀ i : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1,
      (resCurves isA i).toFun t = resPaths isA i (param t) := by
    intro i t ht
    fin_cases i <;> simp [resCurves, resPaths, resArc_apply ht]
  have hmem : ∀ i, resCurves isA i ∈ (resLink isA).curves := fun i => by
    fin_cases i <;> simp [resCurves, resLink]
  have hcov : ∀ c ∈ (resLink isA).curves, ∃ i, c = resCurves isA i := by
    intro c hc
    rcases Multiset.mem_cons.1 (show c ∈ resArc isA 1 (Or.inl rfl) ::ₘ
      {resArc isA (-1) (Or.inr rfl)} from hc) with h | h
    · exact ⟨0, by simp [resCurves, h]⟩
    · exact ⟨1, by simp [resCurves, Multiset.mem_singleton.1 h]⟩
  have hl : ∀ i, (resCurves isA i).loop = false := fun i => by fin_cases i <;> rfl
  have hτ : ∀ i : Fin 2, ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ resPaths isA i = resPath isA τ := fun i => by
    fin_cases i
    · exact ⟨1, Or.inl rfl, rfl⟩
    · exact ⟨-1, Or.inr rfl, rfl⟩
  have hf : ∀ i, ContDiff ℝ ∞ (resPaths isA i) := fun i => by
    obtain ⟨τ, -, e⟩ := hτ i; rw [e]; exact contDiff_resPath _ _
  have hnorm : ∀ i u, ‖resPaths isA i u‖ < 3 ↔ |u| < 3 := fun i u => by
    obtain ⟨τ, h, e⟩ := hτ i; rw [e]; exact norm_resPath_lt_iff _ h _
  refine ⟨hasPicture_ball (resCurves isA) _ (fun _ => (0 : ℝ)) hl happly hf (fun i u => ?_) hnorm
      hmem hcov ?_,
    isRadial_of_paths (resCurves isA) _ hl happly hf hnorm (fun i u hu => ?_) ?_ hmem hcov⟩
  · obtain ⟨τ, -, e⟩ := hτ i; rw [e]; exact deriv_resPath_ne_zero _ _ _
  · intro i j t u he ht hu a b ha hb ha2 hb2
    refine iff_of_true ⟨resPaths isA i t, ⟨?_, ?_⟩, ?_, ?_⟩ le_rfl <;>
      simp only [ha, hb, ha2, hb2, hl]
    · exact Ioo_subset_Icc_self (param_inside ht).1
    · rw [happly i _ (Ioo_subset_Icc_self (param_inside ht).1), (param_inside ht).2]
    · exact Ioo_subset_Icc_self (param_inside hu).1
    · rw [happly j _ (Ioo_subset_Icc_self (param_inside hu).1), (param_inside hu).2, he]
  · obtain ⟨τ, -, e⟩ := hτ i; rw [e]; exact deriv_ends _ _ hu
  · intro p hp
    have h3 : roundedAbs 3 = 3 := by rw [roundedAbs_eq_abs] <;> norm_num
    have h3' : roundedAbs (-3) = 3 := by rw [roundedAbs_neg, h3]
    simp only [marked, mem_insert_iff, mem_singleton_iff] at hp
    cases isA <;> rcases hp with rfl | rfl | rfl | rfl <;>
      simp [Fin.exists_fin_two, resPaths, resPath, h3, h3', Complex.ext_iff]
    all_goals norm_num

/-- **An example of a Kauffman triple**: the crossing of two segments in the plane with its two
resolutions. -/
theorem isKauffmanTriple_cross :
    IsKauffmanTriple PlanarDomain.planeOrientation crossLink (resLink true) (resLink false) := by
  have hd : Disjoint (Metric.ball (0 : ℂ) 3) marked := disjoint_left.2 fun z hz hm => by
    rw [mem_ball_zero_iff, norm_of_mem_marked hm] at hz
    exact lt_irrefl _ hz
  exact ⟨ballChart, isDiscChart_ballChart, hd,
    crossLink_picture.2.agreeOff (resLink_picture true).2,
    crossLink_picture.2.agreeOff (resLink_picture false).2, crossLink_picture.1,
    resolution_eq.1 ▸ (resLink_picture true).1, resolution_eq.2.1 ▸ (resLink_picture false).1⟩

open Classical in
/-- In any triple for the crossing of the segments, a resolution of the model stands in the
place of the `A`-resolution only if it is the `A`-resolution. -/
theorem eq_true_of_isKauffmanTriple {isA : Bool} {X : MulticurveLink 𝓘(ℝ, ℂ) marked}
    (h : IsKauffmanTriple PlanarDomain.planeOrientation crossLink (resLink isA) X) :
    isA = true := by
  obtain ⟨e, ⟨-, ⟨U, hU, htU⟩, hball, -, hsmooth, hpos⟩, hdisj, -, -, hL, hA, -⟩ := h
  rw [univ_inter] at htU
  rw [inter_univ] at hball
  rw [resolution_eq.1] at hA
  rw [resolution_eq.2.2] at hL
  have ho : IsOpen e.target := htU ▸ hU
  have h0 : (0 : ℂ) ∈ e.target := hball (by simp)
  set D := mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm e.target 0 with hDdef
  have hD : HasFDerivAt e.symm D 0 := by
    rw [hDdef, mfderivWithin_eq_fderivWithin, fderivWithin_of_isOpen ho h0]
    exact ((((contMDiffOn_iff_contDiffOn.1 hsmooth) 0 h0).contDiffAt
      (ho.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have hz : axisPath true 0 = 0 ∧ axisPath false 0 = 0 := ⟨rfl, rfl⟩
  have hd1 : D (derivWithin (axisPath true) univ 0) = D (1 : ℂ) := congrArg D
    ((congrFun (derivWithin_univ (f := axisPath true)) 0).trans (deriv_axisPath true 0))
  have hdI : D (derivWithin (axisPath false) univ 0) = D Complex.I := congrArg D
    ((congrFun (derivWithin_univ (f := axisPath false)) 0).trans (deriv_axisPath false 0))
  have hup : crossLink.Above (e.symm 0) (D (1 : ℂ)) (D Complex.I) ↔
      (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) ≤ 1 := by
    rw [← hd1, ← hdI]
    exact hL.2 0 1 0 (mem_univ _) 0 (mem_univ _) (hz.1.trans hz.2.symm)
      (show axisPath true 0 ∈ e.target from hz.1.symm ▸ h0)
  have hdn : crossLink.Above (e.symm 0) (D Complex.I) (D (1 : ℂ)) ↔
      (1 : ℝ) ≤ if (1 : Fin 2) = 0 then (1 : ℝ) else 0 := by
    rw [← hd1, ← hdI]
    exact hL.2 1 0 0 (mem_univ _) 0 (mem_univ _) (hz.2.trans hz.1.symm)
      (show axisPath false 0 ∈ e.target from hz.2.symm ▸ h0)
  obtain ⟨a, b, had, hbd, -⟩ := hup.2 (by simp)
  have hnot : ¬crossLink.Over b a := fun h =>
    absurd (hdn.1 ⟨b, a, hbd, had, h⟩) (by norm_num)
  obtain ⟨hp, hva, hwb⟩ := crossing_eq had.1 hbd.1 hnot
  have hline : ∀ {q : Prop} {v x : ℂ}, v ≠ 0 → x ≠ 0 →
      (SameRay ℝ v x ∨ (q ∧ SameRay ℝ v (-x))) →
      (x.im = 0 → v.im = 0) ∧ (x.re = 0 → v.re = 0) := by
    intro q v x hv hx0 hx
    obtain ⟨r, hr, e⟩ : ∃ r : ℝ, r ≠ 0 ∧ r • v = x := by
      rcases hx with h | ⟨-, h⟩
      · obtain ⟨r, hr, e⟩ := h.exists_pos_left hv hx0; exact ⟨r, hr.ne', e⟩
      · obtain ⟨r, hr, e⟩ := h.exists_pos_left hv (neg_ne_zero.2 hx0)
        exact ⟨-r, neg_ne_zero.2 hr.ne', by rw [neg_smul, e, neg_neg]⟩
    subst e
    simp [hr]
  obtain ⟨r, hr, hva⟩ := hva
  obtain ⟨r', hr', hwb⟩ := hwb
  have h1 : (D (1 : ℂ)).im = 0 :=
    (hline had.2.1 (by rw [hva]; simpa using hr) had.2.2).1 (by rw [hva]; simp)
  have hI : (D Complex.I).re = 0 :=
    (hline hbd.2.1 (by rw [hwb]; simp [hr']) hbd.2.2).2 (by rw [hwb]; simp)
  have hdet : 0 < (D (1 : ℂ)).re * (D Complex.I).im - (D (1 : ℂ)).im * (D Complex.I).re :=
    (isPositivePair_plane_iff _ _ _).1 (hpos 0 h0)
  rw [h1, hI] at hdet
  have hsign := sign_of_chart (isA := isA) (g := e.symm) (U := e.target) hball
    (contMDiffOn_iff_contDiffOn.1 hsmooth).continuousOn e.symm.injOn hp hD h1 had.2.1 hI hbd.2.1
    (fun z hz hz' => ?_) (fun s hs => ?_)
  · cases isA
    · simp at hsign hdet
      exact absurd hdet (not_lt.2 hsign.le)
    · rfl
  · have hzm : z ∈ (⋃ i : Fin 2, axisPath (decide (i = 0)) '' univ) ∩ e.target := by
      refine ⟨mem_iUnion.2 ?_, hball hz⟩
      rcases hz' with h | h
      · exact ⟨1, z.im, mem_univ _, by simp [axisPath, Complex.ext_iff, h]⟩
      · exact ⟨0, z.re, mem_univ _, by simp [axisPath, Complex.ext_iff, h]⟩
    rw [← hL.1] at hzm
    obtain ⟨x, ⟨hx, hxs⟩, rfl⟩ := hzm
    rw [e.left_inv hxs]
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    exact axes_of_mem_crossLink hc hxc
  · have hs' : resPath true 1 s ∈ e.target := hball (by
      rw [mem_closedBall_zero_iff]
      have := normSq_resPath true (Or.inl rfl) s
      have h2 : s * s ≤ 4 := by nlinarith [hs.1, hs.2]
      have h3 : roundedAbs s ^ 2 ≤ 4 := by
        rcases le_or_gt 2 (s * s) with h4 | h4
        · rw [roundedAbs_eq_abs h4, sq_abs]; nlinarith
        · linarith [roundedAbs_sq_le s]
      nlinarith [norm_nonneg (resPath true 1 s)])
    have hzm : resPath true 1 s ∈ (⋃ i : Fin 2, resPaths true i '' univ) ∩ e.target :=
      ⟨mem_iUnion.2 ⟨0, s, mem_univ _, rfl⟩, hs'⟩
    rw [← hA.1] at hzm
    obtain ⟨x, ⟨hx, hxs⟩, hex⟩ := hzm
    rw [← hex, e.left_inv hxs]
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    exact across_ne_zero_of_mem_resLink hc hxc

/-- **The resolutions cannot be exchanged.** With the two resolutions exchanged the crossing of
the segments is not a Kauffman triple. -/
theorem not_isKauffmanTriple_swap :
    ¬IsKauffmanTriple PlanarDomain.planeOrientation crossLink (resLink false) (resLink true) :=
  fun h => Bool.false_ne_true (eq_true_of_isKauffmanTriple h)

end Plane

section Boundary

open HalfPlaneArcs Filter
open scoped Topology

attribute [local instance] HalfPlaneArcs.fact_finrank

/-- A vector at the origin points into the half-plane exactly when its first coordinate is not
negative. -/
theorem isInward_origin_iff (c : EuclideanSpace ℝ (Fin 2)) :
    IsInward (I := 𝓡∂ 2) origin c ↔ 0 ≤ c 0 := by
  have h0 : extChartAt (𝓡∂ 2) origin origin = 0 := by
    show origin.val = 0
    simp [origin, arc_apply]
  have key : ∀ ε : ℝ, extChartAt (𝓡∂ 2) origin origin + ε • c ∈ range (𝓡∂ 2) ↔ 0 ≤ ε * c 0 := by
    intro ε
    rw [h0, range_modelWithCornersEuclideanHalfSpace]
    simp
  unfold IsInward
  simp only [key]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ε, hε, hε0⟩ := (h.and self_mem_nhdsWithin).exists
    exact nonneg_of_mul_nonneg_right hε hε0
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_nonneg hε.le h

/-- **Clockwise.** At the origin the ray to `(1, -1)` is clockwise from the ray to `(1, 1)`,
and not the other way round. -/
theorem isClockwiseFrom_tips :
    IsClockwiseFrom HalfPlaneBand.halfPlaneOrientation origin (tip true) (tip false) ∧
      ¬IsClockwiseFrom HalfPlaneBand.halfPlaneOrientation origin (tip false) (tip true) := by
  have hiff : ∀ a b : EuclideanSpace ℝ (Fin 2),
      IsQuantumBracelet.IsPositivePair (HalfPlaneBand.halfPlaneOrientation.toFun origin) a b ↔
        0 < a 0 * b 1 - a 1 * b 0 := fun a b =>
    EndOrder.exists_basis_halfPlaneOrientation_iff origin a b
  refine ⟨⟨EuclideanSpace.single 0 1, (isInward_origin_iff _).2 (by simp), ?_, ?_⟩, ?_⟩
  · rw [hiff]; simp [tip]
  · rw [hiff]; simp [tip]
  · rintro ⟨c, hc, h1, h2⟩
    rw [isInward_origin_iff] at hc
    rw [hiff] at h1 h2
    simp [tip] at h1 h2
    linarith

open Classical in
/-- The end of the link on the two arcs at the origin along the arc `b`. -/
theorem exists_end (top : Option Bool) (b : Bool) :
    ∃ x : (HalfPlaneArcs.link top).curves × ℝ,
      x ∈ multicurveStrands (HalfPlaneArcs.link top).curves origin ∧ x.1.1 = arc b ∧
        x.1.1.outward x.2 = tip b := by
  obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq
    (show arc b ∈ (HalfPlaneArcs.link top).curves by cases b <;> simp [HalfPlaneArcs.link])
  refine ⟨(x, 0), mem_strands_origin.2 rfl, hx, ?_⟩
  rw [hx, outward_arc b (left_mem_Icc.2 zero_le_one)]
  simp

open Classical in
/-- The two ends at the origin are determined by their arcs. -/
theorem end_ext {top : Option Bool} {x y : (HalfPlaneArcs.link top).curves × ℝ}
    (hx : x ∈ multicurveStrands (HalfPlaneArcs.link top).curves origin)
    (hy : y ∈ multicurveStrands (HalfPlaneArcs.link top).curves origin) (h : x.1.1 = y.1.1) :
    x = y :=
  CrossArcs.injOn_strands_pair rfl rfl arc_ne (injOn_arc _) (injOn_arc _) origin hx hy h

open Classical in
/-- Away from the origin a point lies on one strand. -/
theorem strands_subsingleton {top : Option Bool} {p : EuclideanHalfSpace 2} (hp : p ≠ origin)
    {x y : (HalfPlaneArcs.link top).curves × ℝ}
    (hx : x ∈ multicurveStrands (HalfPlaneArcs.link top).curves p)
    (hy : y ∈ multicurveStrands (HalfPlaneArcs.link top).curves p) : x = y := by
  refine CrossArcs.injOn_strands_pair rfl rfl arc_ne (injOn_arc _) (injOn_arc _) p hx hy ?_
  have key : ∀ {c d : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) HalfPlaneArcs.marked} {t u : ℝ},
      c = arc true → d = arc false → t ∈ MarkedCurve.params c.loop →
      u ∈ MarkedCurve.params d.loop → c.toFun t = p → d.toFun u = p → False := by
    intro c d t u hc hd ht hu htp hup
    subst hc hd
    obtain ⟨rfl, rfl⟩ := eq_zero_of_arc_eq ht hu (htp.trans hup.symm)
    exact hp htp.symm
  rcases CrossArcs.eq_or_eq_of_pair x.1 with e | e <;>
    rcases CrossArcs.eq_or_eq_of_pair y.1 with e' | e'
  · exact e.trans e'.symm
  · exact (key e e' hx.1 hy.1 hx.2 hy.2).elim
  · exact (key e' e hy.1 hx.1 hy.2 hx.2).elim
  · exact e.trans e'.symm

open Classical in
/-- **An example of a boundary merge**: of two ends at the origin the one on top is clockwise,
exponent `1`, or counterclockwise, exponent `-1`. -/
theorem isBoundaryMerge_arcs (b : Bool) :
    IsBoundaryMerge HalfPlaneBand.halfPlaneOrientation (HalfPlaneArcs.link (some b))
      (HalfPlaneArcs.link none)
      (if b then 1 else -1) := by
  obtain ⟨a, ha, ha', hao⟩ := exists_end (some b) b
  obtain ⟨c, hc, hc', hco⟩ := exists_end (some b) (!b)
  have hbne : arc b ≠ arc (!b) := by cases b <;> simp [arc_ne, arc_ne.symm]
  have hne : a ≠ c := fun h => hbne (ha'.symm.trans (h ▸ hc'))
  have hall : ∀ x ∈ multicurveStrands (HalfPlaneArcs.link (some b)).curves origin,
      x = a ∨ x = c := by
    intro x hx
    have h2 : x.1.1 = arc b ∨ x.1.1 = arc (!b) := by
      cases b
      · exact (CrossArcs.eq_or_eq_of_pair x.1).symm
      · exact CrossArcs.eq_or_eq_of_pair x.1
    exact h2.imp (fun h => end_ext hx ha (h.trans ha'.symm))
      fun h => end_ext hx hc (h.trans hc'.symm)
  have hac : (HalfPlaneArcs.link (some b)).Over a c :=
    ⟨⟨origin, ha, hc⟩, fun d hd _ => by cases hd; exact ha'⟩
  have hca : ¬(HalfPlaneArcs.link (some b)).Over c a := fun h =>
    hbne ((h.2 b rfl ha').symm.trans hc')
  have hrefl : ∀ x ∈ multicurveStrands (HalfPlaneArcs.link (some b)).curves origin,
      (HalfPlaneArcs.link (some b)).Over x x := fun x hx => ⟨⟨origin, hx, hx⟩, fun _ _ h => h⟩
  refine ⟨origin, origin_mem.1, origin_mem.2, a, {c}, true, ha, Finset.singleton_nonempty c,
    by simp [hne], ?_, ?_, ?_, rfl, ⟨rfl, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.1 hx]
    exact ⟨hc, hac, hca⟩
  · intro x hx y hy
    rw [Finset.mem_singleton.1 hx]
    rcases hall y hy with rfl | rfl
    · simp [hne, hca]
    · simp [hrefl _ hy]
  · intro x hx hxa
    obtain rfl := (hall x hx).resolve_left hxa
    exact ⟨fun h => hca h.1, fun h => absurd (Finset.mem_singleton_self _) h⟩
  · intro p hp v w
    constructor <;> rintro ⟨x, y, hxv, hyw, -⟩ <;>
      obtain rfl := strands_subsingleton hp hxv.1 hyw.1 <;>
      exact ⟨x, x, hxv, hyw, ⟨p, hxv.1, hxv.1⟩, fun _ _ h => h⟩
  · intro v w
    constructor
    · rintro ⟨x, y, hxv, hyw, -⟩
      exact Or.inr ⟨x, y, Finset.mem_insert.2 ((hall x hxv.1).imp_right Finset.mem_singleton.2),
        Finset.mem_insert.2 ((hall y hyw.1).imp_right Finset.mem_singleton.2), hxv, hyw⟩
    · rintro (⟨x, y, hxv, hyw, -⟩ | ⟨x, y, -, -, hxv, hyw⟩) <;>
        exact ⟨x, y, hxv, hyw, ⟨origin, hxv.1, hyw.1⟩, fun d hd => by simp at hd⟩
  · simp only [if_true, clockwiseSum, Finset.sum_singleton, hao, hco]
    cases b <;> simp [isClockwiseFrom_tips.1, isClockwiseFrom_tips.2]

open Classical in
/-- **No other exponent.** For the same two links the exponent of a boundary merge is that one. -/
theorem eq_of_isBoundaryMerge_arcs {b : Bool} {n : ℤ}
    (h : IsBoundaryMerge HalfPlaneBand.halfPlaneOrientation (HalfPlaneArcs.link (some b))
      (HalfPlaneArcs.link none) n) :
    n = if b then 1 else -1 := by
  obtain ⟨p, -, -, a, B, onTop, ha, ⟨c, hcB⟩, haB, hB, hclass, -, -, -, -, hn⟩ := h
  have hne : a ≠ c := fun h => haB (h ▸ hcB)
  obtain ⟨hc, hover⟩ := hB c hcB
  have hp : p = origin := by
    by_contra hp
    exact hne (strands_subsingleton hp ha hc)
  subst hp
  have harcs : ∀ x y : (HalfPlaneArcs.link (some b)).curves × ℝ,
      x ∈ multicurveStrands (HalfPlaneArcs.link (some b)).curves origin →
      y ∈ multicurveStrands (HalfPlaneArcs.link (some b)).curves origin →
      ¬(HalfPlaneArcs.link (some b)).Over y x → x.1.1 = arc b ∧ y.1.1 = arc (!b) := by
    intro x y hx hy hyx
    have h1 : x.1.1 = arc b := by
      by_contra hxb
      exact hyx ⟨⟨origin, hy, hx⟩, fun d hd h => by cases hd; exact absurd h hxb⟩
    refine ⟨h1, ?_⟩
    have hyb : y.1.1 ≠ arc b := fun h => hyx ⟨⟨origin, hy, hx⟩, fun d hd _ => by cases hd; exact h⟩
    cases b <;> rcases CrossArcs.eq_or_eq_of_pair y.1 with e | e <;> simp_all
  have hBc : B = {c} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hcB, fun x hx => ?_⟩
    have hxa : x ≠ a := fun h => haB (h ▸ hx)
    rcases CrossArcs.eq_or_eq_of_pair x.1 with e | e <;>
      rcases CrossArcs.eq_or_eq_of_pair c.1 with e' | e'
    · exact end_ext (hB x hx).1 hc (e.trans e'.symm)
    all_goals
      rcases CrossArcs.eq_or_eq_of_pair a.1 with e'' | e''
    all_goals first
      | exact end_ext (hB x hx).1 hc (e.trans e'.symm)
      | exact absurd (end_ext (hB x hx).1 ha (e.trans e''.symm)) hxa
      | exact absurd (end_ext ha hc (e''.trans e'.symm)) hne
  have hout : ∀ {x : (HalfPlaneArcs.link (some b)).curves × ℝ} {d : Bool},
      x ∈ multicurveStrands (HalfPlaneArcs.link (some b)).curves origin → x.1.1 = arc d →
      x.1.1.outward x.2 = tip d := by
    intro x d hx hd
    rw [hd, mem_strands_origin.1 hx, outward_arc d (left_mem_Icc.2 zero_le_one)]
    simp
  subst hBc
  cases onTop
  · obtain ⟨h1, h2⟩ := harcs c a hc ha hover.2
    simp only [Bool.false_eq_true, if_false, clockwiseSum, Finset.sum_singleton,
      hout hc h1, hout ha h2] at hn
    cases b <;> simpa [isClockwiseFrom_tips.1, isClockwiseFrom_tips.2] using hn
  · obtain ⟨h1, h2⟩ := harcs a c ha hc hover.2
    simp only [if_true, clockwiseSum, Finset.sum_singleton, hout ha h1, hout hc h2] at hn
    cases b <;> simpa [isClockwiseFrom_tips.1, isClockwiseFrom_tips.2] using hn

end Boundary

section Circles

open PlaneMarkedCurve

attribute [local instance] Complex.finrank_real_complex_fact

variable {M : Set ℂ}

open Classical in
/-- A curve which meets itself only at a marked point and leaves it along different rays, alone
and with all ends simultaneous, as a link. -/
def singleLink (c : MarkedCurve 𝓘(ℝ, ℂ) ℂ M)
    (h : ∀ t ∈ MarkedCurve.params c.loop, ∀ u ∈ MarkedCurve.params c.loop,
      c.toFun t = c.toFun u → t ≠ u → c.toFun t ∈ M ∧ ¬SameRay ℝ (c.outward t) (c.outward u)) :
    MulticurveLink 𝓘(ℝ, ℂ) M where
  curves := {c}
  transverse p :=
    let k := strands_of_nodup (Multiset.nodup_singleton c)
      (fun c => MarkedCurve.params c.loop) (fun c t => c.toFun t) (fun c t => c.outward t) M
      (fun a ha b hb t ht u hu he hne => by
        rw [Multiset.mem_singleton] at ha hb
        subst ha hb
        exact h t ht u hu he (hne.resolve_left fun h => h rfl)) p
    ⟨k.1, k.2.1⟩
  Over a b := ∃ p, a ∈ multicurveStrands _ p ∧ b ∈ multicurveStrands _ p
  mem_of_over _ _ h := h
  over_total p _ ha _ hb := Or.inl ⟨p, ha, hb⟩
  over_trans a b c := by
    rintro ⟨p, ha, hb⟩ ⟨q, hb', hc⟩
    exact ⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hc⟩
  over_antisymm p hp a ha b hb _ _ :=
    ((strands_of_nodup (Multiset.nodup_singleton c)
      (fun c => MarkedCurve.params c.loop) (fun c t => c.toFun t) (fun c t => c.outward t) M
      (fun a ha b hb t ht u hu he hne => by
        rw [Multiset.mem_singleton] at ha hb
        subst ha hb
        exact h t ht u hu he (hne.resolve_left fun h => h rfl)) p).2.2 hp) ha hb

/-- The empty link. -/
def emptyLink (M : Set ℂ) : MulticurveLink 𝓘(ℝ, ℂ) M :=
  ofSimple 0 SimpleMulticurveClassSanity.isSimpleMulticurve_zero

/-- A round circle of centre `0`, as a link, when its centre is the only possible marked
point. -/
def circleLink (M : Set ℂ) (hM : M ⊆ {0}) : MulticurveLink 𝓘(ℝ, ℂ) M :=
  singleLink (PlaneMarkedCurve.circleLoop M 0 1 one_ne_zero fun w hw =>
    by simp [show w = 0 from hM hw])
    fun _ ht _ hu he hne => absurd (injOn_circlePath 0 one_ne_zero ht hu he) hne

open Classical in
/-- **An unknot is removed**: a circle with no marked point, and the empty link. -/
theorem isUnknotRemoval_circle :
    IsUnknotRemoval (circleLink ∅ (empty_subset _)) (emptyLink ∅) := by
  have h0 : (emptyLink ∅).carrier = (∅ : Set ℂ) := by
    simp [MulticurveLink.carrier, emptyLink, ofSimple]
  have h1 : (circleLink ∅ (empty_subset _)).carrier = range (circlePath 0 1) := by
    simp [MulticurveLink.carrier, circleLink, singleLink, PlaneMarkedCurve.circleLoop, loop_toFun]
  refine ⟨_, Multiset.mem_singleton_self _,
    SimpleMulticurveClassSanity.isUnknot_of_circle (z := 0) (r := 1) rfl (fun _ => rfl)
      one_ne_zero (fun w hw => absurd hw (notMem_empty w)),
    fun d hd hne => absurd (Multiset.mem_singleton.1 hd) hne, ?_, ⟨?_, fun p hp v w => ?_⟩⟩
  · rw [h0, h1]; exact Set.sdiff_self.symm
  · rw [h0, h1, empty_sdiff]; exact Set.sdiff_self
  · refine ⟨fun ⟨a, _, ha, _, _⟩ => absurd ?_ hp,
      fun ⟨a, _, _⟩ => absurd (Multiset.coe_mem (x := a.1)) (Multiset.notMem_zero _)⟩
    exact ⟨a.2, by rw [← ha.1.2, Multiset.mem_singleton.1 (Multiset.coe_mem (x := a.1))]⟩

/-- **Not an unknot**: a circle about a marked point is not removed. -/
theorem not_isUnknotRemoval_circle :
    ¬IsUnknotRemoval (circleLink {0} subset_rfl) (emptyLink {0}) := by
  rintro ⟨c, hc, h, -⟩
  obtain rfl := Multiset.mem_singleton.1 hc
  refine SimpleMulticurveClassSanity.not_isUnknot_of_circle (M := {0}) (z := 0) (r := 1) ?_
    one_ne_zero
    rfl h
  exact fun _ => rfl

/-- A link is not obtained from itself by removing an unknot. -/
theorem not_isUnknotRemoval_self {L : MulticurveLink 𝓘(ℝ, ℂ) M} : ¬IsUnknotRemoval L L := by
  rintro ⟨c, hc, -, -, h, -⟩
  have hmem : c.toFun 0 ∈ L.carrier := mem_iUnion₂.2 ⟨c, hc, mem_range_self 0⟩
  exact (h ▸ hmem : c.toFun 0 ∈ L.carrier \ range c.toFun).2 (mem_range_self 0)

/-- A round arc at the marked point `1`, as a link, when no other marked point is on its
circle. -/
def roundArcLink (M : Set ℂ) (h1 : (1 : ℂ) ∈ M) (hM : ∀ w ∈ M, ‖w‖ = 1 → w = 1) :
    MulticurveLink 𝓘(ℝ, ℂ) M :=
  singleLink (PlaneMarkedCurve.circleArc M 0 1 one_ne_zero (by simpa using h1)
    fun w hw h => by simpa using hM w hw (by simpa using h))
    (fun t ht u hu he hne => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      have hu' : u ∈ Icc (0 : ℝ) 1 := hu
      rw [PlaneMarkedCurve.circleArc, arc_toFun_of_mem ht'] at he
      rw [arc_toFun_of_mem hu'] at he
      have hends : t = 0 ∧ u = 1 ∨ t = 1 ∧ u = 0 := by
        by_contra h
        rw [not_or] at h
        rcases eq_or_lt_of_le ht'.2 with rfl | ht1 <;> rcases eq_or_lt_of_le hu'.2 with rfl | hu1
        · exact hne rfl
        · rw [circlePath_one, ← circlePath_zero] at he
          exact h.2 ⟨rfl, (injOn_circlePath 0 one_ne_zero ⟨le_rfl, one_pos⟩ ⟨hu'.1, hu1⟩ he).symm⟩
        · rw [circlePath_one, ← circlePath_zero] at he
          exact h.1 ⟨injOn_circlePath 0 one_ne_zero ⟨ht'.1, ht1⟩ ⟨le_rfl, one_pos⟩ he, rfl⟩
        · exact hne (injOn_circlePath 0 one_ne_zero ⟨ht'.1, ht1⟩ ⟨hu'.1, hu1⟩ he)
      have hv : deriv (circlePath 0 1) 1 = deriv (circlePath 0 1) 0 := by
        rw [deriv_circlePath, deriv_circlePath, mul_one, mul_zero, Circle.exp_two_pi,
          Circle.exp_zero]
      have hray : ¬SameRay ℝ (deriv (circlePath 0 1) 0) (-deriv (circlePath 0 1) 0) := fun h =>
        deriv_circlePath_ne_zero 0 one_ne_zero 0 (eq_zero_of_sameRay_self_neg h)
      refine ⟨?_, ?_⟩
      · rw [PlaneMarkedCurve.circleArc, arc_toFun_of_mem ht']
        rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · simpa [circlePath_zero] using h1
        · simpa [circlePath_one] using h1
      · unfold PlaneMarkedCurve.circleArc
        rw [SimpleMulticurveClassSanity.outward_of_arc_eq rfl
            (fun s hs => arc_toFun_of_mem hs) (contDiff_circlePath 0 1) ht',
          SimpleMulticurveClassSanity.outward_of_arc_eq rfl
            (fun s hs => arc_toFun_of_mem hs) (contDiff_circlePath 0 1) hu']
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [hv] using hray
        · simpa [hv] using fun h => hray h.symm)

/-- **A free contractible arc**: the round arc at its only marked point. -/
theorem hasFreeContractibleArc_round :
    HasFreeContractibleArc (roundArcLink {1} rfl fun _ hw _ => hw) :=
  ⟨_, Multiset.mem_singleton_self _,
    SimpleMulticurveClassSanity.isContractibleArc_of_circle (z := 0) (r := 1) rfl
      (fun _ ht => arc_toFun_of_mem ht) one_ne_zero (fun w hw _ => by simpa using hw),
    fun _ hd hne => absurd (Multiset.mem_singleton.1 hd) hne⟩

/-- An arc about a marked point is not a free contractible arc. -/
theorem not_hasFreeContractibleArc_about_marked :
    ¬HasFreeContractibleArc (roundArcLink {0, 1} (by simp) fun w hw h => by
      rcases hw with rfl | rfl
      · simp at h
      · rfl) := by
  rintro ⟨c, hc, h, -⟩
  obtain rfl := Multiset.mem_singleton.1 hc
  exact SimpleMulticurveClassSanity.not_isContractibleArc_of_circle (z := 0) (r := 1) rfl
    (fun _ ht => arc_toFun_of_mem ht) one_ne_zero (by simp) h

/-- **A crossed arc is not free.** A contractible arc which a segment crosses does not kill the
link. -/
theorem not_hasFreeContractibleArc_crossed :
    ¬HasFreeContractibleArc CrossedRoundArc.link := by
  classical
  rintro ⟨c, hc, harc, hmeet⟩
  rcases Multiset.mem_cons.1 (show c ∈ CrossedRoundArc.round ::ₘ {CrossedRoundArc.chord} from hc)
    with rfl | h
  · have hne : CrossedRoundArc.chord ≠ CrossedRoundArc.round := fun e => by
      have := CrossedRoundArc.nodup_pair
      rw [e] at this
      simp at this
    have h := hmeet _ (show CrossedRoundArc.chord ∈ CrossedRoundArc.round ::ₘ
      {CrossedRoundArc.chord} by simp) hne CrossedRoundArc.mem_both
    rw [mem_singleton_iff, CrossedRoundArc.round_apply (left_mem_Icc.2 zero_le_one),
      circlePath_zero] at h
    simp [Complex.ext_iff] at h
  · rw [Multiset.mem_singleton.1 h] at harc
    have h01 := harc.2.2.1
    rw [CrossedRoundArc.chord_apply (left_mem_Icc.2 zero_le_one),
      CrossedRoundArc.chord_apply (right_mem_Icc.2 zero_le_one)] at h01
    norm_num [CrossedRoundArc.chordPath, Complex.ext_iff] at h01

end Circles

section Relations

attribute [local instance] Complex.finrank_real_complex_fact HalfPlaneArcs.fact_finrank

variable (R : Type*) [CommRing R] (v : Rˣ)

/-- **The Kauffman relation** of the crossing of two segments. -/
theorem kauffman_mem :
    (Finsupp.single (MulticurveLinkClass.mk crossLink) (1 : R) -
        .single (.mk (resLink true)) ↑(v ^ 2) - .single (.mk (resLink false)) ↑(v⁻¹ ^ 2)) ∈
      skeinRelations 𝓘(ℝ, ℂ) CrossingModel.marked PlanarDomain.planeOrientation R v :=
  Or.inl (Or.inl (Or.inl ⟨_, _, _, isKauffmanTriple_cross, rfl⟩))

/-- **The boundary relation**: the clockwise end on top is `v` times the simultaneous one. -/
theorem boundary_mem :
    (Finsupp.single (MulticurveLinkClass.mk (HalfPlaneArcs.link (some true))) (1 : R) -
        .single (.mk (HalfPlaneArcs.link none)) (v : R)) ∈
      skeinRelations (𝓡∂ 2) HalfPlaneArcs.marked HalfPlaneBand.halfPlaneOrientation R v :=
  Or.inl (Or.inl (Or.inr ⟨_, _, _, isBoundaryMerge_arcs true, by simp⟩))

/-- **The value of the unknot**: a circle is `-(v ^ 4 + v ^ (-4))` times the empty link. -/
theorem unknot_mem :
    (Finsupp.single (MulticurveLinkClass.mk (circleLink ∅ (empty_subset _))) (1 : R) +
        .single (.mk (emptyLink ∅)) (↑(v ^ 4) + ↑(v⁻¹ ^ 4))) ∈
      skeinRelations 𝓘(ℝ, ℂ) (∅ : Set ℂ) PlanarDomain.planeOrientation R v :=
  Or.inl (Or.inr ⟨_, _, isUnknotRemoval_circle, rfl⟩)

/-- **The value of a contractible arc**: the round arc is zero. -/
theorem arc_mem :
    Finsupp.single (MulticurveLinkClass.mk (roundArcLink {1} rfl fun _ hw _ => hw)) (1 : R) ∈
      skeinRelations 𝓘(ℝ, ℂ) ({1} : Set ℂ) PlanarDomain.planeOrientation R v :=
  Or.inr ⟨_, hasFreeContractibleArc_round, rfl⟩

end Relations

section NonMembers

open LaurentPolynomial

/-- The unit `q ^ (1 / 2)` of `ℤ[q ^ (1 / 2), q ^ (-1 / 2)]`. -/
def rootQ : (LaurentPolynomial ℤ)ˣ := (isUnit_T 1).unit

/-- Evaluation at `q ^ (1 / 2) = 3`. -/
def evalThree : LaurentPolynomial ℤ →+* ℚ :=
  eval₂ (Int.castRingHom ℚ) (Units.mk0 3 three_ne_zero)

/-- The value of a power of the unit. -/
theorem evalThree_zpow (n : ℤ) :
    evalThree ((rootQ ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = (3 : ℚ) ^ n := by
  have h1 : evalThree (rootQ : LaurentPolynomial ℤ) = 3 := by
    show eval₂ _ _ (T 1 : LaurentPolynomial ℤ) = 3
    rw [← one_mul (T 1 : LaurentPolynomial ℤ), ← map_one C, eval₂_C_mul_T]
    simp
  have h : Units.map evalThree.toMonoidHom rootQ = Units.mk0 3 three_ne_zero := Units.ext h1
  have h2 := map_zpow (Units.map evalThree.toMonoidHom) rootQ n
  rw [h] at h2
  have h3 := congrArg Units.val h2
  rwa [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.coe_map] at h3

/-- The sum of the values of the coefficients at `q ^ (1 / 2) = 3`. -/
def total {α : Type*} : (α →₀ LaurentPolynomial ℤ) →+ ℚ :=
  Finsupp.liftAddHom fun _ => evalThree.toAddMonoidHom

/-- It adds the values. -/
@[simp] theorem total_single {α : Type*} (a : α) (x : LaurentPolynomial ℤ) :
    total (Finsupp.single a x) = evalThree x := by
  simp [total]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S} {o : Manifold.Orientation I S}

/-- The sums which a relation can have. -/
theorem total_of_mem {x : MulticurveLinkClass I M →₀ LaurentPolynomial ℤ}
    (hx : x ∈ skeinRelations I M o (LaurentPolynomial ℤ) rootQ) :
    total x = 1 - 9 - 1 / 9 ∨ (∃ n : ℤ, total x = 1 - (3 : ℚ) ^ n) ∨
      total x = 1 + (81 + 1 / 81) ∨
      total x = 1 ∧ ∃ L, HasFreeContractibleArc L ∧ x = .single (.mk L) 1 := by
  have hp : ∀ k : ℕ, evalThree ((rootQ ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      (3 : ℚ) ^ k := fun k => by simpa using evalThree_zpow (k : ℤ)
  have hn : ∀ k : ℕ, evalThree ((rootQ⁻¹ ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      ((3 : ℚ) ^ k)⁻¹ := fun k => by simpa [zpow_neg] using evalThree_zpow (-(k : ℤ))
  rcases hx with ((⟨L, LA, LB, -, rfl⟩ | ⟨L, L₀, n, -, rfl⟩) | ⟨L, L', -, rfl⟩) | ⟨L, hL, rfl⟩
  · refine Or.inl ?_
    rw [map_sub, map_sub, total_single, total_single, total_single, map_one, hp, hn]
    norm_num
  · refine Or.inr (Or.inl ⟨n, ?_⟩)
    rw [map_sub, total_single, total_single, map_one, evalThree_zpow]
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [map_add, total_single, total_single, map_one, map_add, hp, hn]
    norm_num
  · exact Or.inr (Or.inr (Or.inr ⟨by rw [total_single, map_one], L, hL, rfl⟩))

/-- The number of curves is an invariant of the class. -/
theorem card_curves_of_mk_eq {X Y : MulticurveLink I M}
    (h : MulticurveLinkClass.mk X = MulticurveLinkClass.mk Y) :
    Multiset.card X.curves = Multiset.card Y.curves := by
  classical
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => obtain ⟨e, -⟩ := h; simpa using Fintype.card_congr e
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The empty link is not killed**, whatever the marked surface. -/
theorem empty_notMem :
    Finsupp.single (MulticurveLinkClass.mk (ofSimple (I := I) (M := M) 0
        SimpleMulticurveClassSanity.isSimpleMulticurve_zero)) (1 : LaurentPolynomial ℤ) ∉
      skeinRelations I M o (LaurentPolynomial ℤ) rootQ := by
  intro hx
  rcases total_of_mem hx with h | ⟨n, h⟩ | h | ⟨-, L, ⟨c, hc, -⟩, h⟩
  · norm_num at h
  · rw [total_single, map_one] at h
    linarith [zpow_pos (three_pos : (0 : ℚ) < 3) n]
  · norm_num at h
  · have he := (Finsupp.single_left_inj one_ne_zero).1 h
    have := card_curves_of_mk_eq he.symm
    rw [show (ofSimple (I := I) (M := M) 0
      SimpleMulticurveClassSanity.isSimpleMulticurve_zero).curves = 0 from rfl,
      Multiset.card_zero, Multiset.card_eq_zero] at this
    simp [this] at hc

/-- A number strictly between two successive powers of `3` is no power of `3`. -/
theorem zpow_ne {y : ℚ} {k : ℤ} (h1 : (3 : ℚ) ^ k < y) (h2 : y < (3 : ℚ) ^ (k + 1)) (n : ℤ) :
    (3 : ℚ) ^ n ≠ y := by
  rintro rfl
  have h1' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 3)).1 h1
  have h2' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 3)).1 h2
  omega

attribute [local instance] Complex.finrank_real_complex_fact

/-- **A crossing does not resolve with the coefficient `q` twice.** -/
theorem same_coefficients_notMem :
    Finsupp.single (MulticurveLinkClass.mk crossLink) (1 : LaurentPolynomial ℤ) -
        .single (.mk (resLink true)) ↑(rootQ ^ 2) - .single (.mk (resLink false)) ↑(rootQ ^ 2) ∉
      skeinRelations 𝓘(ℝ, ℂ) CrossingModel.marked PlanarDomain.planeOrientation
        (LaurentPolynomial ℤ) rootQ := by
  intro hx
  have h2 : evalThree ((rootQ ^ 2 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = 9 := by
    have := evalThree_zpow ((2 : ℕ) : ℤ)
    rw [zpow_natCast] at this
    rw [this]; norm_num
  rcases total_of_mem hx with h | ⟨n, h⟩ | h | ⟨h, -⟩ <;>
    rw [map_sub, map_sub, total_single, total_single, total_single, map_one, h2] at h
  · norm_num at h
  · exact zpow_ne (k := 2) (by norm_num : (3 : ℚ) ^ (2 : ℤ) < 18) (by norm_num) n (by linarith)
  · norm_num at h
  · norm_num at h

/-- **The sign of the unknot**: it is not worth `+(q ^ 2 + q ^ (-2))`. -/
theorem unknot_sign_notMem :
    Finsupp.single (MulticurveLinkClass.mk (circleLink ∅ (empty_subset _)))
        (1 : LaurentPolynomial ℤ) -
        .single (.mk (emptyLink ∅)) (↑(rootQ ^ 4) + ↑(rootQ⁻¹ ^ 4)) ∉
      skeinRelations 𝓘(ℝ, ℂ) (∅ : Set ℂ) PlanarDomain.planeOrientation
        (LaurentPolynomial ℤ) rootQ := by
  intro hx
  have h4 : evalThree ((rootQ ^ 4 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = 81 := by
    have := evalThree_zpow ((4 : ℕ) : ℤ)
    rw [zpow_natCast] at this
    rw [this]; norm_num
  have h4' : evalThree ((rootQ⁻¹ ^ 4 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = 1 / 81 := by
    have := evalThree_zpow (-((4 : ℕ) : ℤ))
    rw [zpow_neg, zpow_natCast, ← inv_pow] at this
    rw [this]; norm_num
  rcases total_of_mem hx with h | ⟨n, h⟩ | h | ⟨h, -⟩ <;>
    rw [map_sub, total_single, total_single, map_one, map_add, h4, h4'] at h
  · norm_num at h
  · exact zpow_ne (k := 4) (by norm_num : (3 : ℚ) ^ (4 : ℤ) < 81 + 1 / 81) (by norm_num) n
      (by linarith)
  · norm_num at h
  · norm_num at h

end NonMembers

section Source

open LaurentPolynomial ArcMarkedSurface.TwoStrands

/-- The model of the square is a plane. -/
theorem finrank_square :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by simp [Module.finrank_prod]⟩

attribute [local instance] finrank_square

/-- Two opposite corners of the square. -/
def corners : Set Sq :=
  {(⟨-1, by norm_num⟩, ⟨-1, by norm_num⟩), (⟨1, by norm_num⟩, ⟨1, by norm_num⟩)}

/-- **The source's setting**: a compact surface, finitely many marked points on its boundary and
the Laurent polynomials in `q ^ (1 / 2)`.  There the empty link is not among the relations, for
either orientation of the square. -/
theorem empty_notMem_square (o : Manifold.Orientation sqModel Sq) :
    CompactSpace Sq ∧ corners.Finite ∧ corners ⊆ sqModel.boundary Sq ∧
      Finsupp.single (MulticurveLinkClass.mk (ofSimple (I := sqModel) (M := corners) 0
          SimpleMulticurveClassSanity.isSimpleMulticurve_zero)) (1 : LaurentPolynomial ℤ) ∉
        skeinRelations sqModel corners o (LaurentPolynomial ℤ) rootQ := by
  refine ⟨inferInstance, (finite_singleton _).insert _, fun p hp => ?_, empty_notMem⟩
  rw [ModelWithCorners.boundary_prod]
  refine Or.inl ⟨mem_univ _, (mem_boundary_Icc_iff _).2 ?_⟩
  rcases hp with rfl | rfl
  exacts [Or.inl rfl, Or.inr rfl]

end Source

end

end Skein.MulticurveLinkRelationsSanity
