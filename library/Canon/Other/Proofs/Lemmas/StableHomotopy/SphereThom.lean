import Canon.Other.Proofs.Lemmas.StableHomotopy.Cofibre
import Canon.Other.Proofs.Lemmas.StableHomotopy.MapEquiv
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereRepresents
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereStabilisation

/-!
# The cone of the quotient map is the Thom spectrum of the trivial bundle

Let `H` be the group of a family of spheres and `N` the stabiliser of the coordinate `m`. A point
of level `q` of the spectrum of `N` is a point of the base of that of `H` with a unit vector of its
frame and a vector orthogonal to the frame. Moving the orthogonal vector along the unit vector to
infinity identifies the cone of the quotient map, level by level, with the Thom space of the whole
of `ℝ^ι ⊕ ℝ^q` over the orbits of `H`.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology Set
open scoped unitInterval

/-- The parameter of the interval read as a length in `[0, ∞)`, the end as infinity. -/
def stretch (s : I) : ℝ := s / (1 - s)

/-- A length read as a parameter of the interval. -/
def shrink (r : ℝ) (hr : 0 ≤ r) : I :=
  ⟨r / (1 + r), div_nonneg hr (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- The lengths are not negative. -/
theorem stretch_nonneg (s : I) : 0 ≤ stretch s := div_nonneg s.2.1 (by linarith [s.2.2])

/-- The beginning of the interval is the length zero. -/
theorem stretch_zero : stretch 0 = 0 := by simp [stretch]

/-- Before the end of the interval the remainder is positive. -/
theorem one_sub_pos {s : I} (hs : s ≠ 1) : 0 < 1 - (s : ℝ) := by
  have : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h => hs (Subtype.ext h)
  linarith

/-- A parameter close to the end is a great length. -/
theorem lt_stretch {M : ℝ} (hM : 0 ≤ M) {s : I} (hs : s ≠ 1) (h : M / (1 + M) < (s : ℝ)) :
    M < stretch s := by
  rw [div_lt_iff₀ (by linarith)] at h
  rw [stretch, lt_div_iff₀ (one_sub_pos hs)]
  linarith

/-- Reading a length in the interval and back gives the length. -/
theorem stretch_shrink (r : ℝ) (hr : 0 ≤ r) : stretch (shrink r hr) = r := by
  have h : 1 + r ≠ 0 := by linarith
  simp only [stretch, shrink]
  field_simp
  ring

/-- A length is read before the end of the interval. -/
theorem shrink_ne_one (r : ℝ) (hr : 0 ≤ r) : shrink r hr ≠ 1 := fun h => by
  have h' := congrArg Subtype.val h
  simp only [shrink, Set.Icc.coe_one, div_eq_one_iff_eq (by linarith : 1 + r ≠ 0)] at h'
  linarith

/-- Different parameters before the end are different lengths. -/
theorem stretch_injective {s t : I} (hs : s ≠ 1) (ht : t ≠ 1) (h : stretch s = stretch t) :
    s = t := by
  refine Subtype.ext ?_
  rw [stretch, stretch, div_eq_div_iff (one_sub_pos hs).ne' (one_sub_pos ht).ne'] at h
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

/-- The coordinates of a vector orthogonal to a frame plus a combination of the frame. -/
theorem frameCoord_add_sum (f : Frame ι q) (v : Ambient ι q)
    (hv : ∀ i, ∑ k, f.1 i k * v k = 0) (c : ι → ℝ) (j : ι) :
    frameCoord f (v + ∑ i, c i • f.1 i) j = c j := by
  have hf : ∀ i, ∑ k, f.1 j k * f.1 i k = if j = i then 1 else 0 := fun i => f.2 j i
  simp only [frameCoord, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, hv, zero_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm (f.1 j _), ← Finset.mul_sum, hf]
  simp

/-- The part orthogonal to a frame of such a vector. -/
theorem perp_add_sum (f : Frame ι q) (v : Ambient ι q)
    (hv : ∀ i, ∑ k, f.1 i k * v k = 0) (c : ι → ℝ) :
    perp f (v + ∑ i, c i • f.1 i) = v := by
  simp [perp, frameCoord_add_sum f v hv c]

/-- A combination supported at one vector of the frame is a multiple of it. -/
theorem single_smul_sum (f : Frame ι q) (c : ℝ) (m : ι) :
    ∑ i, (if i = m then c else 0) • f.1 i = c • f.1 m := by
  simp [Finset.sum_ite_eq']

/-- Moving along a vector of the frame keeps the orthogonal part. -/
theorem perp_add_smul (f : Frame ι q) (v : Ambient ι q) (hv : ∀ i, ∑ k, f.1 i k * v k = 0)
    (c : ℝ) (m : ι) : perp f (v + c • f.1 m) = v := by
  rw [← single_smul_sum, perp_add_sum f v hv]

/-- Moving along a vector of the frame by a length gives that length on the frame. -/
theorem frameRadius_add_smul (f : Frame ι q) (v : Ambient ι q)
    (hv : ∀ i, ∑ k, f.1 i k * v k = 0) {c : ℝ} (hc : 0 ≤ c) (m : ι) :
    frameRadius f (v + c • f.1 m) = c := by
  have e : ∀ x, frameCoord f (v + c • f.1 m) x = if x = m then c else 0 := fun x => by
    rw [← single_smul_sum, frameCoord_add_sum f v hv]
  simp [frameRadius, e, ite_pow, Real.sqrt_sq hc]

/-- The pairs of a frame and a vector orthogonal to it or infinite form a closed set. -/
theorem isClosed_orthogonal : IsClosed {p : Frame ι q × OnePoint (Ambient ι q) |
    ∀ w : Ambient ι q, p.2 = (w : OnePoint (Ambient ι q)) → ∀ i, ∑ k, p.1.1 i k * w k = 0} := by
  let c : Frame ι q × Ambient ι q → Frame ι q × OnePoint (Ambient ι q) := Prod.map id (↑)
  have hc : IsOpenEmbedding c := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
  have hU : IsOpen {z : Frame ι q × Ambient ι q | ∃ i, ∑ k, z.1.1 i k * z.2 k ≠ 0} := by
    simp only [Set.ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_ne_fun (continuous_finsetSum _ fun k _ =>
      ((Frame.continuous_coord i k).comp continuous_fst).mul
        ((continuous_apply k).comp continuous_snd)) continuous_const
  rw [← isOpen_compl_iff]
  convert hc.isOpenMap _ hU using 1
  ext ⟨f, v⟩
  constructor
  · intro h
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at h
    obtain ⟨w, hw, i, hi⟩ := h
    exact ⟨(f, w), ⟨i, hi⟩, by simp [c, hw]⟩
  · rintro ⟨⟨f', w⟩, ⟨i, hi⟩, h⟩
    simp only [c, Prod.map, id, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun hp => hi (hp w rfl i)

/-- A vector moved along the `m`th vector of the frame by a length of the interval. -/
def lineVector (m : ι) (s : I) (f : Frame ι q) (v : OnePoint (Ambient ι q)) :
    OnePoint (Ambient ι q) :=
  if s = 1 then ∞ else OnePoint.map (fun w => w + stretch s • f.1 m) v

/-- The end of a line is at infinity. -/
theorem lineVector_one (m : ι) (f : Frame ι q) (v : OnePoint (Ambient ι q)) :
    lineVector m 1 f v = ∞ := if_pos rfl

/-- The lines through infinity stay there. -/
theorem lineVector_infty (m : ι) (s : I) (f : Frame ι q) : lineVector m s f ∞ = ∞ := by
  simp [lineVector]

/-- Before the end a line moves a vector along the frame. -/
theorem lineVector_coe {m : ι} {s : I} (hs : s ≠ 1) (f : Frame ι q) (w : Ambient ι q) :
    lineVector m s f (w : OnePoint (Ambient ι q)) =
      ((w + stretch s • f.1 m : Ambient ι q) : OnePoint (Ambient ι q)) := if_neg hs

/-- A line begins at its vector. -/
theorem lineVector_zero (m : ι) (f : Frame ι q) (v : OnePoint (Ambient ι q)) :
    lineVector m 0 f v = v := by
  induction v using OnePoint.rec with
  | infty => exact lineVector_infty m 0 f
  | coe w => simp [lineVector_coe (show (0 : I) ≠ 1 from zero_ne_one), stretch_zero]

/-- A line is at infinity only at its end or through infinity. -/
theorem lineVector_eq_infty_iff {m : ι} {s : I} {f : Frame ι q} {v : OnePoint (Ambient ι q)} :
    lineVector m s f v = ∞ ↔ s = 1 ∨ v = ∞ := by
  constructor
  · intro h
    by_cases hs : s = 1
    · exact Or.inl hs
    induction v using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe w => exact absurd ((lineVector_coe hs f w).symm.trans h) (coe_ne_infty _)
  · rintro (rfl | rfl)
    · exact lineVector_one m f v
    · exact lineVector_infty m s f

/-- Moving along the frame is continuous on the orthogonal pairs, the end and infinity going to
infinity. -/
theorem continuous_lineVector (m : ι) : Continuous
    fun p : I × {p : Frame ι q × OnePoint (Ambient ι q) |
      ∀ w : Ambient ι q, p.2 = (w : OnePoint (Ambient ι q)) → ∀ i, ∑ k, p.1.1 i k * w k = 0} =>
    lineVector m p.1 p.2.1.1 p.2.1.2 := by
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨s, ⟨⟨f, v⟩, hp⟩⟩
  by_cases hsv : s = 1 ∨ v = ∞
  · intro O hO
    replace hO : O ∈ 𝓝 (∞ : OnePoint (Ambient ι q)) :=
      (lineVector_eq_infty_iff (m := m) (f := f)).2 hsv ▸ hO
    obtain ⟨K, ⟨-, hK⟩, hKO⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hO
    obtain ⟨M₁, hM₁⟩ := (isCompact_univ (X := Frame ι q).prod hK).exists_bound_of_continuousOn
      continuous_frameRadius.continuousOn
    obtain ⟨M₂, hM₂⟩ := (isCompact_univ (X := Frame ι q).prod hK).exists_bound_of_continuousOn
      continuous_perp.continuousOn
    let M : ℝ := max M₁ 0
    have hM : M / (1 + M) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have hB : IsClosed ((↑) '' Metric.closedBall (0 : Ambient ι q) M₂ :
        Set (OnePoint (Ambient ι q))) :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    let U : Set (I × OnePoint (Ambient ι q)) :=
      {z | M / (1 + M) < (z.1 : ℝ)} ∪ Prod.snd ⁻¹' ((↑) '' Metric.closedBall (0 : Ambient ι q) M₂)ᶜ
    have hU : IsOpen U := (isOpen_lt continuous_const
      (continuous_subtype_val.comp continuous_fst)).union (hB.isOpen_compl.preimage continuous_snd)
    refine Filter.mem_map.2 (mem_nhds_iff.2 ⟨(fun p => (p.1, p.2.1.2)) ⁻¹' U, ?_,
      hU.preimage (continuous_fst.prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))), ?_⟩)
    · rintro ⟨s', ⟨⟨f', v'⟩, hp'⟩⟩ hz
      refine hKO ?_
      by_cases hs' : s' = 1
      · exact Or.inr (lineVector_eq_infty_iff.2 (Or.inl hs'))
      induction v' using OnePoint.rec with
      | infty => exact Or.inr (lineVector_infty m s' f')
      | coe w =>
        refine Or.inl ⟨_, fun hy => ?_, (lineVector_coe hs' f' w).symm⟩
        have hr := hM₁ (f', w + stretch s' • f'.1 m) ⟨mem_univ _, hy⟩
        rw [frameRadius_add_smul f' w (hp' w rfl) (stretch_nonneg s') m, Real.norm_eq_abs,
          abs_of_nonneg (stretch_nonneg s')] at hr
        have hw := hM₂ (f', w + stretch s' • f'.1 m) ⟨mem_univ _, hy⟩
        rw [perp_add_smul f' w (hp' w rfl)] at hw
        rcases hz with hz | hz
        · linarith [lt_stretch (le_max_right M₁ 0) hs' hz, le_max_left M₁ 0]
        · exact hz ⟨w, by simpa using hw, rfl⟩
    · rcases hsv with rfl | rfl
      · exact Or.inl (by simpa using hM)
      · exact Or.inr fun h => by simp at h
  · obtain ⟨hs, hv⟩ := not_or.1 hsv
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hv
    let c : (I × Frame ι q) × Ambient ι q → (I × Frame ι q) × OnePoint (Ambient ι q) :=
      Prod.map id (↑)
    have hc : IsOpenEmbedding c := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    have h₁ : ContinuousAt (fun z : (I × Frame ι q) × OnePoint (Ambient ι q) =>
        lineVector m z.1.1 z.1.2 z.2) ((s, f), (w : OnePoint (Ambient ι q))) := by
      refine (hc.continuousAt_iff (x := ((s, f), w))).1 ?_
      have hg : ContinuousAt (fun z : (I × Frame ι q) × Ambient ι q =>
          ((z.2 + stretch z.1.1 • z.1.2.1 m : Ambient ι q) : OnePoint (Ambient ι q)))
          ((s, f), w) := by
        have hf : Continuous fun z : (I × Frame ι q) × Ambient ι q => z.1.2.1 m :=
          (continuous_apply m).comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_fst))
        have hz : Continuous fun z : (I × Frame ι q) × Ambient ι q => (z.1.1 : ℝ) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
        exact OnePoint.continuous_coe.continuousAt.comp (continuous_snd.continuousAt.add
          ((hz.continuousAt.div (continuousAt_const.sub hz.continuousAt)
            (one_sub_pos hs).ne').smul hf.continuousAt))
      refine hg.congr ?_
      filter_upwards [(isOpen_ne.preimage (continuous_fst.comp continuous_fst)).mem_nhds
        (show s ≠ 1 from hs)] with z hz
      exact (lineVector_coe hz z.1.2 z.2).symm
    exact h₁.comp (x := (s, (⟨(f, (w : OnePoint (Ambient ι q))), hp⟩ : _)))
      (f := fun p : I × {p : Frame ι q × OnePoint (Ambient ι q) |
        ∀ w : Ambient ι q, p.2 = (w : OnePoint (Ambient ι q)) → ∀ i, ∑ k, p.1.1 i k * w k = 0} =>
          ((p.1, p.2.1.1), p.2.1.2))
      ((continuous_fst.prodMk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).continuousAt

/-- Suspension commutes with moving along the frame. -/
theorem lineVector_suspendVector (m : ι) (s t : I) (f : Frame ι q)
    (v : OnePoint (Ambient ι q)) :
    lineVector m s f.raise (suspendVector q (t, v)) = suspendVector q (t, lineVector m s f v) := by
  by_cases hs : s = 1
  · subst hs
    rw [lineVector_one, lineVector_one, suspendVector_collapse q t ∞ (.inr (.inr rfl))]
  induction v using OnePoint.rec with
  | infty =>
    rw [suspendVector_collapse q t ∞ (.inr (.inr rfl)), lineVector_infty, lineVector_infty,
      suspendVector_collapse q t ∞ (.inr (.inr rfl))]
  | coe w =>
    rcases intervalChart_cases t with rfl | rfl | ⟨y, rfl⟩
    · rw [suspendVector_collapse q 0 _ (.inl rfl), suspendVector_collapse q 0 _ (.inl rfl),
        lineVector_infty]
    · rw [suspendVector_collapse q 1 _ (.inr (.inl rfl)),
        suspendVector_collapse q 1 _ (.inr (.inl rfl)), lineVector_infty]
    rw [lineVector_coe hs, suspendVector_chart, suspendVector_chart, lineVector_coe hs]
    congr 1
    ext (k | k)
    · simp [splitFirst, Frame.raise]
    · induction k using Fin.cases <;> simp [splitFirst, Frame.raise]

namespace ThomDatum.SphereFibration

variable {D : ThomDatum ι} (S : D.SphereFibration)

/-- Translation of frames by the group is continuous in both. -/
theorem continuous_group_smul_frame :
    Continuous fun p : D.K × Frame ι q => D.ρ p.1 • p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun k => ?_) _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact continuous_finsetSum _ fun l _ => ((continuous_coord_ρ (D := D) i l).comp
    continuous_fst).mul ((Frame.continuous_coord l k).comp continuous_snd)

/-- The Thom spectrum of the trivial bundle `ℝ^ι ⊕ ℝ^q` over the orbits of the group of the
family: the source of the family, one level further. -/
def sphereThom : Spectrum where
  space q := TopCat.of (Quotient (S.sphereSetoid q))
  base q := (Quotient.mk _ (UniversalSpace.point, Frame.standard ι q, ∞) :
    Quotient (S.sphereSetoid q))
  structureMap _ := ⟨S.suspendSphereClass, S.continuous_suspendSphereClass⟩
  structureMap_collapse q := S.sphereSource.structureMap_collapse (q + 1)

variable {S} {N' : Subgroup D.K} {hN' : IsClosed (N' : Set D.K)} (hge : N' ≤ S.group)

/-- A point of the spectrum of the whole group, without the orthogonality. -/
def zeroClass : (widened (D := D) N' hN').ThomSpace q → Quotient (S.sphereSetoid q) :=
  Quotient.map (fun p => p.1) fun a b h => by
    rcases h with h | ⟨g, hg, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨g, hge hg, rfl⟩

/-- The spectrum of the whole group in the Thom spectrum of the trivial bundle. -/
def zeroSection : (widened (D := D) N' hN').madsenTillmann ⟶ S.sphereThom where
  app q := ⟨zeroClass hge, continuous_subtype_val.quotient_map' _⟩
  map_base _ := rfl
  comm q t x := by
    induction x using Quotient.inductionOn with
    | _ a => rfl

/-- The point of the Thom spectrum on the line through a point of the spectrum of `N`. -/
def linePoint (z : I × D.Point q) : D.SpherePoint q :=
  (z.2.1.1, z.2.1.2.1, lineVector S.last z.1 z.2.1.2.1 z.2.1.2.2)

/-- The points on lines depend continuously on time and point. -/
theorem continuous_linePoint : Continuous (linePoint (S := S) (q := q)) := by
  have hp : Continuous fun z : I × D.Point q => z.2.1 := continuous_subtype_val.comp continuous_snd
  exact (continuous_fst.comp hp).prodMk ((continuous_fst.comp (continuous_snd.comp hp)).prodMk
    ((continuous_lineVector S.last).comp (f := fun z : I × D.Point q =>
        (z.1, (⟨z.2.1.2, z.2.2⟩ : {p : Frame ι q × OnePoint (Ambient ι q) |
          ∀ w : Ambient ι q, p.2 = (w : OnePoint (Ambient ι q)) → ∀ i, ∑ k, p.1.1 i k * w k = 0})))
      (continuous_fst.prodMk ((continuous_snd.comp hp).subtype_mk _))))

/-- The class on the line through a class. -/
def lineClass (z : I × D.ThomSpace q) : Quotient (S.sphereSetoid q) :=
  Quotient.lift (fun a => Quotient.mk _ (linePoint (S := S) (z.1, a))) (fun a b h => by
    rcases h with ⟨ha, hb⟩ | ⟨g, hg, rfl⟩
    · exact Quotient.sound (Or.inl ⟨lineVector_eq_infty_iff.2 (Or.inr ha),
        lineVector_eq_infty_iff.2 (Or.inr hb)⟩)
    · refine Quotient.sound (Or.inr ⟨g, ((S.mem_N g).1 hg).1, Prod.ext rfl (Prod.ext rfl ?_)⟩)
      have hrow : (D.ρ g • a.1.2.1).1 S.last = a.1.2.1.1 S.last := by
        rw [Frame.smul_coe]
        simp [((S.mem_N g).1 hg).2, Finset.sum_ite_eq]
      show lineVector S.last z.1 a.1.2.1 a.1.2.2 =
        lineVector S.last z.1 (D.ρ g • a.1.2.1) a.1.2.2
      simp only [lineVector, hrow]) z.2

/-- The classes on lines depend continuously on time and class. -/
theorem continuous_lineClass : Continuous (lineClass (S := S) (q := q)) :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_right (g := lineClass (S := S))
    (continuous_quotient_mk'.comp continuous_linePoint)

/-- The lines, as a homotopy of maps of spectra. -/
def lineHomotopy (S : D.SphereFibration) : D.madsenTillmann ⟶ S.sphereThom.paths where
  app q := ⟨fun x => (⟨fun s => lineClass (S := S) (s, x),
      continuous_lineClass.comp (continuous_id.prodMk continuous_const)⟩ :
        C(I, S.sphereThom.space q)),
    ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_lineClass.comp (continuous_snd.prodMk continuous_fst))⟩
  map_base q := ContinuousMap.ext fun s =>
    Quotient.sound (Or.inl ⟨lineVector_eq_infty_iff.2 (Or.inr rfl), rfl⟩)
  comm q t x := by
    induction x using Quotient.inductionOn with
    | _ a =>
      refine ContinuousMap.ext fun s => congrArg (Quotient.mk _) ?_
      exact Prod.ext rfl (Prod.ext rfl (lineVector_suspendVector S.last s t _ _))

variable (hD : D.N ≤ N')

/-- The lines begin at the zero section. -/
theorem lineHomotopy_zero :
    S.lineHomotopy ≫ S.sphereThom.pathsEval 0 =
      widen (D := D) N' hN' hD ≫ zeroSection hge :=
  Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => by
    induction x using Quotient.inductionOn with
    | _ a => exact congrArg (Quotient.mk _) (Prod.ext rfl (Prod.ext rfl (lineVector_zero _ _ _))))

/-- The lines end at the base point. -/
theorem lineHomotopy_one :
    S.lineHomotopy ≫ S.sphereThom.pathsEval 1 = Spectrum.trivialMap _ _ :=
  Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => by
    induction x using Quotient.inductionOn with
    | _ a => exact Quotient.sound (Or.inl ⟨lineVector_one _ _ _, rfl⟩))

/-- The comparison of the cone of the quotient map with the Thom spectrum of the trivial
bundle. -/
def coneToThom : Spectrum.cofibre (widen (D := D) N' hN' hD) ⟶ S.sphereThom :=
  Spectrum.cofibreDesc _ (zeroSection hge) S.lineHomotopy (lineHomotopy_zero hge hD)
    lineHomotopy_one

/-- Every point of the cone lies on the cone of a point. -/
theorem exists_coneMap (c : Spectrum.CofibreSpace (widen (D := D) N' hN' hD) q) :
    ∃ (s : I) (p : D.Point q),
      c = Spectrum.coneMap (widen (D := D) N' hN' hD) q (s, (Quotient.mk _ p : D.ThomSpace q)) := by
  induction c using Spectrum.cofibre_induction with
  | cone s x =>
    induction x using Quotient.inductionOn with
    | _ p => exact ⟨s, p, rfl⟩
  | target y =>
    induction y using Quotient.inductionOn with
    | _ p =>
      exact ⟨0, p, (Spectrum.coneMap_zero (widen (D := D) N' hN' hD)
        (Quotient.mk _ p : D.ThomSpace q)).symm⟩

/-- A point of the cone at its end or over infinity is the base point. -/
theorem coneMap_eq_base {s : I} {p : D.Point q} (h : s = 1 ∨ p.1.2.2 = ∞) :
    Spectrum.coneMap (widen (D := D) N' hN' hD) q (s, (Quotient.mk _ p : D.ThomSpace q)) =
      (Spectrum.cofibre (widen (D := D) N' hN' hD)).base q := by
  rcases h with rfl | h
  · exact Spectrum.coneMap_one _ _
  · rw [show (Quotient.mk _ p : D.ThomSpace q) = D.basePoint q from
      Quotient.sound (Or.inl ⟨h, rfl⟩)]
    exact Spectrum.coneMap_base _ _

variable (hle : S.group ≤ N')
include hle

/-- Different points of the cone have different images. -/
theorem coneToThom_injective : Function.Injective ((coneToThom (hN' := hN') hge hD).app q) := by
  intro c₁ c₂ h
  obtain ⟨s, p, rfl⟩ := exists_coneMap hD c₁
  obtain ⟨t, p', rfl⟩ := exists_coneMap hD c₂
  rcases Quotient.exact (show (Quotient.mk _ (linePoint (S := S) (s, p)) :
      Quotient (S.sphereSetoid q)) = Quotient.mk _ (linePoint (S := S) (t, p')) from h)
    with ⟨h₁, h₂⟩ | ⟨g, hg, hgp⟩
  · exact (coneMap_eq_base hD (lineVector_eq_infty_iff.1 h₁)).trans
      (coneMap_eq_base hD (lineVector_eq_infty_iff.1 h₂)).symm
  obtain ⟨⟨e, f, v⟩, hv⟩ := p
  obtain ⟨⟨e', f', v'⟩, hv'⟩ := p'
  simp only [smulSpherePoint, linePoint, Prod.mk.injEq] at hgp
  obtain ⟨rfl, rfl, hx⟩ := hgp
  by_cases hs : s = 1 ∨ v = ∞
  · refine (coneMap_eq_base hD hs).trans (coneMap_eq_base hD ?_).symm
    exact lineVector_eq_infty_iff.1 (hx.symm.trans (lineVector_eq_infty_iff.2 hs))
  have ht : ¬(t = 1 ∨ v' = ∞) := fun ht =>
    hs (lineVector_eq_infty_iff.1 (hx.trans (lineVector_eq_infty_iff.2 ht)))
  obtain ⟨hs1, hvi⟩ := not_or.1 hs
  obtain ⟨ht1, hvi'⟩ := not_or.1 ht
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hvi
  obtain ⟨w', rfl⟩ := OnePoint.ne_infty_iff_exists.1 hvi'
  rw [lineVector_coe hs1, lineVector_coe ht1] at hx
  have hx := OnePoint.coe_injective hx
  have hr := congrArg (frameRadius (D.ρ g • f)) hx
  rw [frameRadius_smul, frameRadius_add_smul f w (hv w rfl) (stretch_nonneg s),
    frameRadius_add_smul _ w' (hv' w' rfl) (stretch_nonneg t)] at hr
  obtain rfl := stretch_injective hs1 ht1 hr
  have hw := congrArg (perp (D.ρ g • f)) hx
  rw [perp_smul, perp_add_smul f w (hv w rfl), perp_add_smul _ w' (hv' w' rfl)] at hw
  subst hw
  by_cases h0 : stretch s = 0
  · obtain rfl : s = 0 := stretch_injective hs1 zero_ne_one (h0.trans stretch_zero.symm)
    refine (Spectrum.coneMap_zero (widen (D := D) N' hN' hD) _).trans (Eq.trans ?_
      (Spectrum.coneMap_zero (widen (D := D) N' hN' hD) _).symm)
    exact congrArg (Spectrum.coneTarget (widen (D := D) N' hN' hD) q)
      (Quotient.sound (Or.inr ⟨g, hle hg, Subtype.ext rfl⟩))
  · have hlast : f.1 S.last = (D.ρ g • f).1 S.last :=
      smul_right_injective _ h0 (add_left_cancel hx)
    refine congrArg (fun z => Spectrum.coneMap _ q (s, z)) (Quotient.sound (Or.inr
      ⟨g, (S.mem_N g).2 ⟨hg, fun j => ?_⟩, Subtype.ext rfl⟩))
    have hz : ∀ i, ∑ k, f.1 i k * (0 : Ambient ι q) k = 0 := fun i => by simp
    have e := congrArg (fun y => frameCoord f ((0 : Ambient ι q) + y) j) hlast
    simp only [Frame.smul_coe] at e
    rw [frameCoord_add_sum f 0 hz, ← one_smul ℝ (f.1 S.last), ← single_smul_sum,
      frameCoord_add_sum f 0 hz] at e
    rw [← e]
    simp [eq_comm]

/-- The incidence of a point of the Thom spectrum with a rotation, a length and an orthogonal
vector. -/
abbrev Incidence (S : D.SphereFibration) (q : ℕ) : Type :=
  {p : {p : (S.group × I × OnePoint (Ambient ι q)) × D.SpherePoint q //
      ∀ w : Ambient ι q, p.1.2.2 = (w : OnePoint (Ambient ι q)) →
        ∀ i, ∑ k, (D.ρ (p.1.1 : D.K) • p.2.2.1).1 i k * w k = 0} //
    lineVector S.last p.1.1.2.1 (D.ρ (p.1.1.1 : D.K) • p.1.2.2.1) p.1.1.2.2 = p.1.2.2.2}

omit hle in
/-- Every point lies in the incidence over it, and the projection is a closed map, so a quotient
map. -/
theorem isQuotientMap_incidence :
    IsQuotientMap fun p : Incidence S q => p.1.1.2 := by
  have : CompactSpace S.group := isCompact_iff_compactSpace.1 S.isClosed_group.isCompact
  have hf : Continuous fun p : (S.group × I × OnePoint (Ambient ι q)) × D.SpherePoint q =>
      (D.ρ (p.1.1 : D.K) • p.2.2.1, p.1.2.2) :=
    (continuous_group_smul_frame.comp ((continuous_subtype_val.comp
      (continuous_fst.comp continuous_fst)).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have hc₁ : IsClosed {p : (S.group × I × OnePoint (Ambient ι q)) × D.SpherePoint q |
      ∀ w : Ambient ι q, p.1.2.2 = (w : OnePoint (Ambient ι q)) →
        ∀ i, ∑ k, (D.ρ (p.1.1 : D.K) • p.2.2.1).1 i k * w k = 0} :=
    isClosed_orthogonal.preimage hf
  have hc₂ : IsClosed {p : {p : (S.group × I × OnePoint (Ambient ι q)) × D.SpherePoint q //
      ∀ w : Ambient ι q, p.1.2.2 = (w : OnePoint (Ambient ι q)) →
        ∀ i, ∑ k, (D.ρ (p.1.1 : D.K) • p.2.2.1).1 i k * w k = 0} |
      lineVector S.last p.1.1.2.1 (D.ρ (p.1.1.1 : D.K) • p.1.2.2.1) p.1.1.2.2 = p.1.2.2.2} :=
    isClosed_eq ((continuous_lineVector S.last).comp
      ((continuous_fst.comp (continuous_snd.comp
        (continuous_fst.comp continuous_subtype_val))).prodMk
        ((hf.comp continuous_subtype_val).subtype_mk fun p => p.2)))
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  refine IsClosedMap.isQuotientMap ?_ (continuous_snd.comp
    (continuous_subtype_val.comp continuous_subtype_val)) fun a => ?_
  · exact isClosedMap_snd_of_compactSpace.comp (hc₁.isClosedEmbedding_subtypeVal.isClosedMap.comp
      hc₂.isClosedEmbedding_subtypeVal.isClosedMap)
  · obtain ⟨e, f, x⟩ := a
    induction x using OnePoint.rec with
    | infty =>
      exact ⟨⟨⟨((1, 0, ∞), (e, f, ∞)), fun w hw => absurd hw.symm (coe_ne_infty w)⟩,
        lineVector_infty _ _ _⟩, rfl⟩
    | coe x =>
      obtain ⟨h, hh⟩ := S.exists_rotated (e, f, (x : OnePoint (Ambient ι q)))
      have hr : 0 ≤ frameRadius f x := Real.sqrt_nonneg _
      refine ⟨⟨⟨((h, shrink (frameRadius f x) hr, (perp f x : OnePoint (Ambient ι q))),
        (e, f, (x : OnePoint (Ambient ι q)))), fun w hw i => ?_⟩, ?_⟩, rfl⟩
      · obtain rfl := OnePoint.coe_injective hw
        rw [← perp_smul (D.ρ (h : D.K)) f x]
        exact sum_mul_perp _ _ i
      · rw [lineVector_coe (shrink_ne_one _ hr), stretch_shrink, Frame.smul_coe, Finset.smul_sum]
        refine congrArg OnePoint.some ?_
        simp only [smul_smul, hh x rfl]
        simp [perp]

/-- The comparison is a stable equivalence: a homeomorphism in every level. -/
theorem stableEquivalences_coneToThom :
    stableEquivalences (coneToThom (hN' := hN') hge hD) := by
  let π : ∀ q, Incidence S q → Quotient (S.sphereSetoid q) := fun _ p => Quotient.mk _ p.1.1.2
  let lift : ∀ q, Incidence S q → Spectrum.CofibreSpace (widen (D := D) N' hN' hD) q := fun q p =>
    Spectrum.coneMap (widen (D := D) N' hN' hD) q (p.1.1.1.2.1, (Quotient.mk _
      ⟨((p.1.1.1.1 : D.K) • p.1.1.2.1, D.ρ (p.1.1.1.1 : D.K) • p.1.1.2.2.1, p.1.1.1.2.2),
        p.1.2⟩ : D.ThomSpace q))
  have hlift : ∀ q p, (coneToThom hge hD).app q (lift q p) = π q p := fun q p =>
    (Quotient.sound (Or.inr ⟨(p.1.1.1.1 : D.K), p.1.1.1.1.2,
      Prod.ext rfl (Prod.ext rfl p.2.symm)⟩)).symm
  have hπ : ∀ q, IsQuotientMap (π q) := fun q =>
    isQuotientMap_quotient_mk'.comp isQuotientMap_incidence
  have hbij : ∀ q, Function.Bijective ((coneToThom (hN' := hN') hge hD).app q) := fun q =>
    ⟨coneToThom_injective hge hD hle, fun y => (hπ q).surjective y |>.elim fun p hp =>
      ⟨lift q p, (hlift q p).trans hp⟩⟩
  let e := fun q => Equiv.ofBijective _ (hbij q)
  have hc : ∀ q, Continuous (e q).symm := fun q => (hπ q).continuous_iff.2 (by
    have h : (e q).symm ∘ π q = lift q :=
      funext fun p => (e q).symm_apply_eq.2 (hlift q p).symm
    show Continuous ((e q).symm ∘ π q)
    refine h.symm ▸ ?_
    refine (map_continuous (Spectrum.coneMap _ q)).comp (Continuous.prodMk ?_ ?_)
    · exact continuous_fst.comp (continuous_snd.comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val)))
    · refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
      have hh : Continuous fun p : Incidence S q => (p.1.1.1.1 : D.K) :=
        continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_subtype_val)))
      have ha : Continuous fun p : Incidence S q => p.1.1.2 :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
      exact (hh.smul (continuous_fst.comp ha)).prodMk ((continuous_group_smul_frame.comp
        (hh.prodMk (continuous_fst.comp (continuous_snd.comp ha)))).prodMk
        (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_subtype_val))))))
  exact stableEquivalences_of_eventually_inverse _ 0 (fun q _ => ⟨(e q).symm, hc q⟩)
    (fun q _ => (e q).apply_symm_apply) fun q _ => (e q).symm_apply_apply

end ThomDatum.SphereFibration

end StableHomotopy

end Canon

end
