/-
Tests for oriented bands and band surgery.
-/
import Canon.Kirby.BandSum
import Canon.Lemmas.Kirby.BandSumDirection
import Canon.Lemmas.Links3.Knot.CircleBandArcs
import Canon.Published3.Knot.BandSurgery

/-!
# Tests for `Published3.IsOrientedBand` and `Published3.IsBandSurgery`

The strip between two round circles of a plane, both run counterclockwise, is an oriented band, and
surgery along it gives the stadium around the two circles, run counterclockwise.
-/

namespace Published3

open scoped Manifold ContDiff Function
open Real Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n m : ℕ}
  {ι κ : Type*}

/-! ### Oriented bands -/

/-- Non-example: an oriented band for a link is not one for the reversed link. -/
theorem IsOrientedBand.not_reverse {b : ℝ × ℝ → M} {L : Knot.Link I M n} (h : IsOrientedBand b L) :
    ¬ IsOrientedBand b L.reverse := by
  rintro ⟨-, -, -, hmem, h'⟩
  have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨k, u, hu⟩ := Knot.Link.mem_carrier.1 ((hmem 0 h0).2 (Or.inl rfl))
  obtain ⟨r, hr, -, e⟩ := h.2.2.2.2 0 h0 k (-u) hu
  obtain ⟨r', hr', -, e'⟩ := h' 0 h0 k u hu
  have e'' : mfderiv 𝓘(ℝ, ℝ) I (L.reverse k) u (1 : ℝ) =
      (-1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) I (L k) (-u) (1 : ℝ) :=
    Kirby.mfderiv_comp_reparam_apply ((L.contMDiff k).mdifferentiableAt (by simp))
      (hasDerivAt_neg _)
  have key : ∀ w : E, w ≠ 0 → ∀ v v' : E, v = r • w → v' = r' • w → v' ≠ (-1 : ℝ) • v := by
    rintro w hw _ _ rfl rfl h
    rw [smul_smul, neg_one_mul] at h
    linarith [smul_left_injective ℝ hw h, hr rfl, hr' rfl]
  refine key _ (fun h1 => ?_) _ _ e e' e''
  have h2 := h.2.2.1 0 h0 (h1.trans (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I b 0)).symm)
  exact one_ne_zero (congrArg Prod.snd h2)

/-! ### Surgery -/

/-- Property: surgery removes the open edges of the bands from the link. -/
theorem IsBandSurgery.notMem_carrier {b : ι → ℝ × ℝ → M} {L : Knot.Link I M n}
    {K : Knot.Link I M m} (h : IsBandSurgery b L K) (i : ι) {p : ℝ × ℝ} (hp : p.1 = 0 ∨ p.1 = 1)
    (hp' : p.2 ∈ Ioo (0 : ℝ) 1) : b i p ∉ K.carrier := by
  intro hK
  obtain ⟨c, d, e, -, hcd⟩ := h.2.2.2.1 i
  have h1 : p.1 ∉ Ioo (0 : ℝ) 1 := by rcases hp with h | h <;> rw [h] <;> simp
  have hmem : p ∈ Icc (0 : ℝ × ℝ) 1 := by
    refine ⟨⟨?_, hp'.1.le⟩, ⟨?_, hp'.2.le⟩⟩ <;> rcases hp with h | h <;> simp [h]
  have hu : ∀ u : unitInterval, u ∉ Ioo 0 1 → u = 0 ∨ u = 1 := fun u hu => by
    by_contra! h
    exact hu ⟨unitInterval.pos_iff_ne_zero.2 h.1, unitInterval.lt_one_iff_ne_one.2 h.2⟩
  rcases e.subset ⟨hK, hmem⟩ with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rcases hu u fun h => h1 (hcd u h).1 with rfl | rfl
    · simp at hp'
    · simp at hp'
  · rcases hu u fun h => h1 (hcd u h).2 with rfl | rfl
    · simp at hp'
    · simp at hp'

/-- Property: surgery changes the link, as soon as there is a band. -/
theorem IsBandSurgery.carrier_ne [Nonempty ι] {b : ι → ℝ × ℝ → M} {L : Knot.Link I M n}
    {K : Knot.Link I M m} (h : IsBandSurgery b L K) : K.carrier ≠ L.carrier := by
  intro e
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hp : ((0, 1 / 2) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := by
    constructor <;> constructor <;> norm_num
  refine h.notMem_carrier i (p := (0, 1 / 2)) (Or.inl rfl) (by norm_num) ?_
  rw [e]
  exact ((h.1 i).2.2.2.1 _ hp).2 (Or.inl rfl)

/-- Property: surgery does not change the points of the link off the bands. -/
theorem IsBandSurgery.mem_carrier_iff {b : ι → ℝ × ℝ → M} {L : Knot.Link I M n}
    {K : Knot.Link I M m} (h : IsBandSurgery b L K) {x : M} (hx : ∀ i, x ∉ b i '' Icc 0 1) :
    x ∈ K.carrier ↔ x ∈ L.carrier := by
  have h1 := Set.ext_iff.1 h.2.2.1 x
  rwa [mem_sdiff, mem_sdiff, and_iff_left, and_iff_left] at h1 <;>
    exact fun hU => (mem_iUnion.1 hU).elim hx

/-- Property: surgery along two disjoint families of bands, one after the other, is surgery along
the joint family. -/
theorem IsBandSurgery.trans {l : ℕ} {b : ι → ℝ × ℝ → M} {c : κ → ℝ × ℝ → M} {L : Knot.Link I M n}
    {K : Knot.Link I M m} {J : Knot.Link I M l} (h : IsBandSurgery b L K)
    (h' : IsBandSurgery c K J) (hbc : ∀ i j, Disjoint (b i '' Icc 0 1) (c j '' Icc 0 1)) :
    IsBandSurgery (Sum.elim b c) L J := by
  have hKL : ∀ j, ∀ x ∈ c j '' Icc 0 1, (x ∈ K.carrier ↔ x ∈ L.carrier) := fun j x hx =>
    h.mem_carrier_iff fun i hi => disjoint_left.1 (hbc i j) hi hx
  have hJK : ∀ i, ∀ x ∈ b i '' Icc 0 1, (x ∈ J.carrier ↔ x ∈ K.carrier) := fun i x hx =>
    h'.mem_carrier_iff fun j hj => disjoint_left.1 (hbc i j) hx hj
  have hr : ∀ r₁ r₂ : ℝ, ∀ x y z : E, x = r₁ • y → y = r₂ • z → x = (r₁ * r₂) • z := by
    rintro r₁ r₂ _ _ z rfl rfl
    rw [smul_smul]
  refine ⟨?_, ?_, ?_, ?_, fun k u i v e => ?_⟩
  · rintro (i | j)
    · exact h.1 i
    · obtain ⟨hs, hinj, himm, hmem, hdir⟩ := h'.1 j
      refine ⟨hs, hinj, himm, fun p hp => (hKL j _ ⟨p, hp, rfl⟩).symm.trans (hmem p hp),
        fun p hp i u hu => ?_⟩
      obtain ⟨k, v, hv⟩ := Knot.Link.mem_carrier.1 ((hKL j _ ⟨p, hp, rfl⟩).2
        (Knot.Link.mem_carrier.2 ⟨i, u, hu⟩))
      obtain ⟨r, h0, h1, e⟩ := hdir p hp k v hv
      obtain ⟨s, hs, e'⟩ := h.2.2.2.2 k v i u (hv.trans hu.symm)
      refine ⟨s⁻¹ * r, fun hp => mul_pos (inv_pos.2 hs) (h0 hp),
        fun hp => mul_neg_of_pos_of_neg (inv_pos.2 hs) (h1 hp), hr s⁻¹ r _ _ _ ?_ e⟩
      exact (inv_smul_eq_iff₀ hs.ne').2 e' |>.symm
  · rintro (i | i) (j | j) hij
    · exact h.2.1 fun e => hij (congrArg _ e)
    · exact hbc i j
    · exact (hbc j i).symm
    · exact h'.2.1 fun e => hij (congrArg _ e)
  · ext x
    refine and_congr_left fun hx => ?_
    rw [mem_iUnion, not_exists] at hx
    exact (h'.mem_carrier_iff fun j => hx (Sum.inr j)).trans
      (h.mem_carrier_iff fun i => hx (Sum.inl i))
  · rintro (i | j)
    · obtain ⟨c, d, e, hcd⟩ := h.2.2.2.1 i
      refine ⟨c, d, ?_, hcd⟩
      rw [← e]
      ext p
      exact and_congr_left fun hp => hJK i _ ⟨p, hp, rfl⟩
    · exact h'.2.2.2.1 j
  · have hx : L i v ∈ K.carrier := by
      by_cases hb : ∃ j, L i v ∈ c j '' Icc 0 1
      · obtain ⟨j, hj⟩ := hb
        exact (hKL j _ hj).2 (Knot.Link.mem_carrier.2 ⟨i, v, rfl⟩)
      · exact (h'.mem_carrier_iff (not_exists.1 hb)).1 (Knot.Link.mem_carrier.2 ⟨k, u, e⟩)
    obtain ⟨l, w, hw⟩ := Knot.Link.mem_carrier.1 hx
    obtain ⟨r, hr0, er⟩ := h'.2.2.2.2 k u l w (e.trans hw.symm)
    obtain ⟨s, hs0, es⟩ := h.2.2.2.2 l w i v hw
    exact ⟨r * s, mul_pos hr0 hs0, hr r s _ _ _ er es⟩

/-- Property: the corners of the bands stay on the link. -/
theorem IsBandSurgery.corner_mem {b : ι → ℝ × ℝ → M} {L : Knot.Link I M n} {K : Knot.Link I M m}
    (h : IsBandSurgery b L K) (i : ι) {p : ℝ × ℝ} (hp : p.1 = 0 ∨ p.1 = 1)
    (hp' : p.2 = 0 ∨ p.2 = 1) : b i p ∈ K.carrier := by
  obtain ⟨c, d, e, -, -⟩ := h.2.2.2.1 i
  have hpcd : p ∈ range c ∪ range d := by
    obtain ⟨s, t⟩ := p
    rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
    exacts [Or.inl ⟨0, c.source⟩, Or.inr ⟨0, d.source⟩, Or.inl ⟨1, c.target⟩, Or.inr ⟨1, d.target⟩]
  exact (e.superset hpcd).1

/-- Property: surgery along a band between the two components of a link that gives a knot is the
band sum of the two components. -/
theorem IsBandSurgery.isBandSum {b : ℝ × ℝ → M} {L : Knot.Link I M 2} {K : Knot.Link I M 1}
    (h : IsBandSurgery (fun _ : Unit => b) L K)
    (hb : Kirby.IsBand b (L.component 0) (L.component 1)) :
    Kirby.IsBandSum b (L.component 0) (L.component 1) K := by
  have hL : ∀ x, x ∈ L.carrier ↔ x ∈ (L.component 0).carrier ∨ x ∈ (L.component 1).carrier := by
    intro x
    simp only [Knot.Link.mem_carrier, Fin.exists_fin_two, Fin.exists_fin_one]
    rfl
  have key : ∀ x ∈ L.carrier, x ∉ K.carrier → ∃ p : ℝ × ℝ, (p.1 = 0 ∨ p.1 = 1) ∧
      p.2 ∈ Ioo (0 : ℝ) 1 ∧ b p = x := by
    intro x hx hx'
    by_cases hxb : x ∈ b '' Icc 0 1
    · obtain ⟨p, hp, rfl⟩ := hxb
      have hp1 := ((h.1 ()).2.2.2.1 p hp).1 hx
      refine ⟨p, hp1, ⟨lt_of_le_of_ne hp.1.2 fun h0 => hx' ?_,
        lt_of_le_of_ne hp.2.2 fun h0 => hx' ?_⟩, rfl⟩
      · exact h.corner_mem () hp1 (Or.inl h0.symm)
      · exact h.corner_mem () hp1 (Or.inr h0)
    · exact (hx' ((h.mem_carrier_iff fun _ => hxb).2 hx)).elim
  have hmem : ∀ p : ℝ × ℝ, (p.1 = 0 ∨ p.1 = 1) → p.2 ∈ Ioo (0 : ℝ) 1 → p ∈ Icc (0 : ℝ × ℝ) 1 := by
    rintro ⟨s, t⟩ (rfl | rfl) ht
    exacts [⟨⟨le_rfl, ht.1.le⟩, ⟨zero_le_one, ht.2.le⟩⟩,
      ⟨⟨zero_le_one, ht.1.le⟩, ⟨le_rfl, ht.2.le⟩⟩]
  refine ⟨hb, ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    intro x h0 h1
    obtain ⟨_, u, rfl⟩ := Knot.Link.mem_carrier.1 h0
    obtain ⟨_, v, hv⟩ := Knot.Link.mem_carrier.1 h1
    exact one_ne_zero (L.injective hv).1
  · by_cases hxb : x ∈ b '' Icc 0 1
    · exact Or.inl (Or.inr hxb)
    · exact ((hL x).1 ((h.mem_carrier_iff fun _ => hxb).1 hx)).imp Or.inl id
  · rintro x ⟨hx, hx'⟩
    by_contra hK
    obtain ⟨p, hp, hp', rfl⟩ := key x ((hL x).2 (Or.inl hx)) hK
    exact hx' ⟨p, ⟨(hb.2.2.2.1 p (hmem p hp hp')).1 hx, hp'⟩, rfl⟩
  · rintro x ⟨hx, hx'⟩
    by_contra hK
    obtain ⟨p, hp, hp', rfl⟩ := key x ((hL x).2 (Or.inr hx)) hK
    exact hx' ⟨p, ⟨(hb.2.2.2.2 p (hmem p hp hp')).1 hx, hp'⟩, rfl⟩
  · rw [disjoint_right]
    rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
    exact h.notMem_carrier () hp hp'

end General

/-! ### Two circles and the stadium -/

open Kirby.CircleBand

/-- Example: the strip between the facing arcs of two round circles of a plane, both run
counterclockwise, is an oriented band for the link of the two circles. -/
theorem isOrientedBand_strip {a : ℝ} (ha : 0 < a) (ha' : a < π / 2) :
    IsOrientedBand (band a) (Knot.unlink 2) := by
  refine ⟨contMDiff_band a, injOn_band ha ha', fun p hp => mfderiv_band_injective ha ha' hp,
    fun p hp => ?_, fun p hp k u hu => exists_mfderiv_unlink_eq ha ha' hp hu⟩
  rw [carrier_unlink_two, mem_union, band_mem_range_xyCircle_zero_iff ha ha' hp,
    band_mem_range_xyCircle_three_iff ha ha' hp]

/-- Example: surgery on two round circles of a plane, both run counterclockwise, along the strip
between them gives the stadium around the two circles, run counterclockwise. -/
theorem isBandSurgery_stadium :
    IsBandSurgery (fun _ : Unit => band (π / 3)) (Knot.unlink 2) Kirby.CircleBand.knot.reverse := by
  have hK : Kirby.CircleBand.knot.reverse.carrier = range curve := by
    rw [Knot.Link.carrier_reverse, carrier_knot]
  refine ⟨fun _ => isOrientedBand_strip (by positivity) (by linarith [pi_pos]),
    fun i j h => (h (Subsingleton.elim i j)).elim, ?_, fun _ => ⟨lowerArc, upperArc, ?_,
      disjoint_arcs, fun u hu => arcs_fst_mem hu⟩, fun k u l v h => ?_⟩
  · rw [hK, iUnion_const, range_curve_diff_band]
  · rw [hK, preimage_band_range_curve]
  · have hk : Kirby.CircleBand.knot.reverse k = fun u => curve (-u) := rfl
    obtain ⟨r, hr, hd⟩ := exists_deriv_curve_eq (θ := -u) h
    rw [Knot.mfderiv_apply_one_eq_deriv, Knot.mfderiv_apply_one_eq_deriv, hk]
    have hd' : deriv (fun u => curve (-u)) u = -r • deriv (Knot.unlink 2 l) v := by
      rw [deriv_comp_neg, hd, neg_smul]
    exact ⟨-r, neg_pos.2 hr, hd'⟩

/-- Non-example: the stadium run clockwise is not obtained by this surgery. -/
theorem not_isBandSurgery_stadium :
    ¬ IsBandSurgery (fun _ : Unit => band (π / 3)) (Knot.unlink 2) Kirby.CircleBand.knot := by
  intro h
  have hc : curve π = Knot.unlink 2 0 π := by
    rw [unlink_two_zero, curve_of_cos_le (by rw [cos_pi]; norm_num), sin_pi, mul_zero, zero_add]
  obtain ⟨r, hr, e⟩ := h.2.2.2.2 0 π 0 π hc
  obtain ⟨s, hs, e'⟩ := exists_deriv_curve_eq hc
  rw [Knot.mfderiv_apply_one_eq_deriv, Knot.mfderiv_apply_one_eq_deriv] at e
  have hw : deriv (Knot.unlink 2 0) π ≠ 0 := by
    rw [show Knot.unlink 2 0 = Knot.xyCircle 0 from funext unlink_two_zero]
    exact Knot.deriv_xyCircle_ne_zero 0 π
  linarith [smul_left_injective ℝ hw (e'.symm.trans e)]

end Published3
