import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.TwoZeros

/-!
# Reducing the crossings of two sections

A diagram with one section in a region is changed, keeping the value of its union with a second
one, until the sections cross at most once. A single crossing moves anywhere along the base.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.GraphRegion

variable {S : MarkedSurface} {R : GraphRegion S} {A B B' : CurveDiagram S} {g g' h : ℝ → ℝ}

variable (R) in
/-- A diagram without crossings that is in general position with `A` and runs through the region
along the section `g`. -/
structure RunsAlong (A B : CurveDiagram S) (g : ℝ → ℝ) : Prop where
  isCrossingless : B.IsCrossingless
  isInGeneralPosition : A.IsInGeneralPosition B
  isSection : R.IsSection g
  inter_carrier : B.image ∩ R.carrier = R.graph g

/-- The places in the open base at which the two sections agree. -/
def commonPlaces (R : GraphRegion S) (g h : ℝ → ℝ) : Set ℝ := {u ∈ Ioo R.a R.b | g u - h u = 0}

namespace RunsAlong

variable (hB : R.RunsAlong A B g) (hA : A.image ∩ R.carrier = R.graph h)

include hB hA

lemma finite_commonPlaces : (R.commonPlaces g h).Finite := by
  refine (hB.isInGeneralPosition.union.finite_crossingPoints.subset ?_).of_finite_image
    (f := fun u => R.coords.invFun (planePoint u (g u))) ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact mem_crossingPoints_union hB.isSection hB.isInGeneralPosition hA hB.inter_carrier hu.1 hu.2
  · intro u hu v hv e
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0)
      (R.coords.symm.injOn (R.bandRegion_subset_target (hB.isSection.mem_band hu.1))
        (R.bandRegion_subset_target (hB.isSection.mem_band hv.1)) e)

lemma deriv_ne_zero (hh : R.IsSection h) {u : ℝ} (hu : u ∈ R.commonPlaces g h) :
    deriv (fun u => g u - h u) u ≠ 0 :=
  deriv_sub_ne_zero hB.isSection hh hA hB.inter_carrier hB.isInGeneralPosition hu.1 hu.2

/-- A section transverse to the second one and with the same germs at the sides is run along by a
diagram with the same points outside the region. -/
lemma exists_runsAlong (hAc : A.IsCrossingless) (hh : R.IsSection h) (hg' : R.IsSection g')
    (ha : g =ᶠ[𝓝[Icc R.a R.b] R.a] g') (hb : g =ᶠ[𝓝[Icc R.a R.b] R.b] g')
    (hz : ∀ u ∈ Ioo R.a R.b, g' u - h u = 0 → deriv (fun u => g' u - h u) u ≠ 0) :
    ∃ B', R.RunsAlong A B' g' ∧ B'.image \ R.carrier = B.image \ R.carrier := by
  obtain ⟨B', -, hc, hgp, hin, hout⟩ := exists_variant hB.isSection hh hg' hb ha hA
    hB.inter_carrier hB.isInGeneralPosition hAc hB.isCrossingless hz
  exact ⟨B', ⟨hc, hgp, hg', hin⟩, hout⟩

/-- Two of at least two crossings are removed. -/
theorem exists_fewer (hS : CrossingCalculus S) (hAc : A.IsCrossingless) (hh : R.IsSection h)
    (hn : 2 ≤ (R.commonPlaces g h).ncard) :
    ∃ (B' : CurveDiagram S) (f : ℝ → ℝ) (hB' : R.RunsAlong A B' f),
      g =ᶠ[𝓝[Icc R.a R.b] R.a] f ∧ g =ᶠ[𝓝[Icc R.a R.b] R.b] f ∧
      B'.image \ R.carrier = B.image \ R.carrier ∧
      (R.commonPlaces f h).ncard < (R.commonPlaces g h).ncard ∧
      hB.isInGeneralPosition.union.value = hB'.isInGeneralPosition.union.value := by
  classical
  set Z := R.commonPlaces g h
  have hZ := hB.finite_commonPlaces hA
  -- the first two places
  obtain ⟨c, hc, hcmin⟩ := hZ.exists_minimal (nonempty_of_ncard_ne_zero (by omega : Z.ncard ≠ 0))
  have hne₂ : (Z \ {c}).Nonempty :=
    nonempty_of_ncard_ne_zero (by
      rw [ncard_sdiff_singleton_of_mem hc]; simp only [Z] at hn ⊢; omega)
  obtain ⟨d, ⟨hd, hdc⟩, hdmin⟩ := (hZ.subset sdiff_subset).exists_minimal hne₂
  have hfirst : ∀ u ∈ Z, c ≤ u := fun u hu => (le_total c u).elim id fun h => hcmin hu h
  have hcd : c < d := (hfirst d hd).lt_of_ne (Ne.symm hdc)
  have hsecond : ∀ u ∈ Z, u ≠ c → d ≤ u := fun u hu hne =>
    (le_total d u).elim id fun h => hdmin ⟨hu, hne⟩ h
  obtain ⟨q, ⟨hdq, hqb⟩, hq⟩ : ∃ q ∈ Ioo d R.b, ∀ u ∈ Z, d < u → q < u := by
    have hev : ∀ᶠ q in 𝓝[>] d, ∀ u ∈ Z, d < u → q < u := (hZ.eventually_all).2 fun u _ => by
      by_cases hu : d < u
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with q hq _ using hq
      · exact Eventually.of_forall fun q h => absurd h hu
    obtain ⟨q, h1, h2⟩ := (hev.and (Ioo_mem_nhdsGT hd.1.2)).exists
    exact ⟨q, h2, h1⟩
  set p' := (R.a + c) / 2
  set p := (R.a + p') / 2
  set q' := (d + q) / 2
  have hord : R.a < p ∧ p < p' ∧ p' < c ∧ d < q' ∧ q' < q := by
    have := hc.1.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [p, p', q'] <;> linarith
  obtain ⟨hap, hpp, hpc, hdq', hqq⟩ := hord
  have hab : ∀ u ∈ Icc p q, u ∈ Ioo R.a R.b := fun u hu =>
    ⟨hap.trans_le hu.1, hu.2.trans_lt hqb⟩
  have hzpq : ∀ u ∈ Icc p q, g u - h u = 0 → u = c ∨ u = d := fun u hu e => by
    by_contra hne
    rw [not_or] at hne
    exact (hu.2.trans_lt (hq u ⟨hab u hu, e⟩
      ((hsecond u ⟨hab u hu, e⟩ hne.1).lt_of_ne (Ne.symm hne.2)))).false
  -- the sign beside the two places
  set k : ℝ → ℝ := fun u => g u - h u
  have hk : ContinuousOn k (Icc R.a R.b) := hB.isSection.1.continuousOn.sub hh.1.continuousOn
  have hsub : Icc p q ⊆ Icc R.a R.b := Icc_subset_Icc hap.le hqb.le
  have hne : ∀ u ∈ Icc p q, u ≠ c → u ≠ d → k u ≠ 0 := fun u hu h1 h2 e =>
    (hzpq u hu e).elim h1 h2
  have hpI : p ∈ Icc p q := left_mem_Icc.2 (by linarith)
  have hqI : q ∈ Icc p q := right_mem_Icc.2 (by linarith)
  have hkp : k p ≠ 0 := hne p hpI (by linarith) (by linarith)
  have hpq : 0 < k p * k q := by
    refine (even_ncard_zeros_iff (show p < q by linarith) (hk.mono hsub) hkp
      (hne q hqI (by linarith) (by linarith))
      fun z hz e => hB.deriv_ne_zero hA hh ⟨hab z hz, e⟩).1 ?_
    rw [show {z ∈ Ioo p q | k z = 0} = {c, d} from Set.ext fun z =>
      ⟨fun hz => hzpq z (Ioo_subset_Icc_self hz.1) hz.2, fun hz => by
        rcases hz with rfl | rfl
        · exact ⟨⟨by linarith, by linarith⟩, hc.2⟩
        · exact ⟨⟨by linarith, by linarith⟩, hd.2⟩⟩, ncard_pair hcd.ne]
    exact even_two
  have hside : ∀ u ∈ Icc p q, u < c ∨ d < u → 0 < k p * k u := fun u hu hu' => by
    rcases hu' with hu' | hu'
    · exact mul_pos_of_ne_zero (hk.mono ((uIcc_subset_Icc hpI hu).trans hsub)) fun z hz => by
        rw [uIcc_of_le hu.1] at hz
        exact hne z ⟨hz.1, hz.2.trans hu.2⟩ (hz.2.trans_lt hu').ne
          (hz.2.trans_lt (hu'.trans hcd)).ne
    · have h1 : 0 < k q * k u :=
        mul_pos_of_ne_zero (hk.mono ((uIcc_subset_Icc hqI hu).trans hsub)) fun z hz => by
          rw [uIcc_of_ge hu.2] at hz
          exact hne z ⟨hu.1.trans hz.1, hz.2⟩ ((hcd.trans hu').trans_le hz.1).ne'
            (hu'.trans_le hz.1).ne'
      have h2 := mul_pos hpq h1
      rw [show k p * k q * (k q * k u) = k p * k u * (k q * k q) by ring] at h2
      exact pos_of_mul_pos_left h2 (mul_self_nonneg _)
  obtain ⟨ψ, hψ, hψI, hψ1, hψ0⟩ := exists_cutoff (p := p') (c := c) (d := d) (q := q') hpc hdq'
  obtain ⟨ε, hε, f, hf, hfa, hfb, hfout, hfh⟩ := exists_blend hB.isSection hh
    (s := fun _ => k p) contDiff_const hψ hψI (show R.a < p' by linarith)
    (show q' < R.b by linarith) hψ0
  have hfne : ∀ u ∈ Icc p q, f u - h u ≠ 0 := fun u hu => by
    have hpos : 0 < k p * (f u - h u) := by
      have hkk : 0 < ε * (k p * k p) := mul_pos hε (mul_self_pos.2 hkp)
      rw [hfh, show k p * ((1 - ψ u) * (g u - h u) + ψ u * (ε * k p)) =
        (1 - ψ u) * (k p * k u) + ψ u * (ε * (k p * k p)) by simp only [k]; ring]
      by_cases hI : u ∈ Icc c d
      · rw [hψ1 u hI]; linarith
      · have h1 := hside u hu ((not_and_or.1 hI).imp not_le.1 not_le.1)
        rcases eq_or_lt_of_le (hψI u).2 with e | l
        · rw [e]; linarith
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 l) h1)
            (mul_nonneg (hψI u).1 hkk.le)
    exact right_ne_zero_of_mul hpos.ne'
  have hfar : ∀ u ∈ Ioo R.a R.b, f u - h u = 0 → u ∉ Icc p' q' := fun u _ e hu =>
    hfne u ⟨hpp.le.trans hu.1, hu.2.trans hqq.le⟩ e
  obtain ⟨B', hB', hout⟩ := hB.exists_runsAlong hA hAc hh hf hfa hfb fun u hu e => by
    have he : (fun u => f u - h u) =ᶠ[𝓝 u] k := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds (hfar u hu e)] with v hv
      simp only [k, hfout v hv]
    rw [he.deriv_eq]
    exact hB.deriv_ne_zero hA hh ⟨hu, by rw [← hfout u (hfar u hu e)]; exact e⟩
  refine ⟨B', f, hB', hfa, hfb, hout, ?_, value_eq_of_two_zeros hS hB.isInGeneralPosition
    hB'.isInGeneralPosition hB.isSection hf hh hA hB.inter_carrier hB'.inter_carrier hout hap hpp
    hpc hcd hdq' hqq hqb hc.2 hd.2 hzpq hfne fun u _ hu => (hfout u hu).symm⟩
  refine ncard_lt_ncard ⟨fun u hu => ⟨hu.1, ?_⟩, fun hsub' =>
    hfne c ⟨by linarith, by linarith⟩ (hsub' hc).2⟩ hZ
  rw [← hfout u (hfar u hu.1 hu.2)]
  exact hu.2

/-- All but at most one crossing are removed. -/
theorem exists_le_one (hS : CrossingCalculus S) (hAc : A.IsCrossingless) (hh : R.IsSection h) :
    ∃ (B' : CurveDiagram S) (f : ℝ → ℝ) (hB' : R.RunsAlong A B' f),
      g =ᶠ[𝓝[Icc R.a R.b] R.a] f ∧ g =ᶠ[𝓝[Icc R.a R.b] R.b] f ∧
      B'.image \ R.carrier = B.image \ R.carrier ∧ (R.commonPlaces f h).ncard ≤ 1 ∧
      hB.isInGeneralPosition.union.value = hB'.isInGeneralPosition.union.value := by
  induction hn : (R.commonPlaces g h).ncard using Nat.strong_induction_on generalizing B g with
  | _ n ih =>
  rcases le_or_gt n 1 with h1 | h1
  · exact ⟨B, g, hB, .rfl, .rfl, rfl, hn.le.trans h1, rfl⟩
  obtain ⟨B₁, f₁, h₁, a₁, b₁, o₁, l₁, v₁⟩ := hB.exists_fewer hA hS hAc hh (by omega)
  obtain ⟨B₂, f₂, h₂, a₂, b₂, o₂, l₂, v₂⟩ := ih _ (hn ▸ l₁) h₁ rfl
  exact ⟨B₂, f₂, h₂, a₁.trans a₂, b₁.trans b₂, o₂.trans o₁, l₂, v₁.trans v₂⟩

/-- On the two sides of a single crossing the difference has the sign it has at the right end and
the opposite sign. -/
lemma sign_of_single (hh : R.IsSection h) {c : ℝ} (hc : R.commonPlaces g h = {c})
    (hb : g R.b ≠ h R.b) :
    (∀ u ∈ Ioo R.a c, (g R.b - h R.b) * (g u - h u) < 0) ∧
      ∀ u ∈ Ioc c R.b, 0 < (g R.b - h R.b) * (g u - h u) := by
  have hcm : c ∈ R.commonPlaces g h := hc.symm.subset rfl
  have hk : ContinuousOn (fun u => g u - h u) (Icc R.a R.b) :=
    hB.isSection.1.continuousOn.sub hh.1.continuousOn
  have hne : ∀ z ∈ Ioc R.a R.b, g z - h z = 0 → z = c := fun z hz e => by
    rcases eq_or_lt_of_le hz.2 with rfl | hzb
    · exact absurd (sub_eq_zero.1 e) hb
    · exact hc.subset ⟨⟨hz.1, hzb⟩, e⟩
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have := mul_neg_of_simple_zero (k := fun u => g u - h u) (x := u) (y := R.b)
      (hk.mono (Icc_subset_Icc hu.1.le le_rfl)) ⟨hu.2, hcm.1.2⟩ hcm.2 (hB.deriv_ne_zero hA hh hcm)
      fun z hz e => hne z ⟨hu.1.trans_le hz.1, hz.2⟩ e
    rwa [mul_comm] at this
  · have hI : uIcc R.b u ⊆ Ioc c R.b := ordConnected_Ioc.uIcc_subset ⟨hcm.1.2, le_rfl⟩ hu
    exact mul_pos_of_ne_zero (k := fun u => g u - h u)
      (hk.mono (hI.trans ((Ioc_subset_Icc_self).trans (Icc_subset_Icc hcm.1.1.le le_rfl))))
      fun z hz e => (hI hz).1.ne' (hne z ⟨hcm.1.1.trans (hI hz).1, (hI hz).2⟩ e)

/-- A single crossing moves to any place left of it. -/
theorem exists_single_left (hAc : A.IsCrossingless) (hh : R.IsSection h) {c m : ℝ}
    (hc : R.commonPlaces g h = {c}) (hb : g R.b ≠ h R.b) (hm : m ∈ Ioo R.a c) :
    ∃ (B' : CurveDiagram S) (f : ℝ → ℝ), R.RunsAlong A B' f ∧
      g =ᶠ[𝓝[Icc R.a R.b] R.a] f ∧ g =ᶠ[𝓝[Icc R.a R.b] R.b] f ∧
      B'.image \ R.carrier = B.image \ R.carrier ∧ R.commonPlaces f h = {m} := by
  obtain ⟨hl, hr⟩ := hB.sign_of_single hA hh hc hb
  have hcm : c ∈ R.commonPlaces g h := hc.symm.subset rfl
  set τ := g R.b - h R.b
  have hτ : τ ≠ 0 := sub_ne_zero.2 hb
  set p := (R.a + m) / 2
  set p₁ := (p + m) / 2
  set q := (c + R.b) / 2
  have hp : R.a < p ∧ p < p₁ ∧ p₁ < m ∧ c < q ∧ q < R.b := by
    have := hm.1; have := hcm.1.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [p, p₁, q] <;> linarith
  obtain ⟨hap, hpp, hpm, hcq, hqb⟩ := hp
  obtain ⟨ψ, hψ, hψI, hψ1, hψ0⟩ := exists_cutoff (p := p) (c := p₁) (d := c) (q := q) hpp hcq
  obtain ⟨ε, hε, f, hf, hfa, hfb, -, hfh⟩ := exists_blend hB.isSection hh
    (s := fun u => τ * (u - m)) (contDiff_const.mul (contDiff_id.sub contDiff_const)) hψ hψI hap
    hqb hψ0
  have hττ : 0 < ε * (τ * τ) := mul_pos hε (mul_self_pos.2 hτ)
  have key : ∀ u, τ * (f u - h u) =
      (1 - ψ u) * (τ * (g u - h u)) + ψ u * (ε * (τ * τ) * (u - m)) := fun u => by
    rw [hfh]; ring
  have hneg : ∀ u ∈ Ioo R.a m, τ * (f u - h u) < 0 := fun u hu => by
    rw [key]
    rcases eq_or_lt_of_le (hψI u).2 with e | l
    · rw [e]; nlinarith [hu.2]
    · have h1 : (1 - ψ u) * (τ * (g u - h u)) < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.2 l) (hl u ⟨hu.1, hu.2.trans hm.2⟩)
      nlinarith [mul_nonneg (hψI u).1 (mul_nonneg hττ.le (sub_nonneg.2 hu.2.le))]
  have hpos : ∀ u ∈ Ioo m R.b, 0 < τ * (f u - h u) := fun u hu => by
    rw [key]
    rcases le_or_gt u c with h1 | h1
    · rw [hψ1 u ⟨hpm.le.trans hu.1.le, h1⟩]; nlinarith [hu.1]
    · have h2 := hr u ⟨h1, hu.2.le⟩
      rcases eq_or_lt_of_le (hψI u).2 with e | l
      · rw [e]; nlinarith [hu.1]
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 l) h2)
          (mul_nonneg (hψI u).1 (mul_nonneg hττ.le (sub_nonneg.2 hu.1.le)))
  have hzero : ∀ u ∈ Ioo R.a R.b, f u - h u = 0 → u = m := fun u hu e => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact (hneg u ⟨hu.1, h1⟩).ne (by rw [e, mul_zero])
    · exact (hpos u ⟨h1, hu.2⟩).ne' (by rw [e, mul_zero])
  have hm0 : f m - h m = 0 := by rw [hfh, hψ1 m ⟨hpm.le, hm.2.le⟩]; ring
  obtain ⟨B', hB', hout⟩ := hB.exists_runsAlong hA hAc hh hf hfa hfb fun u hu e => by
    obtain rfl := hzero u hu e
    have he : (fun u => f u - h u) =ᶠ[𝓝 u] fun v => ε * (τ * (v - u)) := by
      filter_upwards [Ioo_mem_nhds hpm hm.2] with v hv
      rw [hfh, hψ1 v (Ioo_subset_Icc_self hv)]; ring
    rw [he.deriv_eq, (((hasDerivAt_id' u).sub_const u).const_mul τ |>.const_mul ε).deriv, mul_one]
    exact mul_ne_zero hε.ne' hτ
  refine ⟨B', f, hB', hfa, hfb, hout, Set.ext fun u => ⟨fun hu => hzero u hu.1 hu.2, ?_⟩⟩
  rintro rfl
  exact ⟨⟨hm.1, hm.2.trans hcm.1.2⟩, hm0⟩

/-- Two diagrams with one crossing each at different places have equal values: both come from a
third one with three crossings. -/
theorem value_eq_of_single (hS : CrossingCalculus S) (hAc : A.IsCrossingless)
    (hh : R.IsSection h) (hB' : R.RunsAlong A B' g')
    (hout : B'.image \ R.carrier = B.image \ R.carrier)
    (ha : g =ᶠ[𝓝[Icc R.a R.b] R.a] g') (hb : g =ᶠ[𝓝[Icc R.a R.b] R.b] g')
    (hbne : g R.b ≠ h R.b) {m c : ℝ} (hm : R.commonPlaces g h = {m})
    (hc : R.commonPlaces g' h = {c}) (hmc : m < c) :
    hB.isInGeneralPosition.union.value = hB'.isInGeneralPosition.union.value := by
  have eb : g R.b = g' R.b := hb.self_of_nhdsWithin (right_mem_Icc.2 R.lt.le)
  obtain ⟨-, hr⟩ := hB.sign_of_single hA hh hm hbne
  obtain ⟨hl', -⟩ := hB'.sign_of_single hA hh hc (eb ▸ hbne)
  rw [← eb] at hl'
  set τ := g R.b - h R.b
  have hτ : τ ≠ 0 := sub_ne_zero.2 hbne
  have hmI : m ∈ Ioo R.a R.b := (hm.symm.subset rfl).1
  have hcI : c ∈ Ioo R.a R.b := (hc.symm.subset rfl).1
  set M := (m + c) / 2
  set δ := (c - m) / 8
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hmM : m = M - 4 * δ ∧ c = M + 4 * δ := by constructor <;> simp only [M, δ] <;> ring
  -- follow the first up to the middle and the second from there
  set φ : ℝ → ℝ := fun u => Real.smoothTransition ((u - (M - δ)) / (2 * δ))
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hφ0 : ∀ u ≤ M - δ, φ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hφ1 : ∀ u, M + δ ≤ u → φ u = 1 := fun u hu => Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  set j : ℝ → ℝ := fun u => g u + φ u * (g' u - g u)
  have hjl : ∀ u ≤ M - δ, j u = g u := fun u hu => by simp [j, hφ0 u hu]
  have hjr : ∀ u, M + δ ≤ u → j u = g' u := fun u hu => by simp [j, hφ1 u hu]
  have hj : R.IsSection j := hB.isSection.of_eventuallyEq
    (hB.isSection.1.add (hφ.contDiffOn.mul (hB'.isSection.1.sub hB.isSection.1)))
    (fun u hu => (convex_Ioo (R.lo u) (R.hi u)).add_smul_sub_mem (hB.isSection.2.1 u hu)
      (hB'.isSection.2.1 u hu) ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show R.a < M - δ by linarith [hmI.1]))]
        with u hu
      exact hjl u (le_of_lt hu))
  obtain ⟨ψ, hψ, hψI, hψ1, hψ0⟩ := exists_cutoff (p := M - 2 * δ) (c := M - δ) (d := M + δ)
    (q := M + 2 * δ) (by linarith) (by linarith)
  obtain ⟨ε, hε, f, hf, hfa, hfb, hfout, hfh⟩ := exists_blend hj hh
    (s := fun u => τ * (M - u)) (contDiff_const.mul (contDiff_const.sub contDiff_id)) hψ hψI
    (show R.a < M - 2 * δ by linarith [hmI.1]) (show M + 2 * δ < R.b by linarith [hcI.2]) hψ0
  have hfl : ∀ u < M - 2 * δ, f u = g u := fun u hu => by
    rw [hfout u fun h => hu.not_ge h.1, hjl u (by linarith)]
  have hfr : ∀ u, M + 2 * δ < u → f u = g' u := fun u hu => by
    rw [hfout u fun h => hu.not_ge h.2, hjr u (by linarith)]
  have hττ : 0 < ε * (τ * τ) := mul_pos hε (mul_self_pos.2 hτ)
  have key : ∀ u, τ * (f u - h u) =
      (1 - ψ u) * (τ * (j u - h u)) + ψ u * (ε * (τ * τ) * (M - u)) := fun u => by
    rw [hfh]; ring
  have hposl : ∀ u ∈ Ioo m M, 0 < τ * (f u - h u) := fun u hu => by
    rw [key]
    rcases le_or_gt (M - δ) u with h1 | h1
    · rw [hψ1 u ⟨h1, by linarith [hu.2]⟩]; nlinarith [hu.2]
    · have h2 := hr u ⟨hu.1, by linarith [hcI.2, hu.2]⟩
      rw [← hjl u h1.le] at h2
      rcases eq_or_lt_of_le (hψI u).2 with e | l
      · rw [e]; nlinarith [hu.2]
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 l) h2)
          (mul_nonneg (hψI u).1 (mul_nonneg hττ.le (sub_nonneg.2 hu.2.le)))
  have hnegr : ∀ u ∈ Ioo M c, τ * (f u - h u) < 0 := fun u hu => by
    rw [key]
    rcases le_or_gt u (M + δ) with h1 | h1
    · rw [hψ1 u ⟨by linarith [hu.1], h1⟩]; nlinarith [hu.1]
    · have h2 := hl' u ⟨by linarith [hmI.1, hu.1], hu.2⟩
      rw [← hjr u h1.le] at h2
      rcases eq_or_lt_of_le (hψI u).2 with e | l
      · rw [e]; nlinarith [hu.1]
      · have h3 := mul_neg_of_pos_of_neg (sub_pos.2 l) h2
        nlinarith [mul_nonneg (hψI u).1 (mul_nonneg hττ.le (sub_nonneg.2 hu.1.le))]
  have hfM : f M - h M = 0 := by rw [hfh, hψ1 M ⟨by linarith, by linarith⟩]; ring
  have hne : ∀ u, m < u → u < c → u ≠ M → f u - h u ≠ 0 := fun u h1 h2 h3 e => by
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · exact (hposl u ⟨h1, h4⟩).ne' (by rw [e, mul_zero])
    · exact (hnegr u ⟨h4, h2⟩).ne (by rw [e, mul_zero])
  have hzero : ∀ u ∈ Ioo R.a R.b, f u - h u = 0 → u = m ∨ u = M ∨ u = c := fun u hu e => by
    rcases le_or_gt u m with h1 | h1
    · exact .inl (hm.subset ⟨hu, by rw [← hfl u (by linarith)]; exact e⟩)
    rcases le_or_gt c u with h2 | h2
    · exact .inr (.inr (hc.subset ⟨hu, by rw [← hfr u (by linarith)]; exact e⟩))
    · exact .inr (.inl (not_not.1 fun h3 => hne u h1 h2 h3 e))
  have hga : g =ᶠ[𝓝[Icc R.a R.b] R.a] f := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show R.a < M - 2 * δ by linarith [hmI.1]))]
      with u hu using (hfl u hu).symm
  have hgb : g =ᶠ[𝓝[Icc R.a R.b] R.b] f := by
    filter_upwards [hb, nhdsWithin_le_nhds (Ioi_mem_nhds
      (show M + 2 * δ < R.b by linarith [hcI.2]))] with u hu hu'
    rw [hu, hfr u hu']
  obtain ⟨B₀, hB₀, hout₀⟩ := hB.exists_runsAlong hA hAc hh hf hga hgb fun u hu e => by
    rcases hzero u hu e with rfl | rfl | rfl
    · have he : (fun v => f v - h v) =ᶠ[𝓝 u] fun v => g v - h v := by
        filter_upwards [Iio_mem_nhds (show u < M - 2 * δ by linarith)] with v hv
        rw [hfl v hv]
      rw [he.deriv_eq]
      exact hB.deriv_ne_zero hA hh (hm.symm.subset rfl)
    · have he : (fun v => f v - h v) =ᶠ[𝓝 M] fun v => ε * (τ * (M - v)) := by
        filter_upwards [Ioo_mem_nhds (show M - δ < M by linarith) (show M < M + δ by linarith)]
          with v hv
        rw [hfh, hψ1 v (Ioo_subset_Icc_self hv)]; ring
      rw [he.deriv_eq, (((hasDerivAt_id' M).const_sub M).const_mul τ |>.const_mul ε).deriv]
      simp [hε.ne', hτ]
    · have he : (fun v => f v - h v) =ᶠ[𝓝 u] fun v => g' v - h v := by
        filter_upwards [Ioi_mem_nhds (show M + 2 * δ < u by linarith)] with v hv
        rw [hfr v hv]
      rw [he.deriv_eq]
      exact hB'.deriv_ne_zero hA hh (hc.symm.subset rfl)
  -- both removals of two crossings
  obtain ⟨a₁, ⟨ha₁, ha₁m⟩, hga₁⟩ : ∃ a₁ ∈ Ioo R.a m, ∀ u ∈ Icc R.a a₁, g u = g' u := by
    rw [nhdsWithin_Icc_eq_nhdsGE R.lt] at ha
    obtain ⟨x, hx, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 ha
    obtain ⟨y, hy⟩ := nonempty_Ioo.2 (lt_min hx hmI.1)
    exact ⟨y, ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩,
      fun u hu => hsub ⟨hu.1, hu.2.trans (hy.2.le.trans (min_le_left _ _))⟩⟩
  obtain ⟨b₁, ⟨hb₁c, hb₁⟩, hgb₁⟩ : ∃ b₁ ∈ Ioo c R.b, ∀ u ∈ Icc b₁ R.b, g u = g' u := by
    rw [nhdsWithin_Icc_eq_nhdsLE R.lt] at hb
    obtain ⟨x, hx, hsub⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 hb
    obtain ⟨y, hy⟩ := nonempty_Ioo.2 (max_lt hx hcI.2)
    exact ⟨y, ⟨(le_max_right _ _).trans_lt hy.1, hy.2⟩,
      fun u hu => hsub ⟨((le_max_left _ _).trans hy.1.le).trans hu.1, hu.2⟩⟩
  have v₁ := value_eq_of_two_zeros (p := M - 7 / 2 * δ) (p' := M - 3 * δ)
    (c := M) (d := c) (q' := b₁) (q := (b₁ + R.b) / 2) hS hB₀.isInGeneralPosition
    hB.isInGeneralPosition hf hB.isSection hh hA hB₀.inter_carrier hB.inter_carrier hout₀.symm
    (by linarith [hmI.1]) (by linarith) (by linarith) (by linarith) hb₁c (by linarith)
    (by linarith) hfM (by rw [hfr c (by linarith)]; exact (hc.symm.subset rfl).2)
    (fun u hu e => (hzero u ⟨by linarith [hu.1, hmI.1], by linarith [hu.2]⟩ e).resolve_left
      (by linarith [hu.1]))
    (fun u hu e => by
      have : u = m := hm.subset ⟨⟨by linarith [hu.1, hmI.1], by linarith [hu.2]⟩, e⟩
      linarith [hu.1])
    fun u hu hu' => by
      rcases not_and_or.1 hu' with h1 | h1
      · exact hfl u (by linarith [not_le.1 h1])
      · rw [hfr u (by linarith [not_le.1 h1]), hgb₁ u ⟨(not_le.1 h1).le, hu.2⟩]
  have v₂ := value_eq_of_two_zeros (p := (R.a + a₁) / 2) (p' := a₁)
    (c := m) (d := M) (q' := M + 3 * δ) (q := M + 7 / 2 * δ) hS hB₀.isInGeneralPosition
    hB'.isInGeneralPosition hf hB'.isSection hh hA hB₀.inter_carrier hB'.inter_carrier
    (hout.trans hout₀.symm) (by linarith) (by linarith) ha₁m (by linarith) (by linarith)
    (by linarith) (by linarith [hcI.2])
    (by rw [hfl m (by linarith)]; exact (hm.symm.subset rfl).2) hfM
    (fun u hu e => by
      rcases hzero u ⟨by linarith [hu.1], by linarith [hu.2, hcI.2]⟩ e with h1 | h1 | h1
      · exact .inl h1
      · exact .inr h1
      · linarith [hu.2])
    (fun u hu e => by
      have : u = c := hc.subset ⟨⟨by linarith [hu.1], by linarith [hu.2, hcI.2]⟩, e⟩
      linarith [hu.2])
    fun u hu hu' => by
      rcases not_and_or.1 hu' with h1 | h1
      · rw [hfl u (by linarith [not_le.1 h1]), hga₁ u ⟨hu.1, (not_le.1 h1).le⟩]
      · exact hfr u (by linarith [not_le.1 h1])
  exact v₁.symm.trans v₂

end RunsAlong

end Canon.MarkedSurface.GraphRegion

end
