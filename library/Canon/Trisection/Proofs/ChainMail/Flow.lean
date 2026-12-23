/-
The flow of a rising field and the zero set of the defect.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Steps
import Canon.Lemmas.Triangulation.Purity
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Endpoint
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Existence
import Canon.Trisection.Proofs.ChainMail.RisingField

/-!
# The flow of a rising field

The climb increases along the orbits of a rising field, and the defect changes sign only upwards.
The barycentres of the simplices of dimension four and three are those below the zero set of the
defect.  So the field is a pseudo-gradient of a Morse function, has a cut with these zeros below,
and each orbit through the cut meets the zero set once: the zero set is carried onto the level.

## Main results

* `HandleCalculus.ChainMail.IsRisingField.strictMono_climb`: the climb increases along orbits;
* `HandleCalculus.ChainMail.IsRisingField.exists_morse_cut`: the Morse function, the cut and the
  crossing of the zero set.
-/

open Set Filter Function Topology AbstractSimplicialComplex Module
open Canon (IsFlowOf IsLinearZero IsLinearChart IsFlowCut HasNoConnection IsPseudoGradient
  IsMorseFunction IsMorseChart morseForm differential IsNondegenerateCriticalPoint
  exists_isFlowOf exists_tendsto_atTop_of_strictMono)
open Canon.CraneYetter (height ranked)
open HandleCalculus.Cerf (crossPoint crossPoint_eq_iff crossPoint_eq_of_flow_eq
  contMDiffAt_crossPoint)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.ChainMail

/-- The model of four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

section Centre

variable {ι : Type*} [Fintype ι] {a : ι → ℝ}

/-- The greatest coordinates of a barycentre are those of its carrier. -/
theorem IsRanking.eq_carrierCentre {p : Fin 4 → ι} (hp : IsRanking a p)
    (ha : a = carrierCentre a) (i : Fin 4) :
    a (p i) = if (i : ℕ) < (carrier a).card then ((carrier a).card : ℝ)⁻¹ else 0 := by
  classical
  have hmem : ∀ u, u ∈ carrier a ↔ 0 < a u := fun u => by simp [carrier]
  have key : p i ∈ carrier a ↔ (i : ℕ) < (carrier a).card := by
    constructor
    · intro h
      have hsub : (Finset.Iic i).image p ⊆ carrier a := fun u hu => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
        exact (hmem _).2 (((hmem _).1 h).trans_le (hp.2.1 j i (Finset.mem_Iic.1 hj)))
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hp.1, Fin.card_Iic] at this
      omega
    · intro h
      by_contra hn
      have hle : a (p i) ≤ 0 := not_lt.1 fun hlt => hn ((hmem _).2 hlt)
      have hsub : carrier a ⊆ (Finset.Iio i).image p := fun u hu => by
        by_cases hr : u ∈ range p
        · obtain ⟨j, rfl⟩ := hr
          exact Finset.mem_image_of_mem p (Finset.mem_Iio.2 (not_le.1 fun hij =>
            ((hp.2.1 i j hij).trans hle).not_gt ((hmem _).1 hu)))
        · exact absurd (((hp.2.2 u hr).trans (hp.2.1 i 3 (Fin.le_last i))).trans hle)
            (not_le.2 ((hmem _).1 hu))
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hp.1, Fin.card_Iio] at this
      omega
  conv_lhs => rw [ha]
  rw [carrierCentre]
  exact if_congr ((hmem _).symm.trans key) rfl rfl

/-- **The defect at a barycentre** is negative for four and five vertices and positive for
fewer. -/
theorem defect_carrierCentre {l c : ℝ} (hι : 4 ≤ Fintype.card ι) (ha : a = carrierCentre a)
    (hl : 0 < l) (hl1 : l < 1) (hc : 0 < c) (hc1 : 3 * c < 1) (hk : 0 < (carrier a).card) :
    (4 ≤ (carrier a).card → defect l c a < 0) ∧ ((carrier a).card ≤ 3 → 0 < defect l c a) := by
  obtain ⟨p, hp⟩ := exists_isRanking hι a
  obtain ⟨-, eh, em⟩ := hp.eval
  simp only [rankHeight, rankMean, hp.eq_carrierCentre ha] at eh em
  refine ⟨fun h4 => ?_, fun h3 => ?_⟩
  · simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      show 0 < (carrier a).card by omega, show 1 < (carrier a).card by omega,
      show 2 < (carrier a).card by omega, show 3 < (carrier a).card by omega, if_true] at eh em
    exact max_lt (by linarith) (by linarith)
  · interval_cases h : (carrier a).card
    all_goals
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl] at eh em
      norm_num at eh em
      first
        | exact lt_max_iff.2 (.inl (by linarith))
        | exact lt_max_iff.2 (.inr (by linarith))

end Centre

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {T : TriangulationB M}
  {W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ)} {ε l c : ℝ}
  {V : M → E4} {φ : ℝ → M → M}

/-- A point lies in a closed simplex of five vertices. -/
theorem exists_isTop_coord (hT : T.IsOfClass (𝓡 4) 1) (y : M) :
    ∃ j, IsTop T j ∧ coord T y ∈ closedFace j := by
  obtain ⟨t, ht, htc, hy⟩ := hT.exists_top_through (T.toHomeomorph.symm y)
    BoundarylessManifold.isInteriorPoint
  exact ⟨t, ⟨ht, by rw [htc, finrank_euclideanSpace_fin]⟩, hy⟩

/-- There are at least four vertices, and a carrier has at most five. -/
theorem card_carrier_le (hT : T.IsOfClass (𝓡 4) 1) (y : M) :
    4 ≤ Fintype.card (Fin T.numVertices) ∧ 0 < (carrier (coord T y)).card ∧
      (carrier (coord T y)).card ≤ 5 := by
  classical
  obtain ⟨j, hj, hy⟩ := exists_isTop_coord hT y
  refine ⟨?_, ?_, ?_⟩
  · have := Finset.card_le_univ j
    rw [hj.2] at this
    omega
  · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ i, coord T y i ≠ 0 by rw [(coord_mem_stdSimplex T y).2]; exact one_ne_zero)
    exact Finset.card_pos.2 ⟨i, by
      simp [carrier, lt_of_le_of_ne ((coord_mem_stdSimplex T y).1 i) (Ne.symm hi)]⟩
  · refine (Finset.card_le_card fun i hi => ?_).trans hj.2.le
    by_contra hn
    simp [carrier, hy.2 i hn] at hi

namespace IsRisingField

/-- The zeros are the barycentres. -/
theorem eq_zero_iff (hV : IsRisingField T W ε l c V) (y : M) :
    V y = 0 ↔ coord T y = carrierCentre (coord T y) := by
  refine ⟨hV.eq_centre y, fun h => ?_⟩
  obtain ⟨e, he⟩ := (hV.linear y h).exists_chart
  exact (he.eq_zero_iff he.mem_source).2 rfl

/-- The zeros are finitely many. -/
theorem finite_zeros (hV : IsRisingField T W ε l c V) : {p | V p = 0}.Finite := by
  refine Set.Finite.of_finite_image (f := fun p => carrier (coord T p)) (toFinite _) ?_
  intro p hp q hq e
  have hce : carrierCentre (coord T p) = carrierCentre (coord T q) := funext fun i => by
    have hiff : 0 < coord T p i ↔ 0 < coord T q i := by
      have := Finset.ext_iff.1 e i
      simpa [carrier] using this
    have hcard := congrArg Finset.card e
    simp only [carrier] at hcard
    simp only [carrierCentre, hiff, hcard]
  refine T.toHomeomorph.symm.injective (Subtype.ext ?_)
  show coord T p = coord T q
  rw [hV.eq_centre p hp, hV.eq_centre q hq, hce]

variable [T2Space M]

/-- At each time of an orbit that is no zero the climb and, from zero, the defect rise in both
directions. -/
theorem eventually_rise (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W)
    (hV : IsRisingField T W ε l c V) (hε : 0 ≤ ε) (hφ : IsFlowOf φ V) {x : M} (hx : V x ≠ 0)
    (s : ℝ) :
    ((∀ᶠ t in 𝓝[>] s, climb ε (coord T (φ s x)) < climb ε (coord T (φ t x))) ∧
      (defect l c (coord T (φ s x)) = 0 → ∀ᶠ t in 𝓝[>] s, 0 < defect l c (coord T (φ t x)))) ∧
      ((∀ᶠ t in 𝓝[<] s, climb ε (coord T (φ t x)) < climb ε (coord T (φ s x))) ∧
      (defect l c (coord T (φ s x)) = 0 → ∀ᶠ t in 𝓝[<] s, defect l c (coord T (φ t x)) < 0)) := by
  classical
  set z := φ s x with hz
  have hz0 : V z ≠ 0 := fun h0 => by
    have h1 := hφ.eq_self_of_field_eq_zero hV.contMDiff h0 (-s)
    rw [hz, ← hφ.map_add, neg_add_cancel, hφ.map_zero] at h1
    exact hx (by rw [h1]; exact h0)
  have hne : coord T z ≠ carrierCentre (coord T z) := fun h => hz0 ((hV.eq_zero_iff z).2 h)
  have hι := (card_carrier_le hT z).1
  have hc : Continuous fun t => coord T (φ t x) :=
    (continuous_coord T).comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun t => φ t x) s
      (ContinuousLinearMap.toSpanSingleton ℝ (V z)) :=
    (hφ.isIntegralCurve x s).congr_mfderiv (by
      refine ContinuousLinearMap.ext_ring ?_
      show (1 : ℝ) • V z = (1 : ℝ) • V z
      rfl)
  -- split a one-sided filter by the top simplices
  have split : ∀ (L : Filter ℝ), L ≤ 𝓝[≠] s → ∀ P : ℝ → Prop,
      (∀ j, IsTop T j → coord T z ∈ closedFace j →
        Tendsto (fun t => (t - s)⁻¹ • (coord T (φ t x) - coord T z))
          (L ⊓ 𝓟 {t | coord T (φ t x) ∈ closedFace j}) (𝓝 (W j z (V z))) →
        IsRising ε l c (coord T z) (W j z (V z)) →
          ∀ᶠ t in L ⊓ 𝓟 {t | coord T (φ t x) ∈ closedFace j}, P t) → ∀ᶠ t in L, P t := by
    intro L hL P hP
    have hall : ∀ᶠ t in L, ∀ j, IsTop T j → coord T (φ t x) ∈ closedFace j → P t := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : IsTop T j
      swap
      · exact Eventually.of_forall fun _ h => absurd h hj
      by_cases hzj : coord T z ∈ closedFace j
      · have h := hP j hj hzj (hW.slope j hj _ s (V z) hd hzj _ (inf_le_left.trans hL)
          (eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)))
          (hV.rising z hne j hj hzj)
        exact (eventually_inf_principal.1 h).mono fun t ht _ hm => ht hm
      · refine (((hc.tendsto s).eventually
          ((isClosed_closedFace j).isOpen_compl.mem_nhds hzj)).filter_mono
            (hL.trans nhdsWithin_le_nhds)).mono fun t ht _ hm => absurd hm ht
    exact hall.mono fun t ht => by
      obtain ⟨j, hj, hm⟩ := exists_isTop_coord hT (φ t x)
      exact ht j hj hm
  have hgt : (𝓝[>] s : Filter ℝ) ≤ 𝓝[≠] s := nhdsWithin_mono s fun t (ht : s < t) => ht.ne'
  have hlt : (𝓝[<] s : Filter ℝ) ≤ 𝓝[≠] s := nhdsWithin_mono s fun t (ht : t < s) => ht.ne
  have t0 : ∀ {L : Filter ℝ}, L ≤ 𝓝 s → Tendsto (fun t => t - s) L (𝓝 0) := fun hL => by
    have := (tendsto_id (x := 𝓝 s)).sub_const s
    simpa using this.mono_left hL
  have pos : ∀ j, ∀ᶠ t in 𝓝[>] s ⊓ 𝓟 {t | coord T (φ t x) ∈ closedFace j}, 0 < t - s := fun j =>
    ((eventually_nhdsWithin_of_forall fun t (ht : s < t) => sub_pos.2 ht).filter_mono inf_le_left)
  have neg : ∀ j, ∀ᶠ t in 𝓝[<] s ⊓ 𝓟 {t | coord T (φ t x) ∈ closedFace j}, 0 < s - t := fun j =>
    ((eventually_nhdsWithin_of_forall fun t (ht : t < s) => sub_pos.2 ht).filter_mono inf_le_left)
  have back : ∀ {L : Filter ℝ} {w}, Tendsto (fun t => (t - s)⁻¹ • (coord T (φ t x) - coord T z))
      L (𝓝 w) → Tendsto (fun t => (s - t)⁻¹ • (coord T z - coord T (φ t x))) L (𝓝 w) :=
    fun h => h.congr fun t => by
      rw [← neg_sub t s, inv_neg, neg_smul, ← smul_neg, neg_sub]
  refine ⟨⟨split _ hgt _ fun j _ _ hs hr => ?_, fun h0 => split _ hgt _ fun j _ _ hs hr => ?_⟩,
    split _ hlt _ fun j _ _ hs hr => ?_, fun h0 => split _ hlt _ fun j _ _ hs hr => ?_⟩
  · exact (hr.eventually_gt hι hε (pos j)
      (t0 (inf_le_left.trans nhdsWithin_le_nhds)) hs).1
  · exact (hr.eventually_gt hι hε (pos j)
      (t0 (inf_le_left.trans nhdsWithin_le_nhds)) hs).2 h0
  · exact (hr.eventually_lt hι (neg j) (by simpa using
      (t0 (inf_le_left.trans (nhdsWithin_le_nhds (s := Iio s)))).neg) (back hs)).1
  · exact (hr.eventually_lt hι (neg j) (by simpa using
      (t0 (inf_le_left.trans (nhdsWithin_le_nhds (s := Iio s)))).neg) (back hs)).2 h0

/-- **The climb increases along the orbits** of points that are no zeros. -/
theorem strictMono_climb (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W)
    (hV : IsRisingField T W ε l c V) (hε : 0 ≤ ε) (hφ : IsFlowOf φ V) {x : M} (hx : V x ≠ 0) :
    StrictMono fun t => climb ε (coord T (φ t x)) := by
  set g := fun t => climb ε (coord T (φ t x))
  have hg : Continuous g := (continuous_climb ε).comp ((continuous_coord T).comp
    (hφ.continuous.comp (continuous_id.prodMk continuous_const)))
  have hr := fun s => (hV.eventually_rise hT hW hε hφ hx s).1.1
  have hmono : ∀ s t, s ≤ t → g s ≤ g t := fun s t hst => by
    have hsub : Icc s t ⊆ {u | g s ≤ g u} :=
      IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
        ((isClosed_le continuous_const hg).inter isClosed_Icc) (le_refl (g s)) fun u hu hsub =>
          (hr u).mono fun v hv => le_trans (show g s ≤ g u from hsub (right_mem_Icc.2 hu.1)) hv.le
    exact hsub (right_mem_Icc.2 hst)
  intro s t hst
  obtain ⟨v, hv, hvI⟩ := ((hr s).and (Ioo_mem_nhdsGT hst)).exists
  exact hv.trans_le (hmono v t hvI.2.le)

/-- The defect changes sign only upwards along orbits. -/
theorem defect_pos_of_nonneg (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W)
    (hV : IsRisingField T W ε l c V) (hε : 0 ≤ ε) (hφ : IsFlowOf φ V) {x : M} (hx : V x ≠ 0)
    {s t : ℝ} (hs : 0 ≤ defect l c (coord T (φ s x))) (hst : s < t) :
    0 < defect l c (coord T (φ t x)) := by
  set D := fun t => defect l c (coord T (φ t x))
  have hD : Continuous D := (continuous_defect l c).comp ((continuous_coord T).comp
    (hφ.continuous.comp (continuous_id.prodMk continuous_const)))
  have hsub : Icc s t ⊆ {u | 0 ≤ D u} :=
    IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      ((isClosed_le continuous_const hD).inter isClosed_Icc) hs fun u hu hsub => by
        rcases (show 0 ≤ D u from hsub (right_mem_Icc.2 hu.1)).eq_or_lt with he | hlt
        · exact ((hV.eventually_rise hT hW hε hφ hx u).1.2 he.symm).mono fun v hv => hv.le
        · exact mem_nhdsWithin_of_mem_nhds ((hD.tendsto u).eventually (eventually_ge_nhds hlt))
  rcases (show 0 ≤ D t from hsub (right_mem_Icc.2 hst.le)).eq_or_lt with he | hlt
  · obtain ⟨v, hv, hvI⟩ := (((hV.eventually_rise hT hW hε hφ hx t).2.2 he.symm).and
      (Ioo_mem_nhdsLT hst)).exists
    exact absurd (hsub ⟨hvI.1.le, hvI.2.le⟩) (not_le.2 hv)
  · exact hlt

variable [CompactSpace M]

/-- The orbit of every point has zeros as limits. -/
theorem exists_tendsto (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W)
    (hV : IsRisingField T W ε l c V) (hε : 0 ≤ ε) (hφ : IsFlowOf φ V) (x : M) :
    (∃ a, V a = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 a)) ∧
      ∃ b, V b = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 b) := by
  have hg : Continuous fun y => climb ε (coord T y) :=
    (continuous_climb ε).comp (continuous_coord T)
  have hfix : ∀ p ∈ {p | V p = 0}, ∀ t, φ t p = p := fun p hp =>
    hφ.eq_self_of_field_eq_zero hV.contMDiff hp
  refine ⟨?_, exists_tendsto_atTop_of_strictMono hφ.continuous hφ.map_add hg hV.finite_zeros hfix
    (fun y hy => hV.strictMono_climb hT hW hε hφ hy) x⟩
  obtain ⟨p, hp, hlim⟩ := exists_tendsto_atTop_of_strictMono hφ.reverse.continuous
    hφ.reverse.map_add hg.neg hV.finite_zeros (fun p hp t => hfix p hp (-t))
    (fun y hy s t hst => neg_lt_neg (hV.strictMono_climb hT hW hε hφ hy (neg_lt_neg hst))) x
  exact ⟨p, hp, by simpa [Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop⟩

/-- **The Morse function, the cut and the crossing of the zero set.** -/
theorem exists_morse_cut (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W)
    (hV : IsRisingField T W ε l c V) (hε : 0 ≤ ε) (hl : 0 < l) (hl1 : l < 1) (hc : 0 < c)
    (hc1 : 3 * c < 1) :
    ∃ (f h : M → ℝ) (φ : ℝ → M → M), IsMorseFunction (𝓡 4) f ∧ IsPseudoGradient f V ∧
      IsFlowOf φ V ∧ IsFlowCut V h ∧ (∀ p i, IsLinearZero V p i → (h p < 0 ↔ i ≤ 1)) ∧
      (∀ x p q i, IsLinearZero V p i → 2 ≤ i → IsLinearZero V q 2 →
        Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) → x = q) ∧
      {y | defect l c (coord T y) = 0} ⊆ IsFlowCut.crossed φ h ∧
      ContinuousOn (crossPoint φ h) {y | defect l c (coord T y) = 0} ∧
      InjOn (crossPoint φ h) {y | defect l c (coord T y) = 0} ∧
      crossPoint φ h '' {y | defect l c (coord T y) = 0} = {y | h y = 0} := by
  classical
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hV.contMDiff
  have hfin := hV.finite_zeros
  set D : M → ℝ := fun y => defect l c (coord T y)
  have hDc : Continuous D := (continuous_defect l c).comp (continuous_coord T)
  set g : M → ℝ := fun y => climb ε (coord T y)
  have hg : Continuous g := (continuous_climb ε).comp (continuous_coord T)
  have hzero : ∀ p, V p = 0 → ∃ i, IsLinearZero V p i ∧ (D p < 0 ↔ i ≤ 1) ∧ D p ≠ 0 := by
    intro p hp
    have he := hV.eq_centre p hp
    obtain ⟨hι, hk0, hk5⟩ := card_carrier_le hT p
    obtain ⟨hneg, hpos⟩ := defect_carrierCentre hι he hl hl1 hc hc1 hk0
    refine ⟨_, hV.linear p he, ⟨fun h => ?_, fun h => hneg (by omega)⟩, ?_⟩
    · by_contra hi
      exact (hpos (by omega)).not_gt h
    · rcases le_or_gt 4 (carrier (coord T p)).card with h | h
      exacts [(hneg h).ne, (hpos (by omega)).ne']
  have hlin : ∀ p i, IsLinearZero V p i → V p = 0 ∧ (D p < 0 ↔ i ≤ 1) := fun p i hi => by
    obtain ⟨e, he⟩ := hi.exists_chart
    have hp := (he.eq_zero_iff he.mem_source).2 rfl
    obtain ⟨j, hj, hiff, -⟩ := hzero p hp
    exact ⟨hp, hi.unique hj ▸ hiff⟩
  have hflow0 : ∀ {x} (t : ℝ), V x = 0 → φ t x = x := fun t hx =>
    hφ.eq_self_of_field_eq_zero hV.contMDiff hx t
  have hD0 : ∀ p, V p = 0 → D p ≠ 0 := fun p hp => by
    obtain ⟨-, -, -, h⟩ := hzero p hp
    exact h
  -- nothing comes down
  have hno : HasNoConnection V φ {p | D p < 0} := fun x a b ha hb haL hbL hta htb => by
    have hx : V x ≠ 0 := fun hx => haL (by
      have e1 := tendsto_nhds_unique hta (tendsto_const_nhds.congr fun t => (hflow0 t hx).symm)
      have e2 := tendsto_nhds_unique htb (tendsto_const_nhds.congr fun t => (hflow0 t hx).symm)
      rw [e1, ← e2]; exact hbL)
    obtain ⟨t, ht⟩ := (((hDc.tendsto b).comp htb).eventually (eventually_lt_nhds hbL)).exists
    obtain ⟨s, hs, hst⟩ := ((((hDc.tendsto a).comp hta).eventually (eventually_gt_nhds
      (lt_of_le_of_ne (not_lt.1 haL) (hD0 a ha).symm))).and (eventually_lt_atBot t)).exists
    exact (hV.defect_pos_of_nonneg hT hW hε hφ hx (le_of_lt hs) hst).not_gt ht
  obtain ⟨h, hcut, hz, -, -⟩ := hno.exists_isFlowCut hV.contMDiff hφ hfin hg
    fun x hx => hV.strictMono_climb hT hW hε hφ hx
  have hcl : ∀ p i, IsLinearZero V p i → (h p < 0 ↔ i ≤ 1) := fun p i hi =>
    (hz p (hlin p i hi).1).trans (hlin p i hi).2
  -- the Morse function
  obtain ⟨f, hfM, hfV⟩ : ∃ f, IsMorseFunction (𝓡 4) f ∧ IsPseudoGradient f V := by
    have hcuts : ∀ v : ℝ, ∃ k, IsFlowCut V k ∧ ∀ p, V p = 0 → (k p < 0 ↔ g p ≤ v) := fun v => by
      have hno' : HasNoConnection V φ {p | g p ≤ v} := fun x a b ha hb haL hbL hta htb => by
        have hx : V x ≠ 0 := fun hx => haL (by
          have e1 := tendsto_nhds_unique hta
            (tendsto_const_nhds.congr fun t => (hflow0 t hx).symm)
          have e2 := tendsto_nhds_unique htb
            (tendsto_const_nhds.congr fun t => (hflow0 t hx).symm)
          rw [e1, ← e2]; exact hbL)
        have hm := (hV.strictMono_climb hT hW hε hφ hx).monotone
        exact haL ((hm.le_of_tendsto ((hg.tendsto a).comp hta) 0).trans
          ((hm.ge_of_tendsto ((hg.tendsto b).comp htb) 0).trans hbL))
      obtain ⟨k, hk, hkz, -, -⟩ := hno'.exists_isFlowCut hV.contMDiff hφ hfin hg
        fun x hx => hV.strictMono_climb hT hW hε hφ hx
      exact ⟨k, hk, hkz⟩
    choose k hk hkz using hcuts
    have hbump : ∀ p : {p | V p = 0}, ∃ (i : ℕ) (e : OpenPartialHomeomorph M E4) (w : M → ℝ)
        (U : Set M), IsLinearChart V p.1 i e ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w ∧ IsOpen U ∧
          p.1 ∈ U ∧ U ⊆ e.source ∧ (∀ x ∈ U, w x = morseForm i (e x)) ∧
          ∀ q : {p | V p = 0}, q ≠ p → w =ᶠ[𝓝 q.1] 0 := fun p => by
      obtain ⟨i, hi, -⟩ := hzero p.1 p.2
      obtain ⟨e, he⟩ := hi.exists_chart
      obtain ⟨w, U, h1, h2, h3, h4, h5, h6⟩ := he.exists_formBump
        (hfin.sdiff (t := {p.1})).isClosed (fun h => h.2 rfl)
      exact ⟨i, e, w, U, he, h1, h2, h3, h4, h5,
        fun q hq => h6 q.1 ⟨q.2, fun h => hq (Subtype.ext h)⟩⟩
    choose i e w U he hw hU hpU hUs hwU hw0 using hbump
    have := hfin.fintype
    set f₀ : M → ℝ := fun x => ∑ p, w p x
    have hnear : ∀ p : {p | V p = 0}, f₀ =ᶠ[𝓝 p.1] fun x => morseForm (i p) (e p x) := fun p => by
      filter_upwards [(hU p).mem_nhds (hpU p),
        eventually_all.2 fun q : {p | V p = 0} => show ∀ᶠ x in 𝓝 p.1, q ≠ p → w q x = 0 from by
          by_cases hq : q = p
          · exact Eventually.of_forall fun _ h => absurd hq h
          · exact (hw0 q p (Ne.symm hq)).mono fun x hx _ => hx] with x hx hx0
      simp only [f₀]
      rw [Finset.sum_eq_single p (fun q _ hq => hx0 q hq) (by simp), hwU p x hx]
    have hf₀ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f₀ := contMDiff_finsetSum fun p _ => hw p
    refine exists_isPseudoGradient_of_cuts hV.contMDiff hφ hk hf₀ (fun p hp => ?_)
      fun x hx hfall => ?_
    · set q : {p | V p = 0} := ⟨p, hp⟩
      obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 (hnear q)
      refine ⟨IsMorseChart.isNondegenerateCriticalPoint (i := i q) (φ := (e q).restr O)
        ⟨restr_mem_maximalAtlas _ (he q).mem_atlas hOo,
          by rw [OpenPartialHomeomorph.restr_source, hOo.interior_eq]
             exact ⟨(he q).mem_source, hpO⟩,
          (he q).map_center, fun x hx => ?_⟩
        (hf₀.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt, ?_⟩
      · rw [OpenPartialHomeomorph.restr_source, hOo.interior_eq] at hx
        rw [show f₀ x = morseForm (i q) (e q x) from hO x hx.2,
          show f₀ p = morseForm (i q) (e q p) from hO p hpO, (he q).map_center]
        simp [morseForm]
      · refine eventually_nhdsWithin_iff.2 ?_
        filter_upwards [(hnear q).eventuallyEq_nhds, (e q).open_source.mem_nhds (he q).mem_source]
          with x hx hxs hne
        rw [differential, hx.mfderiv_eq, ← differential, (he q).differential_morseForm hxs]
        have h0 : e q x ≠ 0 := fun h0 => hne
          ((e q).injOn hxs (he q).mem_source (h0.trans (he q).map_center.symm))
        obtain ⟨m, hm⟩ : ∃ m, e q x m ≠ 0 := by
          by_contra! hall
          exact h0 (PiLp.ext hall)
        have := Finset.single_le_sum (f := fun m => e q x m ^ 2) (fun m _ => sq_nonneg _)
          (Finset.mem_univ m)
        have := pow_two_pos_of_ne_zero hm
        linarith
    · obtain ⟨⟨a, ha, hta⟩, ⟨b, hb, htb⟩⟩ := hV.exists_tendsto hT hW hε hφ x
      have hm := hV.strictMono_climb hT hW hε hφ hx
      have hab : g a < g b :=
        (hm.monotone.le_of_tendsto ((hg.tendsto a).comp hta) 0).trans_lt ((hm one_pos).trans_le
          (hm.monotone.ge_of_tendsto ((hg.tendsto b).comp htb) 1))
      have hb' : ¬k (g a) b < 0 := fun h => ((hkz _ b hb).1 h).not_gt hab
      exact ⟨g a, ((hk (g a)).mem_crossed_iff hφ ha hb hta htb).2 ⟨(hkz _ a ha).2 le_rfl,
        lt_of_le_of_ne (not_lt.1 hb') ((hk _).ne_zero_of_field_eq_zero hb).symm⟩⟩
  -- the zero set
  have hsign : ∀ x a b, V x ≠ 0 → V a = 0 → V b = 0 → Tendsto (fun t => φ t x) atBot (𝓝 a) →
      Tendsto (fun t => φ t x) atTop (𝓝 b) →
      ((∃ t, D (φ t x) = 0) ↔ h a < 0 ∧ 0 < h b) := fun x a b hx ha hb hta htb => by
    have hb0 : 0 < h b ↔ 0 < D b := by
      have h1 := hcut.ne_zero_of_field_eq_zero hb
      have h2 := (hD0 b hb)
      constructor <;> intro hp
      · exact lt_of_le_of_ne (not_lt.1 fun hn => ((hz b hb).2 hn).asymm hp) (Ne.symm h2)
      · exact lt_of_le_of_ne (not_lt.1 fun hn => ((hz b hb).1 hn : D b < 0).asymm hp) h1.symm
    rw [hb0, hz a ha]
    have hA := (hDc.tendsto a).comp hta
    have hB := (hDc.tendsto b).comp htb
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨show D a < 0 from not_le.1 fun hge => ?_,
        show 0 < D b from not_le.1 fun hle => ?_⟩
      · obtain ⟨s, hs, hst⟩ := ((hA.eventually (eventually_gt_nhds
          (lt_of_le_of_ne hge (hD0 a ha).symm))).and
            (eventually_lt_atBot t)).exists
        exact (hV.defect_pos_of_nonneg hT hW hε hφ hx hs.le hst).ne' ht
      · obtain ⟨s, hs, hst⟩ := ((hB.eventually (eventually_lt_nhds
          (lt_of_le_of_ne hle (hD0 b hb)))).and (eventually_gt_atTop t)).exists
        exact (hV.defect_pos_of_nonneg hT hW hε hφ hx ht.ge hst).not_gt hs
    · rintro ⟨hna, hpb⟩
      obtain ⟨s, hs⟩ := (hA.eventually (eventually_lt_nhds hna)).exists
      obtain ⟨t, ht⟩ := (hB.eventually (eventually_gt_nhds hpb)).exists
      exact intermediate_value_univ s t (hDc.comp
        (hφ.continuous.comp (continuous_id.prodMk continuous_const))) ⟨hs.le, ht.le⟩
  have hZ0 : ∀ x, D x = 0 → V x ≠ 0 := fun x hx h0 => hD0 x h0 hx
  have hZ : {y | D y = 0} ⊆ IsFlowCut.crossed φ h := fun x (hx : D x = 0) => by
    obtain ⟨⟨a, ha, hta⟩, ⟨b, hb, htb⟩⟩ := hV.exists_tendsto hT hW hε hφ x
    exact (hcut.mem_crossed_iff hφ ha hb hta htb).2
      ((hsign x a b (hZ0 x hx) ha hb hta htb).1 ⟨0, by rwa [hφ.map_zero]⟩)
  refine ⟨f, h, φ, hfM, hfV, hφ, hcut, hcl, fun x p q i hi h2 hq hta htb => ?_, hZ,
    fun x hx => (contMDiffAt_crossPoint hcut hφ (hZ hx)).continuousAt.continuousWithinAt,
    fun x (hx : D x = 0) y (hy : D y = 0) e => ?_, ?_⟩
  · by_contra hne
    obtain ⟨hp0, hpD⟩ := hlin p i hi
    obtain ⟨hq0, -⟩ := hlin q 2 hq
    have hx : V x ≠ 0 := fun hx => hne
      (tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (hflow0 t hx).symm) htb)
    have hk : (carrier (coord T q)).card = 3 := by
      have := hq.unique (hV.linear q (hV.eq_centre q hq0))
      have := (card_carrier_le hT q).2.2
      omega
    obtain ⟨t, ht⟩ := hV.dips φ hφ x q hne (hV.eq_centre q hq0) hk htb
    have hp : 0 < D p := lt_of_le_of_ne (not_lt.1 fun hn => by
      have := hpD.1 hn
      omega) (hD0 p hp0).symm
    obtain ⟨s, hs, hst⟩ := ((((hDc.tendsto p).comp hta).eventually
      (eventually_gt_nhds hp)).and (eventually_lt_atBot t)).exists
    exact (hV.defect_pos_of_nonneg hT hW hε hφ hx (le_of_lt hs) hst).not_gt ht
  · obtain ⟨t, rfl⟩ := (crossPoint_eq_iff hcut hφ (hZ hx)).1 ⟨hZ hy, e⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact absurd (show D (φ 0 x) = 0 by rwa [hφ.map_zero])
        (hV.defect_pos_of_nonneg hT hW hε hφ (hZ0 x hx) hy.ge ht).ne'
    · exact (hφ.map_zero x).symm
    · exact absurd hy (hV.defect_pos_of_nonneg hT hW hε hφ (hZ0 x hx)
        (by rw [hφ.map_zero]; exact hx.ge) ht).ne'
  · refine Subset.antisymm (image_subset_iff.2 fun x hx =>
      Cerf.apply_crossPoint (hZ hx)) fun y (hy : h y = 0) => ?_
    have hy0 : V y ≠ 0 := fun h0 => hcut.ne_zero_of_field_eq_zero h0 hy
    obtain ⟨⟨a, ha, hta⟩, ⟨b, hb, htb⟩⟩ := hV.exists_tendsto hT hW hε hφ y
    obtain ⟨t, ht⟩ := (hsign y a b hy0 ha hb hta htb).2
      ((hcut.mem_crossed_iff hφ ha hb hta htb).1 ⟨0, by rwa [hφ.map_zero]⟩)
    exact ⟨φ t y, ht, (crossPoint_eq_of_flow_eq hcut hφ (t := -t)
      (hφ.neg_apply t y) hy).2⟩

end IsRisingField

end HandleCalculus.ChainMail

end
