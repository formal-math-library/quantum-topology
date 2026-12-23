import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Boxes
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Components
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CurveGraph
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.GraphShear
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Replace

/-!
# A box at an interior point of a curve

The parameters of the points of a diagram near a point are near the finitely many parameters of
that point. So about an interior point of a curve of a crossingless diagram there is a small box:
in coordinates in which this curve is horizontal and no strand of a second diagram vertical, all
strands through the point are graphs over a short interval, which stay inside a band of height
proportional to its length, and nothing else of the two diagrams comes near.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A property that holds near zero holds on a rectangle about zero. -/
lemma exists_forall_planePoint {P : EuclideanSpace ℝ (Fin 2) → Prop} (h : ∀ᶠ z in 𝓝 0, P z) :
    ∃ ρ > 0, ∀ u v, |u| < ρ → |v| < ρ → P (planePoint u v) := by
  have h0 : planePoint 0 0 = 0 := by ext i; fin_cases i <;> rfl
  obtain ⟨ρ, hρ, hs⟩ := Metric.eventually_nhds_iff.1
    ((continuous_planePoint.tendsto' ((0 : ℝ), (0 : ℝ)) _ h0).eventually h)
  refine ⟨ρ, hρ, fun u v hu hv => hs (y := (u, v)) ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simpa using ⟨hu, hv⟩

namespace CurveDiagram

variable (D : CurveDiagram S)

/-- A parameter translated by an admissible shift has the same point. -/
lemma curve_add_of_isShift {i : Fin D.numCurves} {k : ℤ} (hk : IsShift (D.isArc i) k) (t : ℝ) :
    D.curve i (t + k) = D.curve i t := by
  cases hi : D.isArc i
  · simpa using (D.isTransverse.periodic hi).int_mul k t
  · simp [hk hi]

/-- Every parameter has an admissible translate in the unit interval. -/
lemma exists_shift_mem_Icc {i : Fin D.numCurves} {t : ℝ} (ht : t ∈ paramDomain (D.isArc i)) :
    ∃ k : ℤ, IsShift (D.isArc i) k ∧ t + k ∈ Icc (0 : ℝ) 1 := by
  cases hi : D.isArc i
  · refine ⟨-⌊t⌋, isShift_of_eq_false rfl _, ?_, ?_⟩
    · push_cast; linarith [Int.floor_le t]
    · push_cast; linarith [Int.lt_floor_add_one t]
  · rw [hi] at ht
    exact ⟨0, fun _ => rfl, by simpa [paramDomain] using ht⟩

/-- The parameters of the points near `x` are near the parameters of `x`. -/
lemma eventually_exists_preimage (x : S.carrier) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 x, ∀ i, ∀ t ∈ paramDomain (D.isArc i), D.curve i t = y →
      ∃ t' ∈ paramDomain (D.isArc i), D.curve i t' = x ∧ |t - t'| < δ := by
  refine eventually_all.2 fun i => ?_
  set K : Set ℝ := Icc (0 : ℝ) 1 ∩
    ⋂ t' ∈ paramDomain (D.isArc i) ∩ D.curve i ⁻¹' {x}, {t | δ ≤ |t - t'|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_biInter fun t' _ =>
    isClosed_le continuous_const (by fun_prop))
  have hsub : K ⊆ paramDomain (D.isArc i) := fun t ht => D.Icc_subset_paramDomain i ht.1
  have hcl := (hK.image_of_continuousOn ((D.isTransverse.continuousOn i).mono hsub)).isClosed
  have hx : x ∉ D.curve i '' K := by
    rintro ⟨t, ht, hxt⟩
    have := mem_iInter₂.1 ht.2 t ⟨hsub ht, hxt⟩
    simp only [mem_ofPred_eq, sub_self, abs_zero] at this
    linarith
  filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy t ht hty
  obtain ⟨k, hk, hmem⟩ := D.exists_shift_mem_Icc ht
  have : t + k ∉ K := fun h => hy ⟨_, h, (D.curve_add_of_isShift hk t).trans hty⟩
  simp only [K, mem_inter_iff, hmem, true_and, mem_iInter, not_forall, mem_ofPred_eq,
    not_le] at this
  obtain ⟨t', ⟨ht', hxt'⟩, hlt⟩ := this
  have hk' : IsShift (D.isArc i) (-k) := fun h => by simp [hk h]
  refine ⟨t' + (-k : ℤ), add_mem_paramDomain hk' ht', (D.curve_add_of_isShift hk' t').trans hxt',
    ?_⟩
  rw [show t - (t' + (-k : ℤ)) = t + k - t' by push_cast; ring]
  exact hlt

/-- A point off the marked points is on at most two strands, one if there is no crossing. -/
lemma exists_representatives {x : S.carrier} (hx : x ∉ S.marked) :
    ∃ R : Finset (Fin D.numCurves × ℝ), R.card ≤ 2 ∧ (D.IsCrossingless → R.card ≤ 1) ∧
      (∀ r ∈ R, r.2 ∈ innerDomain (D.isArc r.1) ∧ D.curve r.1 r.2 = x) ∧
      ∀ i, ∀ t ∈ paramDomain (D.isArc i), D.curve i t = x →
        ∃ r ∈ R, ∃ k : ℤ, IsShift (D.isArc i) k ∧ r.1 = i ∧ r.2 = t + k := by
  classical
  set P : Set (Fin D.numCurves × ℝ) :=
    {r | r.2 ∈ Ico (0 : ℝ) 1 ∧ r.2 ∈ innerDomain (D.isArc r.1) ∧ D.curve r.1 r.2 = x} with hP
  have hsame : ∀ r ∈ P, ∀ r' ∈ P, (r.1 = r'.1 ∧ ∃ m : ℤ, r'.2 = r.2 + m) → r = r' := by
    rintro r hr r' hr' ⟨h1, m, hm⟩
    have hm1 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hr'.1.2, hr.1.1]
    have hm2 : (((-1 : ℤ)) : ℝ) < m := by push_cast; linarith [hr'.1.1, hr.1.2]
    rw [Int.cast_lt] at hm1 hm2
    obtain rfl : m = 0 := by omega
    exact Prod.ext h1 (by simpa using hm.symm)
  have hthree : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a = b ∨ b = c ∨ a = c := fun a ha b hb c hc =>
    (D.isTransverse.2.2.2.2.2.2.1 _ _ _ _ ha.2.1 _ hb.2.1 _ hc.2.1 (ha.2.2.trans hb.2.2.symm)
      (hb.2.2.trans hc.2.2.symm)).imp (hsame a ha b hb)
        (Or.imp (hsame b hb c hc) (hsame a ha c hc))
  have hfin : P.Finite := by
    by_contra h
    obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq h 3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hcard
    rcases hthree a (hT (by simp)) b (hT (by simp)) c (hT (by simp)) with e | e | e
    exacts [hab e, hbc e, hac e]
  have hmem : ∀ {r}, r ∈ hfin.toFinset → r ∈ P := fun h => hfin.mem_toFinset.1 h
  refine ⟨hfin.toFinset, ?_, fun hD => ?_, fun r hr => (hmem hr).2, fun i t ht hxt => ?_⟩
  · by_contra h
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (not_le.1 h)
    rcases hthree a (hmem ha) b (hmem hb) c (hmem hc) with e | e | e
    exacts [hab e, hbc e, hac e]
  · exact Finset.card_le_one.2 fun a ha b hb => hsame a (hmem ha) b (hmem hb)
      (hD a.1 b.1 a.2 (hmem ha).2.1 b.2 (hmem hb).2.1 ((hmem ha).2.2.trans (hmem hb).2.2.symm))
  have hin : t ∈ innerDomain (D.isArc i) :=
    (mem_innerDomain_or_eq_endParam ht).resolve_right fun h =>
      hx (hxt ▸ (D.isTransverse.mem_marked_iff ht).2 h)
  cases hi : D.isArc i
  · have e : D.curve i (t + (-⌊t⌋ : ℤ)) = x :=
      (D.curve_add_of_isShift (isShift_of_eq_false hi _) t).trans hxt
    refine ⟨(i, t + (-⌊t⌋ : ℤ)), hfin.mem_toFinset.2 ⟨⟨?_, ?_⟩, ?_, e⟩, -⌊t⌋,
      isShift_of_eq_false rfl _, rfl, rfl⟩
    · push_cast; linarith [Int.floor_le t]
    · push_cast; linarith [Int.lt_floor_add_one t]
    · show _ ∈ innerDomain (D.isArc i)
      rw [hi]
      trivial
  · rw [hi] at hin
    refine ⟨(i, t), hfin.mem_toFinset.2 ⟨Ioo_subset_Ico_self hin, ?_, hxt⟩, 0, fun _ => rfl, rfl,
      by simp⟩
    show t ∈ innerDomain (D.isArc i)
    rw [hi]
    exact hin

variable {D}

/-- In a crossingless diagram two parameters of one interior point differ by an admissible
shift. -/
lemma IsCrossingless.exists_shift (hD : D.IsCrossingless) {i j : Fin D.numCurves} {s t : ℝ}
    (hs : s ∈ innerDomain (D.isArc i)) (ht : t ∈ innerDomain (D.isArc j))
    (h : D.curve i s = D.curve j t) : i = j ∧ ∃ k : ℤ, IsShift (D.isArc i) k ∧ t = s + k := by
  obtain ⟨rfl, k, hk⟩ := hD i j s hs t ht h
  refine ⟨rfl, k, fun hi => ?_, hk⟩
  rw [hi] at hs ht
  have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
  have h2 : (((-1 : ℤ)) : ℝ) < k := by push_cast; linarith [hs.2, ht.1]
  rw [Int.cast_lt] at h1 h2
  omega

variable {A B : CurveDiagram S}

/-- About an interior point of a curve of a crossingless diagram there is an inner box. -/
theorem exists_innerBox (hB : B.IsCrossingless) (i₀ : Fin B.numCurves) {t₀ : ℝ}
    (ht₀ : t₀ ∈ innerDomain (B.isArc i₀)) :
    ∃ X : Box A B, X.curve = i₀ ∧ X.IsInner ∧ X.core ∈ 𝓝 t₀ := by
  classical
  set x := B.curve i₀ t₀
  have hxI : (𝓡∂ 2).IsInteriorPoint x := B.isTransverse.isInteriorPoint ht₀
  have hxm : x ∉ S.marked := B.isTransverse.notMem_marked ht₀
  obtain ⟨R, -, hR1, hR, hRall⟩ := A.exists_representatives hxm
  set b := curveVelocityWithin S (B.isArc i₀) (B.curve i₀) t₀
  have hb : b ≠ 0 := B.isTransverse.2.2.1 i₀ t₀ (innerDomain_subset _ ht₀)
  obtain ⟨c, hc⟩ := exists_alignEquiv_apply_ne hb
    (R.image fun r => curveVelocityWithin S (A.isArc r.1) (A.curve r.1) r.2)
  set L := alignEquiv b hb c
  set κ := PlaneCoords.chart x L
  have hvb : κ.velocity (B.isArc i₀) (B.curve i₀) t₀ = planePoint 1 0 :=
    (PlaneCoords.differential_chart x L b).trans (alignEquiv_self b hb c)
  obtain ⟨β⟩ := κ.nonempty_branch (B.isTransverse.contMDiffOn i₀) (innerDomain_subset _ ht₀)
    (PlaneCoords.mem_chart_source x L) (by rw [hvb]; exact one_ne_zero)
  let α : ∀ r : R, κ.Branch (A.isArc r.1.1) (A.curve r.1.1) r.1.2 := fun r =>
    (κ.nonempty_branch (A.isTransverse.contMDiffOn r.1.1)
      (innerDomain_subset _ (hR r.1 r.2).1)
      (by rw [(hR r.1 r.2).2]; exact PlaneCoords.mem_chart_source x L)
      (by
        rw [PlaneCoords.velocity, (hR r.1 r.2).2, PlaneCoords.differential_chart]
        exact hc _ (Finset.mem_image_of_mem _ r.2)
          (A.isTransverse.2.2.1 _ _ (innerDomain_subset _ (hR r.1 r.2).1)))).some
  -- the window of parameters
  obtain ⟨η, hη, hηs⟩ := Metric.isOpen_iff.1 (isOpen_innerDomain _) t₀ ht₀
  obtain ⟨δ, ⟨hδ0, hδ4, hδη, hδβ⟩, hδα⟩ : ∃ δ, (0 < δ ∧ δ < 1 / 4 ∧ δ < η ∧ δ < β.radius) ∧
      ∀ r, δ < (α r).radius := by
    have h : ∀ r > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < r := fun r hr =>
      mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hr)
    exact (((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((h _ (by norm_num)).and ((h η hη).and (h _ β.radius_pos)))).and
        (eventually_all.2 fun r => h _ (α r).radius_pos)).exists
  have hwin : Icc (t₀ - δ) (t₀ + δ) ⊆ innerDomain (B.isArc i₀) := fun t ht => hηs <| by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hβ : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), t ∈ paramDomain (B.isArc i₀) ∧ |t - t₀| ≤ β.radius :=
    fun t ht => ⟨innerDomain_subset _ (hwin ht),
      abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  obtain ⟨-, hβ0, hgβ, -, hvβ⟩ :=
    β.mem t₀ (innerDomain_subset _ ht₀) (by simpa using β.radius_pos.le)
  have hx0 : κ x 0 = 0 := by simp [κ, PlaneCoords.chart_self]
  have hβd : derivWithin β.graph β.domain (κ x 0) = 0 := by
    rw [hvb] at hvβ
    have := congrArg (fun z => z 1) hvβ
    simpa [planePoint] using this.symm
  -- a bound for the slopes
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 < M ∧
      ∀ r, |derivWithin (α r).graph (α r).domain (κ x 0)| < M - 1 := by
    refine ⟨∑ r, |derivWithin (α r).graph (α r).domain (κ x 0)| + 2, ?_, fun r => ?_⟩
    · have : 0 ≤ ∑ r, |derivWithin (α r).graph (α r).domain (κ x 0)| :=
        Finset.sum_nonneg fun r _ => abs_nonneg _
      linarith
    · linarith [Finset.single_le_sum (fun r _ => abs_nonneg
        (derivWithin (α r).graph (α r).domain (κ x 0))) (Finset.mem_univ r)]
  -- the nearby points
  set V : Set S.carrier := {y | (∀ i, ∀ t ∈ paramDomain (B.isArc i), B.curve i t = y →
      ∃ t' ∈ paramDomain (B.isArc i), B.curve i t' = x ∧ |t - t'| < δ) ∧
      (∀ i, ∀ t ∈ paramDomain (A.isArc i), A.curve i t = y →
      ∃ t' ∈ paramDomain (A.isArc i), A.curve i t' = x ∧ |t - t'| < δ) ∧
      (𝓡∂ 2).IsInteriorPoint y ∧ y ∉ S.marked}
  have hV : V ∈ 𝓝 x := by
    filter_upwards [B.eventually_exists_preimage x hδ0, A.eventually_exists_preimage x hδ0,
      ((𝓡∂ 2).isOpen_interior (M := S.carrier) (n := ∞) (by simp)).mem_nhds hxI,
      S.marked.finite_toSet.isClosed.isOpen_compl.mem_nhds hxm] with y h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hz : ∀ᶠ z in 𝓝 0, z ∈ κ.target ∧ κ.invFun z ∈ V := by
    have h0 : 0 < extChartAt (𝓡∂ 2) x x 0 := by
      have h := interior_mono (extChartAt_target_subset_range (I := 𝓡∂ 2) x)
        ((𝓡∂ 2).isInteriorPoint_iff.1 hxI)
      rwa [interior_range_modelWithCornersEuclideanHalfSpace] at h
    have hhalf : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
        0 ≤ (L.symm z + extChartAt (𝓡∂ 2) x x) 0 :=
      ((by fun_prop : Continuous fun z => (L.symm z + extChartAt (𝓡∂ 2) x x) 0).tendsto' 0 _
        (by simp)).eventually (eventually_ge_nhds h0)
    have htarget : ∀ᶠ z in 𝓝 0, z ∈ κ.target := by
      filter_upwards [PlaneCoords.eventually_mem_target x L, hhalf] with z hz hz' using hz hz'
    refine htarget.and (Tendsto.eventually_mem ?_ hV)
    rw [← PlaneCoords.chart_invFun_zero x L]
    exact (κ.contMDiffOn_invFun.continuousOn.continuousAt htarget).tendsto
  obtain ⟨ρ, hρ, hrect⟩ := exists_forall_planePoint hz
  -- the size of the box
  have hgood : ∀ {a : Bool} {c : ℝ → S.carrier} {s : ℝ} (γ : κ.Branch a c s),
      s ∈ innerDomain a → c s = x → |derivWithin γ.graph γ.domain (κ x 0)| < M - 1 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Icc (-ε) ε ⊆ γ.domain ∧
        ∀ u ∈ Icc (-ε) ε, |γ.graph u| ≤ (M - 1) * |u| := by
    intro a c s γ hs hcs hsl
    have h1 := γ.mem_nhds hs
    have h2 := γ.abs_sub_le (innerDomain_subset _ hs) (M := M - 1) (by rw [hcs]; exact hsl)
    rw [nhdsWithin_eq_nhds.2 h1] at h2
    rw [hcs] at h1 h2
    obtain ⟨-, -, hg, -, -⟩ := γ.mem s (innerDomain_subset _ hs) (by simpa using γ.radius_pos.le)
    have hg0 : γ.graph 0 = 0 := by
      rw [hcs] at hg
      simpa [κ, PlaneCoords.chart_self] using hg
    rw [hx0] at h1 h2
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 (Filter.Eventually.and h1 h2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hr)] with ε hε
    have hu : ∀ u ∈ Icc (-ε) ε, dist u 0 < r := fun u hu => by
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.1, hu.2]
    exact ⟨fun u h => (hb (hu u h)).1, fun u h => by simpa [hg0] using (hb (hu u h)).2⟩
  obtain ⟨ε, ⟨hε0, hερ, hεMρ⟩, ⟨hεβ, hεβg⟩, hεα⟩ : ∃ ε, (0 < ε ∧ ε < ρ ∧ M * ε < ρ) ∧
      (Icc (-ε) ε ⊆ β.domain ∧ ∀ u ∈ Icc (-ε) ε, |β.graph u| ≤ (M - 1) * |u|) ∧
      ∀ r, Icc (-ε) ε ⊆ (α r).domain ∧ ∀ u ∈ Icc (-ε) ε, |(α r).graph u| ≤ (M - 1) * |u| := by
    refine (((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((((eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds).and
      ((((continuous_const_mul M).tendsto' 0 0 (mul_zero M)).eventually
        (eventually_lt_nhds hρ)).filter_mono nhdsWithin_le_nhds)))).and
      ((hgood β ht₀ rfl (by rw [hβd, abs_zero]; linarith)).and
      (eventually_all.2 fun r => hgood (α r) (hR r.1 r.2).1 (hR r.1 r.2).2 (hM r)))).exists
  have hstrict : ∀ {g : ℝ → ℝ}, (∀ u ∈ Icc (-ε) ε, |g u| ≤ (M - 1) * |u|) →
      ∀ u ∈ Icc (-ε) ε, g u ∈ Ioo (-(M * ε)) (M * ε) := fun hg u hu => by
    have h := hg u hu
    have hu' : |u| ≤ ε := abs_le.2 hu
    have : (M - 1) * |u| < M * ε := by nlinarith [abs_nonneg u]
    exact abs_lt.1 (h.trans_lt this)
  have hbox : ∀ {u v : ℝ}, u ∈ Icc (-ε) ε → v ∈ Icc (-(M * ε)) (M * ε) →
      planePoint u v ∈ κ.target ∧ κ.invFun (planePoint u v) ∈ V := fun hu hv =>
    hrect _ _ (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  let G : GraphRegion S :=
    { coords := κ, a := -ε, b := ε, lo := fun _ => -(M * ε), hi := fun _ => M * ε
      lt := by linarith
      contDiffOn_lo := contDiffOn_const
      contDiffOn_hi := contDiffOn_const
      lo_lt_hi := fun _ _ => by nlinarith
      mem_target := fun u hu v hv => (hbox hu hv).1
      interior := fun u hu v hv _ => ⟨(hbox hu hv).2.2.2.1, (hbox hu hv).2.2.2.2⟩
      left_end := .inl (by nlinarith) }
  have hclosed : ∀ y ∈ G.closedCarrier, κ y 0 ∈ Icc (-ε) ε ∧ y ∈ V := by
    rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩
    have h := hbox hu hv
    rw [GraphRegion.planePoint_eta] at h
    exact ⟨(κ.right_inv h.1).symm ▸ hu, h.2⟩
  let e := R.equivFin
  refine ⟨{ curve := i₀, left := t₀ - δ, right := t₀ + δ, region := G, numGraphs := R.card
            strand := fun l => (α (e.symm l)).graph
            left_lt_right := by linarith
            right_lt := by linarith
            source := fun t ht => (β.mem t (hβ t ht.1).1 (hβ t ht.1).2).1
            monotone := fun t ht => (β.mem t (hβ t ht.1).1 (hβ t ht.1).2).2.2.2.1
            mem_band := fun t ht hu _ => by
              obtain ⟨-, -, hg, -⟩ := β.mem t (hβ t ht.1).1 (hβ t ht.1).2
              rw [← hg]
              exact hstrict hεβg _ hu
            only_piece := fun i t ht hy => by
              obtain ⟨t', ht', hxt', hlt⟩ := (hclosed _ hy).2.1 i t ht rfl
              have hin : t' ∈ innerDomain (B.isArc i) :=
                (mem_innerDomain_or_eq_endParam ht').resolve_right fun h =>
                  hxm (hxt' ▸ (B.isTransverse.mem_marked_iff ht').2 h)
              obtain ⟨rfl, k, hk, hkt⟩ := hB.exists_shift hin ht₀ hxt'
              refine .inl ⟨rfl, k, hk, ?_⟩
              obtain ⟨h1, h2⟩ := abs_lt.1 hlt
              exact ⟨by linarith, by linarith⟩
            isSection := fun l => ⟨(α _).contDiffOn.mono (hεα _).1, fun u hu =>
              hstrict (hεα _).2 u (Ioc_subset_Icc_self hu), fun _ =>
              hstrict (hεα _).2 _ (left_mem_Icc.2 (by linarith)), fun h => absurd h (by
                show ¬(-(M * ε) = M * ε)
                intro h'; nlinarith)⟩
            strand_mem := fun l => by
              rintro _ ⟨u, hu, rfl⟩
              obtain ⟨t, ht, htr, hut⟩ :=
                (α (e.symm l)).exists_param u ((hεα _).1 (Ioo_subset_Icc_self hu))
              obtain ⟨hs, -, hg, -⟩ := (α (e.symm l)).mem t ht htr
              refine mem_image.2 ⟨_, t, ht, ?_⟩
              rw [← κ.left_inv hs, ← GraphRegion.planePoint_eta (κ _), ← hg, hut]
              rfl
            exists_strand := fun j s hs hy => by
              obtain ⟨t', ht', hxt', hlt⟩ := (hclosed _ hy).2.2.1 j s (innerDomain_subset _ hs) rfl
              obtain ⟨r, hr, k, hk, rfl, hrk⟩ := hRall j t' ht' hxt'
              refine ⟨e ⟨r, hr⟩, ?_⟩
              rw [Equiv.symm_apply_apply]
              have hsk : s + k ∈ paramDomain (A.isArc r.1) :=
                add_mem_paramDomain hk (innerDomain_subset _ hs)
              have hnear : |s + k - r.2| ≤ (α ⟨r, hr⟩).radius := by
                rw [show s + (k : ℝ) - r.2 = s - t' by linarith [hrk]]
                exact hlt.le.trans (hδα _).le
              obtain ⟨-, hdom, hg, -, hvel⟩ := (α ⟨r, hr⟩).mem (s + k) hsk hnear
              have hcs : A.curve r.1 (s + k) = A.curve r.1 s := A.curve_add_of_isShift hk s
              have hvs : curveVelocityWithin S (A.isArc r.1) (A.curve r.1) (s + k) =
                  curveVelocityWithin S (A.isArc r.1) (A.curve r.1) s :=
                velocity_eq_of_shift hs (by
                  cases hA : A.isArc r.1
                  · trivial
                  · simpa [hA, hk hA] using hs) ⟨k, rfl⟩
              simp only [PlaneCoords.velocity, hcs, hvs] at hdom hg hvel
              refine ⟨hg.symm, _, hvel.trans (congrArg _ ?_)⟩
              rw [derivWithin_subset (hεα _).1
                (uniqueDiffOn_Icc (by linarith : -ε < ε) _ (hclosed _ hy).1)
                ((α ⟨r, hr⟩).contDiffOn.differentiableOn (by simp) _ hdom)]
            numGraphs_le := hR1 }, rfl, ⟨by show -(M * ε) < M * ε; nlinarith, hwin⟩, ?_⟩
  have hc0 : ContinuousAt (fun t => κ (B.curve i₀ t) 0) t₀ := by
    have h1 := (B.isTransverse.continuousOn i₀).continuousAt
      (mem_of_superset ((isOpen_innerDomain _).mem_nhds ht₀) (innerDomain_subset _))
    exact (PiLp.continuous_apply 2 _ (0 : Fin 2)).continuousAt.comp
      ((κ.contMDiffOn_toFun.continuousOn.continuousAt
        (κ.open_source.mem_nhds (PlaneCoords.mem_chart_source x L))).comp h1)
  filter_upwards [Ioo_mem_nhds (show t₀ - δ < t₀ by linarith) (show t₀ < t₀ + δ by linarith),
    mem_of_superset ((isOpen_innerDomain _).mem_nhds ht₀) (innerDomain_subset _),
    hc0.preimage_mem_nhds (Ioo_mem_nhds (show -ε < κ x 0 by linarith [hx0])
      (show κ x 0 < ε by linarith [hx0]))] with t h1 h2 h3
  exact ⟨⟨h1, h2⟩, h3⟩

end CurveDiagram

end Canon.MarkedSurface

end
