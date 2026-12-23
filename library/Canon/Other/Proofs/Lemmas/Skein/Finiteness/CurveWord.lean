import Canon.Other.Proofs.Lemmas.Skein.Bullock.PlanarTrivial
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.HitWord
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.StateProducts
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.WalkCrossing

/-!
# Simple closed curves and diagrams of proportional weight

A simple closed curve in the middle surface of a graph model that crosses the levels transversally
`k` times is a combination of chord diagrams of the band graph with at most a fixed multiple of `k`
chords. Off the levels it is trivial. Otherwise, moved beside a band at its highest point on a
level, it is the drop path of a knot that has the crossings of a closed walk of that many steps.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

namespace Canon.Skein

open BandModel (Plane axisVec weightSpan diagramSkein)
open Canon.ChordCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

/-- A simple closed curve that runs along the axis of a chart near its start is a drop path there
for every short segment. -/
theorem _root_.Canon.SimpleClosedCurve.exists_isDropPath {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {F : Type*}
    [TopologicalSpace F] [ChartedSpace H F] [T2Space F] (δ : SimpleClosedCurve J F)
    {φ : OpenPartialHomeomorph Plane F} (hsrc : φ.source = univ)
    (hev : ∀ᶠ t in 𝓝 0, δ t = φ (t • axisVec)) :
    ∃ s₀ > 0, ∀ s, 0 < s → s ≤ s₀ → IsDropPath J φ axisVec s δ.toFun := by
  have hnorm : ‖(axisVec : Plane)‖ = 1 := by simp [axisVec]
  have hφinj : Injective φ := fun a b h => φ.injOn (hsrc ▸ mem_univ a) (hsrc ▸ mem_univ b) h
  obtain ⟨d, hd, hd'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  set η := min d (1 / 4)
  have hη : 0 < η := lt_min hd (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hline : ∀ t, |t| ≤ η → δ t = φ (t • axisVec) := fun t ht =>
    hd' (show t ∈ closedBall (0 : ℝ) d by simpa using ht.trans (min_le_left _ _))
  obtain ⟨ρ, hρ, hρK⟩ := exists_closedBall_notMem hsrc
    ((isCompact_Icc.image δ.contMDiff_toFun.continuous).isClosed :
      IsClosed (δ.toFun '' Icc η (1 - η)))
    (by rintro ⟨t, ht, he⟩
        have h0 : δ 0 = φ 0 := by simpa using hline 0 (by simpa using hη.le)
        obtain ⟨n, hn⟩ := δ.injective_mod 0 t (h0.trans he.symm)
        obtain ⟨h1, h2⟩ := ht
        rw [hn, zero_add] at h1 h2
        have h1' : (0 : ℝ) < n := by linarith
        have h2' : (n : ℝ) < 1 := by linarith
        norm_cast at h1' h2'
        omega)
  refine ⟨min η ρ, lt_min hη hρ, fun s hs hle => ?_⟩
  have hsη : s ≤ η := hle.trans (min_le_left _ _)
  have hout : ∀ z, s ≤ |z| → φ (z • axisVec) ∉ φ '' ball 0 s := fun z hz => by
    rw [hφinj.mem_set_image, mem_ball, dist_zero_right, norm_smul, hnorm, mul_one,
      Real.norm_eq_abs, not_lt]
    exact hz
  refine ⟨δ.contMDiff_toFun, δ.periodic, hs, by linarith, hnorm,
    fun t ht => hline t (ht.trans hsη), fun t ht => ?_, fun t _ => δ.immersion t⟩
  show δ t ∉ _
  rcases le_or_gt t η with htl | htl
  · rw [hline t (abs_le.2 ⟨by linarith [ht.1], htl⟩)]
    exact hout t (ht.1.trans (le_abs_self t))
  rcases le_or_gt t (1 - η) with htr | htr
  · rintro ⟨p, hp, hp'⟩
    exact hρK p ((ball_subset_closedBall.trans (closedBall_subset_closedBall
      (hle.trans (min_le_right _ _)))) hp) ⟨t, ⟨htl.le, htr⟩, hp'.symm⟩
  · rw [show δ t = δ (t - 1) from (δ.periodic.sub_eq t).symm,
      hline _ (abs_le.2 ⟨by linarith, by linarith [ht.2]⟩)]
    exact hout _ (le_trans (by linarith [ht.2]) (neg_le_abs _))

namespace GraphModel

variable (Γ : GraphModel o) {c : Γ.Edge → ℝ}

/-- A point is on a level if it is in the rectangle at that coordinate. -/
lemma mem_levelSet_iff {x : Γ.middleSurface} :
    x ∈ Γ.levelSet c ↔ ∃ e, x ∈ Γ.middleRect e ∧ Γ.middleChart (.inr e) x 0 = c e := by
  constructor
  · intro hx
    obtain ⟨e, p, ⟨hp, hpe⟩, rfl⟩ := mem_iUnion.1 hx
    exact ⟨e, mem_image_of_mem _ hp, by rw [middleChart_pieceAt hp]; exact hpe⟩
  · rintro ⟨e, ⟨p, hp, rfl⟩, h⟩
    rw [middleChart_pieceAt hp] at h
    exact mem_iUnion.2 ⟨e, p, ⟨hp, h⟩, rfl⟩

variable [T2Space M] (R : Type*) [CommRing R] (A : Rˣ)

/-- A simple closed curve that crosses the levels transversally is a combination of diagrams with
proportionally many chords. -/
theorem mk_flatLift_mem_weightSpan (hc : ∀ e, |c e| ≤ 1)
    (γ : SimpleClosedCurve (𝓡 2) Γ.middleSurface) (hfin : (γ.range ∩ Γ.levelSet c).Finite)
    (hcross : ∀ e t, γ t ∈ Γ.middleRect e → Γ.middleChart (.inr e) (γ t) 0 = c e →
      deriv (fun s => Γ.middleChart (.inr e) (γ s) 0) t ≠ 0) :
    SkeinAlgebra.mk Γ.middleOrientation R A γ.flatLift ∈
      weightSpan Γ.middleOrientation R A Γ.bandGraph
        ((2 * Fintype.card Γ.Edge + 1) * (γ.range ∩ Γ.levelSet c).ncard) := by
  classical
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hG := Γ.isBandGraph_bandGraph
  have hone := BandModel.one_mem_weightSpan (R := R) (A := A) hG
  rcases eq_empty_or_nonempty (γ.range ∩ Γ.levelSet c) with hem | ⟨x, ⟨τ, hτ⟩, hx⟩
  · -- off the levels the curve is trivial
    obtain ⟨v, hv⟩ := exists_subset_star hc
      (isPreconnected_range γ.contMDiff_toFun.continuous) (mem_range_self (0 : ℝ))
      (disjoint_left.2 fun y hy hy' => (eq_empty_iff_forall_notMem.1 hem y) ⟨hy, hy'⟩)
    obtain ⟨k, hk⟩ := BandModel.mk_flatLift_isFramingMultiple_of_starConvex (R := R) (A := A) hE
      (isOpen_starDomain v) (starConvex_starDomain v) (isPositivePatch_starChart hc v) γ
      (by rw [image_starChart]; exact hv)
    rw [hk]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (BandModel.weightSpan_mono (Nat.zero_le _) hone))
  -- the highest point on a level
  obtain ⟨e₀, hτe, hτc⟩ := Γ.mem_levelSet_iff.1 (hτ.symm ▸ hx : γ τ ∈ Γ.levelSet c)
  set S := {p : Plane | p ∈ Γ.middleDomain (.inr e₀) ∧ p 0 = c e₀ ∧
    Γ.pieceAt (.inr e₀) p ∈ γ.range}
  have hSfin : S.Finite := by
    refine Finite.of_finite_image (f := Γ.pieceAt (.inr e₀)) (hfin.subset ?_) fun p hp q hq h => ?_
    · rintro _ ⟨p, ⟨hp, hp0, hpr⟩, rfl⟩
      exact ⟨hpr, Γ.mem_levelSet_iff.2 ⟨e₀, mem_image_of_mem _ hp,
        by rw [middleChart_pieceAt hp]; exact hp0⟩⟩
    · rw [← middleChart_pieceAt hp.1, h, middleChart_pieceAt hq.1]
  have hSne : S.Nonempty := by
    obtain ⟨p, hp, he⟩ := hτe
    refine ⟨p, hp, ?_, he.symm ▸ ⟨τ, rfl⟩⟩
    rwa [← he, middleChart_pieceAt hp] at hτc
  obtain ⟨p₁, ⟨hp₁, hp₁0, ⟨τ₀, hτ₀⟩⟩, hmax⟩ := hSfin.exists_maximalFor (fun p : Plane => p 1) S hSne
  have htop : ∀ p ∈ Γ.middleDomain (.inr e₀), p 0 = c e₀ → Γ.pieceAt (.inr e₀) p ∈ γ.range →
      p 1 ≤ p₁ 1 := fun p hp h0 hr => le_of_not_gt fun h => h.not_ge (hmax ⟨hp, h0, hr⟩ h.le)
  have hp₁eq : p₁ = !₂[c e₀, p₁ 1] := by ext i; fin_cases i <;> simp [hp₁0]
  have hτ₀' : γ τ₀ = Γ.pieceAt (.inr e₀) !₂[c e₀, p₁ 1] := by rw [← hp₁eq]; exact hτ₀
  obtain ⟨δ, v, hiso, hv, hv0, hrect, hcoord, hev, hlow⟩ := exists_levelMove hc γ
    (show |p₁ 1| < 1 from hp₁.2) hτ₀'
    (hcross e₀ τ₀ (by rw [hτ₀']; exact mem_image_of_mem _ (hp₁eq ▸ hp₁))
      (by rw [hτ₀', ← hp₁eq, middleChart_pieceAt hp₁, hp₁0])) htop
  set a := Γ.sideOrdinate (c e₀)
  have ha : |a| < 1 := Γ.abs_sideOrdinate_lt e₀ ((hc e₀).trans_lt (by norm_num))
  -- the chart beside the band
  set q := 10 * (c e₀ + 3) - 1 with hq
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 (hc e₀)
  have hlen : Γ.bandGraph.length (Γ.bandIndex (.inl e₀)) = 58 := by simp [bandGraph, bandLength]
  obtain ⟨φ, -, hsrc, -, hφ, -⟩ := BandModel.exists_besideChart hG (Γ.bandIndex (.inl e₀))
    (q := q) (by rw [hlen, hq]; constructor <;> linarith) true
  let σ : ℝ → ℝ := fun t => 1 / 80 * (√(1 + t ^ 2))⁻¹ * t
  have hσ : ∀ t : ℝ, |σ t| ≤ 1 / 80 * |t| := fun t => by
    have h1 : 1 ≤ √(1 + t ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg t])
    simp only [σ, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [abs_of_pos (show (0 : ℝ) < 1 / 80 by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) (abs_nonneg t)]
  have hφσ : ∀ t : ℝ, |t| ≤ 1 → φ (t • axisVec) =
      Γ.pieceAt (.inr e₀) !₂[c e₀ + σ t, Γ.sideOrdinate (c e₀ + σ t)] := by
    intro t ht
    have hσ2 : |c e₀ + σ t| < 2 := by
      have := abs_add_le (c e₀) (σ t)
      linarith [hσ t, hc e₀]
    rw [hφ, ← Γ.edgeBand_side e₀ hσ2]
    show Γ.bandChart (Γ.bandIndex.symm (Γ.bandIndex (.inl e₀))) _ = _
    rw [Equiv.symm_apply_apply]
    show Γ.edgeBand e₀ _ = _
    congr 1
    ext i
    fin_cases i
    · simp [σ, hq]; ring
    · simp [BandModel.sideHeight]
  have hφ0 : φ 0 = Γ.pieceAt (.inr e₀) !₂[c e₀, a] := by
    simpa [σ, a] using hφσ 0 (by simp)
  have hdev : ∀ᶠ t in 𝓝 0, δ t = φ (t • axisVec) := by
    filter_upwards [hev, Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht ht'
    exact ht.trans (hφσ t (by simpa using ht')).symm
  obtain ⟨s₀, hs₀, hdrop⟩ := δ.exists_isDropPath hsrc hdev
  set s := min s₀ (1 / 4) with hs
  have hspos : 0 < s := lt_min hs₀ (by norm_num)
  have hs4 : s ≤ 1 / 4 := min_le_right _ _
  have hdp := hdrop s hspos (min_le_left _ _)
  -- near the start the curve is beside the band, on the side given by the sign
  have hside : ∀ t, |t| ≤ s → ∀ d, 0 < endSign d * t → δ t ∈ Γ.halfRect c (e₀, d) := by
    intro t ht d hd
    have ht1 : |t| ≤ 1 := by linarith
    have hσt : |σ t| ≤ 1 := by linarith [hσ t]
    have hlt : |c e₀ + σ t| < 2 := by
      have := abs_add_le (c e₀) (σ t)
      linarith [hσ t, hc e₀]
    rw [hdp.drop t ht, hφσ t ht1]
    refine ⟨_, ⟨⟨by simpa using hlt, by simpa using Γ.abs_sideOrdinate_lt e₀ hlt⟩, ?_⟩, rfl⟩
    show 0 < endSign d * (!₂[c e₀ + σ t, Γ.sideOrdinate (c e₀ + σ t)] 0 - c e₀)
    simp [σ]
    have : 0 < (√(1 + t ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    nlinarith
  have hoff : ∀ {y d}, y ∈ Γ.halfRect c (e₀, d) → y ∉ Γ.levelSet c := fun hy =>
    disjoint_left.1 (disjoint_star_levelSet hc _) (halfRect_subset_star _ hy)
  have hstart : δ s ∈ Γ.halfRect c (e₀, true) :=
    hside s (abs_of_pos hspos).le true (by simpa [endSign] using hspos)
  have hend : δ (1 - s) ∈ Γ.halfRect c (e₀, false) := by
    rw [show δ (1 - s) = δ (-s) by rw [sub_eq_add_neg, add_comm]; exact δ.periodic _]
    exact hside _ (by rw [abs_neg, abs_of_pos hspos]) false (by simpa [endSign] using hspos)
  -- the points on the levels
  have hlev : ∀ t, δ t ∈ Γ.levelSet c → γ (v t) ∈ Γ.levelSet c := fun t ht => by
    obtain ⟨e, h1, h2⟩ := Γ.mem_levelSet_iff.1 ht
    exact Γ.mem_levelSet_iff.2 ⟨e, (hrect t e).1 h1, (hcoord t e ((hrect t e).1 h1)).symm.trans h2⟩
  set K := γ.range ∩ Γ.levelSet c
  set T := {t ∈ Icc s (1 - s) | δ t ∈ Γ.levelSet c}
  have hK₀ : γ τ₀ ∈ K := ⟨⟨τ₀, rfl⟩, Γ.mem_levelSet_iff.2 ⟨e₀,
    by rw [hτ₀']; exact mem_image_of_mem _ (hp₁eq ▸ hp₁),
    by rw [hτ₀', ← hp₁eq, middleChart_pieceAt hp₁, hp₁0]⟩⟩
  set γ₁ := γ.reparam v hv
  have hsmall : ∀ {t t' : ℝ}, t ∈ Ico (0 : ℝ) 1 → t' ∈ Ico (0 : ℝ) 1 →
      γ (v t) = γ (v t') → t = t' := by
    intro t t' ht ht' he
    obtain ⟨n, hn⟩ := γ₁.injective_mod t t' he
    obtain rfl : n = 0 := by
      have h1 : (-1 : ℝ) < n := by linarith [ht.2, ht'.1]
      have h2 : (n : ℝ) < 1 := by linarith [ht.1, ht'.2]
      norm_cast at h1 h2
      omega
    simpa using hn.symm
  have hinj : InjOn (fun t => γ (v t)) T := fun t ht t' ht' he =>
    hsmall ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
      ⟨by linarith [ht'.1.1], by linarith [ht'.1.2]⟩ he
  have hmaps : MapsTo (fun t => γ (v t)) T (K \ {γ τ₀}) := fun t ht => by
    refine ⟨⟨⟨v t, rfl⟩, hlev t ht.2⟩, fun he => ?_⟩
    have := hsmall (t := t) (t' := 0) ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩ ⟨le_rfl, one_pos⟩
      (by rw [hv0]; simpa using he)
    linarith [ht.1.1]
  have hTfin : T.Finite := Finite.of_injOn hmaps hinj hfin.sdiff
  have hTcard : T.ncard + 1 ≤ K.ncard := by
    have h1 := ncard_le_ncard_of_injOn _ hmaps hinj hfin.sdiff
    rw [ncard_sdiff_singleton_of_mem hK₀] at h1
    have h2 := (ncard_pos hfin).2 ⟨_, hK₀⟩
    omega
  -- the crossings of the curve
  obtain ⟨v₁, l, w₁, hδc, hlenl⟩ := exists_crosses (P := δ.toFun) (e₀ := e₀) (a := a) hc
    (u := s) (b := 1 - s) (by linarith) δ.contMDiff_toFun.continuous.continuousOn
    (hoff hstart) (hoff hend) hTfin fun t ht htl => by
      obtain ⟨e, hmem, hce⟩ := Γ.mem_levelSet_iff.1 htl
      have hγmem := (hrect t e).1 hmem
      have hcont : ContinuousAt (fun t => γ (v t)) t :=
        γ₁.contMDiff_toFun.continuous.continuousAt
      have hd : deriv (fun s => Γ.middleChart (.inr e) (δ s) 0) t ≠ 0 := by
        have heq : (fun s => Γ.middleChart (.inr e) (δ s) 0) =ᶠ[𝓝 t]
            (fun s => Γ.middleChart (.inr e) (γ s) 0) ∘ v := by
          filter_upwards [hcont.preimage_mem_nhds
            ((Γ.isOpen_middleRect e).mem_nhds hγmem)] with r hr
          exact hcoord r e hr
        have hne := hcross e (v t) hγmem ((hcoord t e hγmem).symm.trans hce)
        rw [heq.deriv_eq, deriv_comp t (differentiableAt_of_deriv_ne_zero hne)
          (hv.contDiff.differentiable (by simp) t)]
        exact mul_ne_zero hne (hv.deriv_ne_zero t)
      obtain ⟨d, hl, hr⟩ := exists_eventually_halfRect
        δ.contMDiff_toFun.continuous.continuousAt hmem hce hd
      refine ⟨(e, d), ?_, hl, hr⟩
      obtain ⟨p, hp, he⟩ := hmem
      refine ⟨p, ⟨hp, fun hee hp0 => ?_⟩, he⟩
      subst hee
      exact hlow t ⟨by linarith [ht.1], by linarith [ht.2]⟩ p hp hp0 he.symm
  obtain rfl : v₁ = Γ.endPoint (e₀, true) :=
    eq_of_mem_star hc hδc.mem_star_ends.1 (halfRect_subset_star _ hstart)
  obtain rfl : w₁ = Γ.endPoint (e₀, false) :=
    eq_of_mem_star hc hδc.mem_star_ends.2 (halfRect_subset_star _ hend)
  -- the walk with these crossings
  obtain ⟨w, hstep, hsize, hwalk⟩ := exists_walk_crosses hc hδc
  have hstep' : (w.step 0).1 = Γ.bandIndex (.inl e₀) := by rw [hstep]
  obtain ⟨x', u, s₂, hx', hxK, hu, humono, hu0, hu1, hs₂, hwdrop, hwknot⟩ :=
    w.exists_walkKnot true hG (φ := φ) hE hsrc (q := q)
      (by rw [hstep', hlen, hq]; constructor <;> linarith) (by rw [hstep']; exact hφ) R A
  have hP0 : w.walkPath (𝓡 2) true x' u 0 = Γ.pieceAt (.inr e₀) !₂[c e₀, a] := by
    rw [← hφ0]
    simpa using (hwdrop s₂ hs₂ le_rfl).drop 0 (by simp [hs₂.le])
  obtain ⟨s₁, hs₁, hwc⟩ := hwalk x' u hx' hxK hu humono hu0 hu1 hP0
  set P := w.walkPath (𝓡 2) true x' u
  -- one segment for both
  set s' := min s (min s₁ s₂) with hs'
  have hs'pos : 0 < s' := lt_min hspos (lt_min hs₁ hs₂)
  have hs's : s' ≤ s := min_le_left _ _
  have hdp' := hdrop s' hs'pos (hs's.trans (min_le_left _ _))
  have hwdp := hwdrop s' hs'pos ((min_le_right _ _).trans (min_le_right _ _))
  have hwc' := hwc s' hs'pos ((min_le_right _ _).trans (min_le_left _ _))
  have hδc' : Γ.Crosses c e₀ a δ.toFun s' (1 - s') (Γ.endPoint (e₀, true)) l
      (Γ.endPoint (e₀, false)) := by
    have h1 : Γ.Crosses c e₀ a δ.toFun s' s (Γ.endPoint (e₀, true)) [] (Γ.endPoint (e₀, true)) := by
      refine .nil hs's ?_
      rintro _ ⟨t, ht, rfl⟩
      exact halfRect_subset_star _ (hside t (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) true
        (by simp [endSign]; linarith [ht.1]))
    have h2 : Γ.Crosses c e₀ a δ.toFun (1 - s) (1 - s') (Γ.endPoint (e₀, false)) []
        (Γ.endPoint (e₀, false)) := by
      refine .nil (by linarith) ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [show δ.toFun t = δ (t - 1) from (δ.periodic.sub_eq t).symm]
      exact halfRect_subset_star _ (hside _ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        false (by simp [endSign]; linarith [ht.2]))
    simpa using (h1.trans hδc).trans h2
  -- the homotopy
  have heq : ∀ t, |t| ≤ s' → δ.toFun t = P t := fun t ht =>
    (hdp'.drop t ht).trans (hwdp.drop t ht).symm
  have hends : δ.toFun s' = P s' ∧ δ.toFun (1 - s') = P (1 - s') := by
    refine ⟨heq _ (abs_of_pos hs'pos).le, ?_⟩
    rw [← hdp'.periodic.sub_eq, ← hwdp.periodic.sub_eq, show 1 - s' - 1 = -s' by ring]
    exact heq _ (by rw [abs_neg, abs_of_pos hs'pos])
  obtain ⟨G, hGc, hGne, hG0, hG1, hGa, hGb⟩ := hδc'.exists_homotopy hc ha hwc' (by linarith)
    hdp'.smooth.continuous.continuousOn hwdp.smooth.continuous.continuousOn hends.1 hends.2
  have hψ : Topology.IsOpenEmbedding φ := φ.isOpenEmbedding hsrc
  obtain ⟨K₁, hK₁, hflat⟩ := hdp'.exists_isDropKnot_isFramingMultiple
    (o := Γ.middleOrientation) (R := R) (A := A) (L := δ.flatLift) hE hψ.injective rfl
    (fun _ _ => rfl) (fun t => δ.immersion t) fun _ t ht t' ht' he hlt => by
      exfalso
      obtain ⟨n, hn⟩ := δ.injective_mod t t' he
      obtain rfl : n = 0 := by
        have h1 : (-1 : ℝ) < n := by linarith [ht.2, ht'.1]
        have h2 : (n : ℝ) < 1 := by linarith [ht.1, ht'.2]
        norm_cast at h1 h2
        omega
      simp at hn
      linarith
  obtain ⟨K₂, hK₂⟩ := hwdp.exists_isDropKnot hE hψ.injective
  have hhom := IsDropPath.mk_isFramingMultiple (o := Γ.middleOrientation) (R := R) (A := A) hE hψ
    hdp' hwdp hK₁ hK₂ G hGc (fun p hp => hφ0 ▸ hGne p hp) hG0 hG1 hGa hGb
  obtain ⟨k, hk⟩ := (hflat.trans hhom).trans (hwknot s' hwdp K₂ hK₂).symm
  rw [SkeinAlgebra.mk_eq_of_isIsotopic _ R A hiso.flatLift, hk]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨w.isState true, ?_⟩, rfl⟩)
  have hlenw : (w.state true).length = w.size + 1 := by simp [BandModel.ClosedWalk.state]
  rw [hlenw]
  have hl : l.length = T.ncard := hlenl
  exact hsize.trans (Nat.mul_le_mul_left _ (by omega))

end GraphModel

end Canon.Skein

end
