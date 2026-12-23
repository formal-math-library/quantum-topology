/-
Every place of a band is flexible.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Corner
import Canon.Trisection.Proofs.Loose.Agree
import Canon.Trisection.Proofs.Loose.Piece

/-!
# Every place is flexible

A point of the core of a band is off the curves of the other colours, on one of them, or on a
crossing of two of them; in each case the curves near the core may be changed there freely.

## Main results

* `HandleCalculus.exists_isFlexible`.
-/

open Set Function Filter Canon Canon.CodeValue
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

/-- The colours of the roles can begin with any two colours. -/
theorem exists_colour {a b : Fin 3} (h : a ≠ b) : ∃ e : Fin 3 ≃ Fin 3, e 0 = a ∧ e 1 = b := by
  revert h a b
  decide

variable {I : Type*} {F : Type} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [Finite I]
  {col : I → Fin 3} {base : I → SimpleClosedCurve (𝓡 2) F} {i : I} {f : ℝ × ℝ → F}

omit [IsManifold (𝓡 2) ∞ F] in
/-- The curves other than those in a given set make a closed set. -/
theorem isOpen_compl_others (p : I → Prop) :
    IsOpen (⋃ k ∈ {k | p k}, (base k).range)ᶜ :=
  ((Set.toFinite _).isCompact_biUnion fun k _ => (base k).isCompact_range).isClosed.isOpen_compl

/-- A place off the other colours is flexible. -/
theorem exists_isFlexible_of_notMem (o : ManifoldOrientation (𝓡 2) F) (hf : IsAnnularBand (𝓡 2) f)
    (τ : ℝ) (hoff : ∀ j, col j ≠ col i → f (τ, 0) ∉ (base j).range) :
    ∃ δ > 0, δ ≤ 1 / 8 ∧ IsFlexible o col base i f τ δ := by
  set K := (⋃ k ∈ {k | col k ≠ col i}, (base k).range)ᶜ with hK
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 (hf.contMDiff.continuous.continuousAt
    (x := ((τ, 0) : ℝ × ℝ)) |>.eventually ((isOpen_compl_others _).mem_nhds
      (show f (τ, 0) ∈ K by simpa [hK] using hoff)))
  refine ⟨min (e / 3) (1 / 8), lt_min (by linarith) (by norm_num), min_le_right _ _, ?_⟩
  intro l r hl hlr hr γ γ' hls hls' heq hbase hdisj hnc hnc' hagree X Y M N pt pt' hM hN
  have hδ : min (e / 3) (1 / 8) ≤ e / 3 := min_le_left _ _
  have hkey : ∀ g, IsNearCore f (min (e / 3) (1 / 8)) g → ∀ t j, col j ≠ col i →
      g t ∈ (base j).range → ∀ n : ℤ, t + n ∉ Ioo l r := by
    rintro g ⟨ξ, η, hs, hg⟩ t j hj hm n hn
    obtain ⟨a1, a2, -⟩ := hs.abs_lt (t + n)
    have hmem : g (t + n) ∈ K := by
      rw [hg]
      refine hball ?_
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_lt, abs_lt]
      rw [abs_lt] at a1 a2
      exact ⟨⟨by linarith [hn.1], by linarith [hn.2]⟩, by linarith, by linarith⟩
    rw [apply_add_int] at hmem
    exact hmem (mem_biUnion (show j ∈ {k | col k ≠ col i} from hj) hm)
  refine (hM.of_agree_off heq fun t j hj ht => ?_).related hls' hN
  have hout : ∀ n : ℤ, t + n ∉ Ioo l r := by
    rw [hbase j hj] at ht
    exact ht.elim (hkey _ hnc t j hj) (hkey _ hnc' t j hj)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, t + n ∈ Icc r (l + 1) := by
    obtain ⟨s, hs⟩ : ∃ n : ℤ, t + n ∈ Ioc l (l + 1) :=
      ⟨⌊l - t⌋ + 1, by
        push_cast
        constructor <;> linarith [Int.floor_le (l - t), Int.lt_floor_add_one (l - t)]⟩
    exact ⟨s, ⟨not_lt.1 fun h => hout s ⟨hs.1, h⟩, hs.2⟩⟩
  filter_upwards [((continuous_add_const (n : ℝ)).tendsto t).eventually (hagree _ hn)] with u hu
  rw [← apply_add_int (γ' i) u n, ← apply_add_int (γ i) u n]
  exact hu

/-- Every place is flexible. -/
theorem exists_isFlexible (o : ManifoldOrientation (𝓡 2) F) (hf : IsAnnularBand (𝓡 2) f)
    (hbd : ∀ j k, col j ≠ col i → col j = col k → j ≠ k →
      Disjoint (base j).range (base k).range)
    (hbt : ∀ j k, col j ≠ col i → col k ≠ col i → col j ≠ col k →
      (base j).IsTransverse (base k))
    (τ : ℝ) : ∃ δ > 0, δ ≤ 1 / 8 ∧ IsFlexible o col base i f τ δ := by
  by_cases hoff : ∀ j, col j ≠ col i → f (τ, 0) ∉ (base j).range
  · exact exists_isFlexible_of_notMem o hf τ hoff
  push Not at hoff
  obtain ⟨j, hj, hjz⟩ := hoff
  have hpar : f (τ, 0) = hf.parallel 0 τ := rfl
  set a := differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (τ, 0) (1, 0) with ha
  have ha0 : a ≠ 0 := fun h => by
    have h1 : ((1 : ℝ), (0 : ℝ)) = 0 := (hf.bijective_mfderiv (τ, 0)).1 (h.trans (map_zero _).symm)
    simpa using congrArg Prod.fst h1
  obtain ⟨colour, hc0, hc1⟩ := exists_colour (Ne.symm hj)
  by_cases hthird : ∃ k, col k ≠ col i ∧ col k ≠ col j ∧ f (τ, 0) ∈ (base k).range
  · -- a corner
    obtain ⟨k, hk, hkj, hkz⟩ := hthird
    set N := (⋃ m ∈ {m | col m ≠ col i ∧ m ≠ j ∧ m ≠ k}, (base m).range)ᶜ with hN
    have hzN : f (τ, 0) ∈ N := by
      simp only [hN, mem_compl_iff, mem_iUnion, not_exists]
      rintro m ⟨hm, hmj, hmk⟩ hmz
      obtain h | h : col m = col j ∨ col m = col k := by
        revert hm hj hk hkj
        generalize col m = p, col j = q, col k = r, col i = s
        revert p q r s
        decide
      · exact disjoint_left.1 (hbd m j hm h hmj) hmz hjz
      · exact disjoint_left.1 (hbd m k hm h hmk) hmz hkz
    obtain ⟨x₀, hx₀⟩ := hjz
    obtain ⟨φ₀, hφ₀⟩ := hkz
    obtain ⟨κ, ρ, hρ, hinj, hax, hvert, hrest⟩ := exists_cornerChart o
      (hbt j k hj hk hkj.symm) (hx₀.trans hφ₀.symm) (isOpen_compl_others _)
      (show base j x₀ ∈ N by rw [hx₀]; exact hzN)
    have hz : κ 0 = f (τ, 0) := by
      have := hax 0 (by simpa using hρ)
      rw [Prod.mk_zero_zero, add_zero, hx₀] at this
      exact this
    obtain ⟨v, hv⟩ := (hrest 0 (Metric.mem_ball_self hρ)).2.1.2 a
    by_cases hv1 : v.1 = 0
    swap
    · have hcol2 : colour 2 = col k := by
        have h1 := colour.injective.ne (show (2 : Fin 3) ≠ 0 by decide)
        have h2 := colour.injective.ne (show (2 : Fin 3) ≠ 1 by decide)
        rw [hc0] at h1
        rw [hc1] at h2
        revert h1 h2 hk hkj hj
        generalize colour 2 = p, col i = q, col j = r, col k = s
        revert p q r s
        decide
      refine exists_isFlexible_of_chart hf (colour := colour) (line := ![i, j, k])
        (corner := true) rfl ?_ hρ hinj (fun q hq => (hrest q hq).1)
        (fun q hq => (hrest q hq).2.1) hz ?_ hax (fun _ => hvert) ?_ ?_
      · intro m _
        fin_cases m
        · exact hc0.symm
        · exact hc1.symm
        · exact hcol2.symm
      · intro w hw
        rwa [(hrest 0 (Metric.mem_ball_self hρ)).2.1.1 (hw.trans hv.symm)]
      · intro q hq m hm hmem
        obtain ⟨-, -, hqN, hq1, -⟩ := hrest q hq
        rw [hc1] at hm
        obtain rfl : m = j := by_contra fun hmj => hqN (mem_biUnion
          (show m ∈ {m | col m ≠ col i ∧ m ≠ j ∧ m ≠ k} from
            ⟨hm ▸ hj, hmj, fun h => hkj (h ▸ hm)⟩) hmem)
        obtain ⟨t, ht⟩ := hmem
        exact ⟨rfl, hq1 t ht⟩
      · intro q hq m hm hmem
        obtain ⟨-, -, hqN, -, hq2⟩ := hrest q hq
        rw [hcol2] at hm
        obtain rfl : m = k := by_contra fun hmk => hqN (mem_biUnion
          (show m ∈ {m | col m ≠ col i ∧ m ≠ j ∧ m ≠ k} from
            ⟨hm ▸ hk, fun h => hkj ((h ▸ hm).symm), hmk⟩) hmem)
        obtain ⟨t, ht⟩ := hmem
        exact ⟨rfl, rfl, hq2 t ht⟩
    · -- the core follows the curve of the colour of `k`: exchange the axes
      obtain ⟨colour', hd0, hd1⟩ := exists_colour (Ne.symm hk)
      have hcol2 : colour' 2 = col j := by
        have h1 := colour'.injective.ne (show (2 : Fin 3) ≠ 0 by decide)
        have h2 := colour'.injective.ne (show (2 : Fin 3) ≠ 1 by decide)
        rw [hd0] at h1
        rw [hd1] at h2
        revert h1 h2 hk hkj hj
        generalize colour' 2 = p, col i = q, col j = r, col k = s
        revert p q r s
        decide
      have hball : ∀ q : ℝ × ℝ, q ∈ Metric.ball (0 : ℝ × ℝ) ρ → q.swap ∈ Metric.ball 0 ρ := by
        intro q hq
        rw [mem_ball_zero_iff, Prod.norm_def] at hq ⊢
        rwa [Prod.fst_swap, Prod.snd_swap, max_comm]
      let sw : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : _ ≃L[ℝ] _)
      have hd : ∀ q, q ∈ Metric.ball (0 : ℝ × ℝ) ρ →
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (κ ∘ Prod.swap) q =
            (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q.swap).comp sw := fun q hq => by
        have hsw : HasFDerivAt (Prod.swap : ℝ × ℝ → ℝ × ℝ) sw q := sw.hasFDerivAt
        rw [mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) (f := Prod.swap) q
          ((hrest _ (hball q hq)).1.mdifferentiableAt (by simp))
          hsw.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hsw.fderiv]
        rfl
      refine exists_isFlexible_of_chart hf (colour := colour') (line := ![i, k, j])
        (b := φ₀) (b' := x₀)
        (corner := true) rfl ?_ hρ (κ := κ ∘ Prod.swap)
        (hinj.comp Prod.swap_injective.injOn hball) (fun q hq => ?_) (fun q hq => ?_) ?_ ?_
        (fun u hu => ?_) (fun _ u hu => ?_) ?_ ?_
      · intro m _
        fin_cases m
        · exact hd0.symm
        · exact hd1.symm
        · exact hcol2.symm
      · exact ((hrest _ (hball q hq)).1).comp q sw.contDiff.contMDiff.contMDiffAt
      · rw [hd q hq]
        exact (hrest _ (hball q hq)).2.1.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).bijective
      · exact hz
      · intro w hw
        rw [differential, hd 0 (Metric.mem_ball_self hρ)] at hw
        have := (hrest 0 (Metric.mem_ball_self hρ)).2.1.1 (hw.trans hv.symm)
        intro hw1
        refine ha0 ?_
        have hv0 : v = 0 := Prod.ext hv1 (by
          rw [← this]
          exact hw1)
        rw [← hv, hv0]
        exact map_zero _
      · exact hvert u hu
      · exact hax u hu
      · intro q hq m hm hmem
        obtain ⟨-, -, hqN, -, hq2⟩ := hrest q.swap (hball q hq)
        rw [hd1] at hm
        obtain rfl : m = k := by_contra fun hmk => hqN (mem_biUnion
          (show m ∈ {m | col m ≠ col i ∧ m ≠ j ∧ m ≠ k} from
            ⟨hm ▸ hk, fun h => hkj ((h ▸ hm).symm), hmk⟩) hmem)
        obtain ⟨t, ht⟩ := hmem
        exact ⟨rfl, hq2 t ht⟩
      · intro q hq m hm hmem
        obtain ⟨-, -, hqN, hq1, -⟩ := hrest q.swap (hball q hq)
        rw [hcol2] at hm
        obtain rfl : m = j := by_contra fun hmj => hqN (mem_biUnion
          (show m ∈ {m | col m ≠ col i ∧ m ≠ j ∧ m ≠ k} from
            ⟨hm ▸ hj, hmj, fun h => hkj (h ▸ hm)⟩) hmem)
        obtain ⟨t, ht⟩ := hmem
        exact ⟨rfl, rfl, hq1 t ht⟩
  · -- one line
    push Not at hthird
    set N := (⋃ m ∈ {m | col m ≠ col i ∧ m ≠ j}, (base m).range)ᶜ with hN
    have hzN : f (τ, 0) ∈ N := by
      simp only [hN, mem_compl_iff, mem_iUnion, not_exists]
      rintro m ⟨hm, hmj⟩ hmz
      by_cases hc : col m = col j
      · exact disjoint_left.1 (hbd m j hm hc hmj) hmz hjz
      · exact hthird m hm hc hmz
    obtain ⟨e, he, hcore⟩ := exists_annularBand o (base j)
    obtain ⟨θ, hθ⟩ := hjz
    have heθ : e (θ, 0) = f (τ, 0) := (hcore θ).trans hθ
    obtain ⟨w, hw⟩ := (he.bijective_mfderiv (θ, 0)).2 a
    classical
    set s : ℝ := if w.1 = 0 then 1 else 0 with hs
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ -
      s • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hLapp : ∀ q, L q = (q.1 - s * q.2, q.2) := fun q => rfl
    have hLbij : Bijective L := by
      refine ⟨fun p q h => ?_, fun q => ⟨(q.1 + s * q.2, q.2), by rw [hLapp]; simp⟩⟩
      simp only [hLapp, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      exact Prod.ext (by linarith) h2
    let κ : ℝ × ℝ → F := fun q => e (((θ, 0) : ℝ × ℝ) + L q)
    have hκd : ∀ q, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (((θ, 0) : ℝ × ℝ) + L q)).comp L := fun q => by
      have hd : HasFDerivAt (fun q => ((θ, 0) : ℝ × ℝ) + L q) L q := L.hasFDerivAt.const_add _
      rw [show κ = e ∘ fun q => ((θ, 0) : ℝ × ℝ) + L q from rfl, mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) q
        (he.contMDiff.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, hd.fderiv]
      rfl
    have hκc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ κ :=
      he.contMDiff.comp (contDiff_const.add L.contDiff).contMDiff
    obtain ⟨ρ₀, hρ₀, hρN⟩ := Metric.eventually_nhds_iff.1
      (hκc.continuous.continuousAt (x := (0 : ℝ × ℝ)) |>.eventually
        ((isOpen_compl_others _).mem_nhds (show κ 0 ∈ N by
          show e (((θ, 0) : ℝ × ℝ) + L 0) ∈ N
          rw [map_zero, add_zero, heθ]
          exact hzN)))
    set ρ := min ρ₀ (1 / 8) with hρ
    have hρ0 : 0 < ρ := lt_min hρ₀ (by norm_num)
    have hsabs : |s| ≤ 1 := by rw [hs]; split_ifs <;> simp
    refine exists_isFlexible_of_chart hf (colour := colour) (line := ![i, j, j])
      (corner := false) rfl ?_ hρ0 (κ := κ) ?_ (fun q _ => hκc q) (fun q _ => ?_) ?_ ?_
      (b := θ) (b' := 0) (fun u _ => ?_) (fun h => absurd h (by simp)) ?_ ?_
    · intro m hm
      fin_cases m
      · exact hc0.symm
      · exact hc1.symm
      · exact absurd (hm rfl) (by simp)
    · intro p hp q hq hpq
      obtain ⟨h2, n, h1⟩ := he.injective_mod _ _ hpq
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
        at hp hq
      have hs2 : s * p.2 = s * q.2 := congrArg (s * ·) (by simpa [hLapp] using h2)
      have h1' : q.1 - s * q.2 = p.1 - s * p.2 + n := by
        simp [hLapp] at h1
        linarith
      have hn : n = 0 := int_eq_zero_of_abs_lt (abs_lt.2 (by
        have hp1 := abs_lt.1 (hp.1.trans_le (min_le_right _ _))
        have hq1 := abs_lt.1 (hq.1.trans_le (min_le_right _ _))
        constructor <;> linarith))
      rw [hn, Int.cast_zero] at h1'
      exact Prod.ext (by linarith) (by simpa [hLapp] using h2)
    · rw [hκd]
      exact (he.bijective_mfderiv _).comp hLbij
    · show e (((θ, 0) : ℝ × ℝ) + L 0) = f (τ, 0)
      rw [map_zero, add_zero, heθ]
    · intro v hv
      rw [differential, hκd, map_zero, add_zero] at hv
      have hLv : L v = w := (he.bijective_mfderiv (θ, 0)).1 (hv.trans hw.symm)
      intro hv1
      have hw1 : w.1 = -(s * v.2) := by rw [← hLv, hLapp, hv1]; simp
      have hw2 : w.2 = v.2 := by rw [← hLv, hLapp]
      refine ha0 ?_
      have hw0 : w = 0 := by
        rw [hs] at hw1
        split_ifs at hw1 with h
        · rw [h, one_mul] at hw1
          exact Prod.ext h (hw2.trans (neg_eq_zero.1 hw1.symm))
        · exact absurd (by simpa using hw1) h
      rw [← hw, hw0]
      exact map_zero _
    · show e (((θ, 0) : ℝ × ℝ) + L (u, 0)) = base j (θ + u)
      rw [hLapp, ← hcore]
      simp
    · intro q hq m hm hmem
      rw [hc1] at hm
      have hqN : κ q ∈ N := hρN ((Metric.mem_ball.1 hq).trans_le (min_le_left _ _))
      obtain rfl : m = j := by_contra fun hmj => hqN (mem_biUnion
        (show m ∈ {m | col m ≠ col i ∧ m ≠ j} from ⟨hm ▸ hj, hmj⟩) hmem)
      obtain ⟨t, ht⟩ := hmem
      refine ⟨rfl, ?_⟩
      have h2 := (he.injective_mod (t, 0) _ ((hcore t).trans ht)).1
      simpa [hLapp] using h2.symm
    · intro q hq m hm hmem
      exfalso
      have hqN : κ q ∈ N := hρN ((Metric.mem_ball.1 hq).trans_le (min_le_left _ _))
      refine hqN (mem_biUnion (show m ∈ {m | col m ≠ col i ∧ m ≠ j} from ⟨?_, fun h => ?_⟩) hmem)
      · rw [hm, ← hc0]
        exact colour.injective.ne (by decide)
      · rw [h, ← hc1] at hm
        exact absurd (colour.injective hm) (by decide)

end HandleCalculus

end
