import Canon.Topology.Knot.KnottedTrivalentGraph
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan


open Set Metric

namespace KTGOperationPairs

abbrev Amb : Type := (ℝ × AddCircle (3 : ℝ)) × ℝ

noncomputable def φ (y : ℝ) : ℝ := 3 / Real.pi * Real.arctan (y - 1 / 2) + 3 / 2

noncomputable def ktgChart (p : (ℝ × ℝ) × ℝ) : Amb :=
  ((p.1.1, ((φ p.1.2 : ℝ) : AddCircle (3 : ℝ))), p.2)

def pt (x θ : ℝ) : Amb := ((x, (θ : AddCircle (3 : ℝ))), 0)

theorem continuous_coe3 : Continuous (fun θ : ℝ ↦ (θ : AddCircle (3 : ℝ))) :=
  continuous_quotient_mk'

theorem continuous_φ : Continuous φ := by unfold φ; fun_prop

theorem φ_strictMono : StrictMono φ := fun y y' h ↦ by
  have := Real.arctan_strictMono (show y - 1 / 2 < y' - 1 / 2 by linarith)
  have hp : (0 : ℝ) < 3 / Real.pi := div_pos (by norm_num) Real.pi_pos
  unfold φ; nlinarith

theorem φ_mem (y : ℝ) : 0 < φ y ∧ φ y < 3 := by
  have h1 := Real.arctan_lt_pi_div_two (y - 1 / 2)
  have h2 := Real.neg_pi_div_two_lt_arctan (y - 1 / 2)
  have hp := Real.pi_pos
  simp only [φ]
  constructor
  · have : -(3 / 2) < 3 / Real.pi * Real.arctan (y - 1 / 2) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hp]; nlinarith
    linarith
  · have : 3 / Real.pi * Real.arctan (y - 1 / 2) < 3 / 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hp]; nlinarith
    linarith

instance fact_three_pos : Fact ((0 : ℝ) < 3) := ⟨by norm_num⟩

theorem pt_inj {a x x' θ θ' : ℝ} (hθ : θ ∈ Ico a (a + 3)) (hθ' : θ' ∈ Ico a (a + 3))
    (h : pt x θ = pt x' θ') : x = x' ∧ θ = θ' := by
  simp only [pt, Prod.mk.injEq, and_true] at h
  exact ⟨h.1, (AddCircle.coe_eq_coe_iff_of_mem_Ico hθ hθ').1 h.2⟩

theorem pt_congr {x x' θ θ' : ℝ} (hx : x = x') (hθ : (θ : AddCircle (3 : ℝ)) = θ') :
    pt x θ = pt x' θ' := by
  simp only [pt, hx, hθ]

theorem pt_add_three (x θ : ℝ) : pt x (θ + 3) = pt x θ :=
  pt_congr rfl (AddCircle.coe_add_period _ _)

theorem isOpenEmbedding_ktgChart : Topology.IsOpenEmbedding ktgChart := by
  have hπ : (3 / Real.pi : ℝ) ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
  have harc : IsOpenMap Real.arctan :=
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding).isOpenMap
  have hφ : IsOpenMap φ :=
    (Homeomorph.addRight (3 / 2 : ℝ)).isOpenMap.comp
      ((Homeomorph.mulLeft₀ _ hπ).isOpenMap.comp
        (harc.comp (Homeomorph.subRight (1 / 2 : ℝ)).isOpenMap))
  have hmem : ∀ y, φ y ∈ Ico (0 : ℝ) (0 + 3) := fun y ↦
    ⟨(φ_mem y).1.le, by linarith [(φ_mem y).2]⟩
  have hf : Topology.IsOpenEmbedding (fun y : ℝ ↦ ((φ y : ℝ) : AddCircle (3 : ℝ))) := by
    refine .of_continuous_injective_isOpenMap
      (continuous_coe3.comp continuous_φ) (fun y y' h ↦ ?_)
      (QuotientAddGroup.isOpenMap_coe.comp hφ)
    exact φ_strictMono.injective ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem y) (hmem y')).1 h)
  exact (Topology.IsOpenEmbedding.id.prodMap hf).prodMap Topology.IsOpenEmbedding.id

noncomputable def θlo : ℝ := φ (1 / 4)

noncomputable def θhi : ℝ := φ (3 / 4)

def thetaEnds (q : Fin 3 × Bool) : Fin 2 :=
  if q.1 = 0 then (if q.2 then 1 else 0) else (if q.2 then 0 else 1)

noncomputable def thetaDisc (v : Fin 2) (p : ℝ × ℝ) : Amb :=
  pt (1 / 2 + 3 / 8 * p.1) (φ (![5 / 16, 11 / 16] v + p.2 / 16))

noncomputable def thetaBand : Fin 3 → ℝ × ℝ → Amb :=
  ![fun p ↦ pt (1 / 2 + p.2 / 8) (φ (3 / 8 + p.1 / 4)),
    fun p ↦ pt (1 / 4 + p.2 / 8) (θhi + (θlo + 3 - θhi) * p.1),
    fun p ↦ pt (3 / 4 + p.2 / 8) (θhi + (θlo + 3 - θhi) * p.1)]

theorem continuous_thetaDisc (v : Fin 2) : Continuous (thetaDisc v) := by
  unfold thetaDisc pt
  exact ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
    (continuous_coe3.comp (continuous_φ.comp (continuous_const.add
      (continuous_snd.div_const _))))).prodMk continuous_const

theorem continuous_thetaBand (i : Fin 3) : Continuous (thetaBand i) := by
  fin_cases i <;> simp only [thetaBand, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;> unfold pt
  · exact ((continuous_const.add (continuous_snd.div_const _)).prodMk
      (continuous_coe3.comp (continuous_φ.comp (continuous_const.add
        (continuous_fst.div_const _))))).prodMk continuous_const
  all_goals exact ((continuous_const.add (continuous_snd.div_const _)).prodMk
      (continuous_coe3.comp (continuous_const.add (continuous_const.mul
        continuous_fst)))).prodMk continuous_const

theorem thetaBand_snd (i : Fin 3) (p : ℝ × ℝ) : (thetaBand i p).2 = 0 := by
  fin_cases i <;> rfl

theorem thetaMap_injOn : InjOn (fun q : (Fin 2 ⊕ Fin 3 ⊕ Fin 0) × (ℝ × ℝ) ↦
    Sum.elim thetaDisc (Sum.elim thetaBand (fun j : Fin 0 ↦ (j.elim0 : ℝ × ℝ → Amb))) q.1 q.2)
    {q | q.2 ∈ Sum.elim (fun _ ↦ closedBall (0 : ℝ × ℝ) 1)
      (Sum.elim (fun _ ↦ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (fun _ ↦ Ico (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) q.1} := by
  have hm := φ_strictMono
  have had : θlo < θhi := hm (by norm_num)
  have ha : 0 < θlo ∧ θlo < 3 := φ_mem (1 / 4)
  have hd : 0 < θhi ∧ θhi < 3 := φ_mem (3 / 4)
  have hwin : ∀ y, 1 / 4 ≤ y → φ y ∈ Ico θlo (θlo + 3) := fun y hy ↦
    ⟨hm.monotone hy, by linarith [(φ_mem y).2]⟩
  have hle : ∀ y, y ≤ 3 / 4 → φ y ≤ θhi := fun y hy ↦ hm.monotone hy
  have hout : ∀ t ∈ Ioo (0 : ℝ) 1, θhi + (θlo + 3 - θhi) * t ∈
      Ioo θhi (θlo + 3) := fun t ht ↦ by
    rw [mem_Ioo] at ht ⊢; constructor <;> nlinarith
  have hwo : ∀ t ∈ Ioo (0 : ℝ) 1, θhi + (θlo + 3 - θhi) * t ∈
      Ico θlo (θlo + 3) := fun t ht ↦ by
    have := hout t ht; rw [mem_Ioo] at this; exact ⟨by linarith, this.2⟩
  have hball : ∀ p : ℝ × ℝ, p ∈ closedBall (0 : ℝ × ℝ) 1 →
      -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 := fun p hp ↦ by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_le, abs_le] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  rintro ⟨v | i | j, p⟩ hq ⟨v' | i' | j', p'⟩ hq' h
  all_goals try exact j.elim0
  all_goals try exact j'.elim0
  all_goals simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, mem_prod, mem_Ioo,
    mem_Icc] at hq hq' h
  · obtain ⟨h1, h2, h3, h4⟩ := hball _ hq
    obtain ⟨h1', h2', h3', h4'⟩ := hball _ hq'
    fin_cases v <;> fin_cases v' <;> simp [thetaDisc] at h ⊢ <;>
      obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith)) (hwin _ (by linarith)) h <;>
      have hy := hm.injective hθ <;>
      first | (exfalso; linarith) | (ext <;> linarith)
  · obtain ⟨h1, h2, h3, h4⟩ := hball _ hq
    fin_cases v <;> fin_cases i' <;> simp [thetaDisc, thetaBand] at h ⊢
    · obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith)) (hwin _ (by linarith)) h
      have := hm.injective hθ; linarith
    · obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith)) (hwo _ hq'.1) h
      have := hle (5 / 16 + p.2 / 16) (by linarith); linarith [(hout _ hq'.1).1]
    · obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith)) (hwo _ hq'.1) h
      have := hle (5 / 16 + p.2 / 16) (by linarith); linarith [(hout _ hq'.1).1]
    · obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith)) (hwin _ (by linarith)) h
      have := hm.injective hθ; linarith
    · obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith)) (hwo _ hq'.1) h
      have := hle (11 / 16 + p.2 / 16) (by linarith); linarith [(hout _ hq'.1).1]
    · obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith)) (hwo _ hq'.1) h
      have := hle (11 / 16 + p.2 / 16) (by linarith); linarith [(hout _ hq'.1).1]
  · obtain ⟨h1, h2, h3, h4⟩ := hball _ hq'
    fin_cases i <;> fin_cases v' <;> simp [thetaDisc, thetaBand] at h ⊢
    · obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith)) (hwin _ (by linarith)) h
      have := hm.injective hθ; linarith
    · obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith)) (hwin _ (by linarith)) h
      have := hm.injective hθ; linarith
    · obtain ⟨hx, hθ⟩ := pt_inj (hwo _ hq.1) (hwin _ (by linarith)) h
      have := hle (5 / 16 + p'.2 / 16) (by linarith); linarith [(hout _ hq.1).1]
    · obtain ⟨hx, hθ⟩ := pt_inj (hwo _ hq.1) (hwin _ (by linarith)) h
      have := hle (11 / 16 + p'.2 / 16) (by linarith); linarith [(hout _ hq.1).1]
    · obtain ⟨hx, hθ⟩ := pt_inj (hwo _ hq.1) (hwin _ (by linarith)) h
      have := hle (5 / 16 + p'.2 / 16) (by linarith); linarith [(hout _ hq.1).1]
    · obtain ⟨hx, hθ⟩ := pt_inj (hwo _ hq.1) (hwin _ (by linarith)) h
      have := hle (11 / 16 + p'.2 / 16) (by linarith); linarith [(hout _ hq.1).1]
  · obtain ⟨ht, hs0, hs1⟩ := hq
    obtain ⟨ht', hs0', hs1'⟩ := hq'
    have hc : θlo + 3 - θhi ≠ 0 := by linarith
    fin_cases i <;> fin_cases i' <;> simp [thetaBand] at h ⊢
    · obtain ⟨hx, hθ⟩ :=
        pt_inj (hwin _ (by linarith [ht.1])) (hwin _ (by linarith [ht'.1])) h
      have := hm.injective hθ
      ext <;> linarith
    · obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith [ht.1])) (hwo _ ht') h
      linarith [hle (3 / 8 + p.1 / 4) (by linarith [ht.2]), (hout _ ht').1]
    · obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith [ht.1])) (hwo _ ht') h
      linarith [hle (3 / 8 + p.1 / 4) (by linarith [ht.2]), (hout _ ht').1]
    · obtain ⟨hx, hθ⟩ := pt_inj (hwo _ ht) (hwin _ (by linarith [ht'.1])) h
      linarith [hle (3 / 8 + p'.1 / 4) (by linarith [ht'.2]), (hout _ ht).1]
    · obtain ⟨hx, hθ⟩ := pt_inj (hwo _ ht) (hwo _ ht') h
      have := mul_left_cancel₀ hc (add_left_cancel hθ)
      ext <;> linarith
    · obtain ⟨hx, hθ⟩ := pt_inj (hwo _ ht) (hwo _ ht') h
      linarith
    · obtain ⟨hx, hθ⟩ := pt_inj (hwo _ ht) (hwin _ (by linarith [ht'.1])) h
      linarith [hle (3 / 8 + p'.1 / 4) (by linarith [ht'.2]), (hout _ ht).1]
    · obtain ⟨hx, hθ⟩ := pt_inj (hwo _ ht) (hwo _ ht') h
      linarith
    · obtain ⟨hx, hθ⟩ := pt_inj (hwo _ ht) (hwo _ ht') h
      have := mul_left_cancel₀ hc (add_left_cancel hθ)
      ext <;> linarith

theorem thetaEnd_injOn : InjOn (fun q : (Fin 3 × Bool) × ℝ ↦
    thetaBand q.1.1 (if q.1.2 then 1 else 0, q.2)) (univ ×ˢ Icc (-1) 1) := by
  have hm := φ_strictMono
  have had : θlo < θhi := hm (by norm_num)
  have ha : 0 < θlo ∧ θlo < 3 := φ_mem (1 / 4)
  have hd : 0 < θhi ∧ θhi < 3 := φ_mem (3 / 4)
  have h1 : θlo < φ (3 / 8) := hm (by norm_num)
  have h2 : φ (3 / 8) < φ (5 / 8) := hm (by norm_num)
  have h3 : φ (5 / 8) < θhi := hm (by norm_num)
  have w1 : φ (3 / 8) ∈ Ico θlo (θlo + 3) := ⟨h1.le, by linarith [(φ_mem (3 / 8)).2]⟩
  have w2 : φ (5 / 8) ∈ Ico θlo (θlo + 3) := ⟨by linarith, by linarith [(φ_mem (5 / 8)).2]⟩
  have w3 : θhi ∈ Ico θlo (θlo + 3) := ⟨had.le, by linarith⟩
  have w4 : θlo ∈ Ico θlo (θlo + 3) := ⟨le_rfl, by linarith⟩
  rintro ⟨⟨i, b⟩, s⟩ hq ⟨⟨i', b'⟩, s'⟩ hq' h
  simp only [mem_prod, mem_univ, mem_Icc, true_and] at hq hq'
  fin_cases i <;> fin_cases i' <;> cases b <;> cases b' <;>
    simp [thetaBand, pt_add_three] at h ⊢ <;> norm_num at h <;>
    obtain ⟨hx, hθ⟩ := pt_inj (by first | exact w1 | exact w2 | exact w3 | exact w4)
      (by first | exact w1 | exact w2 | exact w3 | exact w4) h <;>
    first | linarith | (exfalso; linarith)

noncomputable def theta : RibbonTrivalentGraph Amb where
  nV := 2
  nE := 3
  nC := 0
  ends := thetaEnds
  card_ends v := by
    rw [Nat.card_eq_fintype_card]
    fin_cases v <;> decide
  disc := thetaDisc
  band := thetaBand
  ring j := j.elim0
  twist j := j.elim0
  continuousOn_disc v := (continuous_thetaDisc v).continuousOn
  continuousOn_band i := (continuous_thetaBand i).continuousOn
  continuous_ring j := j.elim0
  ring_periodic j := j.elim0
  band_end i b s hs := by
    rw [mem_Icc] at hs
    have habs : ∀ r : ℝ, -1 ≤ r → r ≤ 1 → ∀ c : ℝ, c = 1 ∨ c = -1 →
        (r, c) ∈ sphere (0 : ℝ × ℝ) 1 := fun r h1 h2 c hc ↦ by
      rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases hc with rfl | rfl <;> simp [abs_le.2 ⟨h1, h2⟩]
    fin_cases i <;> cases b
    · refine ⟨(s / 3, 1), habs _ (by linarith) (by linarith) _ (.inl rfl), ?_⟩
      refine pt_congr (by simp <;> ring) ?_
      simp [thetaEnds]; norm_num
    · refine ⟨(s / 3, -1), habs _ (by linarith) (by linarith) _ (.inr rfl), ?_⟩
      refine pt_congr (by simp <;> ring) ?_
      simp [thetaEnds]; norm_num
    · refine ⟨((s - 2) / 3, 1), habs _ (by linarith) (by linarith) _ (.inl rfl), ?_⟩
      refine pt_congr (by simp <;> ring) ?_
      simp [thetaEnds, θhi]; norm_num
    · refine ⟨((s - 2) / 3, -1), habs _ (by linarith) (by linarith) _ (.inr rfl), ?_⟩
      refine pt_congr (by simp <;> ring) ?_
      simp [thetaEnds, θlo]; norm_num
    · refine ⟨((s + 2) / 3, 1), habs _ (by linarith) (by linarith) _ (.inl rfl), ?_⟩
      refine pt_congr (by simp <;> ring) ?_
      simp [thetaEnds, θhi]; norm_num
    · refine ⟨((s + 2) / 3, -1), habs _ (by linarith) (by linarith) _ (.inr rfl), ?_⟩
      refine pt_congr (by simp <;> ring) ?_
      simp [thetaEnds, θlo]; norm_num
  injOn_end := thetaEnd_injOn
  injOn := thetaMap_injOn
  tame := by
    refine ⟨fun v q ↦ ((thetaDisc v q.1).1, q.2), fun i q ↦ ((thetaBand i q.1).1, q.2),
      fun j ↦ j.elim0, fun v ↦ ?_, fun i ↦ ?_, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun v p ↦ rfl, fun i p ↦ Prod.ext rfl (thetaBand_snd i p).symm, fun j ↦ j.elim0, ?_⟩
    · exact (((continuous_thetaDisc v).fst.comp continuous_fst).prodMk
        continuous_snd).continuousOn
    · exact (((continuous_thetaBand i).fst.comp continuous_fst).prodMk
        continuous_snd).continuousOn
    · rintro ⟨k, p, u⟩ hq ⟨k', p', u'⟩ hq' h
      have key : ∀ (k : Fin 2 ⊕ Fin 3 ⊕ Fin 0) (p : ℝ × ℝ) (u : ℝ),
          Sum.elim (fun v q ↦ ((thetaDisc v q.1).1, q.2))
            (Sum.elim (fun i q ↦ ((thetaBand i q.1).1, q.2))
              (fun j : Fin 0 ↦ (j.elim0 : (ℝ × ℝ) × ℝ → Amb))) k (p, u) =
          ((Sum.elim thetaDisc (Sum.elim thetaBand
            (fun j : Fin 0 ↦ (j.elim0 : ℝ × ℝ → Amb))) k p).1, u) := by
        rintro (v | i | j) p u
        · rfl
        · rfl
        · exact j.elim0
      have snd : ∀ (k : Fin 2 ⊕ Fin 3 ⊕ Fin 0) (p : ℝ × ℝ),
          (Sum.elim thetaDisc (Sum.elim thetaBand
            (fun j : Fin 0 ↦ (j.elim0 : ℝ × ℝ → Amb))) k p).2 = 0 := by
        rintro (v | i | j) p
        · rfl
        · exact thetaBand_snd i p
        · exact j.elim0
      simp only at h
      rw [key, key, Prod.mk.injEq] at h
      have := thetaMap_injOn (x₁ := (k, p)) (x₂ := (k', p')) hq.1 hq'.1
        (Prod.ext h.1 (by rw [snd, snd]))
      simp only [Prod.mk.injEq] at this ⊢
      exact ⟨this.1, this.2, h.2⟩

noncomputable def twoCircles : RibbonTrivalentGraph Amb where
  nV := 0
  nE := 0
  nC := 2
  ends q := q.1.elim0
  card_ends v := v.elim0
  disc v := v.elim0
  band i := i.elim0
  ring j p := pt ((if j = 0 then 1 / 4 else 3 / 4) + p.2 / 8) (3 * p.1)
  twist _ := 1
  continuousOn_disc v := v.elim0
  continuousOn_band i := i.elim0
  continuous_ring j := by
    unfold pt
    exact ((continuous_const.add (continuous_snd.div_const _)).prodMk
      (continuous_coe3.comp (continuous_const.mul continuous_fst))).prodMk continuous_const
  ring_periodic j t s := by
    simp only [pt, Units.val_one, Int.cast_one, one_mul, mul_add, mul_one,
      AddCircle.coe_add_period]
  band_end i := i.elim0
  injOn_end q := q.1.1.elim0
  injOn := by
    rintro ⟨j | i | j, t, s⟩ hq ⟨j' | i' | j', t', s'⟩ hq' h
    · exact j.elim0
    · exact j.elim0
    · exact j.elim0
    · exact i.elim0
    · exact i.elim0
    · exact i.elim0
    · exact j'.elim0
    · exact i'.elim0
    · simp only [mem_ofPred_eq, Sum.elim_inr, mem_prod, mem_Ico, mem_Icc] at hq hq'
      simp only [Sum.elim_inr] at h
      obtain ⟨hx, hθ⟩ := pt_inj (a := 0) (by simp only [mem_Ico]; constructor <;> linarith)
        (by simp only [mem_Ico]; constructor <;> linarith) h
      have ht : t = t' := by linarith
      subst ht
      fin_cases j <;> fin_cases j' <;> simp at hx ⊢ <;> linarith
  tame := by
    refine ⟨fun v ↦ v.elim0, fun i ↦ i.elim0,
      fun j q ↦ (((if j = 0 then 1 / 4 else 3 / 4) + q.1.2 / 8,
        ((3 * q.1.1 : ℝ) : AddCircle (3 : ℝ))), q.2), fun v ↦ v.elim0, fun i ↦ i.elim0,
      fun j ↦ ?_, fun j t s u ↦ ?_, fun v ↦ v.elim0, fun i ↦ i.elim0, fun j p ↦ rfl, ?_⟩
    · exact ((continuous_const.add ((continuous_snd.comp continuous_fst).div_const _)).prodMk
        (continuous_coe3.comp (continuous_const.mul
          (continuous_fst.comp continuous_fst)))).prodMk continuous_snd
    · simp only [Units.val_one, Int.cast_one, one_mul, mul_add, mul_one,
        AddCircle.coe_add_period]
    · rintro ⟨j | i | j, ⟨t, s⟩, u⟩ hq ⟨j' | i' | j', ⟨t', s'⟩, u'⟩ hq' h
      · exact j.elim0
      · exact j.elim0
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0
      · exact i.elim0
      · exact j'.elim0
      · exact i'.elim0
      · simp only [mem_ofPred_eq, Sum.elim_inr, mem_prod, mem_Ico, mem_Icc] at hq hq'
        simp only [Sum.elim_inr, Prod.mk.injEq] at h
        have hθ := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
          (by simp only [mem_Ico]; constructor <;> linarith)
          (by simp only [mem_Ico]; constructor <;> linarith)).1 h.1.2
        have ht : t = t' := by linarith
        subst ht
        obtain ⟨h1, -⟩ := h.1
        fin_cases j <;> fin_cases j' <;> simp at h1 ⊢ <;>
          first | exact ⟨by linarith, h.2⟩ | linarith

theorem exists_rep (a θ : ℝ) : ∃ θ' ∈ Ico a (a + 3), (θ' : AddCircle (3 : ℝ)) = θ := by
  have h := toIcoMod_add_toIcoDiv_zsmul (by norm_num : (0 : ℝ) < 3) a θ
  refine ⟨toIcoMod (by norm_num : (0 : ℝ) < 3) a θ, toIcoMod_mem_Ico _ _ _, ?_⟩
  nth_rewrite 2 [← h]
  rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

theorem ball_of_bounds {a b : ℝ} (h1 : -1 ≤ a) (h2 : a ≤ 1) (h3 : -1 ≤ b) (h4 : b ≤ 1) :
    (a, b) ∈ closedBall (0 : ℝ × ℝ) 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_le, abs_le]
  exact ⟨⟨h1, h2⟩, h3, h4⟩

theorem bounds_of_ball {p : ℝ × ℝ} (hp : p ∈ closedBall (0 : ℝ × ℝ) 1) :
    -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_le, abs_le] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩

theorem mem_flat_iff {A : Set (ℝ × ℝ)} {w : Amb} :
    w ∈ ktgChart '' RibbonTrivalentGraph.flat A ↔ ∃ x y, (x, y) ∈ A ∧ w = pt x (φ y) := by
  constructor
  · rintro ⟨⟨⟨x, y⟩, z⟩, ⟨hA, hz⟩, rfl⟩
    rw [mem_singleton_iff] at hz
    subst hz
    exact ⟨x, y, hA, rfl⟩
  · rintro ⟨x, y, hA, rfl⟩
    exact ⟨((x, y), 0), ⟨hA, rfl⟩, rfl⟩

theorem mem_box_iff {w : Amb} : w ∈ ktgChart '' LocalMove.box ↔
    ∃ x y z, x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 ∧ z ∈ Icc (-1 : ℝ) 1 ∧
      w = ((x, ((φ y : ℝ) : AddCircle (3 : ℝ))), z) := by
  constructor
  · rintro ⟨⟨⟨x, y⟩, z⟩, ⟨⟨hx, hy⟩, hz⟩, rfl⟩
    exact ⟨x, y, z, hx, hy, hz, rfl⟩
  · rintro ⟨x, y, z, hx, hy, hz, rfl⟩
    exact ⟨((x, y), z), ⟨⟨hx, hy⟩, hz⟩, rfl⟩

theorem pt_mem_box {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    pt x (φ y) ∈ ktgChart '' LocalMove.box :=
  mem_box_iff.2 ⟨x, y, 0, hx, hy, ⟨by norm_num, by norm_num⟩, rfl⟩

theorem pt_of_mem_box {x θ : ℝ} (h : pt x θ ∈ ktgChart '' LocalMove.box) :
    x ∈ Icc (0 : ℝ) 1 ∧ ∃ y ∈ Icc (0 : ℝ) 1,
      (θ : AddCircle (3 : ℝ)) = ((φ y : ℝ) : AddCircle (3 : ℝ)) := by
  obtain ⟨x0, y0, z0, hx0, hy0, -, he⟩ := mem_box_iff.1 h
  simp only [pt, Prod.mk.injEq] at he
  exact ⟨he.1.1 ▸ hx0, y0, hy0, he.1.2⟩

theorem mem_theta_discs {w : Amb} : w ∈ theta.discs ↔
    ∃ x y, (x, y) ∈ RibbonTrivalentGraph.bars ∧ w = pt x (φ y) := by
  simp only [RibbonTrivalentGraph.discs, mem_iUnion, mem_image]
  constructor
  · rintro ⟨v, p, hp, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := bounds_of_ball hp
    change Fin 2 at v
    refine ⟨1 / 2 + 3 / 8 * p.1, ![5 / 16, 11 / 16] v + p.2 / 16, ?_, rfl⟩
    simp only [RibbonTrivalentGraph.bars, mem_prod, mem_Icc, mem_union]
    fin_cases v
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact ⟨⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    rw [mem_Icc] at hx
    rcases hy with hy | hy <;> rw [mem_Icc] at hy
    · refine ⟨(0 : Fin 2), ((x - 1 / 2) * (8 / 3), (y - 5 / 16) * 16),
        ball_of_bounds (by linarith) (by linarith) (by linarith) (by linarith), ?_⟩
      show pt _ _ = pt _ _
      congr 1
      · ring
      · congr 1; simp
    · refine ⟨(1 : Fin 2), ((x - 1 / 2) * (8 / 3), (y - 11 / 16) * 16),
        ball_of_bounds (by linarith) (by linarith) (by linarith) (by linarith), ?_⟩
      show pt _ _ = pt _ _
      congr 1
      · ring
      · congr 1; simp

theorem mem_theta_ribbon {w : Amb} : w ∈ theta.ribbon ↔ w ∈ theta.discs ∨
    (∃ x y, (x, y) ∈ Icc (3 / 8 : ℝ) (5 / 8) ×ˢ Icc (3 / 8 : ℝ) (5 / 8) ∧ w = pt x (φ y)) ∨
    (∃ x t, x ∈ Icc (1 / 8 : ℝ) (3 / 8) ∪ Icc (5 / 8) (7 / 8) ∧ t ∈ Icc (0 : ℝ) 1 ∧
      w = pt x (θhi + (θlo + 3 - θhi) * t)) := by
  simp only [RibbonTrivalentGraph.ribbon, mem_union, mem_iUnion, mem_image]
  constructor
  · rintro ((hd | ⟨i, p, ⟨ht, hs⟩, rfl⟩) | ⟨j, -⟩)
    · exact Or.inl hd
    · rw [mem_Icc] at ht hs
      fin_cases i
      · exact Or.inr (Or.inl ⟨1 / 2 + p.2 / 8, 3 / 8 + p.1 / 4,
          ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨1 / 4 + p.2 / 8, p.1, Or.inl ⟨by linarith, by linarith⟩,
          ⟨ht.1, ht.2⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨3 / 4 + p.2 / 8, p.1, Or.inr ⟨by linarith, by linarith⟩,
          ⟨ht.1, ht.2⟩, rfl⟩)
    · exact j.elim0
  · rintro (hd | ⟨x, y, ⟨hx, hy⟩, rfl⟩ | ⟨x, t, hx, ht, rfl⟩)
    · exact Or.inl (Or.inl hd)
    · rw [mem_Icc] at hx hy
      refine Or.inl (Or.inr ⟨(0 : Fin 3), ((y - 3 / 8) * 4, (x - 1 / 2) * 8),
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩)
      show pt _ _ = pt _ _
      congr 1
      · ring
      · congr 1; ring
    · rcases hx with hx | hx <;> rw [mem_Icc] at hx
      · refine Or.inl (Or.inr ⟨(1 : Fin 3), (t, (x - 1 / 4) * 8),
          ⟨ht, ⟨by linarith, by linarith⟩⟩, ?_⟩)
        show pt _ _ = pt _ _
        congr 1; ring
      · refine Or.inl (Or.inr ⟨(2 : Fin 3), (t, (x - 3 / 4) * 8),
          ⟨ht, ⟨by linarith, by linarith⟩⟩, ?_⟩)
        show pt _ _ = pt _ _
        congr 1; ring

theorem mem_twoCircles_ribbon {w : Amb} : w ∈ twoCircles.ribbon ↔
    ∃ x θ, x ∈ Icc (1 / 8 : ℝ) (3 / 8) ∪ Icc (5 / 8) (7 / 8) ∧ w = pt x θ := by
  simp only [RibbonTrivalentGraph.ribbon, RibbonTrivalentGraph.discs, mem_union,
    mem_iUnion, mem_image]
  constructor
  · rintro ((⟨v, -⟩ | ⟨i, -⟩) | ⟨j, p, ⟨-, hs⟩, rfl⟩)
    · exact v.elim0
    · exact i.elim0
    · rw [mem_Icc] at hs
      fin_cases j
      · exact ⟨1 / 4 + p.2 / 8, 3 * p.1, Or.inl ⟨by linarith, by linarith⟩, rfl⟩
      · exact ⟨3 / 4 + p.2 / 8, 3 * p.1, Or.inr ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨x, θ, hx, rfl⟩
    rcases hx with hx | hx <;> rw [mem_Icc] at hx
    · refine Or.inr ⟨(0 : Fin 2), (θ / 3, (x - 1 / 4) * 8),
        ⟨mem_univ _, ⟨by linarith, by linarith⟩⟩, ?_⟩
      show pt _ _ = pt _ _
      congr 1 <;> simp <;> ring
    · refine Or.inr ⟨(1 : Fin 2), (θ / 3, (x - 3 / 4) * 8),
        ⟨mem_univ _, ⟨by linarith, by linarith⟩⟩, ?_⟩
      show pt _ _ = pt _ _
      congr 1 <;> simp <;> ring

theorem twoCircles_discs : twoCircles.discs = ∅ := by
  simp only [RibbonTrivalentGraph.discs, iUnion_eq_empty]
  intro v
  exact v.elim0

theorem outer_in_box {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : ((θhi + (θlo + 3 - θhi) * t : ℝ) : AddCircle (3 : ℝ)) =
      ((φ y : ℝ) : AddCircle (3 : ℝ))) :
    y ∈ Icc 0 (1 / 4) ∪ Icc (3 / 4) 1 := by
  have hm := φ_strictMono
  have ha : 0 < θlo ∧ θlo < 3 := φ_mem (1 / 4)
  have hd : 0 < θhi ∧ θhi < 3 := φ_mem (3 / 4)
  have hy' := φ_mem y
  rw [mem_Icc] at ht hy
  have hc0 : 0 ≤ (θlo + 3 - θhi) * t := mul_nonneg (by linarith) ht.1
  have hc1 : (θlo + 3 - θhi) * t ≤ θlo + 3 - θhi := by nlinarith
  by_cases h3 : θhi + (θlo + 3 - θhi) * t < 3
  · have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ⟨by linarith, by linarith⟩
      ⟨hy'.1.le, by linarith⟩).1 h
    have : φ (3 / 4) ≤ φ y := by show θhi ≤ φ y; linarith
    exact Or.inr ⟨hm.le_iff_le.1 this, hy.2⟩
  · have e1 : θhi + (θlo + 3 - θhi) * t = (θhi + (θlo + 3 - θhi) * t - 3) + 3 := by ring
    rw [e1, AddCircle.coe_add_period] at h
    have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ⟨by linarith, by linarith⟩
      ⟨hy'.1.le, by linarith⟩).1 h
    have : φ y ≤ φ (1 / 4) := by show φ y ≤ θlo; linarith
    exact Or.inl ⟨hy.1, hm.le_iff_le.1 this⟩

theorem isUnzipMove_theta_twoCircles : RibbonTrivalentGraph.IsUnzipMove theta twoCircles := by
  have hm := φ_strictMono
  have ha : 0 < θlo ∧ θlo < 3 := φ_mem (1 / 4)
  have hd : 0 < θhi ∧ θhi < 3 := φ_mem (3 / 4)
  have had : θlo < θhi := hm (by norm_num)
  have hc : 0 < θlo + 3 - θhi := by linarith
  have bars_sq : ∀ x y, (x, y) ∈ RibbonTrivalentGraph.bars →
      x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 := by
    rintro x y ⟨hx, hy⟩
    rw [mem_Icc] at hx
    rcases hy with hy | hy <;> rw [mem_Icc] at hy <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have strip_sq : ∀ x, x ∈ Icc (1 / 8 : ℝ) (3 / 8) ∪ Icc (5 / 8) (7 / 8) →
      x ∈ Icc (0 : ℝ) 1 := by
    rintro x (hx | hx) <;> rw [mem_Icc] at hx ⊢ <;> constructor <;> linarith
  have outer_of_stub : ∀ y, y ∈ Icc (0 : ℝ) (1 / 4) ∪ Icc (3 / 4) 1 → ∃ t ∈ Icc (0 : ℝ) 1,
      ((θhi + (θlo + 3 - θhi) * t : ℝ) : AddCircle (3 : ℝ)) = ((φ y : ℝ) : AddCircle (3 : ℝ)) := by
    rintro y (hy | hy) <;> rw [mem_Icc] at hy
    · have h1 : φ y ≤ θlo := hm.monotone hy.2
      have h0 := φ_mem y
      refine ⟨(φ y + 3 - θhi) / (θlo + 3 - θhi), ⟨div_nonneg (by linarith) hc.le,
        (div_le_one hc).2 (by linarith)⟩, ?_⟩
      rw [mul_div_cancel₀ _ hc.ne', show θhi + (φ y + 3 - θhi) = φ y + 3 by ring,
        AddCircle.coe_add_period]
    · have h1 : θhi ≤ φ y := hm.monotone hy.1
      have h0 := φ_mem y
      refine ⟨(φ y - θhi) / (θlo + 3 - θhi), ⟨div_nonneg (by linarith) hc.le,
        (div_le_one hc).2 (by linarith)⟩, ?_⟩
      rw [mul_div_cancel₀ _ hc.ne', show θhi + (φ y - θhi) = φ y by ring]
  refine ⟨ktgChart, isOpenEmbedding_ktgChart, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    ext w
    rw [mem_inter_iff, mem_theta_ribbon, mem_flat_iff]
    constructor
    · rintro ⟨hd | ⟨x, y, hxy, rfl⟩ | ⟨x, t, hx, ht, rfl⟩, hb⟩
      · obtain ⟨x, y, hxy, rfl⟩ := mem_theta_discs.1 hd
        exact ⟨x, y, Or.inl (Or.inr hxy), rfl⟩
      · exact ⟨x, y, Or.inr hxy, rfl⟩
      · obtain ⟨-, y, hy, e⟩ := pt_of_mem_box hb
        exact ⟨x, y, Or.inl (Or.inl ⟨hx, outer_in_box ht hy e⟩), pt_congr rfl e⟩
    · rintro ⟨x, y, ((⟨hx, hy⟩ | hxy) | ⟨hx, hy⟩), rfl⟩
      · obtain ⟨t, ht, e⟩ := outer_of_stub y hy
        refine ⟨Or.inr (Or.inr ⟨x, t, hx, ht, pt_congr rfl e.symm⟩), pt_mem_box (strip_sq x hx) ?_⟩
        rcases hy with hy | hy <;> rw [mem_Icc] at hy ⊢ <;> constructor <;> linarith
      · exact ⟨Or.inl (mem_theta_discs.2 ⟨x, y, hxy, rfl⟩),
          pt_mem_box (bars_sq x y hxy).1 (bars_sq x y hxy).2⟩
      · rw [mem_Icc] at hx hy
        exact ⟨Or.inr (Or.inl ⟨x, y, ⟨⟨hx.1, hx.2⟩, ⟨hy.1, hy.2⟩⟩, rfl⟩),
          pt_mem_box ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩⟩
  ·
    ext w
    rw [mem_inter_iff, mem_theta_discs, mem_flat_iff]
    constructor
    · rintro ⟨h, -⟩
      exact h
    · rintro ⟨x, y, hxy, rfl⟩
      exact ⟨⟨x, y, hxy, rfl⟩, pt_mem_box (bars_sq x y hxy).1 (bars_sq x y hxy).2⟩
  ·
    ext w
    rw [mem_inter_iff, mem_twoCircles_ribbon, mem_flat_iff]
    constructor
    · rintro ⟨⟨x, θ, hx, rfl⟩, hb⟩
      obtain ⟨-, y, hy, e⟩ := pt_of_mem_box hb
      exact ⟨x, y, ⟨hx, hy⟩, pt_congr rfl e⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      exact ⟨⟨x, φ y, hx, rfl⟩, pt_mem_box (strip_sq x hx) hy⟩
  ·
    rw [twoCircles_discs, empty_inter]
    ext w
    simp [RibbonTrivalentGraph.flat]
  ·
    ext w
    rw [mem_sdiff, mem_sdiff, mem_theta_ribbon, mem_twoCircles_ribbon]
    constructor
    · rintro ⟨hd | ⟨x, y, ⟨hx, hy⟩, rfl⟩ | ⟨x, t, hx, -, rfl⟩, hb⟩
      · obtain ⟨x, y, hxy, rfl⟩ := mem_theta_discs.1 hd
        exact absurd (pt_mem_box (bars_sq x y hxy).1 (bars_sq x y hxy).2) hb
      · rw [mem_Icc] at hx hy
        exact absurd (pt_mem_box ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) hb
      · exact ⟨⟨x, _, hx, rfl⟩, hb⟩
    · rintro ⟨⟨x, θ, hx, rfl⟩, hb⟩
      refine ⟨?_, hb⟩
      obtain ⟨θ', hθ', e⟩ := exists_rep θlo θ
      rw [← pt_congr rfl e] at hb ⊢
      rw [mem_Ico] at hθ'
      by_cases h : θhi ≤ θ'
      · refine Or.inr (Or.inr ⟨x, (θ' - θhi) / (θlo + 3 - θhi), hx,
          ⟨div_nonneg (by linarith) hc.le, (div_le_one hc).2 (by linarith)⟩, ?_⟩)
        rw [mul_div_cancel₀ _ hc.ne', show θhi + (θ' - θhi) = θ' by ring]
      · exfalso
        obtain ⟨y, hy, hyθ⟩ := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
          continuous_φ.continuousOn (show θ' ∈ Icc (φ (1 / 4)) (φ (3 / 4)) from
            ⟨hθ'.1, by show θ' ≤ θhi; linarith⟩)
        rw [mem_Icc] at hy
        rw [← hyθ] at hb
        exact hb (pt_mem_box (strip_sq x hx) ⟨by linarith, by linarith⟩)
  ·
    rw [twoCircles_discs, empty_sdiff]
    ext w
    simp only [mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
    intro hd
    obtain ⟨x, y, hxy, rfl⟩ := mem_theta_discs.1 hd
    exact pt_mem_box (bars_sq x y hxy).1 (bars_sq x y hxy).2

theorem theta_nondegenerate : theta.nV = 2 ∧ theta.nE = 3 ∧ twoCircles.nC = 2 ∧
    pt (1 / 2) (φ (5 / 16)) ∈ theta.discs :=
  ⟨rfl, rfl, rfl, mem_theta_discs.2 ⟨1 / 2, 5 / 16,
    ⟨⟨by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, by norm_num⟩⟩, rfl⟩⟩

theorem not_isUnzipMove_twoCircles_theta :
    ¬ RibbonTrivalentGraph.IsUnzipMove twoCircles theta := by
  rintro ⟨e, -, -, h2, -⟩
  rw [twoCircles_discs, empty_inter] at h2
  have hmem : e ((1 / 2, 5 / 16), 0) ∈ e '' RibbonTrivalentGraph.flat
      RibbonTrivalentGraph.bars :=
    mem_image_of_mem _ ⟨⟨⟨by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, by norm_num⟩⟩, rfl⟩
  rw [← h2] at hmem
  exact hmem

theorem not_isUnzipMove_theta_theta : ¬ RibbonTrivalentGraph.IsUnzipMove theta theta := by
  rintro ⟨e, -, -, h2, -, h4, -⟩
  rw [h2] at h4
  simp only [RibbonTrivalentGraph.flat, empty_prod, image_empty] at h4
  have hmem : e ((1 / 2, 5 / 16), 0) ∈ e '' (RibbonTrivalentGraph.bars ×ˢ {0}) :=
    mem_image_of_mem _ ⟨⟨⟨by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, by norm_num⟩⟩, rfl⟩
  rw [h4] at hmem
  exact hmem

def bubbleEnds (q : Fin 3 × Bool) : Fin 2 :=
  if q.1 = 2 then (if q.2 then 0 else 1) else (if q.2 then 1 else 0)

noncomputable def bubbleBand : Fin 3 → ℝ × ℝ → Amb :=
  ![fun p ↦ pt (1 / 4 + p.2 / 8) (φ (3 / 8 + p.1 / 4)),
    fun p ↦ pt (3 / 4 + p.2 / 8) (φ (3 / 8 + p.1 / 4)),
    fun p ↦ pt (1 / 2 + p.2 / 8) (θhi + (θlo + 3 - θhi) * p.1)]

theorem continuous_bubbleBand (i : Fin 3) : Continuous (bubbleBand i) := by
  fin_cases i <;> simp only [bubbleBand, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;> unfold pt
  · exact ((continuous_const.add (continuous_snd.div_const _)).prodMk
      (continuous_coe3.comp (continuous_φ.comp (continuous_const.add
        (continuous_fst.div_const _))))).prodMk continuous_const
  · exact ((continuous_const.add (continuous_snd.div_const _)).prodMk
      (continuous_coe3.comp (continuous_φ.comp (continuous_const.add
        (continuous_fst.div_const _))))).prodMk continuous_const
  · exact ((continuous_const.add (continuous_snd.div_const _)).prodMk
      (continuous_coe3.comp (continuous_const.add (continuous_const.mul
        continuous_fst)))).prodMk continuous_const

theorem bubbleBand_snd (i : Fin 3) (p : ℝ × ℝ) : (bubbleBand i p).2 = 0 := by
  fin_cases i <;> rfl

theorem bubbleMap_injOn : InjOn (fun q : (Fin 2 ⊕ Fin 3 ⊕ Fin 0) × (ℝ × ℝ) ↦
    Sum.elim thetaDisc (Sum.elim bubbleBand (fun j : Fin 0 ↦ (j.elim0 : ℝ × ℝ → Amb))) q.1 q.2)
    {q | q.2 ∈ Sum.elim (fun _ ↦ closedBall (0 : ℝ × ℝ) 1)
      (Sum.elim (fun _ ↦ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (fun _ ↦ Ico (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) q.1} := by
  have hm := φ_strictMono
  have had : θlo < θhi := hm (by norm_num)
  have ha : 0 < θlo ∧ θlo < 3 := φ_mem (1 / 4)
  have hd : 0 < θhi ∧ θhi < 3 := φ_mem (3 / 4)
  have hwin : ∀ y, 1 / 4 ≤ y → φ y ∈ Ico θlo (θlo + 3) := fun y hy ↦
    ⟨hm.monotone hy, by linarith [(φ_mem y).2]⟩
  have hle : ∀ y, y ≤ 3 / 4 → ∀ θ, φ y = θ → θ ≤ θhi := fun y hy θ h ↦ h ▸ hm.monotone hy
  have hout : ∀ t ∈ Ioo (0 : ℝ) 1, θhi + (θlo + 3 - θhi) * t ∈
      Ioo θhi (θlo + 3) := fun t ht ↦ by
    rw [mem_Ioo] at ht ⊢; constructor <;> nlinarith
  have hwo : ∀ t ∈ Ioo (0 : ℝ) 1, θhi + (θlo + 3 - θhi) * t ∈
      Ico θlo (θlo + 3) := fun t ht ↦ by
    have := hout t ht; rw [mem_Ioo] at this; exact ⟨by linarith, this.2⟩
  rintro ⟨v | i | j, p⟩ hq ⟨v' | i' | j', p'⟩ hq' h
  all_goals try exact j.elim0
  all_goals try exact j'.elim0
  all_goals simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, mem_prod, mem_Ioo,
    mem_Icc] at hq hq' h
  · obtain ⟨h1, h2, h3, h4⟩ := bounds_of_ball hq
    obtain ⟨h1', h2', h3', h4'⟩ := bounds_of_ball hq'
    fin_cases v <;> fin_cases v' <;> simp [thetaDisc] at h ⊢ <;>
      obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith)) (hwin _ (by linarith)) h <;>
      have hy := hm.injective hθ <;>
      first | (exfalso; linarith) | (ext <;> linarith)
  · obtain ⟨h1, h2, h3, h4⟩ := bounds_of_ball hq
    obtain ⟨⟨ht0, ht1⟩, hs0, hs1⟩ := hq'
    fin_cases v <;> fin_cases i' <;> simp [thetaDisc, bubbleBand] at h ⊢ <;>
      first
      | (obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith)) (hwin _ (by linarith)) h
         have := hm.injective hθ; linarith)
      | (obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith)) (hwo _ ⟨ht0, ht1⟩) h
         linarith [hle _ (by linarith) _ hθ, (hout _ ⟨ht0, ht1⟩).1])
  · obtain ⟨h1, h2, h3, h4⟩ := bounds_of_ball hq'
    obtain ⟨⟨ht0, ht1⟩, hs0, hs1⟩ := hq
    fin_cases i <;> fin_cases v' <;> simp [thetaDisc, bubbleBand] at h ⊢ <;>
      first
      | (obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith)) (hwin _ (by linarith)) h
         have := hm.injective hθ; linarith)
      | (obtain ⟨hx, hθ⟩ := pt_inj (hwo _ ⟨ht0, ht1⟩) (hwin _ (by linarith)) h
         linarith [hle _ (by linarith) _ hθ.symm, (hout _ ⟨ht0, ht1⟩).1])
  · obtain ⟨⟨ht0, ht1⟩, hs0, hs1⟩ := hq
    obtain ⟨⟨ht0', ht1'⟩, hs0', hs1'⟩ := hq'
    have hc : θlo + 3 - θhi ≠ 0 := by linarith
    fin_cases i <;> fin_cases i' <;> simp [bubbleBand] at h ⊢ <;>
      first
      | (obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith)) (hwin _ (by linarith)) h
         have := hm.injective hθ
         first | (exfalso; linarith) | (ext <;> linarith))
      | (obtain ⟨hx, hθ⟩ := pt_inj (hwin _ (by linarith)) (hwo _ ⟨ht0', ht1'⟩) h
         linarith [hle _ (by linarith) _ hθ, (hout _ ⟨ht0', ht1'⟩).1])
      | (obtain ⟨hx, hθ⟩ := pt_inj (hwo _ ⟨ht0, ht1⟩) (hwin _ (by linarith)) h
         linarith [hle _ (by linarith) _ hθ.symm, (hout _ ⟨ht0, ht1⟩).1])
      | (obtain ⟨hx, hθ⟩ := pt_inj (hwo _ ⟨ht0, ht1⟩) (hwo _ ⟨ht0', ht1'⟩) h
         have := mul_left_cancel₀ hc (add_left_cancel hθ)
         ext <;> linarith)

theorem bubbleEnd_injOn : InjOn (fun q : (Fin 3 × Bool) × ℝ ↦
    bubbleBand q.1.1 (if q.1.2 then 1 else 0, q.2)) (univ ×ˢ Icc (-1) 1) := by
  have hm := φ_strictMono
  have had : θlo < θhi := hm (by norm_num)
  have ha : 0 < θlo ∧ θlo < 3 := φ_mem (1 / 4)
  have hd : 0 < θhi ∧ θhi < 3 := φ_mem (3 / 4)
  have h1 : θlo < φ (3 / 8) := hm (by norm_num)
  have h2 : φ (3 / 8) < φ (5 / 8) := hm (by norm_num)
  have h3 : φ (5 / 8) < θhi := hm (by norm_num)
  have w1 : φ (3 / 8) ∈ Ico θlo (θlo + 3) := ⟨h1.le, by linarith [(φ_mem (3 / 8)).2]⟩
  have w2 : φ (5 / 8) ∈ Ico θlo (θlo + 3) := ⟨by linarith, by linarith [(φ_mem (5 / 8)).2]⟩
  have w3 : θhi ∈ Ico θlo (θlo + 3) := ⟨had.le, by linarith⟩
  have w4 : θlo ∈ Ico θlo (θlo + 3) := ⟨le_rfl, by linarith⟩
  rintro ⟨⟨i, b⟩, s⟩ hq ⟨⟨i', b'⟩, s'⟩ hq' h
  simp only [mem_prod, mem_univ, mem_Icc, true_and] at hq hq'
  fin_cases i <;> fin_cases i' <;> cases b <;> cases b' <;>
    simp [bubbleBand, pt_add_three] at h ⊢ <;> norm_num at h <;>
    obtain ⟨hx, hθ⟩ := pt_inj (by first | exact w1 | exact w2 | exact w3 | exact w4)
      (by first | exact w1 | exact w2 | exact w3 | exact w4) h <;>
    first | linarith | (exfalso; linarith)

noncomputable def theta2 : RibbonTrivalentGraph Amb where
  nV := 2
  nE := 3
  nC := 0
  ends := bubbleEnds
  card_ends v := by
    rw [Nat.card_eq_fintype_card]
    fin_cases v <;> decide
  disc := thetaDisc
  band := bubbleBand
  ring j := j.elim0
  twist j := j.elim0
  continuousOn_disc v := (continuous_thetaDisc v).continuousOn
  continuousOn_band i := (continuous_bubbleBand i).continuousOn
  continuous_ring j := j.elim0
  ring_periodic j := j.elim0
  band_end i b s hs := by
    rw [mem_Icc] at hs
    have habs : ∀ r : ℝ, -1 ≤ r → r ≤ 1 → ∀ c : ℝ, c = 1 ∨ c = -1 →
        (r, c) ∈ sphere (0 : ℝ × ℝ) 1 := fun r h1 h2 c hc ↦ by
      rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases hc with rfl | rfl <;> simp [abs_le.2 ⟨h1, h2⟩]
    fin_cases i <;> cases b
    · refine ⟨((s - 2) / 3, 1), habs _ (by linarith) (by linarith) _ (.inl rfl), ?_⟩
      refine pt_congr (by simp <;> ring) ?_
      simp [bubbleEnds] <;> norm_num
    · refine ⟨((s - 2) / 3, -1), habs _ (by linarith) (by linarith) _ (.inr rfl), ?_⟩
      refine pt_congr (by simp <;> ring) ?_
      simp [bubbleEnds] <;> norm_num
    · refine ⟨((s + 2) / 3, 1), habs _ (by linarith) (by linarith) _ (.inl rfl), ?_⟩
      refine pt_congr (by simp <;> ring) ?_
      simp [bubbleEnds] <;> norm_num
    · refine ⟨((s + 2) / 3, -1), habs _ (by linarith) (by linarith) _ (.inr rfl), ?_⟩
      refine pt_congr (by simp <;> ring) ?_
      simp [bubbleEnds] <;> norm_num
    · refine ⟨(s / 3, 1), habs _ (by linarith) (by linarith) _ (.inl rfl), ?_⟩
      refine pt_congr (by simp <;> ring) ?_
      simp [bubbleEnds, θhi] <;> norm_num
    · refine ⟨(s / 3, -1), habs _ (by linarith) (by linarith) _ (.inr rfl), ?_⟩
      refine pt_congr (by simp <;> ring) ?_
      simp [bubbleEnds, θlo] <;> norm_num
  injOn_end := bubbleEnd_injOn
  injOn := bubbleMap_injOn
  tame := by
    refine ⟨fun v q ↦ ((thetaDisc v q.1).1, q.2), fun i q ↦ ((bubbleBand i q.1).1, q.2),
      fun j ↦ j.elim0, fun v ↦ ?_, fun i ↦ ?_, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun v p ↦ rfl, fun i p ↦ Prod.ext rfl (bubbleBand_snd i p).symm, fun j ↦ j.elim0, ?_⟩
    · exact (((continuous_thetaDisc v).fst.comp continuous_fst).prodMk
        continuous_snd).continuousOn
    · exact (((continuous_bubbleBand i).fst.comp continuous_fst).prodMk
        continuous_snd).continuousOn
    · rintro ⟨k, p, u⟩ hq ⟨k', p', u'⟩ hq' h
      have key : ∀ (k : Fin 2 ⊕ Fin 3 ⊕ Fin 0) (p : ℝ × ℝ) (u : ℝ),
          Sum.elim (fun v q ↦ ((thetaDisc v q.1).1, q.2))
            (Sum.elim (fun i q ↦ ((bubbleBand i q.1).1, q.2))
              (fun j : Fin 0 ↦ (j.elim0 : (ℝ × ℝ) × ℝ → Amb))) k (p, u) =
          ((Sum.elim thetaDisc (Sum.elim bubbleBand
            (fun j : Fin 0 ↦ (j.elim0 : ℝ × ℝ → Amb))) k p).1, u) := by
        rintro (v | i | j) p u
        · rfl
        · rfl
        · exact j.elim0
      have snd : ∀ (k : Fin 2 ⊕ Fin 3 ⊕ Fin 0) (p : ℝ × ℝ),
          (Sum.elim thetaDisc (Sum.elim bubbleBand
            (fun j : Fin 0 ↦ (j.elim0 : ℝ × ℝ → Amb))) k p).2 = 0 := by
        rintro (v | i | j) p
        · rfl
        · exact bubbleBand_snd i p
        · exact j.elim0
      simp only at h
      rw [key, key, Prod.mk.injEq] at h
      have := bubbleMap_injOn (x₁ := (k, p)) (x₂ := (k', p')) hq.1 hq'.1
        (Prod.ext h.1 (by rw [snd, snd]))
      simp only [Prod.mk.injEq] at this ⊢
      exact ⟨this.1, this.2, h.2⟩

noncomputable def coreCircle : RibbonTrivalentGraph Amb where
  nV := 0
  nE := 0
  nC := 1
  ends q := q.1.elim0
  card_ends v := v.elim0
  disc v := v.elim0
  band i := i.elim0
  ring _ p := pt (1 / 2 + p.2 / 8) (3 * p.1)
  twist _ := 1
  continuousOn_disc v := v.elim0
  continuousOn_band i := i.elim0
  continuous_ring j := by
    unfold pt
    exact ((continuous_const.add (continuous_snd.div_const _)).prodMk
      (continuous_coe3.comp (continuous_const.mul continuous_fst))).prodMk continuous_const
  ring_periodic j t s := by
    simp only [pt, Units.val_one, Int.cast_one, one_mul, mul_add, mul_one,
      AddCircle.coe_add_period]
  band_end i := i.elim0
  injOn_end q := q.1.1.elim0
  injOn := by
    rintro ⟨j | i | j, t, s⟩ hq ⟨j' | i' | j', t', s'⟩ hq' h
    · exact j.elim0
    · exact j.elim0
    · exact j.elim0
    · exact i.elim0
    · exact i.elim0
    · exact i.elim0
    · exact j'.elim0
    · exact i'.elim0
    · simp only [mem_ofPred_eq, Sum.elim_inr, mem_prod, mem_Ico, mem_Icc] at hq hq'
      simp only [Sum.elim_inr] at h
      obtain ⟨hx, hθ⟩ := pt_inj (a := 0) (by simp only [mem_Ico]; constructor <;> linarith)
        (by simp only [mem_Ico]; constructor <;> linarith) h
      have ht : t = t' := by linarith
      subst ht
      fin_cases j <;> fin_cases j' <;> simp <;> linarith
  tame := by
    refine ⟨fun v ↦ v.elim0, fun i ↦ i.elim0,
      fun _ q ↦ ((1 / 2 + q.1.2 / 8, ((3 * q.1.1 : ℝ) : AddCircle (3 : ℝ))), q.2),
      fun v ↦ v.elim0, fun i ↦ i.elim0,
      fun j ↦ ?_, fun j t s u ↦ ?_, fun v ↦ v.elim0, fun i ↦ i.elim0, fun j p ↦ rfl, ?_⟩
    · exact ((continuous_const.add ((continuous_snd.comp continuous_fst).div_const _)).prodMk
        (continuous_coe3.comp (continuous_const.mul
          (continuous_fst.comp continuous_fst)))).prodMk continuous_snd
    · simp only [Units.val_one, Int.cast_one, one_mul, mul_add, mul_one,
        AddCircle.coe_add_period]
    · rintro ⟨j | i | j, ⟨t, s⟩, u⟩ hq ⟨j' | i' | j', ⟨t', s'⟩, u'⟩ hq' h
      · exact j.elim0
      · exact j.elim0
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0
      · exact i.elim0
      · exact j'.elim0
      · exact i'.elim0
      · simp only [mem_ofPred_eq, Sum.elim_inr, mem_prod, mem_Ico, mem_Icc] at hq hq'
        simp only [Sum.elim_inr, Prod.mk.injEq] at h
        have hθ := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
          (by simp only [mem_Ico]; constructor <;> linarith)
          (by simp only [mem_Ico]; constructor <;> linarith)).1 h.1.2
        have ht : t = t' := by linarith
        subst ht
        obtain ⟨h1, -⟩ := h.1
        fin_cases j <;> fin_cases j' <;> simp <;> exact ⟨by linarith, h.2⟩

theorem mem_coreCircle_ribbon {w : Amb} : w ∈ coreCircle.ribbon ↔
    ∃ x θ, x ∈ Icc (3 / 8 : ℝ) (5 / 8) ∧ w = pt x θ := by
  simp only [RibbonTrivalentGraph.ribbon, RibbonTrivalentGraph.discs, mem_union,
    mem_iUnion, mem_image]
  constructor
  · rintro ((⟨v, -⟩ | ⟨i, -⟩) | ⟨j, p, ⟨-, hs⟩, rfl⟩)
    · exact v.elim0
    · exact i.elim0
    · rw [mem_Icc] at hs
      exact ⟨1 / 2 + p.2 / 8, 3 * p.1, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨x, θ, hx, rfl⟩
    rw [mem_Icc] at hx
    refine Or.inr ⟨(0 : Fin 1), (θ / 3, (x - 1 / 2) * 8),
      ⟨mem_univ _, ⟨by linarith, by linarith⟩⟩, ?_⟩
    show pt _ _ = pt _ _
    congr 1 <;> ring

theorem coreCircle_discs : coreCircle.discs = ∅ := by
  simp only [RibbonTrivalentGraph.discs, iUnion_eq_empty]
  intro v
  exact v.elim0

theorem mem_theta2_ribbon {w : Amb} : w ∈ theta2.ribbon ↔ w ∈ theta.discs ∨
    (∃ x y, (x, y) ∈ (Icc (1 / 8 : ℝ) (3 / 8) ∪ Icc (5 / 8) (7 / 8)) ×ˢ Icc (3 / 8 : ℝ) (5 / 8) ∧
      w = pt x (φ y)) ∨
    (∃ x t, x ∈ Icc (3 / 8 : ℝ) (5 / 8) ∧ t ∈ Icc (0 : ℝ) 1 ∧
      w = pt x (θhi + (θlo + 3 - θhi) * t)) := by
  simp only [RibbonTrivalentGraph.ribbon, mem_union, mem_iUnion, mem_image]
  constructor
  · rintro ((hd | ⟨i, p, ⟨ht, hs⟩, rfl⟩) | ⟨j, -⟩)
    · exact Or.inl hd
    · rw [mem_Icc] at ht hs
      fin_cases i
      · exact Or.inr (Or.inl ⟨1 / 4 + p.2 / 8, 3 / 8 + p.1 / 4,
          ⟨Or.inl ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩)
      · exact Or.inr (Or.inl ⟨3 / 4 + p.2 / 8, 3 / 8 + p.1 / 4,
          ⟨Or.inr ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨1 / 2 + p.2 / 8, p.1, ⟨by linarith, by linarith⟩,
          ⟨ht.1, ht.2⟩, rfl⟩)
    · exact j.elim0
  · rintro (hd | ⟨x, y, ⟨hx, hy⟩, rfl⟩ | ⟨x, t, hx, ht, rfl⟩)
    · exact Or.inl (Or.inl hd)
    · rw [mem_Icc] at hy
      rcases hx with hx | hx <;> rw [mem_Icc] at hx
      · refine Or.inl (Or.inr ⟨(0 : Fin 3), ((y - 3 / 8) * 4, (x - 1 / 4) * 8),
          ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩)
        show pt _ _ = pt _ _
        congr 1
        · ring
        · congr 1; ring
      · refine Or.inl (Or.inr ⟨(1 : Fin 3), ((y - 3 / 8) * 4, (x - 3 / 4) * 8),
          ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩)
        show pt _ _ = pt _ _
        congr 1
        · ring
        · congr 1; ring
    · rw [mem_Icc] at hx
      refine Or.inl (Or.inr ⟨(2 : Fin 3), (t, (x - 1 / 2) * 8),
        ⟨ht, ⟨by linarith, by linarith⟩⟩, ?_⟩)
      show pt _ _ = pt _ _
      congr 1; ring

theorem isBubblingMove_coreCircle_theta2 :
    RibbonTrivalentGraph.IsBubblingMove coreCircle theta2 := by
  have hm := φ_strictMono
  have ha : 0 < θlo ∧ θlo < 3 := φ_mem (1 / 4)
  have hd : 0 < θhi ∧ θhi < 3 := φ_mem (3 / 4)
  have had : θlo < θhi := hm (by norm_num)
  have hc : 0 < θlo + 3 - θhi := by linarith
  have hdiscs : theta2.discs = theta.discs := rfl
  have bars_sq : ∀ x y, (x, y) ∈ RibbonTrivalentGraph.bars →
      x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 := by
    rintro x y ⟨hx, hy⟩
    rw [mem_Icc] at hx
    rcases hy with hy | hy <;> rw [mem_Icc] at hy <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have outer_of_stub : ∀ y, y ∈ Icc (0 : ℝ) (1 / 4) ∪ Icc (3 / 4) 1 → ∃ t ∈ Icc (0 : ℝ) 1,
      ((θhi + (θlo + 3 - θhi) * t : ℝ) : AddCircle (3 : ℝ)) =
        ((φ y : ℝ) : AddCircle (3 : ℝ)) := by
    rintro y (hy | hy) <;> rw [mem_Icc] at hy
    · have h1 : φ y ≤ θlo := hm.monotone hy.2
      have h0 := φ_mem y
      refine ⟨(φ y + 3 - θhi) / (θlo + 3 - θhi), ⟨div_nonneg (by linarith) hc.le,
        (div_le_one hc).2 (by linarith)⟩, ?_⟩
      rw [mul_div_cancel₀ _ hc.ne', show θhi + (φ y + 3 - θhi) = φ y + 3 by ring,
        AddCircle.coe_add_period]
    · have h1 : θhi ≤ φ y := hm.monotone hy.1
      have h0 := φ_mem y
      refine ⟨(φ y - θhi) / (θlo + 3 - θhi), ⟨div_nonneg (by linarith) hc.le,
        (div_le_one hc).2 (by linarith)⟩, ?_⟩
      rw [mul_div_cancel₀ _ hc.ne', show θhi + (φ y - θhi) = φ y by ring]
  refine ⟨ktgChart, isOpenEmbedding_ktgChart, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    ext w
    rw [mem_inter_iff, mem_coreCircle_ribbon, mem_flat_iff]
    constructor
    · rintro ⟨⟨x, θ, hx, rfl⟩, hb⟩
      obtain ⟨-, y, hy, e⟩ := pt_of_mem_box hb
      exact ⟨x, y, ⟨hx, hy⟩, pt_congr rfl e⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      rw [mem_Icc] at hx
      exact ⟨⟨x, φ y, ⟨hx.1, hx.2⟩, rfl⟩, pt_mem_box ⟨by linarith, by linarith⟩ hy⟩
  ·
    rw [coreCircle_discs, empty_inter]
    ext w
    simp [RibbonTrivalentGraph.flat]
  ·
    ext w
    rw [mem_inter_iff, mem_theta2_ribbon, mem_flat_iff]
    constructor
    · rintro ⟨hd | ⟨x, y, hxy, rfl⟩ | ⟨x, t, hx, ht, rfl⟩, hb⟩
      · obtain ⟨x, y, hxy, rfl⟩ := mem_theta_discs.1 hd
        exact ⟨x, y, Or.inl (Or.inr hxy), rfl⟩
      · exact ⟨x, y, Or.inr hxy, rfl⟩
      · obtain ⟨-, y, hy, e⟩ := pt_of_mem_box hb
        exact ⟨x, y, Or.inl (Or.inl ⟨hx, outer_in_box ht hy e⟩), pt_congr rfl e⟩
    · rintro ⟨x, y, ((⟨hx, hy⟩ | hxy) | ⟨hx, hy⟩), rfl⟩
      · obtain ⟨t, ht, e⟩ := outer_of_stub y hy
        rw [mem_Icc] at hx
        refine ⟨Or.inr (Or.inr ⟨x, t, ⟨hx.1, hx.2⟩, ht, pt_congr rfl e.symm⟩),
          pt_mem_box ⟨by linarith, by linarith⟩ ?_⟩
        rcases hy with hy | hy <;> rw [mem_Icc] at hy ⊢ <;> constructor <;> linarith
      · exact ⟨Or.inl (mem_theta_discs.2 ⟨x, y, hxy, rfl⟩),
          pt_mem_box (bars_sq x y hxy).1 (bars_sq x y hxy).2⟩
      · rw [mem_Icc] at hy
        refine ⟨Or.inr (Or.inl ⟨x, y, ⟨hx, ⟨hy.1, hy.2⟩⟩, rfl⟩), pt_mem_box ?_
          ⟨by linarith, by linarith⟩⟩
        rcases hx with hx | hx <;> rw [mem_Icc] at hx ⊢ <;> constructor <;> linarith
  ·
    ext w
    rw [mem_inter_iff, hdiscs, mem_theta_discs, mem_flat_iff]
    constructor
    · rintro ⟨h, -⟩
      exact h
    · rintro ⟨x, y, hxy, rfl⟩
      exact ⟨⟨x, y, hxy, rfl⟩, pt_mem_box (bars_sq x y hxy).1 (bars_sq x y hxy).2⟩
  ·
    ext w
    rw [mem_sdiff, mem_sdiff, mem_coreCircle_ribbon, mem_theta2_ribbon]
    constructor
    · rintro ⟨⟨x, θ, hx, rfl⟩, hb⟩
      refine ⟨?_, hb⟩
      obtain ⟨θ', hθ', e⟩ := exists_rep θlo θ
      rw [← pt_congr rfl e] at hb ⊢
      rw [mem_Ico] at hθ'
      by_cases h : θhi ≤ θ'
      · refine Or.inr (Or.inr ⟨x, (θ' - θhi) / (θlo + 3 - θhi), hx,
          ⟨div_nonneg (by linarith) hc.le, (div_le_one hc).2 (by linarith)⟩, ?_⟩)
        rw [mul_div_cancel₀ _ hc.ne', show θhi + (θ' - θhi) = θ' by ring]
      · exfalso
        obtain ⟨y, hy, hyθ⟩ := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
          continuous_φ.continuousOn (show θ' ∈ Icc (φ (1 / 4)) (φ (3 / 4)) from
            ⟨hθ'.1, by show θ' ≤ θhi; linarith⟩)
        rw [mem_Icc] at hy hx
        rw [← hyθ] at hb
        exact hb (pt_mem_box ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
    · rintro ⟨hd | ⟨x, y, ⟨hx, hy⟩, rfl⟩ | ⟨x, t, hx, -, rfl⟩, hb⟩
      · obtain ⟨x, y, hxy, rfl⟩ := mem_theta_discs.1 hd
        exact absurd (pt_mem_box (bars_sq x y hxy).1 (bars_sq x y hxy).2) hb
      · rw [mem_Icc] at hy
        refine absurd (pt_mem_box ?_ ⟨by linarith, by linarith⟩) hb
        rcases hx with hx | hx <;> rw [mem_Icc] at hx ⊢ <;> constructor <;> linarith
      · exact ⟨⟨x, _, hx, rfl⟩, hb⟩
  ·
    rw [coreCircle_discs, empty_sdiff, hdiscs]
    ext w
    simp only [mem_sdiff, mem_empty_iff_false, false_iff, not_and, not_not]
    intro hd
    obtain ⟨x, y, hxy, rfl⟩ := mem_theta_discs.1 hd
    exact pt_mem_box (bars_sq x y hxy).1 (bars_sq x y hxy).2

theorem theta2_nondegenerate : theta2.nV = 2 ∧ theta2.nE = 3 ∧ coreCircle.nC = 1 :=
  ⟨rfl, rfl, rfl⟩

theorem not_isBubblingMove_theta2_coreCircle :
    ¬ RibbonTrivalentGraph.IsBubblingMove theta2 coreCircle := by
  rintro ⟨e, -, -, -, -, h4, -⟩
  rw [coreCircle_discs, empty_inter] at h4
  have hmem : e ((1 / 2, 5 / 16), 0) ∈ e '' RibbonTrivalentGraph.flat
      RibbonTrivalentGraph.bars :=
    mem_image_of_mem _ ⟨⟨⟨by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, by norm_num⟩⟩, rfl⟩
  rw [← h4] at hmem
  exact hmem

end KTGOperationPairs
