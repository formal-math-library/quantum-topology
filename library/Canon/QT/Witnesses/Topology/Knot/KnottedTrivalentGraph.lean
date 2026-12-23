import Canon.Topology.Knot.KnottedTrivalentGraph
import Canon.Topology.Knot.KnottedTrivalentGraph.Sanity
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions


open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.Topology.Knot.KnottedTrivalentGraph

open Kuperberg (Web a2Type)

theorem fact_zero_lt_one : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

attribute [local instance] fact_zero_lt_one

abbrev Strip : Type := ℝ × Icc (0 : ℝ) 1

abbrev stripModel := 𝓘(ℝ, ℝ).prod (𝓡∂ 1)

theorem boundary_strip : stripModel.boundary Strip = univ ×ˢ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) := by
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]; rfl

def vert : Fin 4 → Strip
  | 0 => (0, ⟨1 / 2, by norm_num, by norm_num⟩)
  | 1 => (-1, ⊥)
  | 2 => (1, ⊥)
  | 3 => (1, ⊤)

def xa (k : Fin 3) (t : ℝ) : ℝ := ![1, -1, -1] k * t + ![-1, 1, 1] k

def ya (k : Fin 3) (t : ℝ) : ℝ := ![1 / 2, 1 / 2, -1 / 2] k * t + ![0, 0, 1] k

def yArc (k : Fin 3) (t : ℝ) : Strip := (xa k t, projIcc 0 1 zero_le_one (ya k t))

def endIdx (p : Fin 3 × Bool) : Fin 4 := if p.2 then 0 else p.1.succ

theorem ya_mem_Icc (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ya k t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  fin_cases k <;> simp [ya] <;> constructor <;> linarith

theorem ya_mem_Ioo (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ya k t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  fin_cases k <;> simp [ya] <;> constructor <;> linarith

theorem yArc_snd {k : Fin 3} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((yArc k t).2 : ℝ) = ya k t := by
  simp [yArc, projIcc_of_mem _ (ya_mem_Icc k ht)]

theorem vert_injective : Function.Injective vert := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [vert, Prod.ext_iff, Subtype.ext_iff] at h ⊢ <;>
    norm_num at h

theorem yArc_end (k : Fin 3) (b : Bool) : yArc k (if b then 1 else 0) = vert (endIdx (k, b)) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · fin_cases k <;> cases b <;> simp [yArc, xa, vert, endIdx]
  · rw [yArc_snd (by cases b <;> simp)]
    fin_cases k <;> cases b <;> simp [ya, vert, endIdx]
    all_goals norm_num

theorem yArc_valence (i : Fin 4) :
    Nat.card {p : Fin 3 × Bool // yArc p.1 (if p.2 then 1 else 0) = vert i} =
      if i = 0 then 3 else 1 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun p ↦ endIdx p = i) fun p ↦ by
    rw [yArc_end]; exact vert_injective.eq_iff), Nat.card_eq_fintype_card]
  fin_cases i <;> rfl

theorem vert_zero_notMem : vert 0 ∉ stripModel.boundary Strip := by
  rw [boundary_strip]
  rintro ⟨-, h | h⟩ <;> have := congrArg Subtype.val h <;> norm_num [vert] at this

theorem vert_mem (i : Fin 4) (hi : i ≠ 0) : vert i ∈ stripModel.boundary Strip := by
  rw [boundary_strip]
  fin_cases i
  · exact absurd rfl hi
  · exact ⟨mem_univ _, Or.inl rfl⟩
  · exact ⟨mem_univ _, Or.inl rfl⟩
  · exact ⟨mem_univ _, Or.inr rfl⟩

def centreEnds : Fin 3 ≃ {p : Fin 3 × Bool // yArc p.1 (if p.2 then 1 else 0) = vert 0} where
  toFun k := ⟨(k, true), by rw [yArc_end]; rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k, b⟩, hp⟩
    rw [yArc_end] at hp
    have hb : b = true := by
      have := vert_injective hp
      revert this; fin_cases k <;> cases b <;> decide
    subst hb; rfl

def a2YWeb : Web stripModel Strip (Neg.neg : SignType → SignType) a2Type {vert 1, vert 2, vert 3}
    where
  V := range vert
  finite_V := finite_range _
  nE := 3
  nC := 0
  edge := yArc
  loop := Fin.elim0
  contMDiffOn_edge k := by
    refine ContMDiffOn.prodMk ?_ ?_
    · exact (contMDiff_iff_contDiff.2 (by unfold xa; fun_prop)).contMDiffOn
    · exact contMDiffOn_projIcc.comp
        (contMDiff_iff_contDiff.2 (by unfold ya; fun_prop)).contMDiffOn fun t ht ↦ ya_mem_Icc k ht
  mfderivWithin_edge_ne_zero k t ht h := by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
      (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
    have hx : HasDerivAt (xa k) (![1, -1, -1] k) t := by
      unfold xa
      exact (((hasDerivAt_id' t).const_mul _).add_const _).congr_deriv (mul_one _)
    have h1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (xa k) (Icc 0 1) t :=
      hx.differentiableAt.differentiableWithinAt.mdifferentiableWithinAt
    have h2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1)
        (fun t ↦ projIcc (0 : ℝ) 1 zero_le_one (ya k t)) (Icc 0 1) t :=
      ((contMDiffOn_projIcc.comp (contMDiff_iff_contDiff.2
        (show ContDiff ℝ ∞ (ya k) by unfold ya; fun_prop)).contMDiffOn
        fun t ht ↦ ya_mem_Icc k ht) t ht).mdifferentiableWithinAt (by simp)
    change mfderivWithin 𝓘(ℝ, ℝ) stripModel (fun t ↦ (xa k t, _)) (Icc 0 1) t = 0 at h
    rw [mfderivWithin_prodMk h1 h2 hu, mfderivWithin_eq_fderivWithin,
      hx.hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)] at h
    have key : ∀ (A : ℝ →L[ℝ] ℝ) (B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)), A.prod B = 0 →
        A 1 = 0 := fun A B hAB ↦ by simpa using congrArg (fun L ↦ (L 1).1) hAB
    have := key _ _ h
    fin_cases k <;> simp at this
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem k b := ⟨_, (yArc_end k b).symm⟩
  cell_notMem := by
    rintro (k | j) s hs
    · have hs : s ∈ Ioo (0 : ℝ) 1 := hs
      have hy := ya_mem_Ioo k hs
      have hsnd := yArc_snd (k := k) (Ioo_subset_Icc_self hs)
      simp only [Sum.elim_inl]
      rintro (⟨i, hi⟩ | hb)
      · have := congrArg Prod.fst hi
        obtain ⟨h0, h1⟩ := hs
        fin_cases i <;> fin_cases k <;> simp [vert, yArc, xa] at this <;> linarith
      · rw [boundary_strip] at hb
        obtain ⟨-, hb | hb⟩ := hb <;> rw [hb] at hsnd <;> simp at hsnd <;>
          linarith [hy.1, hy.2]
    · exact j.elim0
  cell_inj := by
    rintro (k | j) (k' | j') s s' hs hs' h
    · have hs : s ∈ Ioo (0 : ℝ) 1 := hs
      have hs' : s' ∈ Ioo (0 : ℝ) 1 := hs'
      have h : yArc k s = yArc k' s' := h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun p : Strip ↦ (p.2 : ℝ)) h
      rw [yArc_snd (Ioo_subset_Icc_self hs), yArc_snd (Ioo_subset_Icc_self hs')] at h2
      obtain ⟨a0, a1⟩ := hs
      obtain ⟨b0, b1⟩ := hs'
      fin_cases k <;> fin_cases k' <;> simp [yArc, xa, ya] at h1 h2 ⊢ <;> linarith
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    obtain ⟨i, rfl⟩ := hv
    rw [yArc_valence]; split_ifs <;> decide
  valence_ext v hv hb := by
    obtain ⟨i, rfl⟩ := hv
    have hi : i ≠ 0 := by rintro rfl; exact vert_zero_notMem hb
    rw [yArc_valence, if_neg hi]
  label c b := Sum.elim (fun _ ↦ if b then 1 else -1) (fun j ↦ j.elim0) c
  involutive := neg_neg
  label_not := by
    rintro (k | j) b
    · cases b <;> rfl
    · exact j.elim0
  extVertices_eq := by
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, hb⟩
      fin_cases i
      · exact absurd hb vert_zero_notMem
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨1, rfl⟩, vert_mem 1 (by decide)⟩
      · exact ⟨⟨2, rfl⟩, vert_mem 2 (by decide)⟩
      · exact ⟨⟨3, rfl⟩, vert_mem 3 (by decide)⟩
  gen _ := true
  gen_type := by
    rintro ⟨v, ⟨i, rfl⟩, hnb⟩
    by_cases hi : i = 0
    · subst hi
      exact ⟨centreEnds, rfl⟩
    · exact absurd (vert_mem i hi) hnb



def thetaSide : Fin 3 → ℝ → ℝ → ℝ × ℝ
  | 0, σ, r => (1 + r, σ)
  | 1, σ, r => (σ, 1 + r)
  | 2, σ, r => (-1 - r, σ)

def thetaDiscThick (v : Fin 2) (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (((1 - |q.2| / 2) * q.1.1, (1 - |q.2| / 2) * q.1.2), 4 * (v.val : ℝ) + q.2 / 2)

def thetaBandThick (i : Fin 3) (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (thetaSide i (q.1.2 / 2) (q.2 * (q.1.1 * (1 - q.1.1))), 4 * q.1.1)

def thetaRingThick : Fin 0 → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun j ↦ j.elim0

def thetaDisc (v : Fin 2) (p : ℝ × ℝ) : (ℝ × ℝ) × ℝ := thetaDiscThick v (p, 0)

def thetaBand (i : Fin 3) (q : ℝ × ℝ) : (ℝ × ℝ) × ℝ := thetaBandThick i (q, 0)

def thetaRing : Fin 0 → ℝ × ℝ → (ℝ × ℝ) × ℝ := fun j ↦ j.elim0

theorem thetaDisc_apply (v : Fin 2) (p : ℝ × ℝ) : thetaDisc v p = (p, 4 * (v.val : ℝ)) := by
  simp [thetaDisc, thetaDiscThick]

theorem thetaBand_apply (i : Fin 3) (q : ℝ × ℝ) :
    thetaBand i q = (thetaSide i (q.2 / 2) 0, 4 * q.1) := by
  simp [thetaBand, thetaBandThick]

theorem continuous_thetaSide (i : Fin 3) : Continuous fun p : ℝ × ℝ ↦ thetaSide i p.1 p.2 := by
  fin_cases i
  · show Continuous fun p : ℝ × ℝ ↦ ((1 + p.2, p.1) : ℝ × ℝ)
    fun_prop
  · show Continuous fun p : ℝ × ℝ ↦ ((p.1, 1 + p.2) : ℝ × ℝ)
    fun_prop
  · show Continuous fun p : ℝ × ℝ ↦ ((-1 - p.2, p.1) : ℝ × ℝ)
    fun_prop

theorem continuous_thetaDiscThick (v : Fin 2) : Continuous (thetaDiscThick v) := by
  have hc : Continuous fun q : (ℝ × ℝ) × ℝ ↦ 1 - |q.2| / 2 :=
    continuous_const.sub ((continuous_abs.comp continuous_snd).div_const 2)
  exact ((hc.mul (continuous_fst.comp continuous_fst)).prodMk
    (hc.mul (continuous_snd.comp continuous_fst))).prodMk
    (continuous_const.add (continuous_snd.div_const 2))

theorem continuous_thetaBandThick (i : Fin 3) : Continuous (thetaBandThick i) := by
  have hin : Continuous fun q : (ℝ × ℝ) × ℝ ↦ (q.1.2 / 2, q.2 * (q.1.1 * (1 - q.1.1))) := by
    fun_prop
  have h4 : Continuous fun q : (ℝ × ℝ) × ℝ ↦ 4 * q.1.1 := by fun_prop
  exact ((continuous_thetaSide i).comp hin).prodMk h4

theorem mem_square {p : ℝ × ℝ} (hp : p ∈ closedBall (0 : ℝ × ℝ) 1) : |p.1| ≤ 1 ∧ |p.2| ≤ 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hp
  exact hp

theorem thetaSide_mem_sphere (i : Fin 3) {σ : ℝ} (hσ : |σ| ≤ 1 / 2) :
    thetaSide i σ 0 ∈ sphere (0 : ℝ × ℝ) 1 := by
  have h1 : |σ| ≤ 1 := by linarith
  rw [mem_sphere_zero_iff_norm, Prod.norm_def]
  fin_cases i <;> simp [thetaSide, Real.norm_eq_abs, h1]

theorem thetaSide_abs (i : Fin 3) (σ : ℝ) {r : ℝ} (hr : -1 ≤ r) :
    |(thetaSide i σ r).1| = 1 + r ∨ |(thetaSide i σ r).2| = 1 + r := by
  have h1 : |1 + r| = 1 + r := abs_of_nonneg (by linarith)
  have h2 : |-1 - r| = 1 + r := by rw [abs_of_nonpos (by linarith)]; ring
  fin_cases i
  · exact Or.inl (by show |1 + r| = 1 + r; exact h1)
  · exact Or.inr (by show |1 + r| = 1 + r; exact h1)
  · exact Or.inl (by show |-1 - r| = 1 + r; exact h2)

theorem thetaSide_inj {i i' : Fin 3} {σ σ' r r' : ℝ} (hσ : |σ| ≤ 1 / 2) (hσ' : |σ'| ≤ 1 / 2)
    (hr : |r| ≤ 1 / 4) (hr' : |r'| ≤ 1 / 4) (h : thetaSide i σ r = thetaSide i' σ' r') :
    i = i' ∧ σ = σ' ∧ r = r' := by
  rw [abs_le] at hσ hσ' hr hr'
  obtain ⟨hσ1, hσ2⟩ := hσ
  obtain ⟨hσ1', hσ2'⟩ := hσ'
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hr1', hr2'⟩ := hr'
  fin_cases i <;> fin_cases i' <;> simp [thetaSide] at h ⊢ <;> obtain ⟨h1, h2⟩ := h <;>
    first | (exfalso; linarith) | (constructor <;> linarith)

theorem thetaDisc_ne_band {v : Fin 2} {i : Fin 3} {x y u t s u' : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hu1 : -1 ≤ u) (hu2 : u ≤ 1) (ht1 : 0 < t) (ht2 : t < 1) (hu1' : -1 ≤ u') :
    thetaDiscThick v ((x, y), u) ≠ thetaBandThick i ((t, s), u') := by
  intro h
  simp only [thetaDiscThick, thetaBandThick, Prod.mk.injEq] at h
  obtain ⟨hside, hz⟩ := h
  have hpos : 0 ≤ (u' + 1) * (t * (1 - t)) :=
    mul_nonneg (by linarith) (mul_nonneg ht1.le (sub_nonneg.2 ht2.le))
  have hsq := mul_self_nonneg t
  have hr1 : -1 ≤ u' * (t * (1 - t)) := by nlinarith
  have hc0 : 0 ≤ 1 - |u| / 2 := by have := abs_le.2 ⟨hu1, hu2⟩; linarith
  have e1 : (1 - |u| / 2) * x = (thetaSide i (s / 2) (u' * (t * (1 - t)))).1 :=
    congrArg Prod.fst hside
  have e2 : (1 - |u| / 2) * y = (thetaSide i (s / 2) (u' * (t * (1 - t)))).2 :=
    congrArg Prod.snd hside
  have hb : 1 + u' * (t * (1 - t)) ≤ 1 - |u| / 2 := by
    rcases thetaSide_abs i (s / 2) hr1 with ha | ha
    · rw [← e1, abs_mul, abs_of_nonneg hc0] at ha
      have := mul_le_of_le_one_right hc0 hx
      linarith
    · rw [← e2, abs_mul, abs_of_nonneg hc0] at ha
      have := mul_le_of_le_one_right hc0 hy
      linarith
  have hv : v.val = 0 ∨ v.val = 1 := by have := v.isLt; omega
  rcases hv with hv | hv
  · have hv' : (v.val : ℝ) = 0 := by exact_mod_cast hv
    have hu : 0 < u := by linarith
    rw [abs_of_pos hu] at hb
    nlinarith
  · have hv' : (v.val : ℝ) = 1 := by exact_mod_cast hv
    have hu : u < 0 := by linarith
    rw [abs_of_neg hu] at hb
    nlinarith [mul_pos (sub_pos.2 ht2) (show (0 : ℝ) < 4 - t by linarith)]

theorem abs_push_le {u t : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) (ht1 : 0 < t) (ht2 : t < 1) :
    |u * (t * (1 - t))| ≤ 1 / 4 := by
  have hpos : 0 < t * (1 - t) := mul_pos ht1 (sub_pos.2 ht2)
  have hq : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  rw [abs_mul, abs_of_pos hpos]
  have := mul_le_mul (abs_le.2 ⟨hu1, hu2⟩) hq hpos.le zero_le_one
  linarith

theorem thetaThick_injOn :
    InjOn (fun q : (Fin 2 ⊕ Fin 3 ⊕ Fin 0) × ((ℝ × ℝ) × ℝ) ↦
        Sum.elim thetaDiscThick (Sum.elim thetaBandThick thetaRingThick) q.1 q.2)
      {q | q.2 ∈ Sum.elim (fun _ ↦ closedBall 0 1) (Sum.elim (fun _ ↦ Ioo 0 1 ×ˢ Icc (-1) 1)
        (fun _ ↦ Ico 0 1 ×ˢ Icc (-1) 1)) q.1 ×ˢ Icc (-1) 1} := by
  rintro ⟨c, ⟨⟨x, y⟩, u⟩⟩ hq ⟨c', ⟨⟨x', y'⟩, u'⟩⟩ hq' h
  rcases c with v | i | j <;> rcases c' with v' | i' | j' <;>
    first | exact j.elim0 | exact j'.elim0 | skip
  ·
    simp only [mem_ofPred_eq, Sum.elim_inl, mem_prod, mem_Icc] at hq hq' h
    obtain ⟨hp, hu1, hu2⟩ := hq
    obtain ⟨hp', hu1', hu2'⟩ := hq'
    obtain ⟨hx, hy⟩ := mem_square hp
    simp only [thetaDiscThick, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hvv : v.val = v'.val := by
      rcases lt_trichotomy v.val v'.val with hlt | heq | hgt
      · have : (v.val : ℝ) + 1 ≤ v'.val := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · exact heq
      · have : (v'.val : ℝ) + 1 ≤ v.val := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith
    have hc : (0 : ℝ) < 1 - |u| / 2 := by have := abs_le.2 ⟨hu1, hu2⟩; linarith
    obtain rfl : v = v' := Fin.ext hvv
    have hu : u = u' := by linarith
    subst hu
    have hx1 : x = x' := mul_left_cancel₀ hc.ne' h1
    have hy1 : y = y' := mul_left_cancel₀ hc.ne' h2
    subst hx1 hy1
    rfl
  ·
    simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, mem_prod, mem_Icc, mem_Ioo] at hq hq' h
    obtain ⟨hp, hu1, hu2⟩ := hq
    obtain ⟨⟨⟨ht1, ht2⟩, -, -⟩, hu1', -⟩ := hq'
    obtain ⟨hx, hy⟩ := mem_square hp
    exact (thetaDisc_ne_band hx hy hu1 hu2 ht1 ht2 hu1' h).elim
  ·
    simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, mem_prod, mem_Icc, mem_Ioo] at hq hq' h
    obtain ⟨⟨⟨ht1, ht2⟩, -, -⟩, hu1, -⟩ := hq
    obtain ⟨hp', hu1', hu2'⟩ := hq'
    obtain ⟨hx', hy'⟩ := mem_square hp'
    exact (thetaDisc_ne_band hx' hy' hu1' hu2' ht1 ht2 hu1 h.symm).elim
  ·
    simp only [mem_ofPred_eq, Sum.elim_inr, Sum.elim_inl, mem_prod, mem_Icc, mem_Ioo] at hq hq' h
    obtain ⟨⟨⟨ht1, ht2⟩, hs1, hs2⟩, hu1, hu2⟩ := hq
    obtain ⟨⟨⟨ht1', ht2'⟩, hs1', hs2'⟩, hu1', hu2'⟩ := hq'
    simp only [thetaBandThick, Prod.mk.injEq] at h
    obtain ⟨hside, hz⟩ := h
    have hxx : x = x' := by linarith
    have hpos : 0 < x * (1 - x) := mul_pos ht1 (sub_pos.2 ht2)
    have hr : |u * (x * (1 - x))| ≤ 1 / 4 := abs_push_le hu1 hu2 ht1 ht2
    have hr' : |u' * (x' * (1 - x'))| ≤ 1 / 4 := abs_push_le hu1' hu2' ht1' ht2'
    have hσ : |y / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have hσ' : |y' / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    subst hxx
    obtain ⟨rfl, hyy, huu⟩ := thetaSide_inj hσ hσ' hr hr' hside
    have hyy' : y = y' := by linarith
    have huu' : u = u' := mul_right_cancel₀ hpos.ne' huu
    subst hyy' huu'
    rfl

theorem thetaSurface_eq (c : Fin 2 ⊕ Fin 3 ⊕ Fin 0) (q : ℝ × ℝ) :
    Sum.elim thetaDisc (Sum.elim thetaBand thetaRing) c q =
      Sum.elim thetaDiscThick (Sum.elim thetaBandThick thetaRingThick) c (q, 0) := by
  rcases c with v | i | j
  · rfl
  · rfl
  · exact j.elim0

theorem thetaEnd_eq (v : Fin 2) : (if decide (v = 1) then (1 : Fin 2) else 0) = v := by
  fin_cases v <;> decide

theorem thetaEnd_bool (v : Fin 2) (b : Bool) (h : (if b then (1 : Fin 2) else 0) = v) :
    b = decide (v = 1) := by
  revert h
  fin_cases v <;> cases b <;> decide

def thetaEndsAt (v : Fin 2) :
    Fin 3 ≃ {p : Fin 3 × Bool // (if p.2 then (1 : Fin 2) else 0) = v} where
  toFun k := ⟨(k, decide (v = 1)), thetaEnd_eq v⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k, b⟩, hp⟩
    have hb : b = decide (v = 1) := thetaEnd_bool v b hp
    subst hb
    rfl

def thetaRibbon : RibbonTrivalentGraph ((ℝ × ℝ) × ℝ) where
  nV := 2
  nE := 3
  nC := 0
  ends p := if p.2 then 1 else 0
  card_ends v := (Nat.card_congr (thetaEndsAt v)).symm.trans (by simp)
  disc := thetaDisc
  band := thetaBand
  ring := thetaRing
  twist := fun j ↦ j.elim0
  continuousOn_disc v :=
    ((continuous_thetaDiscThick v).comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p, (0 : ℝ))))
      |>.continuousOn
  continuousOn_band i :=
    ((continuous_thetaBandThick i).comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p, (0 : ℝ))))
      |>.continuousOn
  continuous_ring j := j.elim0
  ring_periodic j := j.elim0
  band_end i b s hs := by
    refine ⟨thetaSide i (s / 2) 0, thetaSide_mem_sphere i ?h1, ?h2⟩
    case h1 => rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    case h2 => cases b <;> simp [thetaDisc_apply, thetaBand_apply]
  injOn_end := by
    rintro ⟨⟨i, b⟩, s⟩ hq ⟨⟨i', b'⟩, s'⟩ hq' h
    simp only [mem_prod, mem_univ, true_and, mem_Icc] at hq hq'
    simp only [thetaBand_apply, Prod.mk.injEq] at h
    obtain ⟨hside, hz⟩ := h
    have hb : b = b' := by
      cases b <;> cases b' <;> first | rfl | (exfalso; norm_num at hz)
    subst hb
    have hσ : |s / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hq.1, hq.2]
    have hσ' : |s' / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hq'.1, hq'.2]
    have h0 : |(0 : ℝ)| ≤ 1 / 4 := by rw [abs_zero]; norm_num
    obtain ⟨rfl, hss, -⟩ := thetaSide_inj hσ hσ' h0 h0 hside
    have hss' : s = s' := by linarith
    subst hss'
    rfl
  injOn := by
    rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
    have h' : Sum.elim thetaDisc (Sum.elim thetaBand thetaRing) c q =
        Sum.elim thetaDisc (Sum.elim thetaBand thetaRing) c' q' := h
    rw [thetaSurface_eq, thetaSurface_eq] at h'
    have key := thetaThick_injOn (x₁ := (c, (q, 0))) (x₂ := (c', (q', 0))) ⟨hq, by norm_num⟩
      ⟨hq', by norm_num⟩ h'
    simp only [Prod.mk.injEq] at key
    obtain ⟨h1, h2, -⟩ := key
    exact Prod.ext h1 h2
  tame := ⟨thetaDiscThick, thetaBandThick, thetaRingThick,
    fun v ↦ (continuous_thetaDiscThick v).continuousOn,
    fun i ↦ (continuous_thetaBandThick i).continuousOn, fun j ↦ j.elim0, fun j ↦ j.elim0,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun j ↦ j.elim0, thetaThick_injOn⟩

theorem thetaRibbon_nV : thetaRibbon.nV = 2 := rfl

theorem thetaRibbon_nE : thetaRibbon.nE = 3 := rfl

theorem thetaRibbon_nC : thetaRibbon.nC = 0 := rfl

end QT.Witnesses.Topology.Knot.KnottedTrivalentGraph
