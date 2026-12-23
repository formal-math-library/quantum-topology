import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabNumbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabRelabel
import Canon.Other.Proofs.Lemmas.Skein.StripModel.Band
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tangles over the model triangle as slab bands

In the strip coordinates `(x, y, h)` of the model triangle the side `x = 0` is the bottom and the
other two sides, `y < 0` and `y > 0` of `x = 1`, form the top. The map
`(x, y, h) ↦ ((h + χ (x, y)) / 2, y, x)` puts the side `y < 0` in front and below the side `y > 0`
in the first coordinate and keeps the order of the heights on each side. It carries tangles to
slab bands and isotopies to homotopies of these, the ends numbered in their order.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.QuantumTrace

open Skein StripModel
open Skein.Bigon (Spot dom uniqueDiffOn_dom)

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The distance from the point left out. -/
def punctureDist (q : ℝ × ℝ) : ℝ := Real.sqrt (q.2 ^ 2 + (1 - q.1) ^ 2)

/-- The shift of heights: `0` near the bottom and near the side `y < 0`, `1` near the side
`y > 0`. -/
def slabShift (q : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (2 * q.1) *
    Real.smoothTransition (1 / 2 + 2 * q.2 / punctureDist q)

lemma punctureDist_pos {q : ℝ × ℝ} (hq : q ≠ (1, 0)) : 0 < punctureDist q := by
  refine Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) fun h => hq ?_)
  have h1 : q.2 = 0 := by nlinarith [sq_nonneg (q.2), sq_nonneg (1 - q.1)]
  have h2 : 1 - q.1 = 0 := by nlinarith [sq_nonneg (q.2), sq_nonneg (1 - q.1)]
  exact Prod.ext (by linarith) h1

lemma contDiffAt_slabShift {q : ℝ × ℝ} (hq : q ≠ (1, 0)) : ContDiffAt ℝ ∞ slabShift q := by
  have hr := punctureDist_pos hq
  have hd : ContDiffAt ℝ ∞ punctureDist q :=
    ((contDiffAt_snd.pow 2).add ((contDiffAt_const.sub contDiffAt_fst).pow 2)).sqrt
      (Real.sqrt_pos.1 hr).ne'
  exact (Real.smoothTransition.contDiff.contDiffAt.comp q (contDiffAt_const.mul contDiffAt_fst)).mul
    (Real.smoothTransition.contDiff.contDiffAt.comp q
      (contDiffAt_const.add ((contDiffAt_const.mul contDiffAt_snd).div hd hr.ne')))

@[simp] lemma slabShift_zero (y : ℝ) : slabShift (0, y) = 0 := by
  simp [slabShift, Real.smoothTransition.zero]

/-- Near the top the shift is that of the side, where `4 |y|` exceeds the distance from the point
left out. -/
lemma slabShift_eq_of_le {q : ℝ × ℝ} (hx : 1 / 2 ≤ q.1) (hy : punctureDist q ≤ 4 * |q.2|)
    (h0 : q ≠ (1, 0)) : slabShift q = if q.2 < 0 then 0 else 1 := by
  have hr := punctureDist_pos h0
  rw [slabShift, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * q.1 by linarith), one_mul]
  split_ifs with h
  · refine Real.smoothTransition.zero_of_nonpos ?_
    have : 2 * q.2 / punctureDist q ≤ -(1 / 2) := by
      rw [div_le_iff₀ hr]
      linarith [abs_of_neg h]
    linarith
  · refine Real.smoothTransition.one_of_one_le ?_
    have : 1 / 2 ≤ 2 * q.2 / punctureDist q := by
      rw [le_div_iff₀ hr]
      linarith [abs_of_nonneg (not_lt.1 h)]
    linarith

lemma slabShift_one {y : ℝ} (hy : y ≠ 0) : slabShift (1, y) = if y < 0 then 0 else 1 := by
  refine slabShift_eq_of_le (by norm_num) ?_ (by simp [hy])
  have hd : punctureDist (1, y) = |y| := by simp [punctureDist, Real.sqrt_sq_eq_abs]
  rw [hd]
  linarith [abs_nonneg y]

lemma slabShift_mem {q : ℝ × ℝ} : slabShift q ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The point of the slab with given strip coordinates. -/
def slabPoint (p : Spot) : E := !₂[(p.2.2 + slabShift (p.1, p.2.1)) / 2, p.2.1, p.1]

/-- The differential of `slabPoint`. -/
def slabVector (p v : Spot) : E :=
  !₂[(v.2.2 + fderiv ℝ slabShift (p.1, p.2.1) (v.1, v.2.1)) / 2, v.2.1, v.1]

/-- The coordinates at which the shift is smooth. -/
def slabDomain : Set Spot := {p | (p.1, p.2.1) ≠ ((1 : ℝ), (0 : ℝ))}

lemma stripSet_subset_slabDomain : stripSet false ⊆ slabDomain := fun p hp h => by
  simp only [Prod.mk.injEq] at h
  exact hp.2.1 h.1 h.2

lemma contDiffOn_slabPoint : ContDiffOn ℝ ∞ slabPoint slabDomain := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ((contDiffAt_piLp 2).2 fun j => ?_)
  have hc : ContDiffAt ℝ ∞ (fun p : Spot => slabShift (p.1, p.2.1)) p :=
    (contDiffAt_slabShift hp).comp p (contDiffAt_fst.prodMk (contDiffAt_fst.comp p contDiffAt_snd))
  fin_cases j
  exacts [((contDiffAt_snd.comp p contDiffAt_snd).add hc).div_const 2,
    contDiffAt_fst.comp p contDiffAt_snd, contDiffAt_fst]

lemma contDiffOn_slabVector :
    ContDiffOn ℝ ∞ (fun c : Spot × Spot => slabVector c.1 c.2) (Prod.fst ⁻¹' slabDomain) := by
  intro c hc
  refine ContDiffAt.contDiffWithinAt ((contDiffAt_piLp 2).2 fun j => ?_)
  have h1 : ContDiffAt ℝ ∞ (fun c : Spot × Spot => fderiv ℝ slabShift (c.1.1, c.1.2.1)) c :=
    ((contDiffAt_slabShift hc).fderiv_right (m := ∞) (by simp)).comp c
      (show ContDiffAt ℝ ∞ (fun c : Spot × Spot => (c.1.1, c.1.2.1)) c by fun_prop)
  have h2 : ContDiffAt ℝ ∞
      (fun c : Spot × Spot => fderiv ℝ slabShift (c.1.1, c.1.2.1) (c.2.1, c.2.2.1)) c :=
    h1.clm_apply (by fun_prop)
  have h3 : ContDiffAt ℝ ∞ (fun c : Spot × Spot => c.2.2.2) c := by fun_prop
  have h4 : ContDiffAt ℝ ∞ (fun c : Spot × Spot => c.2.2.1) c := by fun_prop
  have h5 : ContDiffAt ℝ ∞ (fun c : Spot × Spot => c.2.1) c := by fun_prop
  fin_cases j
  exacts [(h3.add h2).div_const 2, h4, h5]

lemma slabPoint_injective : Injective slabPoint := by
  intro p q h
  have h0 := congrArg (fun x : E => x 0) h
  have h1 := congrArg (fun x : E => x 1) h
  have h2 := congrArg (fun x : E => x 2) h
  simp [slabPoint] at h0 h1 h2
  rw [h1, h2] at h0
  exact Prod.ext h2 (Prod.ext h1 (by linarith))

lemma slabVector_injective (p : Spot) : Injective (slabVector p) := by
  intro v w h
  have h0 := congrArg (fun x : E => x 0) h
  have h1 := congrArg (fun x : E => x 1) h
  have h2 := congrArg (fun x : E => x 2) h
  simp [slabVector] at h0 h1 h2
  rw [h1, h2] at h0
  exact Prod.ext h2 (Prod.ext h1 (by linarith))

lemma slabVector_smul_add (p v w : Spot) (r s : ℝ) :
    slabVector p (r • v + s • w) = r • slabVector p v + s • slabVector p w := by
  have e : ((r • v + s • w).1, (r • v + s • w).2.1) = r • (v.1, v.2.1) + s • (w.1, w.2.1) := rfl
  ext j
  rw [slabVector, e, map_add, map_smul, map_smul]
  fin_cases j <;> simp [slabVector] <;> ring

lemma linearIndependent_slabVector {p v w : Spot} (h : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℝ ![slabVector p v, slabVector p w] :=
  LinearIndependent.pair_iff.2 fun r s he => LinearIndependent.pair_iff.1 h r s
    (slabVector_injective p (by
      rw [slabVector_smul_add, he]; ext j; fin_cases j <;> simp [slabVector, Prod.mk_zero_zero]))

/-- The velocity of a curve carried into the slab. -/
lemma hasDerivWithinAt_slabPoint {c : ℝ → Spot} {v : Spot} {s : Set ℝ} {t : ℝ}
    (hc : HasDerivWithinAt c v s t) (hp : c t ∈ slabDomain) :
    HasDerivWithinAt (fun u => slabPoint (c u)) (slabVector (c t) v) s t := by
  have hq : HasDerivWithinAt (fun u => ((c u).1, (c u).2.1)) (v.1, v.2.1) s t :=
    hc.fst.prodMk hc.snd.fst
  have hχ := ((contDiffAt_slabShift hp).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivWithinAt t hq
  refine hasDerivWithinAt_iff_hasFDerivWithinAt.2 ((hasFDerivWithinAt_euclidean).2 fun j => ?_)
  have key : ∀ {f : ℝ → ℝ} {d : ℝ}, HasDerivWithinAt f d s t → f = (fun u => slabPoint (c u) j) →
      d = slabVector (c t) v j → HasFDerivWithinAt (fun u => slabPoint (c u) j)
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (slabVector (c t) v))) s t := by
    intro f d hf ef ed
    subst ef
    refine (hasDerivWithinAt_iff_hasFDerivWithinAt.1 hf).congr_fderiv ?_
    ext
    simp [ed]
  fin_cases j
  · have h2 : HasDerivWithinAt (fun u => (c u).2.2) v.2.2 s t := hc.snd.snd
    exact key ((h2.add hχ).div_const 2) (funext fun u => by simp [slabPoint])
      (by simp [slabVector])
  · exact key hc.snd.fst (funext fun u => by simp [slabPoint]) (by simp [slabVector])
  · exact key hc.fst (funext fun u => by simp [slabPoint]) (by simp [slabVector])

variable {l a : ℕ}

/-- The curves of a band in the slab, the arcs first. -/
def slabCurve (c : Fin l ⊕ Fin a → ℝ → Spot × Spot) : Fin a ⊕ Fin l → ℝ → E :=
  fun k t => slabPoint (c k.swap t).1

/-- The fields of a band in the slab. -/
def slabField (c : Fin l ⊕ Fin a → ℝ → Spot × Spot) : Fin a ⊕ Fin l → ℝ → E :=
  fun k t => slabVector (c k.swap t).1 (c k.swap t).2

/-- Whether an end is on the top. -/
def slabTop (c : Fin l ⊕ Fin a → ℝ → Spot × Spot) (p : Fin a × Fin 2) : Bool :=
  decide (slabCurve c (.inl p.1) ((p.2 : ℕ) : ℝ) 2 = 1)

/-- The first coordinate of an end. -/
def slabKey (c : Fin l ⊕ Fin a → ℝ → Spot × Spot) (p : Fin a × Fin 2) : ℝ :=
  slabCurve c (.inl p.1) ((p.2 : ℕ) : ℝ) 0

/-- The flag of an end: set on the side `y < 0`. -/
def slabFlag (c : Fin l ⊕ Fin a → ℝ → Spot × Spot) (p : Fin a × Fin 2) : Bool :=
  decide ((c (.inr p.1) ((p.2 : ℕ) : ℝ)).1.2.1 < 0)

lemma natCast_fin_two (b : Fin 2) : ((b : ℕ) : ℝ) = endTime (finTwoEquiv b) := by
  fin_cases b <;> simp [endTime] <;> rfl

lemma slabTimes_eq (k : Fin a ⊕ Fin l) : slabTimes k = dom (k.swap : Fin l ⊕ Fin a) := by
  cases k <;> rfl

lemma natCast_fin_two_mem (b : Fin 2) : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by
  fin_cases b <;> simp

variable {c : Fin l ⊕ Fin a → ℝ → Spot × Spot}

lemma slabKey_cases (h : IsBand false c) (p : Fin a × Fin 2) :
    (slabTop c p = false ∧ (c (.inr p.1) ((p.2 : ℕ) : ℝ)).1.1 = 0 ∧
        slabKey c p = (c (.inr p.1) ((p.2 : ℕ) : ℝ)).1.2.2 / 2) ∨
      (slabTop c p = true ∧ (c (.inr p.1) ((p.2 : ℕ) : ℝ)).1.1 = 1 ∧
        (c (.inr p.1) ((p.2 : ℕ) : ℝ)).1.2.1 ≠ 0 ∧
        slabKey c p = ((c (.inr p.1) ((p.2 : ℕ) : ℝ)).1.2.2 +
          if slabFlag c p then 0 else 1) / 2) := by
  have hend := h.ends p.1 (finTwoEquiv p.2)
  rw [← natCast_fin_two] at hend
  have hm := h.mem (.inr p.1) _ (natCast_fin_two_mem p.2)
  rcases hend with hx | hx
  · exact .inl ⟨by simp [slabTop, slabCurve, slabPoint, hx], hx,
      by simp [slabKey, slabCurve, slabPoint, hx]⟩
  · refine .inr ⟨by simp [slabTop, slabCurve, slabPoint, hx], hx, hm.2.1 hx, ?_⟩
    simp [slabKey, slabCurve, slabPoint, slabFlag, hx, slabShift_one (hm.2.1 hx)]

/-- Ends on one face have distinct first coordinates. -/
lemma slabKey_injective (h : IsBand false c) (p q : Fin a × Fin 2) (ht : slabTop c p = slabTop c q)
    (hk : slabKey c p = slabKey c q) : p = q := by
  by_contra hne
  have hne' : (p.1, finTwoEquiv p.2) ≠ (q.1, finTwoEquiv q.2) := fun e => hne
    (Prod.ext (congrArg (·.1) e) (finTwoEquiv.injective (congrArg (·.2) e)))
  have hp := h.height (.inr p.1) _ (natCast_fin_two_mem p.2)
  have hq := h.height (.inr q.1) _ (natCast_fin_two_mem q.2)
  have hends := h.ends_ne _ _ hne'
  simp only [← natCast_fin_two] at hends
  rcases slabKey_cases h p with ⟨hp0, hpx, hpk⟩ | ⟨hp0, hpx, hpy, hpk⟩ <;>
    rcases slabKey_cases h q with ⟨hq0, hqx, hqk⟩ | ⟨hq0, hqx, hqy, hqk⟩ <;>
    (try (rw [hp0, hq0] at ht; cases ht))
  · refine hends ⟨hpx.trans hqx.symm, fun hpu => ?_⟩ (by linarith)
    rcases hpu with h1 | ⟨h1, -⟩
    · rw [hpx] at h1; norm_num at h1
    · cases h1
  · rw [hpk, hqk] at hk
    refine hends ⟨hpx.trans hqx.symm, fun _ => ?_⟩ ?_ <;>
      simp only [slabFlag, decide_eq_true_eq] at hk <;>
      split_ifs at hk with h1 h2 h2 <;>
      first
      | linarith [hp.1, hp.2, hq.1, hq.2]
      | exact mul_pos_of_neg_of_neg h1 h2
      | exact mul_pos (lt_of_le_of_ne (not_lt.1 h1) hpy.symm)
          (lt_of_le_of_ne (not_lt.1 h2) hqy.symm)

/-- A band of the model triangle goes to a slab band, the ends numbered in their order. -/
theorem isSlabBand_slab {n m : ℕ} (h : IsBand false c) {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}
    (he : IsEndNumbering (slabTop c) (slabKey c) e) :
    IsSlabBand e (slabCurve c) (slabField c) := by
  have hdom : ∀ k : Fin a ⊕ Fin l, MapsTo (fun t => (c k.swap t).1) (slabTimes k) slabDomain :=
    fun k t ht => stripSet_subset_slabDomain (h.mem k.swap t (slabTimes_eq k ▸ ht))
  have hder : ∀ k : Fin a ⊕ Fin l, ∀ t ∈ slabTimes k,
      derivWithin (slabCurve c k) (slabTimes k) t = slabVector (c k.swap t).1
        (derivWithin (fun u => (c k.swap u).1) (dom k.swap) t) := fun k t ht => by
    rw [slabTimes_eq] at ht ⊢
    exact (hasDerivWithinAt_slabPoint (h.hasDerivWithinAt_pos k.swap ht)
      (stripSet_subset_slabDomain (h.mem k.swap t ht))).derivWithin (uniqueDiffOn_dom _ t ht)
  have hz : ∀ k t, slabCurve c k t 2 = (c k.swap t).1.1 := fun k t => by simp [slabCurve, slabPoint]
  exact
  { smooth := fun k => (contDiffOn_slabPoint.comp
      ((h.smooth k.swap).fst.mono (slabTimes_eq k).subset) (hdom k))
    smooth_field := fun k => contDiffOn_slabVector.comp
      ((h.smooth k.swap).mono (slabTimes_eq k).subset) (hdom k)
    periodic := fun i t => congrArg (fun x : Spot × Spot => slabPoint x.1) (h.periodic i t)
    periodic_field := fun i t =>
      congrArg (fun x : Spot × Spot => slabVector x.1 x.2) (h.periodic i t)
    independent := fun k t ht => by
      rw [hder k t ht]
      exact linearIndependent_slabVector (h.independent _ t (slabTimes_eq k ▸ ht))
    eq_imp := fun k k' s hs t ht he => by
      obtain ⟨hk, h'⟩ := h.injective k.swap k'.swap s (slabTimes_eq k ▸ hs) t
        (slabTimes_eq k' ▸ ht) (slabPoint_injective he)
      obtain rfl : k = k' := by simpa using congrArg Sum.swap hk
      refine ⟨rfl, h'.imp id fun ⟨⟨i, hi⟩, hj⟩ => ⟨⟨i, ?_⟩, hj⟩⟩
      simpa using congrArg Sum.swap hi
    arc_mem_slab := fun i t ht => hz (.inl i) t ▸ h.arc_interior i t ht
    circle_mem_slab := fun i t => hz (.inr i) t ▸ h.loop_interior i t
    end_height := fun i b => by
      rw [hz, tangleBoundaryPoint_two, he.isRight_eq (i, b)]
      rcases slabKey_cases h (i, b) with ⟨h0, hx, -⟩ | ⟨h0, hx, -⟩ <;> simp [h0, hx]
    bottom_strictMono := he.bottom_strictMono
    top_strictMono := he.top_strictMono
    transverse := fun i b => by
      have hb := natCast_fin_two_mem b
      set f : ℝ → Spot := fun u => (c (.inr i) u).1
      have hd : HasDerivWithinAt f (derivWithin f (Icc 0 1) ((b : ℕ) : ℝ)) (Icc 0 1)
          ((b : ℕ) : ℝ) := h.hasDerivWithinAt_pos (.inr i) hb
      have hne : (derivWithin f (Icc 0 1) ((b : ℕ) : ℝ)).1 ≠ 0 := by
        rw [natCast_fin_two]; exact h.transverse i _
      have hv : derivWithin (slabCurve c (.inl i)) (Icc (0 : ℝ) 1) ((b : ℕ) : ℝ) 2 =
          (derivWithin f (Icc 0 1) ((b : ℕ) : ℝ)).1 := by
        rw [show derivWithin (slabCurve c (.inl i)) (Icc (0 : ℝ) 1) ((b : ℕ) : ℝ) = _ from
          hder (.inl i) _ hb]
        simp [slabVector]
        rfl
      rw [hv]
      refine lt_of_le_of_ne ?_ (mul_ne_zero (left_ne_zero_of_mul_eq_one (faceSign_mul_self _))
        (mul_ne_zero (left_ne_zero_of_mul_eq_one (endDir_mul_self b)) hne)).symm
      -- the level moves inwards from the end
      have hg : HasDerivWithinAt (fun s => faceSign (e (i, b)) * (f (endTimeAt b s)).1)
          (faceSign (e (i, b)) * (endDir b * (derivWithin f (Icc 0 1) ((b : ℕ) : ℝ)).1))
          (Ioc 0 1) 0 := by
        have hx : HasDerivWithinAt (fun u => (f u).1)
            (derivWithin f (Icc 0 1) ((b : ℕ) : ℝ)).1 (Icc 0 1) ((b : ℕ) : ℝ) := hd.fst
        exact ((hx.scomp_of_eq 0 (hasDerivAt_endTimeAt b 0).hasDerivWithinAt
          (fun s hs => endTimeAt_mem_Icc hs) (by simp [endTimeAt])).mono
            Ioc_subset_Icc_self).const_mul _
      have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioc_neBot one_pos
      refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hg) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : 0 < s := hs.1
      rw [slope_def_field]
      refine div_nonneg ?_ (by linarith)
      have hm : (f (endTimeAt b s)).1 ∈ Icc (0 : ℝ) 1 :=
        (h.mem (.inr i) _ (endTimeAt_mem_Icc (Ioc_subset_Icc_self hs))).1
      have hx : (f (endTimeAt b 0)).1 = if (e (i, b)).isRight then (1 : ℝ) else 0 := by
        rw [he.isRight_eq (i, b), show endTimeAt b 0 = ((b : ℕ) : ℝ) by simp [endTimeAt]]
        rcases slabKey_cases h (i, b) with ⟨h0, hx, -⟩ | ⟨h0, hx, -⟩ <;> simp [h0, f, hx]
      rw [hx]
      rcases e (i, b) with j | j <;> simp [faceSign] <;> linarith [hm.1, hm.2]
    end_field := fun i b => by
      obtain ⟨x, hx, hv⟩ := h.vertical i (finTwoEquiv b)
      rw [← natCast_fin_two] at hv
      show slabVector (c (.inr i) _).1 (c (.inr i) _).2 2 = 0 ∧ _ < _
      rw [hv]
      simp [slabVector, slabField, hv, Prod.mk_zero_zero, hx] }

/-- Every band of the model triangle goes to a slab band. -/
theorem exists_isSlabBand_slab (h : IsBand false c) :
    ∃ (n m : ℕ) (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m),
      IsEndNumbering (slabTop c) (slabKey c) e ∧ IsSlabBand e (slabCurve c) (slabField c) := by
  obtain ⟨n, m, e, he⟩ := exists_isEndNumbering (slabKey_injective h)
  exact ⟨n, m, e, he, isSlabBand_slab h he⟩

/-- The signs of the bottom ends in their order. -/
def bottomSigns {ι : Type*} {n m : ℕ} (e : ι ≃ Fin n ⊕ Fin m) (sign : ι → ℤˣ) (j : Fin n) : ℤˣ :=
  sign (e.symm (.inl j))

/-- The flags and signs of the top ends in their order. -/
def rowEnds {ι : Type*} {n m : ℕ} (e : ι ≃ Fin n ⊕ Fin m) (flag : ι → Bool) (sign : ι → ℤˣ)
    (j : Fin m) : Bool × ℤˣ :=
  (flag (e.symm (.inr j)), sign (e.symm (.inr j)))

variable {T T' : Skein.Tangle (surface false).punctured}

/-- An isotopy of tangles gives a homotopy of the slab bands, the components renumbered and
reversed, and keeps the flags on the top. -/
theorem exists_slabHomotopic_of_isotopicVia {σ : Fin T.numArcs ≃ Fin T'.numArcs}
    {r : Fin T.numArcs → Bool} (hiso : T.IsotopicVia T' σ r) {n m : ℕ}
    {e : Fin T.numArcs × Fin 2 ≃ Fin n ⊕ Fin m}
    (he : IsEndNumbering (slabTop (bandOf T)) (slabKey (bandOf T)) e) :
    ∃ (e' : Fin T'.numArcs × Fin 2 ≃ Fin n ⊕ Fin m) (τ : Fin T.numLoops ≃ Fin T'.numLoops)
      (r' : Fin T.numLoops → Bool),
      IsEndNumbering (slabTop (bandOf T')) (slabKey (bandOf T')) e' ∧
      (relabelEnd σ r).trans e' = e ∧
      (∀ j, slabFlag (bandOf T') (e'.symm (.inr j)) = slabFlag (bandOf T) (e.symm (.inr j))) ∧
      SlabHomotopic e (slabCurve (bandOf T), slabField (bandOf T))
        (relabelCurve σ τ r r' (slabCurve (bandOf T')),
          relabelCurve σ τ r r' (slabField (bandOf T'))) := by
  obtain ⟨τ, r', Φ, Ψ, hΦ, hΨ, hband, hΦ0, hΨ0, hΦ1, hΨ1⟩ := hiso
  let Tu : ℝ → Skein.Tangle (surface false).punctured := fun u =>
    ⟨T.numLoops, T.numArcs, fun i t => Φ i (u, t), fun i t => Ψ i (u, t), hband u⟩
  let C : Fin T.numLoops ⊕ Fin T.numArcs → ℝ × ℝ → Spot × Spot :=
    Sum.elim (fun i p => frameCoord false (Φ i p)) fun i p => frameCoord false (Ψ i p)
  have hC : ∀ k, ContDiffOn ℝ ∞ (C k) (univ ×ˢ dom k) := by
    rintro (i | i)
    exacts [contDiffOn_frameCoord_comp ((hΦ i).contMDiffOn),
      contDiffOn_frameCoord_comp (hΨ i)]
  have hB : ∀ u, IsBand false fun k t => C k (u, t) := fun u => by
    have e₀ : (fun k t => C k (u, t)) = bandOf (Tu u) := by
      funext k t; rcases k with i | i <;> rfl
    rw [e₀]
    exact isBand_bandOf (Tu u)
  have hb := natCast_fin_two_mem
  have hcont : ∀ (i : Fin T.numArcs) (b : Fin 2),
      Continuous fun u => (C (.inr i) (u, ((b : ℕ) : ℝ))).1 := fun i b =>
    (hC (.inr i)).continuousOn.fst.comp_continuous
      (continuous_id.prodMk continuous_const) fun u => ⟨mem_univ _, hb b⟩
  have hX : ∀ p : Fin T.numArcs × Fin 2,
      Continuous fun u => slabKey (fun k t => C k (u, t)) p := fun p => by
    have h1 := contDiffOn_slabPoint.continuousOn.comp_continuous (hcont p.1 p.2)
      fun u => stripSet_subset_slabDomain ((hB u).mem (.inr p.1) _ (hb p.2))
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp h1
  -- a continuous function without values in between is constant
  have hconst : ∀ {f : ℝ → ℝ} {v : ℝ}, Continuous f → (∀ u, f u ≠ v) → ∀ u w,
      f u < v → f w < v := fun {f v} hf hne u w hu => by
    by_contra hw
    obtain ⟨x, -, hx⟩ := isPreconnected_univ.intermediate_value (mem_univ u) (mem_univ w)
      hf.continuousOn (show v ∈ Icc (f u) (f w) from ⟨hu.le, not_lt.1 hw⟩)
    exact hne x hx
  have htop : ∀ u, slabTop (fun k t => C k (u, t)) = slabTop (fun k t => C k (0, t)) := by
    intro u
    funext p
    have hz : ∀ u, (C (.inr p.1) (u, ((p.2 : ℕ) : ℝ))).1.1 ≠ 1 / 2 := fun u => by
      rcases slabKey_cases (hB u) p with ⟨-, hx, -⟩ | ⟨-, hx, -⟩ <;> rw [hx] <;> norm_num
    have hc := continuous_fst.comp (hcont p.1 p.2)
    rcases slabKey_cases (hB u) p with ⟨h1, hx, -⟩ | ⟨h1, hx, -⟩ <;>
      rcases slabKey_cases (hB 0) p with ⟨h0, hx0, -⟩ | ⟨h0, hx0, -⟩ <;> rw [h1, h0]
    · have := hconst hc hz u 0 (by simp [hx])
      rw [comp_apply, hx0] at this; norm_num at this
    · have := hconst hc hz 0 u (by simp [hx0])
      rw [comp_apply, hx] at this; norm_num at this
  have hflag : ∀ p, slabTop (fun k t => C k (0, t)) p = true → ∀ u,
      slabFlag (fun k t => C k (u, t)) p = slabFlag (fun k t => C k (0, t)) p := by
    intro p hp u
    have hy : ∀ u, (C (.inr p.1) (u, ((p.2 : ℕ) : ℝ))).1.2.1 ≠ 0 := fun u => by
      rcases slabKey_cases (hB u) p with ⟨h1, -⟩ | ⟨-, -, h2, -⟩
      · rw [htop u, hp] at h1; cases h1
      · exact h2
    have hc := (continuous_fst.comp continuous_snd).comp (hcont p.1 p.2)
    exact decide_eq_decide.2 ⟨hconst hc hy u 0, hconst hc hy 0 u⟩
  have e0 : ∀ k, ∀ t ∈ dom k, C k (0, t) = bandOf T k t := by
    rintro (i | i) t ht
    exacts [congrArg (frameCoord false) (hΦ0 i t), congrArg (frameCoord false) (hΨ0 i t ht)]
  have e1 : ∀ k, ∀ t ∈ dom k, C k (1, t) =
      bandOf T' (k.map τ σ) (relabelTime r r' k.swap t) := by
    rintro (i | i) t ht
    exacts [congrArg (frameCoord false) (hΦ1 i t), congrArg (frameCoord false) (hΨ1 i t ht)]
  have hnum0 :
      IsEndNumbering (slabTop fun k t => C k (0, t)) (slabKey fun k t => C k (0, t)) e := by
    have ht : slabTop (fun k t => C k (0, t)) = slabTop (bandOf T) := funext fun p =>
      decide_eq_decide.2 (by simp only [slabCurve, Sum.swap_inl, e0 (.inr p.1) _ (hb p.2)])
    have hk : slabKey (fun k t => C k (0, t)) = slabKey (bandOf T) := funext fun p => by
      simp only [slabKey, slabCurve, Sum.swap_inl, e0 (.inr p.1) _ (hb p.2)]
    rwa [ht, hk]
  have hnum : ∀ u, IsEndNumbering (slabTop fun k t => C k (u, t))
      (slabKey fun k t => C k (u, t)) e := fun u => by
    rw [htop u]
    exact hnum0.of_continuous (Y := fun u => slabKey fun k t => C k (u, t)) hX
      (fun u p q hpq => slabKey_injective (hB u) p q (by rw [htop u]; exact hpq)) u
  have hfam : IsSlabFamily e (fun k p => slabPoint (C k.swap p).1)
      fun k p => slabVector (C k.swap p).1 (C k.swap p).2 :=
    ⟨fun k => contDiffOn_slabPoint.comp (((hC k.swap).fst).mono
        (Set.prod_mono subset_rfl (slabTimes_eq k).subset))
        fun p hp => stripSet_subset_slabDomain ((hB p.1).mem k.swap p.2 (slabTimes_eq k ▸ hp.2)),
      fun k => contDiffOn_slabVector.comp ((hC k.swap).mono
        (Set.prod_mono subset_rfl (slabTimes_eq k).subset))
        fun p hp => stripSet_subset_slabDomain ((hB p.1).mem k.swap p.2 (slabTimes_eq k ▸ hp.2)),
      fun u => isSlabBand_slab (hB u) (hnum u)⟩
  have hend : ∀ p : Fin T.numArcs × Fin 2, C (.inr p.1) (1, ((p.2 : ℕ) : ℝ)) =
      bandOf T' (.inr (relabelEnd σ r p).1) (((relabelEnd σ r p).2 : ℕ) : ℝ) := fun p => by
    rw [e1 (.inr p.1) _ (hb p.2), Sum.swap_inr, relabelTime_end (σ := σ)]
    rfl
  refine ⟨(relabelEnd σ r).symm.trans e, τ, r', ⟨fun p => ?_, fun j k hjk => ?_, fun j k hjk => ?_⟩,
    by ext p; simp, fun j => ?_, ⟨_, _, hfam, fun k t ht => ?_⟩⟩
  · obtain ⟨q, rfl⟩ := (relabelEnd σ r).surjective p
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, (hnum 1).isRight_eq q]
    exact decide_eq_decide.2 (by simp only [slabCurve, Sum.swap_inl, hend q])
  · have := (hnum 1).bottom_strictMono hjk
    simpa only [slabKey, slabCurve, Sum.swap_inl, hend, Equiv.symm_trans_apply,
      Equiv.symm_symm] using this
  · have := (hnum 1).top_strictMono hjk
    simpa only [slabKey, slabCurve, Sum.swap_inl, hend, Equiv.symm_trans_apply,
      Equiv.symm_symm] using this
  · have hj : slabTop (fun k t => C k (0, t)) (e.symm (.inr j)) = true := by
      rw [← hnum0.isRight_eq]; simp
    have := hflag _ hj 1
    simp only [slabFlag, hend, e0 (.inr _) _ (hb _), decide_eq_decide] at this
    simp only [slabFlag, Equiv.symm_trans_apply, Equiv.symm_symm]
    exact decide_eq_decide.2 this
  · rw [slabTimes_eq] at ht
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [slabCurve, e0 _ t ht]
    · simp only [slabField, e0 _ t ht]
    all_goals rcases k with i | i
    exacts [congrArg (fun x : Spot × Spot => slabPoint x.1) (e1 (.inr i) t ht),
      congrArg (fun x : Spot × Spot => slabPoint x.1) (e1 (.inl i) t ht),
      congrArg (fun x : Spot × Spot => slabVector x.1 x.2) (e1 (.inr i) t ht),
      congrArg (fun x : Spot × Spot => slabVector x.1 x.2) (e1 (.inl i) t ht)]

end Canon.QuantumTrace
