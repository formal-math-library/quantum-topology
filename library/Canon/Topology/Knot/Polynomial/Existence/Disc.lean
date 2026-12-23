import Canon.Skein.Diagram.Curve
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic

section

open Set Function

namespace A3P

/-- The determinant of two plane vectors. -/
def det (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- A piecewise C¹ arc of `K` from rim to rim: ends on the frontier, the rest in the interior;
`f` is C¹ off the finite set `corners` (empty for an arc of a diagram). -/
structure Arc (K : Set (ℝ × ℝ)) where
  f : ℝ → ℝ × ℝ
  a : ℝ
  b : ℝ
  lt : a < b
  cont : Continuous f
  corners : Finset ℝ
  smooth : ∀ t, t ∉ corners → ContDiffAt ℝ 1 f t
  start : f a ∈ frontier K
  stop : f b ∈ frontier K
  inside : ∀ t ∈ Ioo a b, f t ∈ interior K

variable {K : Set (ℝ × ℝ)}

namespace Arc

/-- The first end. -/
def src (A : Arc K) : ℝ × ℝ := A.f A.a

/-- The last end. -/
def tgt (A : Arc K) : ℝ × ℝ := A.f A.b

/-- The points of the arc. -/
def trace (A : Arc K) : Set (ℝ × ℝ) := A.f '' Icc A.a A.b

/-- The arc has no double point. -/
def Simple (A : Arc K) : Prop := InjOn A.f (Icc A.a A.b)

/-- Same ends, in the same direction. -/
def SameEnds (A A' : Arc K) : Prop := A.src = A'.src ∧ A.tgt = A'.tgt

end Arc

/-- The crossings of `A` and `B`, as parameter pairs. -/
def cross (A B : Arc K) : Set (ℝ × ℝ) :=
  {st | st.1 ∈ Icc A.a A.b ∧ st.2 ∈ Icc B.a B.b ∧ A.f st.1 = B.f st.2}

/-- The sign of the crossing `st`: the sign of `det (A', B')`. -/
noncomputable def sgn (A B : Arc K) (st : ℝ × ℝ) : ℤ :=
  (SignType.sign (det (deriv A.f st.1) (deriv B.f st.2)) : ℤ)

/-- Every crossing of `A` and `B` is off the corners and transverse. -/
def Transverse (A B : Arc K) : Prop :=
  ∀ st ∈ cross A B, st.1 ∉ A.corners ∧ st.2 ∉ B.corners ∧
    det (deriv A.f st.1) (deriv B.f st.2) ≠ 0

/-- The ends of `A` and of `B` are four points: no crossing on the rim. -/
def EndsApart (A B : Arc K) : Prop := Disjoint ({A.src, A.tgt} : Set _) {B.src, B.tgt}

/-- The signed number of crossings of `A` and `B`. -/
noncomputable def count (A B : Arc K) : ℤ := ∑ᶠ st ∈ cross A B, sgn A B st

theorem det_swap (u v : ℝ × ℝ) : det v u = - det u v := by unfold det; ring

theorem cross_swap (A B : Arc K) : cross B A = Prod.swap '' cross A B := by
  rw [Set.image_swap_eq_preimage_swap]
  ext st; simp only [cross, mem_preimage]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩

theorem sgn_swap (A B : Arc K) (st : ℝ × ℝ) : sgn B A st.swap = - sgn A B st := by
  unfold sgn
  rw [Prod.fst_swap, Prod.snd_swap, det_swap, Left.sign_neg, SignType.coe_neg]

theorem count_swap (A B : Arc K) : count B A = - count A B := by
  unfold count
  rw [cross_swap, finsum_mem_image Prod.swap_injective.injOn]
  simp only [sgn_swap, finsum_mem_def]
  rw [← finsum_neg_distrib]
  congr 1; ext x
  by_cases hx : x ∈ cross A B <;> simp [Set.indicator, hx]

/-- Spider lemma, sign form: a single crossing has the sign of the count. -/
theorem count_single {A B : Arc K} {st : ℝ × ℝ} (h : cross A B = {st}) :
    count A B = sgn A B st := by
  rw [count, h, finsum_mem_singleton]

theorem count_pair {A B : Arc K} {p q : ℝ × ℝ} (hpq : p ≠ q) (h : cross A B = {p, q}) :
    count A B = sgn A B p + sgn A B q := by
  rw [count, h, finsum_mem_pair hpq]

theorem sgn_mem {A B : Arc K} (hT : Transverse A B) {st : ℝ × ℝ} (h : st ∈ cross A B) :
    sgn A B st = 1 ∨ sgn A B st = -1 := by
  have := (hT st h).2.2
  unfold sgn
  rcases lt_or_gt_of_ne this with h' | h'
  · right; rw [sign_neg h']; rfl
  · left; rw [sign_pos h']; rfl

/-- Two arcs crossing exactly twice with count `0` cross with opposite signs, so they form
the bigon of `code_tangency` (`bigon_iff`); the other case has count `±2`. -/
theorem lens {A B : Arc K} (hT : Transverse A B)
    {p q : ℝ × ℝ} (hpq : p ≠ q) (h : cross A B = {p, q}) (h0 : count A B = 0) :
    sgn A B q = - sgn A B p ∧ (sgn A B p = 1 ∨ sgn A B p = -1) := by
  rw [count_pair hpq h] at h0
  exact ⟨by omega, sgn_mem hT (by rw [h]; exact Or.inl rfl)⟩

/-- Code leg of a pass at a crossing of sign `ε` leaving in direction `e`: the under pass has
legs `0` (backwards) and `2` (forwards), the over pass `1` (direction `ε`) and `3`. -/
def leg (isOver : Bool) (ε e : ℤ) : ZMod 4 :=
  if isOver then (if e = ε then 1 else 3) else (if e = 1 then 2 else 0)

/-- The bigon of `code_tangency` between crossings `x₁`, `x₂` joined by a sub-arc of each strand:
at `xᵢ` the over strand's edge leaves along `eᵢ`, the under strand's along `fᵢ`
(`e₂ = -e₁`, `f₂ = -f₁`); legs `k, k + 1` at one end meet legs `l, l - 1` at the other. -/
def Bigon (ε₁ ε₂ e₁ f₁ : ℤ) : Prop :=
  (leg true ε₁ e₁ + 1 = leg false ε₁ f₁ ∧ leg true ε₂ (-e₁) - 1 = leg false ε₂ (-f₁)) ∨
    (leg false ε₁ f₁ + 1 = leg true ε₁ e₁ ∧ leg false ε₂ (-f₁) - 1 = leg true ε₂ (-e₁))

/-- Exact alternative: the bigon has the adjacency of `code_tangency` iff the signs differ. -/
theorem bigon_iff (ε₁ ε₂ e₁ f₁ : ℤ) (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1)
    (he : e₁ = 1 ∨ e₁ = -1) (hf : f₁ = 1 ∨ f₁ = -1) : Bigon ε₁ ε₂ e₁ f₁ ↔ ε₂ = -ε₁ := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases he with rfl | rfl <;>
    rcases hf with rfl | rfl <;> simp [Bigon, leg] <;> decide

/-- Statement (1): in `K` the signed count is determined by the four ends (with directions). -/
def CountLaw (K : Set (ℝ × ℝ)) : Prop :=
  ∀ A B A' B' : Arc K, Transverse A B → Transverse A' B' → EndsApart A B → A.SameEnds A' →
    B.SameEnds B' → count A B = count A' B'

theorem cross_eq_empty {A B : Arc K} (hd : Disjoint A.trace B.trace) : cross A B = ∅ := by
  ext st
  simp only [cross, mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2, h3⟩
  exact Set.disjoint_left.mp hd ⟨st.1, h1, h3⟩ ⟨st.2, h2, rfl⟩

theorem count_of_disjoint {A B : Arc K} (hd : Disjoint A.trace B.trace) : count A B = 0 := by
  rw [count, cross_eq_empty hd, finsum_mem_empty]

theorem transverse_of_disjoint {A B : Arc K} (hd : Disjoint A.trace B.trace) :
    Transverse A B := by
  intro st h; rw [cross_eq_empty hd] at h; exact absurd h (notMem_empty st)

/-- If some pair with these ends is disjoint, the count is `0`. -/
theorem count_eq_zero (hL : CountLaw K) {A B A' B' : Arc K}
    (hT : Transverse A B) (hE : EndsApart A B) (hA : A.SameEnds A') (hB : B.SameEnds B')
    (hd : Disjoint A'.trace B'.trace) : count A B = 0 := by
  rw [hL A B A' B' hT (transverse_of_disjoint hd) hE hA hB, count_of_disjoint hd]

/-- Two pairs with the same ends crossing once cross with the same sign. -/
theorem sgn_single_eq (hL : CountLaw K) {A B A' B' : Arc K}
    (hT : Transverse A B) (hT' : Transverse A' B') (hE : EndsApart A B)
    (hA : A.SameEnds A') (hB : B.SameEnds B') {st st' : ℝ × ℝ} (h : cross A B = {st})
    (h' : cross A' B' = {st'}) : sgn A B st = sgn A' B' st' := by
  rw [← count_single h, ← count_single h']
  exact hL A B A' B' hT hT' hE hA hB

/-- A pair crossing once has no disjoint pair with the same ends. -/
theorem not_single_of_disjoint (hL : CountLaw K) {A B A' B' : Arc K}
    (hT : Transverse A B) (hE : EndsApart A B) (hA : A.SameEnds A') (hB : B.SameEnds B')
    (hd : Disjoint A'.trace B'.trace) {st : ℝ × ℝ} (h : cross A B = {st}) : False := by
  have h0 := count_eq_zero hL hT hE hA hB hd
  rw [count_single h] at h0
  rcases sgn_mem hT (h ▸ rfl : st ∈ cross A B) with h1 | h1 <;> omega

/-- In a tangency move the arcs cross with opposite signs (ends of a disjoint pair). -/
theorem lens_of_disjoint (hL : CountLaw K) {A B A' B' : Arc K}
    (hT : Transverse A B) (hE : EndsApart A B) (hA : A.SameEnds A') (hB : B.SameEnds B')
    (hd : Disjoint A'.trace B'.trace) {p q : ℝ × ℝ} (hpq : p ≠ q) (h : cross A B = {p, q}) :
    sgn A B q = - sgn A B p :=
  (lens hT hpq h (count_eq_zero hL hT hE hA hB hd)).1

/-- The linear map `(h, k) ↦ h • u - k • v`. -/
noncomputable def lin (u v : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v

theorem lin_injective {u v : ℝ × ℝ} (h : det u v ≠ 0) : Injective (lin u v) := by
  refine (injective_iff_map_eq_zero (lin u v)).2 fun hk hz => ?_
  simp only [lin, sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hz
  unfold det at h
  have h1 : hk.1 * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination v.2 * hz.1 - v.1 * hz.2
  have h2 : hk.2 * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination u.2 * hz.1 - u.1 * hz.2
  exact Prod.ext (by simpa [h] using h1) (by simpa [h] using h2)

theorem lin_antilipschitz {u v : ℝ × ℝ} (h : det u v ≠ 0) : ∃ C, AntilipschitzWith C (lin u v) :=
  ⟨_, ((LinearEquiv.ofInjectiveEndo (lin u v).toLinearMap
    (lin_injective h)).toContinuousLinearEquiv).antilipschitz⟩

theorem hasFDerivAt_diff (A B : Arc K) {st : ℝ × ℝ} (h1 : st.1 ∉ A.corners)
    (h2 : st.2 ∉ B.corners) :
    HasFDerivAt (fun st : ℝ × ℝ => A.f st.1 - B.f st.2)
      (lin (deriv A.f st.1) (deriv B.f st.2)) st := by
  have hA := ((A.smooth _ h1).differentiableAt one_ne_zero).hasDerivAt
  have hB := ((B.smooth _ h2).differentiableAt one_ne_zero).hasDerivAt
  rw [hasDerivAt_iff_hasFDerivAt] at hA hB
  have := (hA.comp st hasFDerivAt_fst).sub (hB.comp st hasFDerivAt_snd)
  refine this.congr_fderiv ?_
  ext <;> simp [lin]

/-- Transverse arcs cross finitely often. -/
theorem cross_finite {A B : Arc K} (hT : Transverse A B) : (cross A B).Finite := by
  have hc : IsCompact (cross A B) := by
    have : cross A B = (Icc A.a A.b ×ˢ Icc B.a B.b) ∩
        {st : ℝ × ℝ | A.f st.1 = B.f st.2} := by
      ext st; simp only [cross, mem_inter_iff, mem_prod, mem_ofPred_eq, and_assoc]
    rw [this]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_eq (A.cont.comp continuous_fst) (B.cont.comp continuous_snd))
  refine hc.finite (isDiscrete_iff_nhdsNE.2 fun st hst => ?_)
  obtain ⟨h1, h2, h3⟩ := hT st hst
  have hne := (hasFDerivAt_diff A B h1 h2).eventually_ne (c := 0) (lin_antilipschitz h3)
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [hne] with z hz hzS
  exact hz (sub_eq_zero.2 hzS.2.2)

theorem ne_of_frontier_interior {x y : ℝ × ℝ} (hx : x ∈ frontier K) (hy : y ∈ interior K) :
    x ≠ y := by
  rintro rfl; exact disjoint_interior_frontier.ne_of_mem hy hx rfl

/-- A point of `B` is not an end of `A`. -/
theorem ne_ends {A B : Arc K} (hE : EndsApart A B) {t : ℝ} (ht : t ∈ Icc B.a B.b) :
    B.f t ≠ A.src ∧ B.f t ≠ A.tgt := by
  have hB : B.f t ∈ ({B.src, B.tgt} : Set _) ∨ B.f t ∈ interior K := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Or.inl (Or.inl (by rw [← h]; rfl))
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · exact Or.inl (Or.inr (by rw [h']; rfl))
    exact Or.inr (B.inside t ⟨h, h'⟩)
  rcases hB with hB | hB
  · exact ⟨fun h => Set.disjoint_right.mp hE hB (Or.inl h),
      fun h => Set.disjoint_right.mp hE hB (Or.inr h)⟩
  · exact ⟨(ne_of_frontier_interior A.start hB).symm, (ne_of_frontier_interior A.stop hB).symm⟩

theorem EndsApart.symm {A B : Arc K} (hE : EndsApart A B) : EndsApart B A :=
  Disjoint.symm hE

/-- Crossings of arcs with four ends are inside. -/
theorem mem_Ioo_of_cross {A B : Arc K} (hE : EndsApart A B) {st : ℝ × ℝ}
    (h : st ∈ cross A B) : st.1 ∈ Ioo A.a A.b ∧ st.2 ∈ Ioo B.a B.b := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := ne_ends hE h2
  have e2 := ne_ends hE.symm h1
  refine ⟨⟨lt_of_le_of_ne h1.1 ?_, lt_of_le_of_ne h1.2 ?_⟩,
    ⟨lt_of_le_of_ne h2.1 ?_, lt_of_le_of_ne h2.2 ?_⟩⟩
  · intro he; exact e1.1 (by rw [← h3, ← he]; rfl)
  · intro he; exact e1.2 (by rw [← h3, he]; rfl)
  · intro he; exact e2.1 (by rw [h3, ← he]; rfl)
  · intro he; exact e2.2 (by rw [h3, he]; rfl)

section Join

variable (P Q : Arc K) {s t : ℝ} (hs : s ∈ Ioo P.a P.b) (ht : t ∈ Ioo Q.a Q.b)
  (h : P.f s = Q.f t)

/-- The function of `join`: `P` up to `s`, then `Q` from `t`. -/
noncomputable def joinFun (s t : ℝ) (u : ℝ) : ℝ × ℝ :=
  if u ≤ s then P.f u else Q.f (u + (t - s))

include h in
theorem joinFun_cont : Continuous (joinFun P Q s t) :=
  Continuous.if_le P.cont (Q.cont.comp (continuous_id.add continuous_const)) continuous_id
    continuous_const fun u hu => by simp [hu, h]

theorem joinFun_eq_lt {u : ℝ} (hu : u < s) : joinFun P Q s t =ᶠ[nhds u] P.f := by
  filter_upwards [Iio_mem_nhds hu] with v hv
  simp [joinFun, le_of_lt (show v < s from hv)]

theorem joinFun_eq_gt {u : ℝ} (hu : s < u) :
    joinFun P Q s t =ᶠ[nhds u] fun v => Q.f (v + (t - s)) := by
  filter_upwards [Ioi_mem_nhds hu] with v hv
  simp [joinFun, not_le.2 (show s < v from hv)]

/-- Follow `P` up to the parameter `s`, then `Q` from the parameter `t` (`P s = Q t`). -/
noncomputable def join : Arc K where
  f := joinFun P Q s t
  a := P.a
  b := s + (Q.b - t)
  lt := by linarith [hs.1, ht.2]
  cont := joinFun_cont P Q h
  corners := insert s (P.corners.filter (· < s) ∪
    (Q.corners.image (· + (s - t))).filter (s < ·))
  smooth u hu := by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      not_or, not_and] at hu
    rcases lt_or_gt_of_ne hu.1 with hlt | hlt
    · exact (P.smooth u fun hc => hu.2.1 hc hlt).congr_of_eventuallyEq (joinFun_eq_lt P Q hlt)
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (joinFun_eq_gt P Q hlt)
      refine (Q.smooth _ fun hc => hu.2.2 ⟨_, hc, by ring⟩ hlt).comp u ?_
      exact contDiffAt_id.add contDiffAt_const
  start := by simpa [joinFun, hs.1.le] using P.start
  stop := by
    have : ¬ s + (Q.b - t) ≤ s := by linarith [ht.2]
    simpa [joinFun, this, show s + (Q.b - t) + (t - s) = Q.b by ring] using Q.stop
  inside u hu := by
    by_cases hus : u ≤ s
    · simpa [joinFun, hus] using P.inside u ⟨hu.1, lt_of_le_of_lt hus hs.2⟩
    · have := hu.2
      simpa [joinFun, hus] using Q.inside (u + (t - s)) ⟨by linarith [ht.1, not_le.1 hus],
        by linarith⟩

theorem join_src : (join P Q hs ht h).src = P.src := by
  simp [Arc.src, join, joinFun, hs.1.le]

theorem join_tgt : (join P Q hs ht h).tgt = Q.tgt := by
  have : ¬ s + (Q.b - t) ≤ s := by linarith [ht.2]
  simp [Arc.tgt, join, joinFun, this, show s + (Q.b - t) + (t - s) = Q.b by ring]

variable {P Q} (X : Arc K) {p q : ℝ × ℝ} (hp : cross X P = {p}) (hq : cross X Q = {q})
  (hx : P.f s ∉ X.trace)

include hp hx in
theorem p_ne : p.2 ≠ s := by
  have hm : p ∈ cross X P := by rw [hp]; rfl
  intro he; exact hx ⟨p.1, hm.1, by rw [hm.2.2, he]⟩

include hq hx h in
theorem q_ne : q.2 ≠ t := by
  have hm : q ∈ cross X Q := by rw [hq]; rfl
  intro he; exact hx ⟨q.1, hm.1, by rw [hm.2.2, he, h]⟩

include hp hq hx in
theorem cross_join : cross X (join P Q hs ht h) =
    (if p.2 < s then {p} else ∅) ∪ (if t < q.2 then {(q.1, q.2 + (s - t))} else ∅) := by
  have hpm : p ∈ cross X P := by rw [hp]; rfl
  have hqm : q ∈ cross X Q := by rw [hq]; rfl
  have hpn := p_ne X hp hx
  have hqn := q_ne h X hq hx
  ext st
  simp only [cross, join, joinFun, mem_union]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hu : st.2 ≤ s
    · rw [if_pos hu] at h3
      have : st ∈ cross X P := ⟨h1, ⟨h2.1, hu.trans hs.2.le⟩, h3⟩
      rw [hp, mem_singleton_iff] at this
      subst this
      left; rw [if_pos (lt_of_le_of_ne hu hpn)]; rfl
    · rw [if_neg hu] at h3
      have : (st.1, st.2 + (t - s)) ∈ cross X Q :=
        ⟨h1, ⟨by linarith [ht.1, not_le.1 hu], by linarith [h2.2]⟩, h3⟩
      rw [hq, mem_singleton_iff] at this
      right
      rw [if_pos (by rw [← this]; simp only; linarith [not_le.1 hu])]
      rw [mem_singleton_iff, ← this]; ext <;> simp; ring
  · rintro (hm | hm)
    · split_ifs at hm with hlt
      · rw [mem_singleton_iff] at hm; subst hm
        exact ⟨hpm.1, ⟨hpm.2.1.1, hlt.le.trans (by linarith [ht.2])⟩, by
          rw [if_pos hlt.le]; exact hpm.2.2⟩
      · exact absurd hm (notMem_empty _)
    · split_ifs at hm with hlt
      · rw [mem_singleton_iff] at hm; subst hm
        have hn : ¬ q.2 + (s - t) ≤ s := by linarith
        refine ⟨hqm.1, ⟨by linarith [hs.1], by linarith [hqm.2.1.2]⟩, ?_⟩
        rw [if_neg hn, show q.2 + (s - t) + (t - s) = q.2 by ring]; exact hqm.2.2
      · exact absurd hm (notMem_empty _)

theorem deriv_join_lt {u : ℝ} (hu : u < s) : deriv (join P Q hs ht h).f u = deriv P.f u :=
  (joinFun_eq_lt P Q hu).deriv_eq

theorem deriv_join_gt {u : ℝ} (hu : s < u) :
    deriv (join P Q hs ht h).f u = deriv Q.f (u + (t - s)) := by
  rw [show (join P Q hs ht h).f = joinFun P Q s t from rfl, (joinFun_eq_gt P Q hu).deriv_eq,
    deriv_comp_add_const]

include hp hq hx in
theorem count_join : count X (join P Q hs ht h) =
    (if p.2 < s then sgn X P p else 0) + (if t < q.2 then sgn X Q q else 0) := by
  have e1 : sgn X (join P Q hs ht h) p = sgn X P p ∨ ¬ p.2 < s := by
    by_cases hl : p.2 < s
    · left; simp only [sgn, deriv_join_lt hs ht h hl]
    · right; exact hl
  have e2 : sgn X (join P Q hs ht h) (q.1, q.2 + (s - t)) = sgn X Q q ∨ ¬ t < q.2 := by
    by_cases hl : t < q.2
    · left; simp only [sgn]
      rw [deriv_join_gt hs ht h (by linarith), show q.2 + (s - t) + (t - s) = q.2 by ring]
    · right; exact hl
  rw [count, cross_join hs ht h X hp hq hx]
  by_cases h1 : p.2 < s <;> by_cases h2 : t < q.2 <;>
    simp only [h1, h2, if_true, if_false, union_empty, empty_union, finsum_mem_empty,
      finsum_mem_singleton, zero_add, add_zero]
  · rw [← insert_eq, finsum_mem_pair]
    · rw [e1.resolve_right (not_not.2 h1), e2.resolve_right (not_not.2 h2)]
    · intro he; rw [Prod.ext_iff] at he; simp only at he; linarith [he.2]
  · rw [e1.resolve_right (not_not.2 h1)]
  · rw [e2.resolve_right (not_not.2 h2)]

include hp hq hx in
theorem transverse_join (hP : Transverse X P) (hQ : Transverse X Q) :
    Transverse X (join P Q hs ht h) := by
  intro st hst
  rw [cross_join hs ht h X hp hq hx] at hst
  have hpm : p ∈ cross X P := by rw [hp]; rfl
  have hqm : q ∈ cross X Q := by rw [hq]; rfl
  rcases hst with hm | hm
  · split_ifs at hm with hlt
    · rw [mem_singleton_iff] at hm; subst hm
      obtain ⟨c1, c2, c3⟩ := hP _ hpm
      refine ⟨c1, ?_, by rwa [deriv_join_lt hs ht h hlt]⟩
      simp only [join, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Finset.mem_image, not_or]
      exact ⟨hlt.ne, fun hc => c2 hc.1, fun hc => absurd hc.2 (by linarith)⟩
    · exact absurd hm (notMem_empty _)
  · split_ifs at hm with hlt
    · rw [mem_singleton_iff] at hm; subst hm
      obtain ⟨c1, c2, c3⟩ := hQ _ hqm
      refine ⟨c1, ?_, ?_⟩
      · simp only [join, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          Finset.mem_image, not_or]
        refine ⟨by linarith, fun hc => absurd hc.2 (by linarith), ?_⟩
        rintro ⟨⟨c, hc, hce⟩, -⟩
        have : c = q.2 := by linarith
        exact c2 (this ▸ hc)
      · simp only
        rwa [deriv_join_gt hs ht h (by linarith), show q.2 + (s - t) + (t - s) = q.2 by ring]
    · exact absurd hm (notMem_empty _)

end Join

/-- Three arcs, each two crossing once, at `p i j` (`i < j`, parameters on `i`, then on `j`),
no three through one point. -/
structure Three (K : Set (ℝ × ℝ)) where
  A : Fin 3 → Arc K
  apart : ∀ i j, i ≠ j → EndsApart (A i) (A j)
  transverse : ∀ i j, i ≠ j → Transverse (A i) (A j)
  p : Fin 3 → Fin 3 → ℝ × ℝ
  single : ∀ i j, i < j → cross (A i) (A j) = {p i j}
  no_triple : ∀ i j k, i < j → k ≠ i → k ≠ j → (A i).f (p i j).1 ∉ (A k).trace

namespace Three

variable (T : Three K)

/-- The sign at the crossing of arcs `i < j`. -/
noncomputable def σ (i j : Fin 3) : ℤ := sgn (T.A i) (T.A j) (T.p i j)

/-- Along each arc: arc `0` meets `p 0 1` before `p 0 2`, arc `1` meets `p 0 1` before `p 1 2`,
arc `2` meets `p 0 2` before `p 1 2`. -/
def order : Fin 3 → Prop
  | 0 => (T.p 0 1).1 < (T.p 0 2).1
  | 1 => (T.p 0 1).2 < (T.p 1 2).1
  | 2 => (T.p 0 2).2 < (T.p 1 2).2

theorem σ_eq (hL : CountLaw K) (T' : Three K) (hE : ∀ i, (T.A i).SameEnds (T'.A i))
    (i j : Fin 3) (hij : i < j) : T.σ i j = T'.σ i j :=
  sgn_single_eq hL (T.transverse i j hij.ne) (T'.transverse i j hij.ne) (T.apart i j hij.ne)
    (hE i) (hE j)
    (T.single i j hij) (T'.single i j hij)

theorem mem (i j : Fin 3) (hij : i < j) : T.p i j ∈ cross (T.A i) (T.A j) := by
  rw [T.single i j hij]; rfl

theorem σ_mem (i j : Fin 3) (hij : i < j) : T.σ i j = 1 ∨ T.σ i j = -1 :=
  sgn_mem (T.transverse i j hij.ne) (T.mem i j hij)

theorem single_swap (i j : Fin 3) (hij : i < j) :
    cross (T.A j) (T.A i) = {(T.p i j).swap} := by
  rw [cross_swap, T.single i j hij, image_singleton]

/-- Arc `i` up to its crossing with arc `j`, then arc `j`. -/
noncomputable def J (i j : Fin 3) (hij : i < j) : Arc K :=
  join (T.A i) (T.A j) (mem_Ioo_of_cross (T.apart i j hij.ne) (T.mem i j hij)).1
    (mem_Ioo_of_cross (T.apart i j hij.ne) (T.mem i j hij)).2 (T.mem i j hij).2.2

theorem J_src (i j : Fin 3) (hij : i < j) : (T.J i j hij).src = (T.A i).src := join_src ..

theorem J_tgt (i j : Fin 3) (hij : i < j) : (T.J i j hij).tgt = (T.A j).tgt := join_tgt ..

theorem apart_J (i j k : Fin 3) (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) :
    EndsApart (T.A k) (T.J i j hij) := by
  have h1 := T.apart k i hki
  have h2 := T.apart k j hkj
  unfold EndsApart at *
  rw [T.J_src, T.J_tgt]
  rw [Set.disjoint_left] at *
  rintro x hx (rfl | rfl)
  · exact h1 hx (Or.inl rfl)
  · exact h2 hx (Or.inr rfl)

theorem J_sameEnds (T' : Three K) (hE : ∀ i, (T.A i).SameEnds (T'.A i)) (i j : Fin 3)
    (hij : i < j) : (T.J i j hij).SameEnds (T'.J i j hij) := by
  unfold Arc.SameEnds
  rw [T.J_src, T.J_tgt, T'.J_src, T'.J_tgt]
  exact ⟨(hE i).1, (hE j).2⟩

/-- Arc `0` against arcs `1`, `2` joined at their crossing. -/
theorem count_J12 : count (T.A 0) (T.J 1 2 (by decide)) =
    (if (T.p 0 1).2 < (T.p 1 2).1 then T.σ 0 1 else 0) +
      (if (T.p 1 2).2 < (T.p 0 2).2 then T.σ 0 2 else 0) :=
  count_join _ _ _ _ (T.single 0 1 (by decide)) (T.single 0 2 (by decide))
    (T.no_triple 1 2 0 (by decide) (by decide) (by decide))

theorem transverse_J12 : Transverse (T.A 0) (T.J 1 2 (by decide)) :=
  transverse_join _ _ _ _ (T.single 0 1 (by decide)) (T.single 0 2 (by decide))
    (T.no_triple 1 2 0 (by decide) (by decide) (by decide)) (T.transverse 0 1 (by decide))
    (T.transverse 0 2 (by decide))

/-- Arc `2` against arcs `0`, `1` joined at their crossing. -/
theorem count_J01 : count (T.A 2) (T.J 0 1 (by decide)) =
    (if (T.p 0 2).1 < (T.p 0 1).1 then - T.σ 0 2 else 0) +
      (if (T.p 0 1).2 < (T.p 1 2).1 then - T.σ 1 2 else 0) := by
  rw [J, count_join _ _ _ _ (T.single_swap 0 2 (by decide)) (T.single_swap 1 2 (by decide))
    (T.no_triple 0 1 2 (by decide) (by decide) (by decide))]
  simp only [Prod.snd_swap, sgn_swap, σ]

theorem transverse_J01 : Transverse (T.A 2) (T.J 0 1 (by decide)) :=
  transverse_join _ _ _ _ (T.single_swap 0 2 (by decide)) (T.single_swap 1 2 (by decide))
    (T.no_triple 0 1 2 (by decide) (by decide) (by decide)) (T.transverse 2 0 (by decide))
    (T.transverse 2 1 (by decide))

theorem ne_02 : (T.p 0 2).2 ≠ (T.p 1 2).2 := by
  intro he
  apply T.no_triple 1 2 0 (by decide) (by decide) (by decide)
  have h1 := (T.mem 1 2 (by decide)).2.2
  have h2 := (T.mem 0 2 (by decide)).2.2
  exact ⟨(T.p 0 2).1, (T.mem 0 2 (by decide)).1, by rw [h1, h2, he]⟩

theorem ne_01 : (T.p 0 1).1 ≠ (T.p 0 2).1 := by
  intro he
  apply T.no_triple 0 1 2 (by decide) (by decide) (by decide)
  have h2 := (T.mem 0 2 (by decide)).2.2
  exact ⟨(T.p 0 2).2, (T.mem 0 2 (by decide)).2.1, by rw [he, h2]⟩

end Three

theorem neg_mem_units {x : ℤ} (h : x = 1 ∨ x = -1) : -x = 1 ∨ -x = -1 := by omega

theorem ite_cases {α β α' β' : Prop} [Decidable α] [Decidable β] [Decidable α']
    [Decidable β'] {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (h : (if α then x else 0) + (if β then y else 0) =
      (if α' then x else 0) + (if β' then y else 0)) : (α ↔ α') ↔ (β ↔ β') := by
  by_cases a : α <;> by_cases b : β <;> by_cases a' : α' <;> by_cases b' : β' <;>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

theorem prop_cases {a b c a' b' c' β β' γ γ' : Prop} (h1 : (b ↔ b') ↔ (β ↔ β'))
    (h2 : (γ ↔ γ') ↔ (b ↔ b')) (hβ : β ↔ ¬c) (hβ' : β' ↔ ¬c') (hγ : γ ↔ ¬a)
    (hγ' : γ' ↔ ¬a') :
    ((a ↔ a') ∧ (b ↔ b') ∧ (c ↔ c')) ∨ ((a ↔ ¬a') ∧ (b ↔ ¬b') ∧ (c ↔ ¬c')) := by
  rw [hβ, hβ'] at h1; rw [hγ, hγ'] at h2
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases ha' : a' <;>
    by_cases hb' : b' <;> by_cases hc' : c' <;> simp_all

/-- For fixed ends there are two arrangements, related by reversing all three orders. -/
theorem three_arcs_two (hL : CountLaw K) (T T' : Three K)
    (hE : ∀ i, (T.A i).SameEnds (T'.A i)) :
    (∀ i, T.order i ↔ T'.order i) ∨ (∀ i, T.order i ↔ ¬ T'.order i) := by
  have e01 := T.σ_eq hL T' hE 0 1 (by decide)
  have e02 := T.σ_eq hL T' hE 0 2 (by decide)
  have e12 := T.σ_eq hL T' hE 1 2 (by decide)
  have E1 := hL _ _ _ _ T.transverse_J12 T'.transverse_J12
    (T.apart_J 1 2 0 (by decide) (by decide) (by decide)) (hE 0)
    (T.J_sameEnds T' hE 1 2 (by decide))
  rw [T.count_J12, T'.count_J12, e01, e02] at E1
  have E2 := hL _ _ _ _ T.transverse_J01 T'.transverse_J01
    (T.apart_J 0 1 2 (by decide) (by decide) (by decide)) (hE 2)
    (T.J_sameEnds T' hE 0 1 (by decide))
  rw [T.count_J01, T'.count_J01, e02, e12] at E2
  have h1 := ite_cases (T'.σ_mem 0 1 (by decide)) (T'.σ_mem 0 2 (by decide)) E1
  have h2 := ite_cases (neg_mem_units (T'.σ_mem 0 2 (by decide)))
    (neg_mem_units (T'.σ_mem 1 2 (by decide))) E2
  have key := prop_cases (a := T.order 0) (b := T.order 1) (c := T.order 2)
    (a' := T'.order 0) (b' := T'.order 1) (c' := T'.order 2) h1 h2
    (by show _ ↔ ¬ ((T.p 0 2).2 < (T.p 1 2).2); rw [not_lt]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h T.ne_02.symm⟩)
    (by show _ ↔ ¬ ((T'.p 0 2).2 < (T'.p 1 2).2); rw [not_lt]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h T'.ne_02.symm⟩)
    (by show _ ↔ ¬ ((T.p 0 1).1 < (T.p 0 2).1); rw [not_lt]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h T.ne_01.symm⟩)
    (by show _ ↔ ¬ ((T'.p 0 1).1 < (T'.p 0 2).1); rw [not_lt]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h T'.ne_01.symm⟩)
  rcases key with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · left; intro i; fin_cases i
    exacts [a, b, c]
  · right; intro i; fin_cases i
    exacts [a, b, c]

end A3P

open Set unitInterval

namespace A3P

/-- The plane as `ℂ`. -/
noncomputable def toC (x : ℝ × ℝ) : ℂ := Complex.equivRealProdCLM.symm x

theorem continuous_toC : Continuous toC := Complex.equivRealProdCLM.symm.continuous

theorem toC_ne {x q : ℝ × ℝ} (h : x ≠ q) : toC (x - q) ≠ 0 := by
  intro h0
  apply h
  rw [toC, map_sub, sub_eq_zero] at h0
  exact Complex.equivRealProdCLM.symm.injective h0

variable {K : Set (ℝ × ℝ)}

/-- A loop of a closed disc contracts in the disc, keeping its ends. -/
theorem loop_contract (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) (γ : C(I, ℝ × ℝ))
    (hγ : ∀ t, γ t ∈ K) (h01 : γ 0 = γ 1) :
    ∃ H : C(I × I, ℝ × ℝ), (∀ t, H (0, t) = γ t) ∧ (∀ t, H (1, t) = γ 0) ∧
      (∀ s, H (s, 0) = γ 0) ∧ (∀ s, H (s, 1) = γ 0) ∧ ∀ x, H x ∈ K := by
  obtain ⟨e, he, hr⟩ := hK
  have hm : ∀ t, γ t ∈ range e := fun t => hr ▸ hγ t
  let g : I → Metric.closedBall (0 : ℂ) 1 := fun t => he.toHomeomorph.symm ⟨γ t, hm t⟩
  have hg : Continuous g :=
    he.toHomeomorph.symm.continuous.comp (γ.continuous.subtype_mk _)
  have hge : ∀ t, e (g t) = γ t := fun t =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨γ t, hm t⟩)
  have g01 : g 1 = g 0 := by
    simp only [g]; congr 2; exact h01.symm
  let F : I × I → Metric.closedBall (0 : ℂ) 1 := fun x =>
    ⟨(1 - (x.1 : ℝ)) • (g x.2 : ℂ) + (x.1 : ℝ) • (g 0 : ℂ),
      convex_closedBall (0 : ℂ) 1 (g x.2).2 (g 0).2 (unitInterval.one_minus_nonneg x.1)
        x.1.2.1 (sub_add_cancel 1 _)⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun x : I × I => (g x.2 : ℂ) :=
      continuous_subtype_val.comp (hg.comp continuous_snd)
    have h2 : Continuous fun x : I × I => ((x.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h2).smul h1).add (h2.smul continuous_const)
  have hF0 : ∀ t, F (0, t) = g t := fun t => by ext; simp [F]
  have hF1 : ∀ t, F (1, t) = g 0 := fun t => by ext; simp [F]
  have hFs : ∀ s, F (s, 0) = g 0 := fun s => by
    ext; simp only [F]; rw [← add_smul, sub_add_cancel, one_smul]
  refine ⟨⟨fun x => e (F x), he.continuous.comp hF⟩, fun t => ?_, fun t => ?_, fun s => ?_,
    fun s => ?_, fun x => hr ▸ mem_range_self _⟩
  · simp only [ContinuousMap.coe_mk]; rw [hF0, hge]
  · simp only [ContinuousMap.coe_mk]; rw [hF1, hge]
  · simp only [ContinuousMap.coe_mk]; rw [hFs, hge]
  · have : F (s, 1) = F (s, 0) := by simp only [F, g01]
    simp only [ContinuousMap.coe_mk]; rw [this, hFs, hge]

/-- The nonzero complex numbers, the base of `exp`. -/
abbrev Cx := {z : ℂ // z ≠ 0}

/-- A loop of a closed disc winds `0` around a point off the disc: lifts of `γ - q` through
`exp` close up. -/
theorem lift_loop_outside (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) {q : ℝ × ℝ} (hq : q ∉ K)
    (γ : C(I, ℝ × ℝ)) (hγ : ∀ t, γ t ∈ K) (h01 : γ 0 = γ 1) (Λ : C(I, ℂ))
    (hΛ : ∀ t, Complex.exp (Λ t) = toC (γ t - q)) : Λ 1 = Λ 0 := by
  obtain ⟨H, h0, h1, hs0, hs1, hK'⟩ := loop_contract hK γ hγ h01
  have ne : ∀ x, H x ≠ q := fun x h => hq (h ▸ hK' x)
  have cov := Complex.isCoveringMap_exp
  let γ' : C(I, Cx) := ⟨fun t => ⟨toC (γ t - q), toC_ne (h0 t ▸ ne (0, t))⟩,
    Continuous.subtype_mk (continuous_toC.comp (γ.continuous.sub continuous_const)) _⟩
  let c : C(I, Cx) := ContinuousMap.const I (γ' 0)
  have hrel : γ'.HomotopicRel c {0, 1} := ⟨{
    toFun := fun x => ⟨toC (H x - q), toC_ne (ne x)⟩
    continuous_toFun :=
      Continuous.subtype_mk (continuous_toC.comp (H.continuous.sub continuous_const)) _
    map_zero_left := fun t => by ext; simp [γ', h0]
    map_one_left := fun t => by ext; simp [c, γ', h1]
    prop' := fun s x hx => by
      rcases hx with rfl | rfl
      · ext; simp [γ', hs0]
      · ext; simp [γ', hs1, h01] }⟩
  have e0 : γ' 0 = (⟨Complex.exp (Λ 0), Complex.exp_ne_zero _⟩ : Cx) :=
    Subtype.ext (hΛ 0).symm
  have hl := cov.liftPath_apply_one_eq_of_homotopicRel hrel (Λ 0) e0 e0
  have hΛeq : Λ = cov.liftPath γ' (Λ 0) e0 :=
    (cov.eq_liftPath_iff' e0).2 ⟨funext fun t => Subtype.ext (hΛ t), rfl⟩
  have hc : cov.liftPath c (Λ 0) e0 = ContinuousMap.const I (Λ 0) := cov.liftPath_const e0
  have h1' : Λ 1 = cov.liftPath γ' (Λ 0) e0 1 := congrArg (fun f : C(I, ℂ) => f 1) hΛeq
  rw [h1', hl, hc]
  rfl

/-- A loop of a closed disc winds `0` around a rim point it misses. -/
theorem lift_loop_frontier (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) {p : ℝ × ℝ}
    (hp : p ∈ frontier K) (γ : C(I, ℝ × ℝ)) (hγ : ∀ t, γ t ∈ K) (hγp : ∀ t, γ t ≠ p)
    (h01 : γ 0 = γ 1) (Λ : C(I, ℂ)) (hΛ : ∀ t, Complex.exp (Λ t) = toC (γ t - p)) :
    Λ 1 = Λ 0 := by
  have hc : Continuous fun t => ‖toC (γ t - p)‖ :=
    (continuous_toC.comp (γ.continuous.sub continuous_const)).norm
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  set m := ‖toC (γ t₀ - p)‖
  have hm : 0 < m := norm_pos_iff.2 (toC_ne (hγp t₀))
  have hmin : ∀ t, m ≤ ‖toC (γ t - p)‖ := fun t => ht₀ (mem_univ t)
  have hpc : p ∈ closure Kᶜ := by
    rw [← frontier_compl] at hp; exact frontier_subset_closure hp
  have hnhds : {x : ℝ × ℝ | ‖toC (x - p)‖ < m} ∈ nhds p := by
    refine IsOpen.mem_nhds ?_ (by show ‖toC (p - p)‖ < m; rwa [sub_self, toC, map_zero, norm_zero])
    exact isOpen_lt ((continuous_toC.comp (continuous_id.sub continuous_const)).norm)
      continuous_const
  obtain ⟨q, hqm, hqK⟩ := mem_closure_iff_nhds.1 hpc _ hnhds
  have hqm' : ‖toC (q - p)‖ < m := hqm
  let ρ : I → ℂ := fun t => toC (γ t - q) / toC (γ t - p)
  have hρ : ∀ t, ρ t = 1 - toC (q - p) / toC (γ t - p) := fun t => by
    have := toC_ne (hγp t)
    simp only [ρ]
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq this, toC, toC, toC, ← map_add]
    congr 1; abel
  have hre : ∀ t, 0 < (ρ t).re := fun t => by
    rw [hρ, Complex.sub_re, Complex.one_re, sub_pos]
    refine lt_of_le_of_lt (Complex.re_le_norm _) ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 (toC_ne (hγp t)))]
    exact lt_of_lt_of_le hqm' (hmin t)
  have hρc : Continuous ρ :=
    (continuous_toC.comp (γ.continuous.sub continuous_const)).div
      (continuous_toC.comp (γ.continuous.sub continuous_const)) fun t => toC_ne (hγp t)
  let Λq : C(I, ℂ) := ⟨fun t => Λ t + Complex.log (ρ t), Λ.continuous.add
    (continuous_iff_continuousAt.2 fun t =>
      (continuousAt_clog (Complex.mem_slitPlane_iff.2 (Or.inl (hre t)))).comp
        hρc.continuousAt)⟩
  have hq : q ∉ K := hqK
  have hΛq : ∀ t, Complex.exp (Λq t) = toC (γ t - q) := fun t => by
    have hne : ρ t ≠ 0 := fun h0 => by simpa [h0] using hre t
    simp only [Λq, ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_log hne, hΛ, ρ]
    exact mul_div_cancel₀ _ (toC_ne (hγp t))
  have := lift_loop_outside hK hq γ hγ h01 Λq hΛq
  simp only [Λq, ContinuousMap.coe_mk, ρ, h01] at this
  exact add_right_cancel this

/-- Two paths of a closed disc with the same ends, missing a rim point `p`, turn around `p` by
the same angle: lifts of `γᵢ - p` through `exp` have the same increment. -/
theorem lift_paths_frontier (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) {p u v : ℝ × ℝ}
    (hp : p ∈ frontier K) (γ₀ γ₁ : Path u v) (hγ₀ : ∀ t, γ₀ t ∈ K) (hγ₁ : ∀ t, γ₁ t ∈ K)
    (hp₀ : ∀ t, γ₀ t ≠ p) (hp₁ : ∀ t, γ₁ t ≠ p) (Λ₀ Λ₁ : C(I, ℂ))
    (h₀ : ∀ t, Complex.exp (Λ₀ t) = toC (γ₀ t - p))
    (h₁ : ∀ t, Complex.exp (Λ₁ t) = toC (γ₁ t - p)) :
    Λ₀ 1 - Λ₀ 0 = Λ₁ 1 - Λ₁ 0 := by
  set c := Λ₀ 1 - Λ₁ 1
  let L₀ : Path (Λ₀ 0) (Λ₀ 1) := ⟨Λ₀, rfl, rfl⟩
  let L₁ : Path (Λ₁ 0 + c) (Λ₀ 1) :=
    ⟨⟨fun t => Λ₁ t + c, Λ₁.continuous.add continuous_const⟩, rfl, by simp [c]⟩
  let γ := γ₀.trans γ₁.symm
  let L := L₀.trans L₁.symm
  have hexp : Complex.exp c = toC (v - p) / toC (v - p) := by
    have e0 := h₀ 1; have e1 := h₁ 1
    simp only [Path.target] at e0 e1
    rw [Complex.exp_sub, e0, e1]
  have hv : toC (v - p) ≠ 0 := toC_ne (by simpa using hp₀ 1)
  have hL : ∀ t, Complex.exp (L t) = toC (γ t - p) := fun t => by
    simp only [L, γ, Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact h₀ _
    · show Complex.exp (Λ₁ _ + c) = _
      rw [Complex.exp_add, h₁, hexp, div_self hv, mul_one]
      rfl
  have := lift_loop_frontier hK hp γ.toContinuousMap
    (fun t => by
      simp only [Path.coe_toContinuousMap, γ, Path.trans_apply, Path.symm_apply]
      split_ifs <;> simp [hγ₀, hγ₁])
    (fun t => by
      simp only [Path.coe_toContinuousMap, γ, Path.trans_apply, Path.symm_apply]
      split_ifs <;> simp [hp₀, hp₁])
    (by simp) L.toContinuousMap hL
  simp only [Path.coe_toContinuousMap, Path.target, Path.source] at this
  simp only [c] at this
  linear_combination this

/-- Two lifts through `exp` of the same path have the same increment. -/
theorem lift_incr_eq (Λ Λ' : C(I, ℂ)) (h : ∀ t, Complex.exp (Λ t) = Complex.exp (Λ' t)) :
    Λ 1 - Λ 0 = Λ' 1 - Λ' 0 := by
  have cov := Complex.isCoveringMap_exp
  let g : C(I, Cx) := ⟨fun t => ⟨Complex.exp (Λ t), Complex.exp_ne_zero _⟩,
    Continuous.subtype_mk (Complex.continuous_exp.comp Λ.continuous) _⟩
  let Λ'' : C(I, ℂ) := ⟨fun t => Λ' t + (Λ 0 - Λ' 0), Λ'.continuous.add continuous_const⟩
  have e0 : g 0 = (⟨Complex.exp (Λ 0), Complex.exp_ne_zero _⟩ : Cx) := rfl
  have h1 : Λ = cov.liftPath g (Λ 0) e0 :=
    (cov.eq_liftPath_iff' e0).2 ⟨rfl, rfl⟩
  have h2 : Λ'' = cov.liftPath g (Λ 0) e0 := by
    refine (cov.eq_liftPath_iff' e0).2 ⟨funext fun t => Subtype.ext ?_, by simp [Λ'']⟩
    simp only [Function.comp_apply, ContinuousMap.coe_mk, Λ'', g, Complex.exp_add,
      Complex.exp_sub, h]
    field_simp [Complex.exp_ne_zero]
  have h3 := h1.trans h2.symm
  have a1 : Λ 1 = Λ' 1 + (Λ 0 - Λ' 0) := congrArg (fun f : C(I, ℂ) => f 1) h3
  rw [a1]; ring

/-- `α e^{iθ} + β e^{-iθ}` with `‖β‖ < ‖α‖` winds once around `0`. -/
theorem lift_two_terms {α β : ℂ} (h : ‖β‖ < ‖α‖) (Λ : C(I, ℂ))
    (hΛ : ∀ t : I, Complex.exp (Λ t) = α * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) +
      β * Complex.exp (-(2 * Real.pi * Complex.I * (t : ℝ)))) :
    Λ 1 - Λ 0 = 2 * Real.pi * Complex.I := by
  have hα : α ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (norm_nonneg _) h)
  let w : I → ℂ := fun t => β / α * Complex.exp (((-4 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  have hw : ∀ t, ‖w t‖ < 1 := fun t => by
    simp only [w, norm_mul, norm_div, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (div_lt_one (norm_pos_iff.2 hα)).2 h
  have hre : ∀ t, 0 < (1 + w t).re := fun t => by
    rw [Complex.add_re, Complex.one_re]
    have := Complex.re_le_norm (-(w t))
    rw [Complex.neg_re, norm_neg] at this
    linarith [hw t]
  have hwc : Continuous w := by fun_prop
  let Λ' : C(I, ℂ) := ⟨fun t => Complex.log α + 2 * Real.pi * Complex.I * (t : ℝ) +
      Complex.log (1 + w t), by
    refine (continuous_const.add (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_subtype_val))).add ?_
    exact continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (g := Complex.log) (f := fun t => 1 + w t)
        (continuousAt_clog (Complex.mem_slitPlane_iff.2 (Or.inl (hre t))))
        (continuous_const.add hwc).continuousAt⟩
  have hΛ' : ∀ t, Complex.exp (Λ t) = Complex.exp (Λ' t) := fun t => by
    have hne : 1 + w t ≠ 0 := fun h0 => by simpa [h0] using hre t
    simp only [Λ', ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_log hα,
      Complex.exp_log hne, hΛ, w]
    have e : Complex.exp (-(2 * Real.pi * Complex.I * (t : ℝ))) =
        Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) *
          Complex.exp (((-4 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [e]; field_simp
  rw [lift_incr_eq Λ Λ' hΛ']
  simp only [Λ', ContinuousMap.coe_mk, w, Set.Icc.coe_one, Set.Icc.coe_zero,
    Complex.ofReal_one, Complex.ofReal_zero, mul_zero, mul_one]
  have : Complex.exp (((-4 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨-2, by push_cast; ring⟩
  rw [this, zero_mul, Complex.exp_zero]; ring

/-- `α e^{iθ} + β e^{-iθ}` with `‖α‖ < ‖β‖` winds once around `0`, clockwise. -/
theorem lift_two_terms' {α β : ℂ} (h : ‖α‖ < ‖β‖) (Λ : C(I, ℂ))
    (hΛ : ∀ t : I, Complex.exp (Λ t) = α * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) +
      β * Complex.exp (-(2 * Real.pi * Complex.I * (t : ℝ)))) :
    Λ 1 - Λ 0 = -(2 * Real.pi * Complex.I) := by
  let Λr : C(I, ℂ) := ⟨fun t => Λ (σ t), Λ.continuous.comp continuous_symm⟩
  have hr : ∀ t : I, Complex.exp (Λr t) =
      β * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) +
        α * Complex.exp (-(2 * Real.pi * Complex.I * (t : ℝ))) := fun t => by
    have e2 : Complex.exp (2 * Real.pi * Complex.I) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨1, by push_cast; ring⟩
    simp only [Λr, ContinuousMap.coe_mk, hΛ, coe_symm_eq, Complex.ofReal_sub,
      Complex.ofReal_one]
    have a : 2 * Real.pi * Complex.I * (1 - (t : ℝ)) =
        2 * Real.pi * Complex.I + -(2 * Real.pi * Complex.I * (t : ℝ)) := by ring
    have b : -(2 * Real.pi * Complex.I * (1 - (t : ℝ))) =
        -(2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I * (t : ℝ) := by ring
    have e2' : Complex.exp (-(2 * Real.pi * Complex.I)) = 1 := by
      rw [Complex.exp_neg, e2, inv_one]
    rw [b, a, Complex.exp_add, Complex.exp_add, e2, e2']
    ring
  have := lift_two_terms h Λr hr
  simp only [Λr, ContinuousMap.coe_mk, symm_one, symm_zero] at this
  linear_combination -this

theorem toC_eq (x : ℝ × ℝ) : toC x = x.1 + x.2 * Complex.I :=
  Complex.equivRealProdCLM_symm_apply x

theorem toC_circle (u v : ℝ × ℝ) (θ : ℝ) :
    toC (Real.cos θ • u + Real.sin θ • v) =
      (toC u - Complex.I * toC v) / 2 * Complex.exp (θ * Complex.I) +
        (toC u + Complex.I * toC v) / 2 * Complex.exp (-(θ * Complex.I)) := by
  rw [toC_eq, toC_eq u, toC_eq v]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [Complex.cos, Complex.sin, neg_mul]
  ring_nf

theorem normSq_sub (u v : ℝ × ℝ) :
    ‖(toC u - Complex.I * toC v) / 2‖ ^ 2 - ‖(toC u + Complex.I * toC v) / 2‖ ^ 2 =
      u.1 * v.2 - u.2 * v.1 := by
  rw [toC_eq, toC_eq]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.div_re,
    Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  norm_num
  ring

/-- The image of the circle under the linear map `(x, y) ↦ x • u + y • v` winds around `0` by
the sign of `det (u, v)`. -/
theorem lift_linear_circle {u v : ℝ × ℝ} (hd : u.1 * v.2 - u.2 * v.1 ≠ 0) (Λ : C(I, ℂ))
    (hΛ : ∀ t : I, Complex.exp (Λ t) = toC (Real.cos (2 * Real.pi * t) • u +
      Real.sin (2 * Real.pi * t) • v)) :
    Λ 1 - Λ 0 = 2 * Real.pi * Complex.I * (SignType.sign (u.1 * v.2 - u.2 * v.1) : ℤ) := by
  have h' : ∀ t : I, Complex.exp (Λ t) =
      (toC u - Complex.I * toC v) / 2 * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) +
        (toC u + Complex.I * toC v) / 2 * Complex.exp (-(2 * Real.pi * Complex.I * (t : ℝ))) :=
    fun t => by
      rw [hΛ, toC_circle]; push_cast; ring_nf
  have hn := normSq_sub u v
  rcases lt_or_gt_of_ne hd with hl | hl
  · rw [sign_neg hl, lift_two_terms' _ Λ h']
    · simp
    · have : ‖(toC u - Complex.I * toC v) / 2‖ ^ 2 < ‖(toC u + Complex.I * toC v) / 2‖ ^ 2 := by
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
  · rw [sign_pos hl, lift_two_terms _ Λ h']
    · simp
    · have : ‖(toC u + Complex.I * toC v) / 2‖ ^ 2 < ‖(toC u - Complex.I * toC v) / 2‖ ^ 2 := by
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this

theorem toC_sub (x y : ℝ × ℝ) : toC (x - y) = toC x - toC y := map_sub _ _ _

theorem norm_toC_le (x : ℝ × ℝ) : ‖toC x‖ ≤ 2 * ‖x‖ := by
  have h := Complex.norm_le_abs_re_add_abs_im (toC x)
  rw [toC_eq] at h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero,
    add_zero, zero_add] at h
  rw [toC_eq]
  linarith [norm_fst_le x, norm_snd_le x, Real.norm_eq_abs x.1, Real.norm_eq_abs x.2]

theorem le_norm_toC (x : ℝ × ℝ) : ‖x‖ ≤ ‖toC x‖ := by
  have h1 := Complex.abs_re_le_norm (toC x)
  have h2 := Complex.abs_im_le_norm (toC x)
  rw [toC_eq] at h1 h2 ⊢
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero,
    add_zero, zero_add] at h1 h2
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le h1 h2

/-- A point of the circle of radius `r`. -/
noncomputable def circ (r : ℝ) (t : ℝ) : ℝ × ℝ :=
  (r * Real.cos (2 * Real.pi * t), r * Real.sin (2 * Real.pi * t))

theorem circ_ne {r : ℝ} (hr : 0 < r) (t : ℝ) : circ r t ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [circ, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, hr.ne', false_or] at h1 h2
  have := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  rw [h1, h2] at this; norm_num at this

theorem norm_circ_le {r : ℝ} (hr : 0 < r) (t : ℝ) : ‖circ r t‖ ≤ r := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, circ, abs_mul, abs_mul,
    abs_of_pos hr]
  exact max_le (mul_le_of_le_one_right hr.le (Real.abs_cos_le_one _))
    (mul_le_of_le_one_right hr.le (Real.abs_sin_le_one _))

/-- Near a zero `z₀` with invertible derivative `L`, a C¹ map winds around `0` on small circles
by the sign of `det L`. -/
theorem lift_small_circle {F : ℝ × ℝ → ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ} {z₀ : ℝ × ℝ}
    (hFc : Continuous F) (hF : HasFDerivAt F L z₀) (h0 : F z₀ = 0) {c : ℝ} (hc : 0 < c)
    (hL : ∀ h, c * ‖h‖ ≤ ‖L h‖)
    (hd : (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 ≠ 0) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → ∀ Λ : C(I, ℂ),
      (∀ t : I, Complex.exp (Λ t) = toC (F (z₀ + circ r t))) →
      Λ 1 - Λ 0 = 2 * Real.pi * Complex.I *
        (SignType.sign ((L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) : ℤ) := by
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hF).def (show 0 < c / 4 by positivity)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 ho
  refine ⟨δ, hδ, fun r hr hrδ Λ hΛ => ?_⟩
  have hlt : ∀ t : I, ‖toC (F (z₀ + circ r t) - L (circ r t))‖ < ‖toC (L (circ r t))‖ :=
    fun t => by
      have hn : 0 < ‖circ r t‖ := norm_pos_iff.2 (circ_ne hr t)
      have h1 := hδ' (show dist (circ r t) 0 < δ by
        rw [dist_zero_right]; exact lt_of_le_of_lt (norm_circ_le hr t) hrδ)
      rw [h0, sub_zero] at h1
      calc ‖toC (F (z₀ + circ r t) - L (circ r t))‖
          ≤ 2 * ‖F (z₀ + circ r t) - L (circ r t)‖ := norm_toC_le _
        _ ≤ 2 * (c / 4 * ‖circ r t‖) := by linarith
        _ < c * ‖circ r t‖ := by nlinarith
        _ ≤ ‖L (circ r t)‖ := hL _
        _ ≤ ‖toC (L (circ r t))‖ := le_norm_toC _
  have hLne : ∀ t : I, toC (L (circ r t)) ≠ 0 := fun t h => by
    have := hlt t; rw [h, norm_zero] at this; exact absurd this (not_lt.2 (norm_nonneg _))
  let ρ : I → ℂ := fun t => toC (F (z₀ + circ r t)) / toC (L (circ r t))
  have hρ : ∀ t, ρ t = 1 + toC (F (z₀ + circ r t) - L (circ r t)) / toC (L (circ r t)) :=
    fun t => by
      simp only [ρ]
      rw [toC_sub, sub_div, div_self (hLne t)]
      ring
  have hre : ∀ t, 0 < (ρ t).re := fun t => by
    rw [hρ, Complex.add_re, Complex.one_re]
    have := Complex.re_le_norm (-(toC (F (z₀ + circ r t) - L (circ r t)) /
      toC (L (circ r t))))
    rw [Complex.neg_re, norm_neg, norm_div] at this
    have h2 : ‖toC (F (z₀ + circ r t) - L (circ r t))‖ / ‖toC (L (circ r t))‖ < 1 :=
      (div_lt_one (norm_pos_iff.2 (hLne t))).2 (hlt t)
    linarith
  have hcirc : Continuous fun t : I => circ r t := by unfold circ; fun_prop
  have hρc : Continuous ρ := by
    refine Continuous.div ?_ ?_ hLne
    · exact continuous_toC.comp (hFc.comp (continuous_const.add hcirc))
    · exact continuous_toC.comp (L.continuous.comp hcirc)
  let Λ' : C(I, ℂ) := ⟨fun t => Λ t - Complex.log (ρ t), Λ.continuous.sub
    (continuous_iff_continuousAt.2 fun t =>
      (continuousAt_clog (Complex.mem_slitPlane_iff.2 (Or.inl (hre t)))).comp
        hρc.continuousAt)⟩
  have hΛ' : ∀ t : I, Complex.exp (Λ' t) = toC (Real.cos (2 * Real.pi * t) •
      (r • L (1, 0)) + Real.sin (2 * Real.pi * t) • (r • L (0, 1))) := fun t => by
    have hne : ρ t ≠ 0 := fun h => by simpa [h] using hre t
    have hc' : circ r t = (r * Real.cos (2 * Real.pi * t)) • ((1 : ℝ), (0 : ℝ)) +
        (r * Real.sin (2 * Real.pi * t)) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [circ]
    have hLc : L (circ r t) = Real.cos (2 * Real.pi * t) • (r • L (1, 0)) +
        Real.sin (2 * Real.pi * t) • (r • L (0, 1)) := by
      rw [hc', map_add, map_smul, map_smul, smul_smul, smul_smul, mul_comm r, mul_comm r]
    simp only [Λ', ContinuousMap.coe_mk, Complex.exp_sub, Complex.exp_log hne, hΛ, ρ]
    have hFne : toC (F (z₀ + circ r t)) ≠ 0 := fun h => hne (by simp only [ρ, h, zero_div])
    rw [← hLc]; field_simp [hLne t, hFne]
  have key := lift_linear_circle (u := r • L (1, 0)) (v := r • L (0, 1)) ?_ Λ' hΛ'
  · have e : (r • L (1, 0)).1 * (r • L (0, 1)).2 - (r • L (1, 0)).2 * (r • L (0, 1)).1 =
        r ^ 2 * ((L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e, sign_mul, sign_pos (by positivity), one_mul] at key
    have hρ01 : ρ 1 = ρ 0 := by
      simp only [ρ, circ, Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero,
        Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    simp only [Λ', ContinuousMap.coe_mk, hρ01] at key
    linear_combination key
  · have e : (r • L (1, 0)).1 * (r • L (0, 1)).2 - (r • L (1, 0)).2 * (r • L (0, 1)).1 =
        r ^ 2 * ((L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]; exact mul_ne_zero (by positivity) hd

end A3P

end

section

open Set Function unitInterval

namespace A3P

/-- The affine parametrization of `[x, y]` by the unit interval. -/
def aff (x y : ℝ) (u : I) : ℝ := x + u * (y - x)

theorem continuous_aff (x y : ℝ) : Continuous (aff x y) := by unfold aff; fun_prop

theorem aff_mem {x y : ℝ} (h : x ≤ y) (u : I) : aff x y u ∈ Icc x y := by
  unfold aff; constructor <;> nlinarith [u.2.1, u.2.2]

/-- The point of the unit interval over `u ∈ [x, y]`. -/
noncomputable def nrm (x y u : ℝ) : I := projIcc 0 1 zero_le_one ((u - x) / (y - x))

theorem continuous_nrm (x y : ℝ) : Continuous (nrm x y) :=
  continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)

theorem aff_nrm {x y u : ℝ} (hu : u ∈ Icc x y) : aff x y (nrm x y u) = u := by
  rcases eq_or_lt_of_le (hu.1.trans hu.2) with h | h
  · subst h
    have : u = x := le_antisymm hu.2 hu.1
    subst this; simp [aff]
  · have h0 : 0 ≤ (u - x) / (y - x) := div_nonneg (by linarith [hu.1]) (by linarith)
    have h1 : (u - x) / (y - x) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hu.2])
    simp only [aff, nrm, projIcc_of_mem _ ⟨h0, h1⟩]
    field_simp; ring

/-- `Λ` is a continuous logarithm of `g` on `[x, y]`. -/
def IsLift (Λ g : ℝ → ℂ) (x y : ℝ) : Prop :=
  ContinuousOn Λ (Icc x y) ∧ ∀ u ∈ Icc x y, Complex.exp (Λ u) = g u

theorem IsLift.mono {Λ g : ℝ → ℂ} {x y x' y' : ℝ} (h : IsLift Λ g x y) (hx : x ≤ x')
    (hy : y' ≤ y) : IsLift Λ g x' y' :=
  ⟨h.1.mono (Icc_subset_Icc hx hy), fun u hu => h.2 u (Icc_subset_Icc hx hy hu)⟩

theorem IsLift.incr_eq {Λ Λ' g : ℝ → ℂ} {x y : ℝ} (hxy : x ≤ y) (h : IsLift Λ g x y)
    (h' : IsLift Λ' g x y) : Λ y - Λ x = Λ' y - Λ' x := by
  have key := lift_incr_eq
    ⟨fun u => Λ (aff x y u), h.1.comp_continuous (continuous_aff x y) (aff_mem hxy)⟩
    ⟨fun u => Λ' (aff x y u), h'.1.comp_continuous (continuous_aff x y) (aff_mem hxy)⟩
    (fun u => by
      simp only [ContinuousMap.coe_mk]; rw [h.2 _ (aff_mem hxy u), h'.2 _ (aff_mem hxy u)])
  simpa [aff] using key

theorem exists_lift {g : ℝ → ℂ} {x y : ℝ} (hxy : x ≤ y) (hg : ContinuousOn g (Icc x y))
    (h0 : ∀ u ∈ Icc x y, g u ≠ 0) : ∃ Λ, IsLift Λ g x y := by
  have cov := Complex.isCoveringMap_exp
  let γ : C(I, Cx) := ⟨fun u => ⟨g (aff x y u), h0 _ (aff_mem hxy u)⟩,
    (hg.comp_continuous (continuous_aff x y) (aff_mem hxy)).subtype_mk _⟩
  have e0 : γ 0 = ⟨Complex.exp (Complex.log (γ 0).1), Complex.exp_ne_zero _⟩ :=
    Subtype.ext (Complex.exp_log (γ 0).2).symm
  let L := cov.liftPath γ _ e0
  refine ⟨fun u => L (nrm x y u), (L.continuous.comp (continuous_nrm x y)).continuousOn,
    fun u hu => ?_⟩
  have := congrArg Subtype.val (congrFun (cov.liftPath_lifts γ _ e0) (nrm x y u))
  simp only [comp_apply] at this
  rw [this]; simp [γ, aff_nrm hu]

open Classical in
/-- The increment of a continuous logarithm of `g` along `[x, y]` (`0` if there is none). -/
noncomputable def incr (g : ℝ → ℂ) (x y : ℝ) : ℂ :=
  if h : ∃ Λ, IsLift Λ g x y then h.choose y - h.choose x else 0

theorem incr_eq {Λ g : ℝ → ℂ} {x y : ℝ} (hxy : x ≤ y) (h : IsLift Λ g x y) :
    incr g x y = Λ y - Λ x := by
  have he : ∃ Λ, IsLift Λ g x y := ⟨Λ, h⟩
  rw [incr, dif_pos he]; exact he.choose_spec.incr_eq hxy h

theorem incr_split {g : ℝ → ℂ} {x m y : ℝ} (hxm : x ≤ m) (hmy : m ≤ y)
    (hg : ContinuousOn g (Icc x y)) (h0 : ∀ u ∈ Icc x y, g u ≠ 0) :
    incr g x y = incr g x m + incr g m y := by
  obtain ⟨Λ, hΛ⟩ := exists_lift (hxm.trans hmy) hg h0
  rw [incr_eq (hxm.trans hmy) hΛ, incr_eq hxm (hΛ.mono le_rfl hmy),
    incr_eq hmy (hΛ.mono hxm le_rfl)]
  ring

theorem incr_neg {g : ℝ → ℂ} {x y : ℝ} (hxy : x ≤ y) (hg : ContinuousOn g (Icc x y))
    (h0 : ∀ u ∈ Icc x y, g u ≠ 0) : incr (fun u => -g u) x y = incr g x y := by
  obtain ⟨Λ, hΛ⟩ := exists_lift hxy hg h0
  have h' : IsLift (fun u => Λ u + Real.pi * Complex.I) (fun u => -g u) x y :=
    ⟨hΛ.1.add continuousOn_const, fun u hu => by
      rw [Complex.exp_add, hΛ.2 u hu, Complex.exp_pi_mul_I]; ring⟩
  rw [incr_eq hxy h', incr_eq hxy hΛ]; ring

theorem exp_incr {g : ℝ → ℂ} {x y : ℝ} (hxy : x ≤ y) (hg : ContinuousOn g (Icc x y))
    (h0 : ∀ u ∈ Icc x y, g u ≠ 0) : Complex.exp (incr g x y) = g y / g x := by
  obtain ⟨Λ, hΛ⟩ := exists_lift hxy hg h0
  rw [incr_eq hxy hΛ, Complex.exp_sub, hΛ.2 y ⟨hxy, le_rfl⟩, hΛ.2 x ⟨le_rfl, hxy⟩]

/-- The increment of a continuous logarithm of `G` around the rectangle `[s₁, s₂] × [t₁, t₂]`,
counterclockwise, edge by edge. -/
noncomputable def wind (G : ℝ × ℝ → ℂ) (s₁ s₂ t₁ t₂ : ℝ) : ℂ :=
  incr (fun s => G (s, t₁)) s₁ s₂ + incr (fun t => G (s₂, t)) t₁ t₂ -
    incr (fun s => G (s, t₂)) s₁ s₂ - incr (fun t => G (s₁, t)) t₁ t₂

theorem wind_split_s {G : ℝ × ℝ → ℂ} (hG : Continuous G) {s₁ m s₂ t₁ t₂ : ℝ} (h1 : s₁ ≤ m)
    (h2 : m ≤ s₂) (hb : ∀ z ∈ Icc s₁ s₂ ×ˢ Icc t₁ t₁, G z ≠ 0)
    (ht : ∀ z ∈ Icc s₁ s₂ ×ˢ Icc t₂ t₂, G z ≠ 0) :
    wind G s₁ s₂ t₁ t₂ = wind G s₁ m t₁ t₂ + wind G m s₂ t₁ t₂ := by
  have c1 : Continuous fun s => G (s, t₁) := by fun_prop
  have c2 : Continuous fun s => G (s, t₂) := by fun_prop
  unfold wind
  rw [incr_split h1 h2 c1.continuousOn (fun s hs => hb _ ⟨hs, le_rfl, le_rfl⟩),
    incr_split h1 h2 c2.continuousOn (fun s hs => ht _ ⟨hs, le_rfl, le_rfl⟩)]
  ring

theorem wind_split_t {G : ℝ × ℝ → ℂ} (hG : Continuous G) {s₁ s₂ t₁ m t₂ : ℝ} (h1 : t₁ ≤ m)
    (h2 : m ≤ t₂) (hl : ∀ z ∈ Icc s₁ s₁ ×ˢ Icc t₁ t₂, G z ≠ 0)
    (hr : ∀ z ∈ Icc s₂ s₂ ×ˢ Icc t₁ t₂, G z ≠ 0) :
    wind G s₁ s₂ t₁ t₂ = wind G s₁ s₂ t₁ m + wind G s₁ s₂ m t₂ := by
  have c1 : Continuous fun t => G (s₁, t) := by fun_prop
  have c2 : Continuous fun t => G (s₂, t) := by fun_prop
  unfold wind
  rw [incr_split h1 h2 c1.continuousOn (fun t ht => hl _ ⟨⟨le_rfl, le_rfl⟩, ht⟩),
    incr_split h1 h2 c2.continuousOn (fun t ht => hr _ ⟨⟨le_rfl, le_rfl⟩, ht⟩)]
  ring

theorem exists_lift₂ {G : ℝ × ℝ → ℂ} (hG : Continuous G) {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ ≤ s₂)
    (ht : t₁ ≤ t₂) (h0 : ∀ z ∈ Icc s₁ s₂ ×ˢ Icc t₁ t₂, G z ≠ 0) :
    ∃ Λ : ℝ × ℝ → ℂ, Continuous Λ ∧
      ∀ z ∈ Icc s₁ s₂ ×ˢ Icc t₁ t₂, Complex.exp (Λ z) = G z := by
  have cov := Complex.isCoveringMap_exp
  have hm : ∀ x : I × I, (aff s₁ s₂ x.1, aff t₁ t₂ x.2) ∈ Icc s₁ s₂ ×ˢ Icc t₁ t₂ :=
    fun x => ⟨aff_mem hs x.1, aff_mem ht x.2⟩
  let H : C(I × I, Cx) := ⟨fun x => ⟨G (aff s₁ s₂ x.1, aff t₁ t₂ x.2), h0 _ (hm x)⟩, by
    refine Continuous.subtype_mk ?_ _
    exact hG.comp (((continuous_aff s₁ s₂).comp continuous_fst).prodMk
      ((continuous_aff t₁ t₂).comp continuous_snd))⟩
  let γ : C(I, Cx) := ⟨fun v => H (0, v), H.continuous.comp (continuous_const.prodMk
    continuous_id)⟩
  obtain ⟨f, hf⟩ : ∃ f : C(I, ℂ), ∀ v, H (0, v) = ⟨Complex.exp (f v), Complex.exp_ne_zero _⟩ := by
    have e0 : γ 0 = ⟨Complex.exp (Complex.log (γ 0).1), Complex.exp_ne_zero _⟩ :=
      Subtype.ext (Complex.exp_log (γ 0).2).symm
    exact ⟨cov.liftPath γ _ e0, fun v => (congrFun (cov.liftPath_lifts γ _ e0) v).symm⟩
  let Lh := cov.liftHomotopy H f hf
  refine ⟨fun z => Lh (nrm s₁ s₂ z.1, nrm t₁ t₂ z.2), ?_, fun z hz => ?_⟩
  · exact Lh.continuous.comp (((continuous_nrm s₁ s₂).comp continuous_fst).prodMk
      ((continuous_nrm t₁ t₂).comp continuous_snd))
  have := congrArg Subtype.val
    (congrFun (cov.liftHomotopy_lifts H f hf) (nrm s₁ s₂ z.1, nrm t₁ t₂ z.2))
  simp only [comp_apply] at this
  rw [this]; simp [H, aff_nrm hz.1, aff_nrm hz.2]

/-- No winding around a rectangle without zeros. -/
theorem wind_zero {G : ℝ × ℝ → ℂ} (hG : Continuous G) {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ ≤ s₂)
    (ht : t₁ ≤ t₂) (h0 : ∀ z ∈ Icc s₁ s₂ ×ˢ Icc t₁ t₂, G z ≠ 0) : wind G s₁ s₂ t₁ t₂ = 0 := by
  obtain ⟨Λ, hc, hΛ⟩ := exists_lift₂ hG hs ht h0
  have e1 : IsLift (fun s => Λ (s, t₁)) (fun s => G (s, t₁)) s₁ s₂ :=
    ⟨(hc.comp (by fun_prop)).continuousOn, fun s hs' => hΛ _ ⟨hs', le_rfl, ht⟩⟩
  have e2 : IsLift (fun t => Λ (s₂, t)) (fun t => G (s₂, t)) t₁ t₂ :=
    ⟨(hc.comp (by fun_prop)).continuousOn, fun t ht' => hΛ _ ⟨⟨hs, le_rfl⟩, ht'⟩⟩
  have e3 : IsLift (fun s => Λ (s, t₂)) (fun s => G (s, t₂)) s₁ s₂ :=
    ⟨(hc.comp (by fun_prop)).continuousOn, fun s hs' => hΛ _ ⟨hs', ht, le_rfl⟩⟩
  have e4 : IsLift (fun t => Λ (s₁, t)) (fun t => G (s₁, t)) t₁ t₂ :=
    ⟨(hc.comp (by fun_prop)).continuousOn, fun t ht' => hΛ _ ⟨⟨le_rfl, hs⟩, ht'⟩⟩
  unfold wind
  rw [incr_eq hs e1, incr_eq ht e2, incr_eq hs e3, incr_eq ht e4]
  ring

end A3P

end

section

open Set Function

namespace A3P

section Ind

open Classical

variable {G : ℝ × ℝ → ℂ} {Z : Finset (ℝ × ℝ)}

/-- The closed rectangle `[s₁, s₂] × [t₁, t₂]`. -/
def rect (s₁ s₂ t₁ t₂ : ℝ) : Set (ℝ × ℝ) := Icc s₁ s₂ ×ˢ Icc t₁ t₂

/-- `Z` holds the zeros of `G` on the rectangle, and its points there are inside. -/
def Good (G : ℝ × ℝ → ℂ) (Z : Finset (ℝ × ℝ)) (s₁ s₂ t₁ t₂ : ℝ) : Prop :=
  s₁ ≤ s₂ ∧ t₁ ≤ t₂ ∧ (∀ z ∈ rect s₁ s₂ t₁ t₂, G z = 0 → z ∈ Z) ∧
    ∀ z ∈ Z, z ∈ rect s₁ s₂ t₁ t₂ → z.1 ∈ Ioo s₁ s₂ ∧ z.2 ∈ Ioo t₁ t₂

theorem rect_mono {s₁ s₂ t₁ t₂ s₁' s₂' t₁' t₂' : ℝ} (h1 : s₁ ≤ s₁') (h2 : s₂' ≤ s₂)
    (h3 : t₁ ≤ t₁') (h4 : t₂' ≤ t₂) : rect s₁' s₂' t₁' t₂' ⊆ rect s₁ s₂ t₁ t₂ :=
  prod_mono (Icc_subset_Icc h1 h2) (Icc_subset_Icc h3 h4)

theorem Good.nz {s₁ s₂ t₁ t₂ : ℝ} (hg : Good G Z s₁ s₂ t₁ t₂) {R : Set (ℝ × ℝ)}
    (hR : R ⊆ rect s₁ s₂ t₁ t₂) (hZ : ∀ z ∈ Z, z ∉ R) : ∀ z ∈ R, G z ≠ 0 :=
  fun z hz h0 => hZ z (hg.2.2.1 z (hR hz) h0) hz

theorem Good.edges {s₁ s₂ t₁ t₂ : ℝ} (hg : Good G Z s₁ s₂ t₁ t₂) :
    (∀ z ∈ rect s₁ s₂ t₁ t₁, G z ≠ 0) ∧ (∀ z ∈ rect s₁ s₂ t₂ t₂, G z ≠ 0) ∧
      (∀ z ∈ rect s₁ s₁ t₁ t₂, G z ≠ 0) ∧ (∀ z ∈ rect s₂ s₂ t₁ t₂, G z ≠ 0) := by
  obtain ⟨hs, ht, -, hb⟩ := id hg
  refine ⟨hg.nz (rect_mono le_rfl le_rfl le_rfl ht) ?_,
    hg.nz (rect_mono le_rfl le_rfl ht le_rfl) ?_,
    hg.nz (rect_mono le_rfl hs le_rfl le_rfl) ?_, hg.nz (rect_mono hs le_rfl le_rfl le_rfl) ?_⟩ <;>
  · intro z hz hR
    have h := hb z hz (rect_mono le_rfl le_rfl le_rfl le_rfl (by
      first
      | exact rect_mono le_rfl le_rfl le_rfl ht hR
      | exact rect_mono le_rfl le_rfl ht le_rfl hR
      | exact rect_mono le_rfl hs le_rfl le_rfl hR
      | exact rect_mono hs le_rfl le_rfl le_rfl hR))
    simp only [rect, mem_prod, mem_Icc] at hR
    simp only [mem_Ioo] at h
    linarith [h.1.1, h.1.2, h.2.1, h.2.2, hR.1.1, hR.1.2, hR.2.1, hR.2.2]

theorem Good.split_s {s₁ m s₂ t₁ t₂ : ℝ} (hg : Good G Z s₁ s₂ t₁ t₂) (h1 : s₁ < m) (h2 : m < s₂)
    (hm : ∀ z ∈ Z, z.1 ≠ m) : Good G Z s₁ m t₁ t₂ ∧ Good G Z m s₂ t₁ t₂ := by
  obtain ⟨hs, ht, hz, hb⟩ := hg
  refine ⟨⟨h1.le, ht, fun z h => hz z (rect_mono le_rfl h2.le le_rfl le_rfl h), fun z hzZ h => ?_⟩,
    ⟨h2.le, ht, fun z h => hz z (rect_mono h1.le le_rfl le_rfl le_rfl h), fun z hzZ h => ?_⟩⟩
  · have e := hb z hzZ (rect_mono le_rfl h2.le le_rfl le_rfl h)
    exact ⟨⟨e.1.1, lt_of_le_of_ne h.1.2 (hm z hzZ)⟩, e.2⟩
  · have e := hb z hzZ (rect_mono h1.le le_rfl le_rfl le_rfl h)
    exact ⟨⟨lt_of_le_of_ne h.1.1 (hm z hzZ).symm, e.1.2⟩, e.2⟩

theorem Good.split_t {s₁ s₂ t₁ m t₂ : ℝ} (hg : Good G Z s₁ s₂ t₁ t₂) (h1 : t₁ < m) (h2 : m < t₂)
    (hm : ∀ z ∈ Z, z.2 ≠ m) : Good G Z s₁ s₂ t₁ m ∧ Good G Z s₁ s₂ m t₂ := by
  obtain ⟨hs, ht, hz, hb⟩ := hg
  refine ⟨⟨hs, h1.le, fun z h => hz z (rect_mono le_rfl le_rfl le_rfl h2.le h), fun z hzZ h => ?_⟩,
    ⟨hs, h2.le, fun z h => hz z (rect_mono le_rfl le_rfl h1.le le_rfl h), fun z hzZ h => ?_⟩⟩
  · have e := hb z hzZ (rect_mono le_rfl le_rfl le_rfl h2.le h)
    exact ⟨e.1, ⟨e.2.1, lt_of_le_of_ne h.2.2 (hm z hzZ)⟩⟩
  · have e := hb z hzZ (rect_mono le_rfl le_rfl h1.le le_rfl h)
    exact ⟨e.1, ⟨lt_of_le_of_ne h.2.1 (hm z hzZ).symm, e.2.2⟩⟩

theorem sum_split_s (ι : ℝ × ℝ → ℤ) {s₁ m s₂ t₁ t₂ : ℝ} (h1 : s₁ ≤ m) (h2 : m ≤ s₂)
    (hm : ∀ z ∈ Z, z.1 ≠ m) :
    ∑ z ∈ Z.filter (· ∈ rect s₁ s₂ t₁ t₂), (ι z : ℂ) =
      ∑ z ∈ Z.filter (· ∈ rect s₁ m t₁ t₂), (ι z : ℂ) +
        ∑ z ∈ Z.filter (· ∈ rect m s₂ t₁ t₂), (ι z : ℂ) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  have := hm z hz
  simp only [rect, mem_prod, mem_Icc]
  rcases lt_or_gt_of_ne this with h | h
  · by_cases a : (s₁ ≤ z.1 ∧ z.1 ≤ s₂) ∧ t₁ ≤ z.2 ∧ z.2 ≤ t₂
    · rw [if_pos a, if_pos ⟨⟨a.1.1, h.le⟩, a.2⟩, if_neg (by intro c; linarith [c.1.1])]; ring
    · rw [if_neg a, if_neg (by intro c; exact a ⟨⟨c.1.1, by linarith [c.1.2]⟩, c.2⟩),
        if_neg (by intro c; linarith [c.1.1])]; ring
  · by_cases a : (s₁ ≤ z.1 ∧ z.1 ≤ s₂) ∧ t₁ ≤ z.2 ∧ z.2 ≤ t₂
    · rw [if_pos a, if_neg (by intro c; linarith [c.1.2]), if_pos ⟨⟨h.le, a.1.2⟩, a.2⟩]; ring
    · rw [if_neg a, if_neg (by intro c; linarith [c.1.2]),
        if_neg (by intro c; exact a ⟨⟨by linarith [c.1.1], c.1.2⟩, c.2⟩)]; ring

theorem sum_split_t (ι : ℝ × ℝ → ℤ) {s₁ s₂ t₁ m t₂ : ℝ} (h1 : t₁ ≤ m) (h2 : m ≤ t₂)
    (hm : ∀ z ∈ Z, z.2 ≠ m) :
    ∑ z ∈ Z.filter (· ∈ rect s₁ s₂ t₁ t₂), (ι z : ℂ) =
      ∑ z ∈ Z.filter (· ∈ rect s₁ s₂ t₁ m), (ι z : ℂ) +
        ∑ z ∈ Z.filter (· ∈ rect s₁ s₂ m t₂), (ι z : ℂ) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  have := hm z hz
  simp only [rect, mem_prod, mem_Icc]
  rcases lt_or_gt_of_ne this with h | h
  · by_cases a : (s₁ ≤ z.1 ∧ z.1 ≤ s₂) ∧ t₁ ≤ z.2 ∧ z.2 ≤ t₂
    · rw [if_pos a, if_pos ⟨a.1, a.2.1, h.le⟩, if_neg (by intro c; linarith [c.2.1])]; ring
    · rw [if_neg a, if_neg (by intro c; exact a ⟨c.1, c.2.1, by linarith [c.2.2]⟩),
        if_neg (by intro c; linarith [c.2.1])]; ring
  · by_cases a : (s₁ ≤ z.1 ∧ z.1 ≤ s₂) ∧ t₁ ≤ z.2 ∧ z.2 ≤ t₂
    · rw [if_pos a, if_neg (by intro c; linarith [c.2.2]), if_pos ⟨a.1, h.le, a.2.2⟩]; ring
    · rw [if_neg a, if_neg (by intro c; linarith [c.2.2]),
        if_neg (by intro c; exact a ⟨c.1, by linarith [c.2.1], c.2.2⟩)]; ring

variable (ι : ℝ × ℝ → ℤ)

/-- Small squares around each point of `Z` wind by its index. -/
def LocIdx (G : ℝ × ℝ → ℂ) (Z : Finset (ℝ × ℝ)) (ι : ℝ × ℝ → ℤ) : Prop :=
  ∀ z ∈ Z, ∃ δ > 0, ∀ r, 0 < r → r < δ →
    wind G (z.1 - r) (z.1 + r) (z.2 - r) (z.2 + r) = 2 * Real.pi * Complex.I * ι z

theorem card_filter_lt {s₁ s₂ t₁ t₂ s₁' s₂' t₁' t₂' : ℝ}
    (hR : rect s₁' s₂' t₁' t₂' ⊆ rect s₁ s₂ t₁ t₂) {q : ℝ × ℝ} (hq : q ∈ Z)
    (hq1 : q ∈ rect s₁ s₂ t₁ t₂) (hq2 : q ∉ rect s₁' s₂' t₁' t₂') :
    (Z.filter (· ∈ rect s₁' s₂' t₁' t₂')).card < (Z.filter (· ∈ rect s₁ s₂ t₁ t₂)).card := by
  refine Finset.card_lt_card ⟨fun z hz => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1,
    hR (Finset.mem_filter.1 hz).2⟩, fun h => ?_⟩
  exact hq2 (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hq, hq1⟩))).2

theorem cut_s (hG : Continuous G) {n : ℕ}
    (ih : ∀ m < n, ∀ s₁ s₂ t₁ t₂, (Z.filter (· ∈ rect s₁ s₂ t₁ t₂)).card = m →
      Good G Z s₁ s₂ t₁ t₂ → wind G s₁ s₂ t₁ t₂ =
        2 * Real.pi * Complex.I * ∑ z ∈ Z.filter (· ∈ rect s₁ s₂ t₁ t₂), (ι z : ℂ))
    {s₁ s₂ t₁ t₂ : ℝ} (hn : (Z.filter (· ∈ rect s₁ s₂ t₁ t₂)).card = n)
    (hg : Good G Z s₁ s₂ t₁ t₂) {p q : ℝ × ℝ} (hp : p ∈ Z.filter (· ∈ rect s₁ s₂ t₁ t₂))
    (hq : q ∈ Z.filter (· ∈ rect s₁ s₂ t₁ t₂)) (hpq : p.1 < q.1) :
    wind G s₁ s₂ t₁ t₂ =
      2 * Real.pi * Complex.I * ∑ z ∈ Z.filter (· ∈ rect s₁ s₂ t₁ t₂), (ι z : ℂ) := by
  obtain ⟨m, hm, hmZ⟩ := (Ioo_infinite hpq).exists_notMem_finset (Z.image Prod.fst)
  have hm' : ∀ z ∈ Z, z.1 ≠ m := fun z hz he => hmZ (Finset.mem_image.2 ⟨z, hz, he⟩)
  rw [Finset.mem_filter] at hp hq
  have ep := hg.2.2.2 p hp.1 hp.2
  have eq := hg.2.2.2 q hq.1 hq.2
  have h1 : s₁ < m := by linarith [ep.1.1, hm.1]
  have h2 : m < s₂ := by linarith [eq.1.2, hm.2]
  obtain ⟨gl, gr⟩ := hg.split_s h1 h2 hm'
  obtain ⟨eb, et, -, -⟩ := hg.edges
  rw [wind_split_s hG h1.le h2.le eb et, sum_split_s ι h1.le h2.le hm', mul_add]
  have cl := card_filter_lt (rect_mono le_rfl h2.le le_rfl le_rfl) hq.1 hq.2
    (fun h => by linarith [h.1.2, hm.2])
  have cr := card_filter_lt (rect_mono h1.le le_rfl le_rfl le_rfl) hp.1 hp.2
    (fun h => by linarith [h.1.1, hm.1])
  rw [ih _ (hn ▸ cl) _ _ _ _ rfl gl, ih _ (hn ▸ cr) _ _ _ _ rfl gr]

theorem cut_t (hG : Continuous G) {n : ℕ}
    (ih : ∀ m < n, ∀ s₁ s₂ t₁ t₂, (Z.filter (· ∈ rect s₁ s₂ t₁ t₂)).card = m →
      Good G Z s₁ s₂ t₁ t₂ → wind G s₁ s₂ t₁ t₂ =
        2 * Real.pi * Complex.I * ∑ z ∈ Z.filter (· ∈ rect s₁ s₂ t₁ t₂), (ι z : ℂ))
    {s₁ s₂ t₁ t₂ : ℝ} (hn : (Z.filter (· ∈ rect s₁ s₂ t₁ t₂)).card = n)
    (hg : Good G Z s₁ s₂ t₁ t₂) {p q : ℝ × ℝ} (hp : p ∈ Z.filter (· ∈ rect s₁ s₂ t₁ t₂))
    (hq : q ∈ Z.filter (· ∈ rect s₁ s₂ t₁ t₂)) (hpq : p.2 < q.2) :
    wind G s₁ s₂ t₁ t₂ =
      2 * Real.pi * Complex.I * ∑ z ∈ Z.filter (· ∈ rect s₁ s₂ t₁ t₂), (ι z : ℂ) := by
  obtain ⟨m, hm, hmZ⟩ := (Ioo_infinite hpq).exists_notMem_finset (Z.image Prod.snd)
  have hm' : ∀ z ∈ Z, z.2 ≠ m := fun z hz he => hmZ (Finset.mem_image.2 ⟨z, hz, he⟩)
  rw [Finset.mem_filter] at hp hq
  have ep := hg.2.2.2 p hp.1 hp.2
  have eq := hg.2.2.2 q hq.1 hq.2
  have h1 : t₁ < m := by linarith [ep.2.1, hm.1]
  have h2 : m < t₂ := by linarith [eq.2.2, hm.2]
  obtain ⟨gl, gr⟩ := hg.split_t h1 h2 hm'
  obtain ⟨-, -, el, er⟩ := hg.edges
  rw [wind_split_t hG h1.le h2.le el er, sum_split_t ι h1.le h2.le hm', mul_add]
  have cl := card_filter_lt (rect_mono le_rfl le_rfl le_rfl h2.le) hq.1 hq.2
    (fun h => by linarith [h.2.2, hm.2])
  have cr := card_filter_lt (rect_mono le_rfl le_rfl h1.le le_rfl) hp.1 hp.2
    (fun h => by linarith [h.2.1, hm.1])
  rw [ih _ (hn ▸ cl) _ _ _ _ rfl gl, ih _ (hn ▸ cr) _ _ _ _ rfl gr]

/-- Try the four ways out of a rectangle. -/
local macro "side" : tactic => `(tactic| first
  | (left; linarith) | (right; left; linarith) | (right; right; left; linarith)
  | (right; right; right; linarith))

theorem wind_single (hG : Continuous G) (hloc : LocIdx G Z ι) {s₁ s₂ t₁ t₂ : ℝ}
    (hg : Good G Z s₁ s₂ t₁ t₂) {z₀ : ℝ × ℝ} (h1 : Z.filter (· ∈ rect s₁ s₂ t₁ t₂) = {z₀}) :
    wind G s₁ s₂ t₁ t₂ = 2 * Real.pi * Complex.I * ι z₀ := by
  have hz₀ : z₀ ∈ Z.filter (· ∈ rect s₁ s₂ t₁ t₂) := by
    rw [h1]; exact Finset.mem_singleton_self _
  rw [Finset.mem_filter] at hz₀
  have e := hg.2.2.2 z₀ hz₀.1 hz₀.2
  obtain ⟨δ, hδ, hloc⟩ := hloc z₀ hz₀.1
  obtain ⟨r, hr0, hrδ, c1, c2, c3, c4⟩ : ∃ r, 0 < r ∧ r < δ ∧ s₁ < z₀.1 - r ∧
      z₀.1 + r < s₂ ∧ t₁ < z₀.2 - r ∧ z₀.2 + r < t₂ := by
    set μ := min δ (min (min (z₀.1 - s₁) (s₂ - z₀.1)) (min (z₀.2 - t₁) (t₂ - z₀.2)))
    have m1 : μ ≤ δ := min_le_left _ _
    have m2 := min_le_right δ (min (min (z₀.1 - s₁) (s₂ - z₀.1)) (min (z₀.2 - t₁) (t₂ - z₀.2)))
    have m3 := min_le_left (min (z₀.1 - s₁) (s₂ - z₀.1)) (min (z₀.2 - t₁) (t₂ - z₀.2))
    have m4 := min_le_right (min (z₀.1 - s₁) (s₂ - z₀.1)) (min (z₀.2 - t₁) (t₂ - z₀.2))
    have m5 := min_le_left (z₀.1 - s₁) (s₂ - z₀.1)
    have m6 := min_le_right (z₀.1 - s₁) (s₂ - z₀.1)
    have m7 := min_le_left (z₀.2 - t₁) (t₂ - z₀.2)
    have m8 := min_le_right (z₀.2 - t₁) (t₂ - z₀.2)
    have m0 : 0 < μ :=
      lt_min hδ (lt_min (lt_min (by linarith [e.1.1]) (by linarith [e.1.2]))
        (lt_min (by linarith [e.2.1]) (by linarith [e.2.2])))
    refine ⟨μ / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hZ : ∀ z ∈ Z, z ∈ rect s₁ s₂ t₁ t₂ → z = z₀ := fun z hz hR => by
    have : z ∈ Z.filter (· ∈ rect s₁ s₂ t₁ t₂) := Finset.mem_filter.2 ⟨hz, hR⟩
    rwa [h1, Finset.mem_singleton] at this
  have nz : ∀ {a b c d : ℝ}, s₁ ≤ a → b ≤ s₂ → t₁ ≤ c → d ≤ t₂ → z₀ ∉ rect a b c d →
      ∀ z ∈ rect a b c d, G z ≠ 0 := fun ha hb hc hd hn =>
    hg.nz (rect_mono ha hb hc hd) fun z hz hR => hn (hZ z hz (rect_mono ha hb hc hd hR) ▸ hR)
  have out : ∀ {a b c d : ℝ}, (b < z₀.1 ∨ z₀.1 < a ∨ d < z₀.2 ∨ z₀.2 < c) →
      z₀ ∉ rect a b c d := fun h hR => by
    simp only [rect, mem_prod, mem_Icc] at hR
    rcases h with h | h | h | h <;> linarith [hR.1.1, hR.1.2, hR.2.1, hR.2.2]
  obtain ⟨eb, et, -, -⟩ := hg.edges
  have w1 := wind_split_s hG c1.le (by linarith) eb et
  have w2 := wind_zero hG c1.le hg.2.1
    (nz le_rfl (by linarith) le_rfl le_rfl (out (by side)))
  have w3 := wind_split_s hG (show z₀.1 - r ≤ z₀.1 + r by linarith) c2.le
    (nz c1.le le_rfl le_rfl hg.2.1 (out (by side)))
    (nz c1.le le_rfl hg.2.1 le_rfl (out (by side)))
  have w4 := wind_zero hG c2.le hg.2.1
    (nz (by linarith) le_rfl le_rfl le_rfl (out (by side)))
  have w5 := wind_split_t hG (s₁ := z₀.1 - r) (s₂ := z₀.1 + r) (t₂ := t₂) c3.le
    (by linarith)
    (nz (by linarith) (by linarith) (by linarith) (by linarith) (out (by side)))
    (nz (by linarith) (by linarith) (by linarith) (by linarith) (out (by side)))
  have w6 := wind_zero hG (show z₀.1 - r ≤ z₀.1 + r by linarith) c3.le
    (nz c1.le c2.le le_rfl (by linarith) (out (by side)))
  have w7 := wind_split_t hG (s₁ := z₀.1 - r) (s₂ := z₀.1 + r) (t₂ := t₂)
    (show z₀.2 - r ≤ z₀.2 + r by linarith) c4.le
    (nz (by linarith) (by linarith) (by linarith) (by linarith) (out (by side)))
    (nz (by linarith) (by linarith) (by linarith) (by linarith) (out (by side)))
  have w8 := wind_zero hG (show z₀.1 - r ≤ z₀.1 + r by linarith) c4.le
    (nz c1.le c2.le (by linarith) le_rfl (out (by side)))
  rw [w1, w2, w3, w4, w5, w6, w7, w8, hloc r hr0 hrδ]
  ring

/-- The winding of `G` around a good rectangle is `2πi` times the sum of the indices of the
points of `Z` in it. -/
theorem wind_eq_sum (hG : Continuous G) (hloc : LocIdx G Z ι) (n : ℕ) :
    ∀ s₁ s₂ t₁ t₂, (Z.filter (· ∈ rect s₁ s₂ t₁ t₂)).card = n → Good G Z s₁ s₂ t₁ t₂ →
      wind G s₁ s₂ t₁ t₂ =
        2 * Real.pi * Complex.I * ∑ z ∈ Z.filter (· ∈ rect s₁ s₂ t₁ t₂), (ι z : ℂ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s₁ s₂ t₁ t₂ hn hg
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · interval_cases n
    · have he := Finset.card_eq_zero.1 hn
      rw [he, Finset.sum_empty, mul_zero]
      refine wind_zero hG hg.1 hg.2.1 fun z hz h0 => ?_
      have : z ∈ Z.filter (· ∈ rect s₁ s₂ t₁ t₂) :=
        Finset.mem_filter.2 ⟨hg.2.2.1 z hz h0, hz⟩
      rw [he] at this; exact Finset.notMem_empty _ this
    · obtain ⟨z₀, h1⟩ := Finset.card_eq_one.1 hn
      rw [h1, Finset.sum_singleton]
      exact wind_single ι hG hloc hg h1
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1
      (show 1 < (Z.filter (· ∈ rect s₁ s₂ t₁ t₂)).card by omega)
    by_cases h : p.1 = q.1
    · have h' : p.2 ≠ q.2 := fun h' => hpq (Prod.ext h h')
      rcases lt_or_gt_of_ne h' with h' | h'
      · exact cut_t ι hG ih hn hg hp hq h'
      · exact cut_t ι hG ih hn hg hq hp h'
    · rcases lt_or_gt_of_ne h with h | h
      · exact cut_s ι hG ih hn hg hp hq h
      · exact cut_s ι hG ih hn hg hq hp h

end Ind

end A3P

end

section

open Set Function

namespace A3P

theorem slit_of_im {w : ℂ} {a : ℝ} (hw : w.im ≠ 0) :
    1 + (a : ℂ) * w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases ha : a = 0
  · left; simp [ha]
  · right; simp [ha, hw]

/-- On an edge where `g` is a right-half-plane multiple of the affine `ℓ u = P + (u - x) V`
(with `V / P` not real), the increment is read off from principal logarithms. -/
theorem incr_affine {g ℓ : ℝ → ℂ} {x y : ℝ} (hxy : x ≤ y) (hg : ContinuousOn g (Icc x y))
    {P V : ℂ} (hP : P ≠ 0) (hV : (V / P).im ≠ 0) (hℓ : ∀ u, ℓ u = P + ((u - x : ℝ) : ℂ) * V)
    (hρ : ∀ u ∈ Icc x y, 0 < (g u / ℓ u).re) :
    incr g x y = Complex.log (1 + ((y - x : ℝ) : ℂ) * (V / P)) +
      Complex.log (g y / ℓ y) - Complex.log (g x / ℓ x) := by
  have hq : ∀ u, ℓ u = P * (1 + ((u - x : ℝ) : ℂ) * (V / P)) := fun u => by
    rw [hℓ]; field_simp
  have hq0 : ∀ u, ℓ u ≠ 0 := fun u => by
    rw [hq]; exact mul_ne_zero hP (Complex.slitPlane_ne_zero (slit_of_im hV))
  have hρ' : ∀ u ∈ Icc x y, g u / ℓ u ∈ Complex.slitPlane := fun u hu =>
    Complex.mem_slitPlane_iff.2 (Or.inl (hρ u hu))
  have hℓc : Continuous ℓ := by
    have : ℓ = fun u => P + ((u - x : ℝ) : ℂ) * V := funext hℓ
    rw [this]; fun_prop
  have hΛ : IsLift (fun u => Complex.log P + Complex.log (1 + ((u - x : ℝ) : ℂ) * (V / P)) +
      Complex.log (g u / ℓ u)) g x y := by
    refine ⟨?_, fun u hu => ?_⟩
    · refine (continuousOn_const.add ?_).add ?_
      · exact ContinuousOn.clog (by fun_prop) fun u _ => slit_of_im hV
      · exact ContinuousOn.clog (hg.div hℓc.continuousOn fun u _ => hq0 u) hρ'
    · have h1 : g u / ℓ u ≠ 0 := Complex.slitPlane_ne_zero (hρ' u hu)
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hP,
        Complex.exp_log (Complex.slitPlane_ne_zero (slit_of_im hV)), Complex.exp_log h1,
        ← hq]
      field_simp [hq0 u]
  rw [incr_eq hxy hΛ]
  simp only [sub_self, Complex.ofReal_zero, zero_mul, add_zero, Complex.log_one]
  ring

theorem im_div_toC (p v : ℝ × ℝ) : (toC v / toC p).im = det p v / Complex.normSq (toC p) := by
  rw [Complex.div_im, toC_eq, toC_eq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero,
    zero_add, det]
  ring

theorem det_map (L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (p v : ℝ × ℝ) :
    det (L p) (L v) = det (L (1, 0)) (L (0, 1)) * det p v := by
  have e : ∀ q : ℝ × ℝ, L q = q.1 • L (1, 0) + q.2 • L (0, 1) := fun q => by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
  rw [e p, e v]
  simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem toC_map_add (L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (v w : ℝ × ℝ) (a : ℝ) :
    toC (L (v + a • w)) = toC (L v) + (a : ℂ) * toC (L w) := by
  rw [map_add, map_smul, toC_eq, toC_eq, toC_eq]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast; ring

theorem norm_pair_le {a b r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) : ‖((a, b) : ℝ × ℝ)‖ ≤ r := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le ha hb

theorem exp_wind {G : ℝ × ℝ → ℂ} (hG : Continuous G) {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ ≤ s₂)
    (ht : t₁ ≤ t₂) (h0 : ∀ s ∈ Icc s₁ s₂, ∀ t ∈ Icc t₁ t₂, (s = s₁ ∨ s = s₂ ∨ t = t₁ ∨ t = t₂) →
      G (s, t) ≠ 0) : Complex.exp (wind G s₁ s₂ t₁ t₂) = 1 := by
  have c1 : ∀ t, Continuous fun s => G (s, t) := fun t => by fun_prop
  have c2 : ∀ s, Continuous fun t => G (s, t) := fun s => by fun_prop
  have lo : s₁ ∈ Icc s₁ s₂ := ⟨le_rfl, hs⟩
  have hi : s₂ ∈ Icc s₁ s₂ := ⟨hs, le_rfl⟩
  have lo' : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, ht⟩
  have hi' : t₂ ∈ Icc t₁ t₂ := ⟨ht, le_rfl⟩
  unfold wind
  rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add,
    exp_incr hs (c1 t₁).continuousOn (fun s hs => h0 s hs t₁ lo' (by tauto)),
    exp_incr ht (c2 s₂).continuousOn (fun t ht => h0 s₂ hi t ht (by tauto)),
    exp_incr hs (c1 t₂).continuousOn (fun s hs => h0 s hs t₂ hi' (by tauto)),
    exp_incr ht (c2 s₁).continuousOn (fun t ht => h0 s₁ lo t ht (by tauto))]
  have a1 := h0 s₁ lo t₁ lo' (by tauto)
  have a2 := h0 s₂ hi t₁ lo' (by tauto)
  have a3 := h0 s₂ hi t₂ hi' (by tauto)
  have a4 := h0 s₁ lo t₂ hi' (by tauto)
  field_simp

theorem four_args {W qb qr qt ql : ℂ}
    (hW : W = Complex.log qb + Complex.log qr - Complex.log qt - Complex.log ql)
    (hexp : Complex.exp W = 1) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (hb : 0 < ε * qb.im)
    (hr : 0 < ε * qr.im) (ht : ε * qt.im < 0) (hl : ε * ql.im < 0) :
    W = 2 * Real.pi * Complex.I * ε := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
  have h1 : W.im = Complex.arg qb + Complex.arg qr - Complex.arg qt - Complex.arg ql := by
    rw [hW]; simp [Complex.log_im]
  have h2 : W.im = n * (2 * Real.pi) := by rw [hn]; simp
  have pb := Complex.arg_le_pi qb; have pr := Complex.arg_le_pi qr
  have pt := Complex.arg_le_pi qt; have pl := Complex.arg_le_pi ql
  have nb := Complex.neg_pi_lt_arg qb; have nr := Complex.neg_pi_lt_arg qr
  have nt := Complex.neg_pi_lt_arg qt; have nl := Complex.neg_pi_lt_arg ql
  have hπ := Real.pi_pos
  rcases hε with rfl | rfl
  · simp only [one_mul] at hb hr ht hl
    have ab := Complex.arg_nonneg_iff.2 hb.le; have ar := Complex.arg_nonneg_iff.2 hr.le
    have at' := Complex.arg_neg_iff.2 ht; have al := Complex.arg_neg_iff.2 hl
    have c1 : (0 : ℝ) < n := by nlinarith
    have c2 : (n : ℝ) < 2 := by nlinarith
    have : n = 1 := by
      have := (show (0 : ℤ) < n by exact_mod_cast c1); have := (show n < 2 by exact_mod_cast c2)
      omega
    rw [hn, this]; push_cast; ring
  · simp only [neg_mul, one_mul, neg_pos, neg_lt_zero] at hb hr ht hl
    have ab := Complex.arg_neg_iff.2 hb; have ar := Complex.arg_neg_iff.2 hr
    have at' := Complex.arg_nonneg_iff.2 ht.le; have al := Complex.arg_nonneg_iff.2 hl.le
    have c1 : (n : ℝ) < 0 := by nlinarith
    have c2 : (-2 : ℝ) < n := by nlinarith
    have : n = -1 := by
      have := (show n < 0 by exact_mod_cast c1); have := (show (-2 : ℤ) < n by exact_mod_cast c2)
      omega
    rw [hn, this]; push_cast; ring

theorem norm_sub_le_of {z z₀ : ℝ × ℝ} {r : ℝ} (h1 : |z.1 - z₀.1| ≤ r) (h2 : |z.2 - z₀.2| ≤ r) :
    ‖z - z₀‖ ≤ r := by
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le h1 h2

/-- Near a zero `z₀` with invertible derivative `L`, a C¹ map winds around `0` on small squares
by the sign of `det L`. -/
theorem wind_small_square {F : ℝ × ℝ → ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ} {z₀ : ℝ × ℝ}
    (hFc : Continuous F) (hF : HasFDerivAt F L z₀) (h0 : F z₀ = 0) {c : ℝ} (hc : 0 < c)
    (hL : ∀ h, c * ‖h‖ ≤ ‖L h‖) (hd : det (L (1, 0)) (L (0, 1)) ≠ 0) :
    ∃ δ > 0, ∀ r, 0 < r → r < δ →
      wind (fun z => toC (F z)) (z₀.1 - r) (z₀.1 + r) (z₀.2 - r) (z₀.2 + r) =
        2 * Real.pi * Complex.I * (SignType.sign (det (L (1, 0)) (L (0, 1))) : ℤ) := by
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hF).def (show 0 < c / 4 by positivity)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 ho
  have key : ∀ h : ℝ × ℝ, h ≠ 0 → ‖h‖ < δ → 0 < (toC (F (z₀ + h)) / toC (L h)).re := by
    intro h hn hh
    have hn' : 0 < ‖h‖ := norm_pos_iff.2 hn
    have h1 := hδ' (show dist h 0 < δ by rwa [dist_zero_right])
    rw [h0, sub_zero] at h1
    have hlt : ‖toC (F (z₀ + h) - L h)‖ < ‖toC (L h)‖ :=
      calc ‖toC (F (z₀ + h) - L h)‖ ≤ 2 * ‖F (z₀ + h) - L h‖ := norm_toC_le _
        _ ≤ 2 * (c / 4 * ‖h‖) := by linarith
        _ < c * ‖h‖ := by nlinarith
        _ ≤ ‖L h‖ := hL _
        _ ≤ ‖toC (L h)‖ := le_norm_toC _
    have hLne : toC (L h) ≠ 0 := fun e => by
      rw [e, norm_zero] at hlt; exact absurd hlt (not_lt.2 (norm_nonneg _))
    have e : toC (F (z₀ + h)) / toC (L h) = 1 + toC (F (z₀ + h) - L h) / toC (L h) := by
      rw [toC_sub, sub_div, div_self hLne]; ring
    rw [e, Complex.add_re, Complex.one_re]
    have := Complex.re_le_norm (-(toC (F (z₀ + h) - L h) / toC (L h)))
    rw [Complex.neg_re, norm_neg, norm_div] at this
    have h2 : ‖toC (F (z₀ + h) - L h)‖ / ‖toC (L h)‖ < 1 :=
      (div_lt_one (norm_pos_iff.2 hLne)).2 hlt
    linarith
  refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
  have hG : Continuous fun z => toC (F z) := continuous_toC.comp hFc
  have bd : ∀ z : ℝ × ℝ, |z.1 - z₀.1| ≤ r → |z.2 - z₀.2| ≤ r →
      (z.1 - z₀.1 ≠ 0 ∨ z.2 - z₀.2 ≠ 0) → 0 < (toC (F z) / toC (L (z - z₀))).re := by
    intro z h1 h2 h3
    have hn : z - z₀ ≠ 0 := fun e => by
      rcases h3 with h3 | h3
      · exact h3 (by simpa using congrArg Prod.fst e)
      · exact h3 (by simpa using congrArg Prod.snd e)
    have := key (z - z₀) hn (lt_of_le_of_lt (norm_sub_le_of h1 h2) hrδ)
    rwa [add_sub_cancel] at this
  have nz : ∀ z : ℝ × ℝ, |z.1 - z₀.1| ≤ r → |z.2 - z₀.2| ≤ r →
      (z.1 - z₀.1 ≠ 0 ∨ z.2 - z₀.2 ≠ 0) → toC (L (z - z₀)) ≠ 0 ∧ toC (F z) ≠ 0 := by
    intro z h1 h2 h3
    have := bd z h1 h2 h3
    constructor
    · intro e; rw [e, div_zero, Complex.zero_re] at this; exact lt_irrefl _ this
    · intro e; rw [e, zero_div, Complex.zero_re] at this; exact lt_irrefl _ this
  have hq : ∀ (a : ℝ) (p v : ℝ × ℝ), (1 + (a : ℂ) * (toC (L v) / toC (L p))).im =
      a * (det (L (1, 0)) (L (0, 1)) * det p v / Complex.normSq (toC (L p))) := by
    intro a p v
    rw [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, zero_add, im_div_toC, det_map]
  have edge_h : ∀ t, |t - z₀.2| = r → incr (fun s => toC (F (s, t))) (z₀.1 - r) (z₀.1 + r) =
      Complex.log (1 + ((z₀.1 + r - (z₀.1 - r) : ℝ) : ℂ) *
        (toC (L (1, 0)) / toC (L ((z₀.1 - r, t) - z₀)))) +
      Complex.log (toC (F (z₀.1 + r, t)) / toC (L ((z₀.1 + r, t) - z₀))) -
      Complex.log (toC (F (z₀.1 - r, t)) / toC (L ((z₀.1 - r, t) - z₀))) := by
    intro t ht
    have ht0 : t - z₀.2 ≠ 0 := fun e => by rw [e, abs_zero] at ht; exact hr.ne ht
    have hP := (nz (z₀.1 - r, t) (by simp [abs_of_pos hr]) ht.le (Or.inr ht0)).1
    refine incr_affine (ℓ := fun u => toC (L ((u, t) - z₀))) (by linarith)
      (hG.comp (by fun_prop)).continuousOn hP
      ?_ (fun u => ?_) (fun u hu => ?_)
    · rw [im_div_toC, det_map]
      refine div_ne_zero (mul_ne_zero hd ?_) (Complex.normSq_pos.2 hP).ne'
      intro e; apply ht0; simp [det] at e; linarith
    · rw [show (u, t) - z₀ = ((z₀.1 - r, t) - z₀) + (u - (z₀.1 - r)) • ((1 : ℝ), (0 : ℝ)) from
        Prod.ext (by simp; ring) (by simp), toC_map_add]
    · exact bd (u, t) (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) ht.le (Or.inr ht0)
  have edge_v : ∀ s, |s - z₀.1| = r → incr (fun t => toC (F (s, t))) (z₀.2 - r) (z₀.2 + r) =
      Complex.log (1 + ((z₀.2 + r - (z₀.2 - r) : ℝ) : ℂ) *
        (toC (L (0, 1)) / toC (L ((s, z₀.2 - r) - z₀)))) +
      Complex.log (toC (F (s, z₀.2 + r)) / toC (L ((s, z₀.2 + r) - z₀))) -
      Complex.log (toC (F (s, z₀.2 - r)) / toC (L ((s, z₀.2 - r) - z₀))) := by
    intro s hs
    have hs0 : s - z₀.1 ≠ 0 := fun e => by rw [e, abs_zero] at hs; exact hr.ne hs
    have hP := (nz (s, z₀.2 - r) hs.le (by simp [abs_of_pos hr]) (Or.inl hs0)).1
    refine incr_affine (ℓ := fun u => toC (L ((s, u) - z₀))) (by linarith)
      (hG.comp (by fun_prop)).continuousOn hP
      ?_ (fun u => ?_) (fun u hu => ?_)
    · rw [im_div_toC, det_map]
      refine div_ne_zero (mul_ne_zero hd ?_) (Complex.normSq_pos.2 hP).ne'
      intro e; apply hs0; simp [det] at e; linarith
    · rw [show (s, u) - z₀ = ((s, z₀.2 - r) - z₀) + (u - (z₀.2 - r)) • ((0 : ℝ), (1 : ℝ)) from
        Prod.ext (by simp) (by simp; ring), toC_map_add]
    · exact bd (s, u) hs.le (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) (Or.inl hs0)
  have a1 : |z₀.2 - r - z₀.2| = r := by simp [abs_of_pos hr]
  have a2 : |z₀.2 + r - z₀.2| = r := by simp [abs_of_pos hr]
  have a3 : |z₀.1 + r - z₀.1| = r := by simp [abs_of_pos hr]
  have a4 : |z₀.1 - r - z₀.1| = r := by simp [abs_of_pos hr]
  have hexp : Complex.exp (wind (fun z => toC (F z)) (z₀.1 - r) (z₀.1 + r) (z₀.2 - r)
      (z₀.2 + r)) = 1 := by
    refine exp_wind hG (by linarith) (by linarith) fun s hs t ht hst => ?_
    have h1 : |s - z₀.1| ≤ r := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 : |t - z₀.2| ≤ r := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine (nz (s, t) h1 h2 ?_).2
    rcases hst with h | h | h | h
    · left; intro e; simp only [h] at e; linarith
    · left; intro e; simp only [h] at e; linarith
    · right; intro e; simp only [h] at e; linarith
    · right; intro e; simp only [h] at e; linarith
  have hW : wind (fun z => toC (F z)) (z₀.1 - r) (z₀.1 + r) (z₀.2 - r) (z₀.2 + r) =
      Complex.log (1 + ((z₀.1 + r - (z₀.1 - r) : ℝ) : ℂ) *
        (toC (L (1, 0)) / toC (L ((z₀.1 - r, z₀.2 - r) - z₀)))) +
      Complex.log (1 + ((z₀.2 + r - (z₀.2 - r) : ℝ) : ℂ) *
        (toC (L (0, 1)) / toC (L ((z₀.1 + r, z₀.2 - r) - z₀)))) -
      Complex.log (1 + ((z₀.1 + r - (z₀.1 - r) : ℝ) : ℂ) *
        (toC (L (1, 0)) / toC (L ((z₀.1 - r, z₀.2 + r) - z₀)))) -
      Complex.log (1 + ((z₀.2 + r - (z₀.2 - r) : ℝ) : ℂ) *
        (toC (L (0, 1)) / toC (L ((z₀.1 - r, z₀.2 - r) - z₀)))) := by
    unfold wind
    rw [edge_h _ a1, edge_v _ a3, edge_h _ a2, edge_v _ a4]
    ring
  have n1 := Complex.normSq_pos.2
    (nz (z₀.1 - r, z₀.2 - r) a4.le a1.le (Or.inl (by simp [hr.ne']))).1
  have n2 := Complex.normSq_pos.2
    (nz (z₀.1 + r, z₀.2 - r) a3.le a1.le (Or.inl (by simp [hr.ne']))).1
  have n3 := Complex.normSq_pos.2
    (nz (z₀.1 - r, z₀.2 + r) a4.le a2.le (Or.inl (by simp [hr.ne']))).1
  have d1 : det ((z₀.1 - r, z₀.2 - r) - z₀) (1, 0) = r := by simp [det]
  have d2 : det ((z₀.1 + r, z₀.2 - r) - z₀) (0, 1) = r := by simp [det]
  have d3 : det ((z₀.1 - r, z₀.2 + r) - z₀) (1, 0) = -r := by simp [det]
  have d4 : det ((z₀.1 - r, z₀.2 - r) - z₀) (0, 1) = -r := by simp [det]
  have e1 : z₀.1 + r - (z₀.1 - r) = 2 * r := by ring
  have e2 : z₀.2 + r - (z₀.2 - r) = 2 * r := by ring
  set ε : ℝ := ((SignType.sign (det (L (1, 0)) (L (0, 1))) : ℤ) : ℝ) with hε
  have hεD : 0 < ε * det (L (1, 0)) (L (0, 1)) ∧ (ε = 1 ∨ ε = -1) := by
    rcases lt_or_gt_of_ne hd with h | h
    · rw [hε, sign_neg h]; norm_num; exact h
    · rw [hε, sign_pos h]; norm_num; exact h
  have sg : ∀ a n d : ℝ, 0 < a → 0 < n →
      ε * (a * (det (L (1, 0)) (L (0, 1)) * d / n)) =
        a * ((ε * det (L (1, 0)) (L (0, 1))) * d) / n := fun a n d _ hn => by
    field_simp
  have key2 := four_args hW hexp ε hεD.2
    (by rw [hq, d1, e1, sg _ _ _ (by positivity) n1]; have := hεD.1; positivity)
    (by rw [hq, d2, e2, sg _ _ _ (by positivity) n2]; have := hεD.1; positivity)
    (by
      rw [hq, d3, e1, sg _ _ _ (by positivity) n3]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
        (mul_neg_of_pos_of_neg hεD.1 (by linarith))) n3)
    (by
      rw [hq, d4, e2, sg _ _ _ (by positivity) n1]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
        (mul_neg_of_pos_of_neg hεD.1 (by linarith))) n1)
  rw [key2, hε, Complex.ofReal_intCast]

end A3P

end

section

open Set Function unitInterval

namespace A3P

variable {K : Set (ℝ × ℝ)}

theorem isClosed_of_disc (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) : IsClosed K := by
  obtain ⟨e, he, hr⟩ := hK
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  rw [← hr]; exact (isCompact_range he.continuous).isClosed

theorem Arc.mem (hK : IsClosed K) (A : Arc K) {t : ℝ} (ht : t ∈ Icc A.a A.b) : A.f t ∈ K := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; exact hK.frontier_subset A.start
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · rw [h']; exact hK.frontier_subset A.stop
  exact interior_subset (A.inside t ⟨h, h'⟩)

/-- An arc as a path between its ends. -/
def Arc.path (A : Arc K) : Path A.src A.tgt where
  toFun u := A.f (aff A.a A.b u)
  continuous_toFun := A.cont.comp (continuous_aff _ _)
  source' := by simp [aff, Arc.src]
  target' := by simp [aff, Arc.tgt]

theorem cont_sub (A : Arc K) (p : ℝ × ℝ) : Continuous fun s => toC (A.f s - p) :=
  continuous_toC.comp (A.cont.sub continuous_const)

/-- The turning of an arc around a rim point it misses depends only on its ends. -/
theorem incr_arc_eq (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) {p : ℝ × ℝ}
    (hp : p ∈ frontier K) {A A' : Arc K} (hA : A.SameEnds A')
    (h : ∀ t ∈ Icc A.a A.b, A.f t ≠ p) (h' : ∀ t ∈ Icc A'.a A'.b, A'.f t ≠ p) :
    incr (fun s => toC (A.f s - p)) A.a A.b = incr (fun s => toC (A'.f s - p)) A'.a A'.b := by
  have hKc := isClosed_of_disc hK
  obtain ⟨Λ, hΛ⟩ := exists_lift A.lt.le (cont_sub A p).continuousOn
    fun t ht => toC_ne (h t ht)
  obtain ⟨Λ', hΛ'⟩ := exists_lift A'.lt.le (cont_sub A' p).continuousOn
    fun t ht => toC_ne (h' t ht)
  rw [incr_eq A.lt.le hΛ, incr_eq A'.lt.le hΛ']
  let γ₁ : Path A.src A.tgt := (A'.path.cast hA.1 hA.2)
  have key := lift_paths_frontier hK hp A.path γ₁
    (fun t => A.mem hKc (aff_mem A.lt.le t)) (fun t => A'.mem hKc (aff_mem A'.lt.le t))
    (fun t => h _ (aff_mem A.lt.le t)) (fun t => h' _ (aff_mem A'.lt.le t))
    ⟨fun u => Λ (aff A.a A.b u), hΛ.1.comp_continuous (continuous_aff _ _) (aff_mem A.lt.le)⟩
    ⟨fun u => Λ' (aff A'.a A'.b u),
      hΛ'.1.comp_continuous (continuous_aff _ _) (aff_mem A'.lt.le)⟩
    (fun t => hΛ.2 _ (aff_mem A.lt.le t)) (fun t => hΛ'.2 _ (aff_mem A'.lt.le t))
  simpa [aff] using key

theorem incr_arc_eq' (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) {p : ℝ × ℝ}
    (hp : p ∈ frontier K) {B B' : Arc K} (hB : B.SameEnds B')
    (h : ∀ t ∈ Icc B.a B.b, B.f t ≠ p) (h' : ∀ t ∈ Icc B'.a B'.b, B'.f t ≠ p) :
    incr (fun t => toC (p - B.f t)) B.a B.b = incr (fun t => toC (p - B'.f t)) B'.a B'.b := by
  have e : ∀ X : Arc K, (fun t => toC (p - X.f t)) = fun t => -toC (X.f t - p) := fun X =>
    funext fun t => by rw [toC_sub, toC_sub]; ring
  rw [e B, e B', incr_neg B.lt.le (cont_sub B p).continuousOn fun t ht => toC_ne (h t ht),
    incr_neg B'.lt.le (cont_sub B' p).continuousOn fun t ht => toC_ne (h' t ht)]
  exact incr_arc_eq hK hp hB h h'

theorem det_neg_right (u v : ℝ × ℝ) : det u (-v) = - det u v := by
  simp only [det, Prod.fst_neg, Prod.snd_neg]; ring

theorem wind_arcs {A B : Arc K} (hT : Transverse A B) (hE : EndsApart A B) :
    wind (fun z => toC (A.f z.1 - B.f z.2)) A.a A.b B.a B.b =
      -(2 * Real.pi * Complex.I * count A B) := by
  classical
  set Z := (cross_finite hT).toFinset
  have hG : Continuous fun z : ℝ × ℝ => toC (A.f z.1 - B.f z.2) :=
    continuous_toC.comp ((A.cont.comp continuous_fst).sub (B.cont.comp continuous_snd))
  have hZ : ∀ z, z ∈ Z ↔ z ∈ cross A B := fun z => Set.Finite.mem_toFinset _
  have hrect : ∀ z ∈ Z, z ∈ rect A.a A.b B.a B.b :=
    fun z hz => ⟨((hZ z).1 hz).1, ((hZ z).1 hz).2.1⟩
  have hgood : Good (fun z : ℝ × ℝ => toC (A.f z.1 - B.f z.2)) Z A.a A.b B.a B.b := by
    refine ⟨A.lt.le, B.lt.le, fun z hz h0 => (hZ z).2 ⟨hz.1, hz.2, ?_⟩,
      fun z hz _ => mem_Ioo_of_cross hE ((hZ z).1 hz)⟩
    by_contra hne; exact toC_ne hne h0
  have hloc : LocIdx (fun z : ℝ × ℝ => toC (A.f z.1 - B.f z.2)) Z (fun z => -sgn A B z) := by
    intro z hz
    have hc := (hZ z).1 hz
    obtain ⟨c1, c2, c3⟩ := hT z hc
    obtain ⟨C, hC⟩ := lin_antilipschitz c3
    have hL : ∀ h, 1 / ((C : ℝ) + 1) * ‖h‖ ≤ ‖lin (deriv A.f z.1) (deriv B.f z.2) h‖ := by
      intro h
      have := hC.le_mul_dist h 0
      rw [map_zero, dist_zero_right, dist_zero_right] at this
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (lin (deriv A.f z.1) (deriv B.f z.2) h)]
    have h10 : lin (deriv A.f z.1) (deriv B.f z.2) (1, 0) = deriv A.f z.1 := by simp [lin]
    have h01 : lin (deriv A.f z.1) (deriv B.f z.2) (0, 1) = -deriv B.f z.2 := by simp [lin]
    have hd : det (lin (deriv A.f z.1) (deriv B.f z.2) (1, 0))
        (lin (deriv A.f z.1) (deriv B.f z.2) (0, 1)) ≠ 0 := by
      rw [h10, h01, det_neg_right]; exact neg_ne_zero.2 c3
    obtain ⟨δ, hδ, hw⟩ := wind_small_square (F := fun st => A.f st.1 - B.f st.2)
      ((A.cont.comp continuous_fst).sub (B.cont.comp continuous_snd))
      (hasFDerivAt_diff A B c1 c2) (sub_eq_zero.2 hc.2.2) (by positivity) hL hd
    refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
    rw [hw r hr hrδ, h10, h01, det_neg_right, Left.sign_neg, SignType.coe_neg]
    rfl
  rw [wind_eq_sum _ hG hloc _ _ _ _ _ rfl hgood, Finset.filter_true_of_mem hrect, count,
    finsum_mem_eq_finite_toFinset_sum _ (cross_finite hT)]
  push_cast
  rw [Finset.sum_neg_distrib]
  ring

/-- In a closed disc the signed count is determined by the four ends. -/
theorem count_law (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) : CountLaw K := by
  intro A B A' B' hT hT' hE hA hB
  have hE' : EndsApart A' B' := by
    unfold EndsApart at *; rwa [← hA.1, ← hA.2, ← hB.1, ← hB.2]
  have w1 := wind_arcs hT hE
  have w2 := wind_arcs hT' hE'
  have e : wind (fun z => toC (A.f z.1 - B.f z.2)) A.a A.b B.a B.b =
      wind (fun z => toC (A'.f z.1 - B'.f z.2)) A'.a A'.b B'.a B'.b := by
    unfold wind
    have s1 : B'.f B'.a = B.f B.a := hB.1.symm
    have s2 : B'.f B'.b = B.f B.b := hB.2.symm
    have s3 : A'.f A'.a = A.f A.a := hA.1.symm
    have s4 : A'.f A'.b = A.f A.b := hA.2.symm
    simp only [s1, s2, s3, s4]
    rw [incr_arc_eq hK B.start hA (fun t ht => (ne_ends hE.symm ht).1)
        (fun t ht => s1 ▸ (ne_ends hE'.symm ht).1),
      incr_arc_eq hK B.stop hA (fun t ht => (ne_ends hE.symm ht).2)
        (fun t ht => s2 ▸ (ne_ends hE'.symm ht).2),
      incr_arc_eq' hK A.stop hB (fun t ht => (ne_ends hE ht).2)
        (fun t ht => s4 ▸ (ne_ends hE' ht).2),
      incr_arc_eq' hK A.start hB (fun t ht => (ne_ends hE ht).1)
        (fun t ht => s3 ▸ (ne_ends hE' ht).1)]
  rw [w1, w2] at e
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact_mod_cast mul_left_cancel₀ hπ (neg_injective e)

end A3P

end

section

open Set Function

namespace A3

/-- The determinant of two plane vectors. -/
def det (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- A C¹ arc of `K` from rim to rim: ends on the frontier, the rest in the interior. -/
structure Arc (K : Set (ℝ × ℝ)) where
  f : ℝ → ℝ × ℝ
  a : ℝ
  b : ℝ
  lt : a < b
  smooth : ContDiff ℝ 1 f
  start : f a ∈ frontier K
  stop : f b ∈ frontier K
  inside : ∀ t ∈ Ioo a b, f t ∈ interior K

variable {K : Set (ℝ × ℝ)}

namespace Arc

/-- The first end. -/
def src (A : Arc K) : ℝ × ℝ := A.f A.a

/-- The last end. -/
def tgt (A : Arc K) : ℝ × ℝ := A.f A.b

/-- The points of the arc. -/
def trace (A : Arc K) : Set (ℝ × ℝ) := A.f '' Icc A.a A.b

/-- The arc has no double point. -/
def Simple (A : Arc K) : Prop := InjOn A.f (Icc A.a A.b)

/-- Same ends, in the same direction. -/
def SameEnds (A A' : Arc K) : Prop := A.src = A'.src ∧ A.tgt = A'.tgt

end Arc

/-- The crossings of `A` and `B`, as parameter pairs. -/
def cross (A B : Arc K) : Set (ℝ × ℝ) :=
  {st | st.1 ∈ Icc A.a A.b ∧ st.2 ∈ Icc B.a B.b ∧ A.f st.1 = B.f st.2}

/-- The sign of the crossing `st`: the sign of `det (A', B')`. -/
noncomputable def sgn (A B : Arc K) (st : ℝ × ℝ) : ℤ :=
  (SignType.sign (det (deriv A.f st.1) (deriv B.f st.2)) : ℤ)

/-- Every crossing of `A` and `B` is transverse. -/
def Transverse (A B : Arc K) : Prop :=
  ∀ st ∈ cross A B, det (deriv A.f st.1) (deriv B.f st.2) ≠ 0

/-- The ends of `A` and of `B` are four points: no crossing on the rim. -/
def EndsApart (A B : Arc K) : Prop := Disjoint ({A.src, A.tgt} : Set _) {B.src, B.tgt}

/-- The signed number of crossings of `A` and `B`. -/
noncomputable def count (A B : Arc K) : ℤ := ∑ᶠ st ∈ cross A B, sgn A B st

/-- A C¹ arc as a piecewise C¹ arc without corners. -/
def Arc.toP (A : Arc K) : A3P.Arc K where
  f := A.f
  a := A.a
  b := A.b
  lt := A.lt
  cont := A.smooth.continuous
  corners := ∅
  smooth _ _ := A.smooth.contDiffAt
  start := A.start
  stop := A.stop
  inside := A.inside

theorem Transverse.toP {A B : Arc K} (h : Transverse A B) : A3P.Transverse A.toP B.toP :=
  fun st hst => ⟨Finset.notMem_empty _, Finset.notMem_empty _, h st hst⟩

/-- Transverse arcs cross finitely often. -/
theorem cross_finite {A B : Arc K} (h : Transverse A B) : (cross A B).Finite :=
  A3P.cross_finite h.toP

theorem count_swap (A B : Arc K) : count B A = - count A B := A3P.count_swap A.toP B.toP

/-- The signed count is determined by the four ends (with directions). No hypothesis. -/
theorem count_eq (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) {A B A' B' : Arc K}
    (hT : Transverse A B) (hT' : Transverse A' B') (hE : EndsApart A B)
    (hA : A.SameEnds A') (hB : B.SameEnds B') : count A B = count A' B' :=
  A3P.count_law hK A.toP B.toP A'.toP B'.toP hT.toP hT'.toP hE hA hB

/-- If some pair with these ends is disjoint, the count is `0`. -/
theorem count_eq_zero (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) {A B A' B' : Arc K}
    (hT : Transverse A B) (hE : EndsApart A B) (hA : A.SameEnds A') (hB : B.SameEnds B')
    (hd : Disjoint A'.trace B'.trace) : count A B = 0 :=
  A3P.count_eq_zero (A := A.toP) (B := B.toP) (A' := A'.toP) (B' := B'.toP)
    (A3P.count_law hK) hT.toP hE hA hB hd

/-- Spider lemma, sign form: a single crossing has the sign of the count. -/
theorem count_single {A B : Arc K} {st : ℝ × ℝ} (h : cross A B = {st}) :
    count A B = sgn A B st := A3P.count_single (A := A.toP) (B := B.toP) h

/-- Two pairs with the same ends crossing once cross with the same sign. -/
theorem sgn_single_eq (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) {A B A' B' : Arc K}
    (hT : Transverse A B) (hT' : Transverse A' B') (hE : EndsApart A B)
    (hA : A.SameEnds A') (hB : B.SameEnds B') {st st' : ℝ × ℝ} (h : cross A B = {st})
    (h' : cross A' B' = {st'}) : sgn A B st = sgn A' B' st' :=
  A3P.sgn_single_eq (A := A.toP) (B := B.toP) (A' := A'.toP) (B' := B'.toP)
    (A3P.count_law hK) hT.toP hT'.toP hE hA hB h h'

/-- A pair crossing once has no disjoint pair with the same ends. -/
theorem not_single_of_disjoint (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) {A B A' B' : Arc K}
    (hT : Transverse A B) (hE : EndsApart A B) (hA : A.SameEnds A') (hB : B.SameEnds B')
    (hd : Disjoint A'.trace B'.trace) {st : ℝ × ℝ} (h : cross A B = {st}) : False :=
  A3P.not_single_of_disjoint (A := A.toP) (B := B.toP) (A' := A'.toP) (B' := B'.toP)
    (A3P.count_law hK) hT.toP hE hA hB hd h

/-- Code leg of a pass at a crossing of sign `ε` leaving in direction `e`: the under pass has
legs `0` (backwards) and `2` (forwards), the over pass `1` (direction `ε`) and `3`. -/
def leg (isOver : Bool) (ε e : ℤ) : ZMod 4 :=
  if isOver then (if e = ε then 1 else 3) else (if e = 1 then 2 else 0)

/-- The bigon of `code_tangency` between crossings `x₁`, `x₂` joined by a sub-arc of each strand:
at `xᵢ` the over strand's edge leaves along `eᵢ`, the under strand's along `fᵢ`
(`e₂ = -e₁`, `f₂ = -f₁`); legs `k, k + 1` at one end meet legs `l, l - 1` at the other. -/
def Bigon (ε₁ ε₂ e₁ f₁ : ℤ) : Prop :=
  (leg true ε₁ e₁ + 1 = leg false ε₁ f₁ ∧ leg true ε₂ (-e₁) - 1 = leg false ε₂ (-f₁)) ∨
    (leg false ε₁ f₁ + 1 = leg true ε₁ e₁ ∧ leg false ε₂ (-f₁) - 1 = leg true ε₂ (-e₁))

/-- Exact alternative: the bigon has the adjacency of `code_tangency` iff the signs differ. -/
theorem bigon_iff (ε₁ ε₂ e₁ f₁ : ℤ) (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1)
    (he : e₁ = 1 ∨ e₁ = -1) (hf : f₁ = 1 ∨ f₁ = -1) : Bigon ε₁ ε₂ e₁ f₁ ↔ ε₂ = -ε₁ :=
  A3P.bigon_iff ε₁ ε₂ e₁ f₁ h₁ h₂ he hf

/-- Two simple arcs crossing exactly twice with count `0` cross with opposite signs, so
they form the bigon of `code_tangency` (`bigon_iff`); the other case has count `±2`. -/
theorem lens {A B : Arc K} (hA : A.Simple) (hB : B.Simple) (hT : Transverse A B)
    {p q : ℝ × ℝ} (hpq : p ≠ q) (h : cross A B = {p, q}) (h0 : count A B = 0) :
    sgn A B q = - sgn A B p ∧ (sgn A B p = 1 ∨ sgn A B p = -1) :=
  A3P.lens (A := A.toP) (B := B.toP) hT.toP hpq h h0

/-- In a tangency move the arcs cross with opposite signs (ends of a disjoint pair). -/
theorem lens_of_disjoint (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) {A B A' B' : Arc K}
    (hT : Transverse A B) (hE : EndsApart A B) (hA : A.SameEnds A') (hB : B.SameEnds B')
    (hd : Disjoint A'.trace B'.trace) {p q : ℝ × ℝ} (hpq : p ≠ q) (h : cross A B = {p, q}) :
    sgn A B q = - sgn A B p :=
  A3P.lens_of_disjoint (A := A.toP) (B := B.toP) (A' := A'.toP) (B' := B'.toP)
    (A3P.count_law hK) hT.toP hE hA hB hd hpq h

/-- Three arcs, each two crossing once, at `p i j` (`i < j`, parameters on `i`, then on `j`),
no three through one point. -/
structure Three' (K : Set (ℝ × ℝ)) where
  A : Fin 3 → Arc K
  apart : ∀ i j, i ≠ j → EndsApart (A i) (A j)
  transverse : ∀ i j, i ≠ j → Transverse (A i) (A j)
  p : Fin 3 → Fin 3 → ℝ × ℝ
  single : ∀ i j, i < j → cross (A i) (A j) = {p i j}
  no_triple : ∀ i j k, i < j → k ≠ i → k ≠ j → (A i).f (p i j).1 ∉ (A k).trace

namespace Three'

variable (T : Three' K)

/-- The sign at the crossing of arcs `i < j`. -/
noncomputable def σ (i j : Fin 3) : ℤ := sgn (T.A i) (T.A j) (T.p i j)

/-- Along each arc: arc `0` meets `p 0 1` before `p 0 2`, arc `1` meets `p 0 1` before `p 1 2`,
arc `2` meets `p 0 2` before `p 1 2`. -/
def order : Fin 3 → Prop
  | 0 => (T.p 0 1).1 < (T.p 0 2).1
  | 1 => (T.p 0 1).2 < (T.p 1 2).1
  | 2 => (T.p 0 2).2 < (T.p 1 2).2

/-- The same three arcs as piecewise C¹ arcs. -/
def toP : A3P.Three K where
  A i := (T.A i).toP
  apart := T.apart
  transverse i j h := (T.transverse i j h).toP
  p := T.p
  single := T.single
  no_triple := T.no_triple

theorem order_toP (i : Fin 3) : T.toP.order i ↔ T.order i := by
  fin_cases i <;> exact Iff.rfl

end Three'

/-- For fixed ends there are two arrangements, related by reversing all three orders. -/
theorem three_arcs_two (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) (T T' : Three' K)
    (hE : ∀ i, (T.A i).SameEnds (T'.A i)) :
    (∀ i, T.order i ↔ T'.order i) ∨ (∀ i, T.order i ↔ ¬ T'.order i) := by
  rcases A3P.three_arcs_two (A3P.count_law hK) T.toP T'.toP hE with h | h
  · left; intro i; rw [← T.order_toP, ← T'.order_toP]; exact h i
  · right; intro i; rw [← T.order_toP, ← T'.order_toP]; exact h i

end A3

end

section

open Set Function

namespace A3P

variable {K : Set (ℝ × ℝ)}

/-- Swapping the two arcs joined at their crossing keeps the count against an arc `X` that
crosses each of them once (their ends then lie on opposite sides of `X`). -/
def SwapLaw (K : Set (ℝ × ℝ)) : Prop :=
  ∀ (X P Q : Arc K) {s t : ℝ} (hs : s ∈ Ioo P.a P.b) (ht : t ∈ Ioo Q.a Q.b) (h : P.f s = Q.f t)
    {p q : ℝ × ℝ}, cross X P = {p} → cross X Q = {q} → Transverse X P → Transverse X Q →
    EndsApart X P → EndsApart X Q → P.f s ∉ X.trace →
    count X (join P Q hs ht h) = count X (join Q P ht hs h.symm)

theorem ite_rule {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (hc : c ↔ ¬a) (hd : d ↔ ¬b)
    (h : (if a then x else 0) + (if d then y else 0) =
      (if c then x else 0) + (if b then y else 0)) : (a ↔ b) ↔ x = y := by
  by_cases ha : a <;> by_cases hb : b <;> rcases hx with rfl | rfl <;>
    rcases hy with rfl | rfl <;> simp_all

namespace Three

variable (T : Three K)

theorem lt_iff_not_lt {u v : ℝ} (h : u ≠ v) : u < v ↔ ¬ v < u :=
  ⟨fun h' h'' => lt_asymm h' h'', fun h' => lt_of_le_of_ne (not_lt.1 h') h⟩

theorem ne_12 : (T.p 0 1).2 ≠ (T.p 1 2).1 := by
  intro he
  apply T.no_triple 1 2 0 (by decide) (by decide) (by decide)
  have h1 := (T.mem 0 1 (by decide)).2.2
  exact ⟨(T.p 0 1).1, (T.mem 0 1 (by decide)).1, by rw [h1, he]⟩

/-- Arc `0` against arcs `2`, `1` joined at their crossing. -/
theorem count_J21 : count (T.A 0) (join (T.A 2) (T.A 1)
    (mem_Ioo_of_cross (T.apart 1 2 (by decide)) (T.mem 1 2 (by decide))).2
    (mem_Ioo_of_cross (T.apart 1 2 (by decide)) (T.mem 1 2 (by decide))).1
    (T.mem 1 2 (by decide)).2.2.symm) =
    (if (T.p 0 2).2 < (T.p 1 2).2 then T.σ 0 2 else 0) +
      (if (T.p 1 2).1 < (T.p 0 1).2 then T.σ 0 1 else 0) :=
  count_join _ _ _ _ (T.single 0 2 (by decide)) (T.single 0 1 (by decide))
    (by rw [← (T.mem 1 2 (by decide)).2.2]
        exact T.no_triple 1 2 0 (by decide) (by decide) (by decide))

/-- Arc `2` against arcs `1`, `0` joined at their crossing. -/
theorem count_J10 : count (T.A 2) (join (T.A 1) (T.A 0)
    (mem_Ioo_of_cross (T.apart 0 1 (by decide)) (T.mem 0 1 (by decide))).2
    (mem_Ioo_of_cross (T.apart 0 1 (by decide)) (T.mem 0 1 (by decide))).1
    (T.mem 0 1 (by decide)).2.2.symm) =
    (if (T.p 1 2).1 < (T.p 0 1).2 then - T.σ 1 2 else 0) +
      (if (T.p 0 1).1 < (T.p 0 2).1 then - T.σ 0 2 else 0) := by
  rw [count_join _ _ _ _ (T.single_swap 1 2 (by decide)) (T.single_swap 0 2 (by decide))
    (by rw [← (T.mem 0 1 (by decide)).2.2]
        exact T.no_triple 0 1 2 (by decide) (by decide) (by decide))]
  simp only [Prod.snd_swap, sgn_swap, σ]

/-- The rule relating orders and signs, from the swap law. -/
theorem three_arcs_of_swap (hS : SwapLaw K) :
    ((T.order 0 ↔ T.order 1) ↔ T.σ 0 2 = T.σ 1 2) ∧
      ((T.order 1 ↔ T.order 2) ↔ T.σ 0 1 = T.σ 0 2) := by
  have o0 : T.order 0 ↔ (T.p 0 1).1 < (T.p 0 2).1 := Iff.rfl
  have o1 : T.order 1 ↔ (T.p 0 1).2 < (T.p 1 2).1 := Iff.rfl
  have o2 : T.order 2 ↔ (T.p 0 2).2 < (T.p 1 2).2 := Iff.rfl
  constructor
  · have E := hS (T.A 2) (T.A 0) (T.A 1)
      (mem_Ioo_of_cross (T.apart 0 1 (by decide)) (T.mem 0 1 (by decide))).1
      (mem_Ioo_of_cross (T.apart 0 1 (by decide)) (T.mem 0 1 (by decide))).2
      (T.mem 0 1 (by decide)).2.2 (T.single_swap 0 2 (by decide))
      (T.single_swap 1 2 (by decide)) (T.transverse 2 0 (by decide))
      (T.transverse 2 1 (by decide)) (T.apart 2 0 (by decide)) (T.apart 2 1 (by decide))
      (T.no_triple 0 1 2 (by decide) (by decide) (by decide))
    have E' : count (T.A 2) (T.J 0 1 (by decide)) = _ := E
    rw [T.count_J01, T.count_J10, add_comm (ite ((T.p 1 2).1 < (T.p 0 1).2) _ _)] at E'
    have key := ite_rule (neg_mem_units (T.σ_mem 0 2 (by decide)))
      (neg_mem_units (T.σ_mem 1 2 (by decide))) (lt_iff_not_lt T.ne_01)
      (lt_iff_not_lt T.ne_12) E'
    rw [neg_inj] at key
    rw [← key, o0, o1, lt_iff_not_lt T.ne_01, lt_iff_not_lt T.ne_12, not_iff_not]
  · have E := hS (T.A 0) (T.A 1) (T.A 2)
      (mem_Ioo_of_cross (T.apart 1 2 (by decide)) (T.mem 1 2 (by decide))).1
      (mem_Ioo_of_cross (T.apart 1 2 (by decide)) (T.mem 1 2 (by decide))).2
      (T.mem 1 2 (by decide)).2.2 (T.single 0 1 (by decide))
      (T.single 0 2 (by decide)) (T.transverse 0 1 (by decide))
      (T.transverse 0 2 (by decide)) (T.apart 0 1 (by decide)) (T.apart 0 2 (by decide))
      (T.no_triple 1 2 0 (by decide) (by decide) (by decide))
    have E' : count (T.A 0) (T.J 1 2 (by decide)) = _ := E
    rw [T.count_J12, T.count_J21, add_comm (ite ((T.p 0 2).2 < (T.p 1 2).2) _ _)] at E'
    have key := ite_rule (T.σ_mem 0 1 (by decide)) (T.σ_mem 0 2 (by decide))
      (lt_iff_not_lt T.ne_12.symm) (lt_iff_not_lt T.ne_02.symm) E'
    rw [← key, o1, o2]

end Three

end A3P

namespace A3

variable {K : Set (ℝ × ℝ)}

/-- The signs fix the orders up to reversing all three (given the swap law). -/
theorem three_arcs_of_swap (hS : A3P.SwapLaw K) (T : Three' K) :
    ((T.order 0 ↔ T.order 1) ↔ T.σ 0 2 = T.σ 1 2) ∧
      ((T.order 1 ↔ T.order 2) ↔ T.σ 0 1 = T.σ 0 2) := by
  have h := T.toP.three_arcs_of_swap hS
  rw [T.order_toP, T.order_toP, T.order_toP] at h
  exact h

end A3

end

section

open Set Function

namespace A3P

/-- Shifting the parameter shifts the interval of the increment. -/
theorem incr_shift {g : ℝ → ℂ} {x y : ℝ} (c : ℝ) (hxy : x ≤ y)
    (hg : ContinuousOn g (Icc (x + c) (y + c))) (h0 : ∀ u ∈ Icc (x + c) (y + c), g u ≠ 0) :
    incr (fun u => g (u + c)) x y = incr g (x + c) (y + c) := by
  obtain ⟨Λ, hΛ⟩ := exists_lift (by linarith) hg h0
  have hm : ∀ u ∈ Icc x y, u + c ∈ Icc (x + c) (y + c) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h' : IsLift (fun u => Λ (u + c)) (fun u => g (u + c)) x y :=
    ⟨hΛ.1.comp (continuousOn_id.add continuousOn_const) hm, fun u hu => hΛ.2 _ (hm u hu)⟩
  rw [incr_eq hxy h', incr_eq (by linarith) hΛ]

theorem incr_congr {g g' : ℝ → ℂ} {x y : ℝ} (hxy : x ≤ y) (hg : ContinuousOn g (Icc x y))
    (h0 : ∀ u ∈ Icc x y, g u ≠ 0) (he : EqOn g g' (Icc x y)) : incr g x y = incr g' x y := by
  obtain ⟨Λ, hΛ⟩ := exists_lift hxy hg h0
  have h' : IsLift Λ g' x y := ⟨hΛ.1, fun u hu => (hΛ.2 u hu).trans (he hu)⟩
  rw [incr_eq hxy hΛ, incr_eq hxy h']

theorem incr_const (z : ℂ) (hz : z ≠ 0) {x y : ℝ} (hxy : x ≤ y) :
    incr (fun _ => z) x y = 0 := by
  have h : IsLift (fun _ => Complex.log z) (fun _ => z) x y :=
    ⟨continuousOn_const, fun _ _ => Complex.exp_log hz⟩
  rw [incr_eq hxy h, sub_self]

/-- The point of the circle of radius `r` about `c` at angle `θ`. -/
noncomputable def cpt (c : ℂ) (r θ : ℝ) : ℂ := c + r * Complex.exp (θ * Complex.I)

theorem continuous_cexp_I : Continuous fun θ : ℝ => Complex.exp (θ * Complex.I) := by
  fun_prop

theorem exp_two_pi_I' : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
  push_cast; exact Complex.exp_two_pi_mul_I

theorem exp_add_pi_I (θ : ℝ) :
    Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) = - Complex.exp (θ * Complex.I) := by
  push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring

theorem norm_cexp_I (θ : ℝ) : ‖Complex.exp (θ * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

variable {f : ℂ → ℂ} {c : ℂ} {r : ℝ}

theorem mem_ball_of (hr : 0 < r) {k : ℝ} (hk : |k| ≤ 1) (θ : ℝ) :
    c + (k * r : ℝ) * Complex.exp (θ * Complex.I) ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_cexp_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
  nlinarith

/-- The winding of `f` on the circle around `q`. -/
noncomputable def wnd (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (q : ℂ) : ℂ :=
  incr (fun θ => f (cpt c r θ) - q) 0 (2 * Real.pi)

/-- Closing edges of a rectangle over a full turn cancel. -/
theorem wind_turn {G : ℝ × ℝ → ℂ} (hG : Continuous G)
    (hp : ∀ t, G (2 * Real.pi, t) = G (0, t))
    (h0 : ∀ z ∈ Icc 0 (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1, G z ≠ 0) :
    incr (fun θ => G (θ, 0)) 0 (2 * Real.pi) = incr (fun θ => G (θ, 1)) 0 (2 * Real.pi) := by
  have := wind_zero hG (by positivity) zero_le_one h0
  unfold wind at this
  rw [show (fun t => G (2 * Real.pi, t)) = fun t => G (0, t) from funext hp] at this
  linear_combination this

theorem cpt_ne (hr : 0 < r) (hinj : InjOn f (Metric.closedBall c r)) (θ : ℝ) :
    f (cpt c r θ) ≠ f c := by
  intro h
  have h1 : cpt c r θ ∈ Metric.closedBall c r := by
    simpa [cpt] using mem_ball_of (c := c) hr (k := 1) (by simp) θ
  have := hinj h1 (Metric.mem_closedBall_self hr.le) h
  simp only [cpt, add_eq_left, mul_eq_zero, Complex.ofReal_eq_zero, Complex.exp_ne_zero,
    or_false] at this
  exact hr.ne' this

/-- An injective map of a disc winds around the image of the centre (Borsuk: deform to the odd
map `θ ↦ f (c + r e^{iθ}/2) - f (c - r e^{iθ}/2)`, whose half-turn increment is `iπ` mod
`2πi`). -/
theorem wnd_center_ne (hf : Continuous f) (hr : 0 < r) (hinj : InjOn f (Metric.closedBall c r)) :
    wnd f c r (f c) ≠ 0 := by
  set e : ℝ → ℂ := fun θ => Complex.exp (θ * Complex.I) with he
  have ec : Continuous e := continuous_cexp_I
  let G : ℝ × ℝ → ℂ := fun z =>
    f (c + (((1 - z.2 / 2) * r : ℝ) : ℂ) * e z.1) - f (c + ((-(z.2 / 2) * r : ℝ) : ℂ) * e z.1)
  have hG : Continuous G := by fun_prop
  have hG0 : ∀ z ∈ Icc 0 (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1, G z ≠ 0 := by
    rintro ⟨θ, t⟩ ⟨-, ht⟩ h
    have m1 := mem_ball_of (c := c) hr (k := 1 - t / 2)
      (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩) θ
    have m2 := mem_ball_of (c := c) hr (k := -(t / 2))
      (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩) θ
    have := hinj m1 m2 (sub_eq_zero.1 h)
    have h2 : ((r : ℝ) : ℂ) * e θ = 0 := by
      have := congrArg (fun w => w - c) this
      simp only [add_sub_cancel_left] at this
      push_cast at this ⊢
      linear_combination this
    simp only [mul_eq_zero, Complex.ofReal_eq_zero, he, Complex.exp_ne_zero, or_false] at h2
    exact hr.ne' h2
  have hp : ∀ t, G (2 * Real.pi, t) = G (0, t) := fun t => by
    simp only [G, he, exp_two_pi_I', Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have key := wind_turn hG hp hG0
  have e0 : (fun θ => G (θ, 0)) = fun θ => f (cpt c r θ) - f c := funext fun θ => by
    simp [G, cpt, he]
  set g : ℝ → ℂ := fun θ => G (θ, 1) with hg
  have gc : Continuous g := hG.comp (continuous_id.prodMk continuous_const)
  have g0 : ∀ θ, g θ ≠ 0 := fun θ h => by
    have := hG0 (θ + 2 * Real.pi * (-⌊θ / (2 * Real.pi)⌋ : ℤ), 1) ?_
    · apply this
      have hper : e (θ + 2 * Real.pi * (-⌊θ / (2 * Real.pi)⌋ : ℤ)) = e θ := by
        simp only [he]; push_cast
        rw [add_mul, Complex.exp_add]
        have : (2 * (Real.pi : ℂ) * -(⌊θ / (2 * Real.pi)⌋ : ℂ)) * Complex.I =
            (-⌊θ / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp only [G]; rw [hper]; exact h
    · refine ⟨⟨?_, ?_⟩, ⟨zero_le_one, le_rfl⟩⟩
      · have := Int.floor_le (θ / (2 * Real.pi))
        have hπ := Real.pi_pos
        push_cast
        have : θ / (2 * Real.pi) * (2 * Real.pi) = θ := div_mul_cancel₀ _ (by positivity)
        nlinarith
      · have := Int.lt_floor_add_one (θ / (2 * Real.pi))
        have hπ := Real.pi_pos
        push_cast
        have : θ / (2 * Real.pi) * (2 * Real.pi) = θ := div_mul_cancel₀ _ (by positivity)
        nlinarith
  have godd : ∀ θ, g (θ + Real.pi) = - g θ := fun θ => by
    simp only [hg, G, he, exp_add_pi_I]
    have a1 : c + (((1 - 1 / 2) * r : ℝ) : ℂ) * -Complex.exp (θ * Complex.I) =
        c + ((-(1 / 2) * r : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by push_cast; ring
    have a2 : c + ((-(1 / 2) * r : ℝ) : ℂ) * -Complex.exp (θ * Complex.I) =
        c + (((1 - 1 / 2) * r : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by push_cast; ring
    rw [a1, a2]; ring
  have hπ := Real.pi_pos
  have s1 := incr_split (g := g) (x := 0) (m := Real.pi) (y := 2 * Real.pi) hπ.le (by linarith)
    gc.continuousOn fun u _ => g0 u
  have s2 := incr_shift (g := g) (x := 0) (y := Real.pi) Real.pi hπ.le gc.continuousOn
    fun u _ => g0 u
  rw [show (fun u => g (u + Real.pi)) = fun u => - g u from funext godd,
    incr_neg hπ.le gc.continuousOn fun u _ => g0 u, zero_add,
    show Real.pi + Real.pi = 2 * Real.pi by ring] at s2
  have s3 := exp_incr (g := g) hπ.le gc.continuousOn fun u _ => g0 u
  have gπ := godd 0
  rw [zero_add] at gπ
  rw [gπ, neg_div, div_self (g0 0)] at s3
  unfold wnd
  rw [← e0, key, s1, ← s2]
  intro h0
  have : incr g 0 Real.pi = 0 := by linear_combination h0 / 2
  rw [this, Complex.exp_zero] at s3
  norm_num at s3

theorem continuous_cpt (c : ℂ) (r : ℝ) : Continuous (cpt c r) := by
  unfold cpt; fun_prop

theorem cpt_two_pi (c : ℂ) (r : ℝ) : cpt c r (2 * Real.pi) = cpt c r 0 := by
  simp only [cpt, exp_two_pi_I', Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- The winding does not change for points near the centre's image. -/
theorem wnd_near (hf : Continuous f) {m : ℝ}
    (hm : ∀ θ ∈ Icc 0 (2 * Real.pi), m ≤ ‖f (cpt c r θ) - f c‖) {q : ℂ}
    (hq : ‖q - f c‖ < m) : wnd f c r q = wnd f c r (f c) := by
  let G : ℝ × ℝ → ℂ := fun z => f (cpt c r z.1) - (f c + z.2 * (q - f c))
  have hG : Continuous G := by
    have := continuous_cpt c r
    fun_prop
  have hp : ∀ t, G (2 * Real.pi, t) = G (0, t) := fun t => by simp only [G, cpt_two_pi]
  have h0 : ∀ z ∈ Icc 0 (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1, G z ≠ 0 := by
    rintro ⟨θ, t⟩ ⟨hθ, ht⟩ h
    have e1 : f (cpt c r θ) - f c = t * (q - f c) := by
      simp only [G] at h; linear_combination h
    have := hm θ hθ
    rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
    nlinarith [norm_nonneg (q - f c), ht.2]
  have := wind_turn hG hp h0
  unfold wnd
  simp only [G, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul,
    add_sub_cancel] at this
  exact this.symm

/-- A loop of `f` on the circle winds `0` around points off the image of the disc. -/
theorem wnd_out (hf : Continuous f) (hr : 0 < r) {q : ℂ}
    (hq : q ∉ f '' Metric.closedBall c r) : wnd f c r q = 0 := by
  let G : ℝ × ℝ → ℂ := fun z =>
    f (c + (((1 - z.2) * r : ℝ) : ℂ) * Complex.exp (z.1 * Complex.I)) - q
  have hG : Continuous G := by
    have := continuous_cexp_I
    fun_prop
  have hp : ∀ t, G (2 * Real.pi, t) = G (0, t) := fun t => by
    simp only [G, exp_two_pi_I', Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have h0 : ∀ z ∈ Icc 0 (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1, G z ≠ 0 := by
    rintro ⟨θ, t⟩ ⟨-, ht⟩ h
    exact hq ⟨_, mem_ball_of hr (k := 1 - t)
      (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩) θ, sub_eq_zero.1 h⟩
  have := wind_turn hG hp h0
  unfold wnd
  have e0 : (fun θ => G (θ, 0)) = fun θ => f (cpt c r θ) - q := funext fun θ => by
    simp [G, cpt]
  have e1 : (fun θ => G (θ, 1)) = fun _ => f c - q := funext fun θ => by simp [G]
  have hne : f c - q ≠ 0 := fun h =>
    hq ⟨c, Metric.mem_closedBall_self hr.le, sub_eq_zero.1 h⟩
  rw [← e0, this, e1, incr_const _ hne (by positivity)]

/-- Invariance of domain in the plane: an injective map of a closed disc sends the centre to
an interior point of the image. -/
theorem iod (hf : Continuous f) (hr : 0 < r) (hinj : InjOn f (Metric.closedBall c r)) :
    f c ∈ interior (f '' Metric.closedBall c r) := by
  have hc : ContinuousOn (fun θ => ‖f (cpt c r θ) - f c‖) (Icc 0 (2 * Real.pi)) :=
    ((hf.comp (continuous_cpt c r)).sub continuous_const).norm.continuousOn
  obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hc
  have hm : 0 < ‖f (cpt c r θ₀) - f c‖ := norm_pos_iff.2 (sub_ne_zero.2 (cpt_ne hr hinj θ₀))
  refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Metric.ball_mem_nhds _ hm) ?_)
  intro q hq
  by_contra hout
  have h1 := wnd_out hf hr hout
  rw [wnd_near hf (fun θ hθ => hmin hθ) (by rwa [Metric.mem_ball, dist_eq_norm] at hq)] at h1
  exact wnd_center_ne hf hr hinj h1

/-- The radial retraction onto the closed disc of radius `ρ` about `w`. -/
noncomputable def retr (w : ℂ) (ρ : ℝ) (v : ℂ) : ℂ := w + ((ρ / max ρ ‖v - w‖ : ℝ) : ℂ) * (v - w)

theorem continuous_retr (w : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : Continuous (retr w ρ) := by
  unfold retr
  have : Continuous fun v : ℂ => ρ / max ρ ‖v - w‖ :=
    continuous_const.div (continuous_const.max (by fun_prop)) fun v =>
      (lt_of_lt_of_le hρ (le_max_left _ _)).ne'
  fun_prop

theorem retr_mem (w : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (v : ℂ) : ‖retr w ρ v - w‖ ≤ ρ := by
  have hm : 0 < max ρ ‖v - w‖ := lt_of_lt_of_le hρ (le_max_left _ _)
  rw [retr, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hρ.le hm.le), div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le

theorem retr_eq (w : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {v : ℂ} (hv : v ∈ Metric.closedBall w ρ) :
    retr w ρ v = v := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hv
  rw [retr, max_eq_left hv, div_self hρ.ne', Complex.ofReal_one, one_mul, add_sub_cancel]

theorem toC_ofC (v : ℂ) : toC (Complex.equivRealProdCLM v) = v :=
  Complex.equivRealProdCLM.symm_apply_apply v

theorem toC_injective : Injective toC := Complex.equivRealProdCLM.symm.injective

variable {K : Set (ℝ × ℝ)}

/-- Rim points of a closed disc come from the unit circle. -/
theorem norm_of_frontier {e : Metric.closedBall (0 : ℂ) 1 → ℝ × ℝ} (he : Topology.IsEmbedding e)
    (hr : range e = K) (z : Metric.closedBall (0 : ℂ) 1) (hz : e z ∈ frontier K) :
    ‖(z : ℂ)‖ = 1 := by
  have hz1 : ‖(z : ℂ)‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.1 z.2
  by_contra hne
  have hlt : ‖(z : ℂ)‖ < 1 := lt_of_le_of_ne hz1 hne
  set ρ := 1 - ‖(z : ℂ)‖
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  let F : ℂ → ℂ := fun v => toC (e ⟨retr 0 1 v, by
    simpa using retr_mem (0 : ℂ) one_pos v⟩)
  have hF : Continuous F := continuous_toC.comp (he.continuous.comp
    ((continuous_retr 0 one_pos).subtype_mk _))
  have hsub : ∀ v ∈ Metric.closedBall (z : ℂ) ρ, v ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_eq_norm] at hv ⊢
    have := norm_le_insert' v (z : ℂ)
    simp only [ρ] at hv
    rw [sub_zero]; linarith
  have hinj : InjOn F (Metric.closedBall (z : ℂ) ρ) := by
    intro v hv v' hv' h
    have := he.injective (toC_injective h)
    simpa [retr_eq 0 one_pos (hsub v hv), retr_eq 0 one_pos (hsub v' hv')] using this
  have hi := iod hF hρ hinj
  have hFz : F z = toC (e z) := by
    simp only [F]; congr 3; exact retr_eq 0 one_pos z.2
  rw [hFz] at hi
  have hK : e z ∈ interior K := by
    refine mem_interior.2 ⟨toC ⁻¹' interior (F '' Metric.closedBall (z : ℂ) ρ), ?_,
      isOpen_interior.preimage continuous_toC, hi⟩
    intro x hx
    obtain ⟨v, -, hv⟩ := interior_subset hx
    rw [← toC_injective hv, ← hr]; exact mem_range_self _
  exact disjoint_interior_frontier.ne_of_mem hK hz rfl

/-- Points from the unit circle are not interior points of the disc. -/
theorem not_interior_of_norm {e : Metric.closedBall (0 : ℂ) 1 → ℝ × ℝ}
    (he : Topology.IsEmbedding e) (hr : range e = K) (z : Metric.closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ)‖ = 1) : e z ∉ interior K := by
  intro hin
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hin)
  set w := toC (e z)
  have hρ : 0 < ε / 2 := by positivity
  have hmem : ∀ v, Complex.equivRealProdCLM (retr w (ε / 2) v) ∈ range e := fun v => by
    rw [hr]; apply hb
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt (le_norm_toC _) ?_
    rw [toC_sub, toC_ofC]
    linarith [retr_mem w hρ v]
  let F : ℂ → ℂ := fun v => (he.toHomeomorph.symm ⟨_, hmem v⟩ : ℂ)
  have hF : Continuous F := continuous_subtype_val.comp (he.toHomeomorph.symm.continuous.comp
    ((Complex.equivRealProdCLM.continuous.comp (continuous_retr w hρ)).subtype_mk _))
  have hinj : InjOn F (Metric.closedBall w (ε / 2)) := by
    intro v hv v' hv' h
    have h1 := he.toHomeomorph.symm.injective (Subtype.ext h)
    have h2 := Complex.equivRealProdCLM.injective (congrArg Subtype.val h1)
    rwa [retr_eq w hρ hv, retr_eq w hρ hv'] at h2
  have hi := iod hF hρ hinj
  have hFw : F w = z := by
    have : (⟨_, hmem w⟩ : range e) = ⟨e z, mem_range_self z⟩ := by
      ext1
      simp only [retr_eq w hρ (Metric.mem_closedBall_self hρ.le), w]
      exact Complex.equivRealProdCLM.apply_symm_apply (e z)
    simp only [F, this]
    rw [he.toHomeomorph_symm_apply]
  rw [hFw] at hi
  have hsub : F '' Metric.closedBall w (ε / 2) ⊆ Metric.closedBall 0 1 := by
    rintro _ ⟨v, -, rfl⟩; exact Subtype.coe_prop _
  have := interior_mono hsub hi
  rw [interior_closedBall _ one_ne_zero, Metric.mem_ball, dist_zero_right] at this
  linarith

/-- `u` and `v` are joined by a path of `K` missing the arc `X`. -/
def Joined (X : Arc K) (u v : ℝ × ℝ) : Prop :=
  ∃ g : ℝ → ℝ × ℝ, Continuous g ∧ ∃ x y, x ≤ y ∧ g x = u ∧ g y = v ∧
    ∀ t ∈ Icc x y, g t ∈ K ∧ g t ∉ X.trace

theorem Joined.symm {X : Arc K} {u v : ℝ × ℝ} (h : Joined X u v) : Joined X v u := by
  obtain ⟨g, hg, x, y, hxy, hx, hy, hm⟩ := h
  exact ⟨fun t => g (-t), hg.comp continuous_neg, -y, -x, neg_le_neg hxy, by simp [hy],
    by simp [hx], fun t ht => hm (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

theorem arg_exp_I {θ : ℝ} (h : θ ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨h.1, by linarith [h.2]⟩

/-- The point at angle `θ` from `-a` on the unit circle. -/
noncomputable def cc (a : ℂ) (θ : ℝ) : ℂ := -a * Complex.exp (θ * Complex.I)

theorem norm_cc {a : ℂ} (ha : ‖a‖ = 1) (θ : ℝ) : ‖cc a θ‖ = 1 := by
  rw [cc, norm_mul, norm_neg, ha, norm_cexp_I, one_mul]

theorem cc_arg {a z : ℂ} (ha : ‖a‖ = 1) (hz : ‖z‖ = 1) : cc a (Complex.arg (-z / a)) = z := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have h := Complex.norm_mul_exp_arg_mul_I (-z / a)
  rw [norm_div, norm_neg, ha, hz, div_one, Complex.ofReal_one, one_mul] at h
  rw [cc, h]; field_simp

theorem cc_inj {a : ℂ} (ha : ‖a‖ = 1) {θ θ' : ℝ} (h : θ ∈ Ioc (-Real.pi) Real.pi)
    (h' : θ' ∈ Ioc (-Real.pi) Real.pi) (he : cc a θ = cc a θ') : θ = θ' := by
  have ha0 : -a ≠ 0 := by intro h0; rw [neg_eq_zero] at h0; subst h0; simp at ha
  rw [← arg_exp_I h, ← arg_exp_I h', mul_left_cancel₀ ha0 he]

theorem cc_pi (a : ℂ) : cc a Real.pi = a := by
  rw [cc, Complex.exp_pi_mul_I]; ring

theorem arg_mem (z : ℂ) : Complex.arg z ∈ Ioc (-Real.pi) Real.pi :=
  ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩

/-- Of three rim points other than the ends of `X`, two are joined off `X` (along the rim). -/
theorem joined_three (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) (X : Arc K) {u₁ u₂ u₃ : ℝ × ℝ}
    (h₁ : u₁ ∈ frontier K) (h₂ : u₂ ∈ frontier K) (h₃ : u₃ ∈ frontier K)
    (n₁ : u₁ ∉ ({X.src, X.tgt} : Set _)) (n₂ : u₂ ∉ ({X.src, X.tgt} : Set _))
    (n₃ : u₃ ∉ ({X.src, X.tgt} : Set _)) :
    Joined X u₁ u₂ ∨ Joined X u₁ u₃ ∨ Joined X u₂ u₃ := by
  obtain ⟨e, he, hr⟩ := hK
  have hKc := isClosed_of_disc ⟨e, he, hr⟩
  have rep : ∀ u ∈ frontier K, ∃ z : Metric.closedBall (0 : ℂ) 1, e z = u ∧ ‖(z : ℂ)‖ = 1 := by
    intro u hu
    obtain ⟨z, hz⟩ : u ∈ range e := hr ▸ hKc.frontier_subset hu
    exact ⟨z, hz, norm_of_frontier he hr z (hz ▸ hu)⟩
  obtain ⟨za, hea, hna⟩ := rep _ X.start
  obtain ⟨zb, heb, hnb⟩ := rep _ X.stop
  set a : ℂ := (za : ℂ)
  have mem : ∀ θ, cc a θ ∈ Metric.closedBall (0 : ℂ) 1 := fun θ => by
    rw [Metric.mem_closedBall, dist_zero_right, norm_cc hna]
  let g : ℝ → ℝ × ℝ := fun θ => e ⟨cc a θ, mem θ⟩
  have hg : Continuous g := he.continuous.comp (Continuous.subtype_mk (by
    unfold cc; have := continuous_cexp_I; fun_prop) _)
  set ψb := Complex.arg (-(zb : ℂ) / a)
  have hψb : cc a ψb = zb := cc_arg hna hnb
  have path : ∀ θ₁ θ₂, θ₁ ≤ θ₂ → -Real.pi < θ₁ → θ₂ < Real.pi → ψb ∉ Icc θ₁ θ₂ →
      Joined X (g θ₁) (g θ₂) := by
    intro θ₁ θ₂ h12 h1 h2 hb
    refine ⟨g, hg, θ₁, θ₂, h12, rfl, rfl, fun t ht => ⟨hr ▸ mem_range_self _, ?_⟩⟩
    have htI : t ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rintro ⟨s, hs, hes⟩
    have hes' : X.f s = e ⟨cc a t, mem t⟩ := hes
    rcases eq_or_lt_of_le hs.1 with hs1 | hs1
    · have : e za = e ⟨cc a t, mem t⟩ := by rw [hea, hs1]; exact hes'
      have h' := congrArg Subtype.val (he.injective this)
      have := cc_inj hna htI ⟨by linarith [Real.pi_pos], le_rfl⟩ (by rw [cc_pi]; exact h'.symm)
      linarith [ht.2]
    rcases eq_or_lt_of_le hs.2 with hs2 | hs2
    · have : e zb = e ⟨cc a t, mem t⟩ := by rw [heb, ← hs2]; exact hes'
      have h' := congrArg Subtype.val (he.injective this)
      have := cc_inj hna htI (arg_mem _) (by rw [hψb]; exact h'.symm)
      exact hb (by rw [show ψb = t from this.symm]; exact ht)
    · exact not_interior_of_norm he hr ⟨cc a t, mem t⟩ (norm_cc hna t)
        (by rw [← hes']; exact X.inside s ⟨hs1, hs2⟩)
  have pt : ∀ u ∈ frontier K, u ∉ ({X.src, X.tgt} : Set _) → ∃ ψ, g ψ = u ∧
      -Real.pi < ψ ∧ ψ < Real.pi ∧ ψ ≠ ψb := by
    intro u hu hn
    obtain ⟨z, hz, hnz⟩ := rep u hu
    have hgz : g (Complex.arg (-(z : ℂ) / a)) = u := by
      rw [← hz]; simp only [g]; congr 1; exact Subtype.ext (cc_arg hna hnz)
    refine ⟨_, hgz, (arg_mem _).1, lt_of_le_of_ne (arg_mem _).2 fun hπ => hn (Or.inl ?_), ?_⟩
    · show u = X.f X.a
      rw [← hgz, hπ, ← hea]; simp only [g, cc_pi]; rfl
    · intro hψ; apply hn (Or.inr ?_)
      show u = X.f X.b
      rw [← hgz, hψ, ← heb]; simp only [g, hψb]
  have side : ∀ ψ ψ', -Real.pi < ψ → ψ < Real.pi → -Real.pi < ψ' → ψ' < Real.pi → ψ ≠ ψb →
      ψ' ≠ ψb → (ψ < ψb ↔ ψ' < ψb) → Joined X (g ψ) (g ψ') := by
    intro ψ ψ' a1 a2 a3 a4 a5 a6 hs
    rcases le_total ψ ψ' with h | h
    · refine path ψ ψ' h a1 a4 fun hb => ?_
      have c : ψ < ψb := lt_of_le_of_ne hb.1 a5
      linarith [hs.1 c, hb.2]
    · refine (path ψ' ψ h a3 a2 fun hb => ?_).symm
      have c : ψ' < ψb := lt_of_le_of_ne hb.1 a6
      linarith [hs.2 c, hb.2]
  obtain ⟨ψ₁, e₁, a₁, b₁, c₁⟩ := pt u₁ h₁ n₁
  obtain ⟨ψ₂, e₂, a₂, b₂, c₂⟩ := pt u₂ h₂ n₂
  obtain ⟨ψ₃, e₃, a₃, b₃, c₃⟩ := pt u₃ h₃ n₃
  subst e₁ e₂ e₃
  by_cases d₁ : ψ₁ < ψb <;> by_cases d₂ : ψ₂ < ψb <;> by_cases d₃ : ψ₃ < ψb
  all_goals first
    | exact Or.inl (side _ _ a₁ b₁ a₂ b₂ c₁ c₂ (by tauto))
    | exact Or.inr (Or.inl (side _ _ a₁ b₁ a₃ b₃ c₁ c₃ (by tauto)))
    | exact Or.inr (Or.inr (side _ _ a₂ b₂ a₃ b₃ c₂ c₃ (by tauto)))

/-- The function `g` on `[x, y]` as a path. -/
def fpath (g : ℝ → ℝ × ℝ) (hg : Continuous g) (x y : ℝ) : Path (g x) (g y) where
  toFun u := g (aff x y u)
  continuous_toFun := hg.comp (continuous_aff _ _)
  source' := by simp [aff]
  target' := by simp [aff]

/-- The turning of a path of `K` around a rim point it misses depends only on its ends. -/
theorem incr_fun_eq (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) {p : ℝ × ℝ}
    (hp : p ∈ frontier K) {g g' : ℝ → ℝ × ℝ} (hg : Continuous g) (hg' : Continuous g')
    {x y x' y' : ℝ} (hxy : x ≤ y) (hxy' : x' ≤ y') (h1 : g x = g' x') (h2 : g y = g' y')
    (hm : ∀ t ∈ Icc x y, g t ∈ K ∧ g t ≠ p) (hm' : ∀ t ∈ Icc x' y', g' t ∈ K ∧ g' t ≠ p) :
    incr (fun t => toC (p - g t)) x y = incr (fun t => toC (p - g' t)) x' y' := by
  have e : ∀ f : ℝ → ℝ × ℝ, (fun t => toC (p - f t)) = fun t => -toC (f t - p) := fun f =>
    funext fun t => by rw [toC_sub, toC_sub]; ring
  have c1 : Continuous fun t => toC (g t - p) := continuous_toC.comp (hg.sub continuous_const)
  have c2 : Continuous fun t => toC (g' t - p) := continuous_toC.comp (hg'.sub continuous_const)
  rw [e g, e g', incr_neg hxy c1.continuousOn fun t ht => toC_ne (hm t ht).2,
    incr_neg hxy' c2.continuousOn fun t ht => toC_ne (hm' t ht).2]
  obtain ⟨Λ, hΛ⟩ := exists_lift hxy c1.continuousOn fun t ht => toC_ne (hm t ht).2
  obtain ⟨Λ', hΛ'⟩ := exists_lift hxy' c2.continuousOn fun t ht => toC_ne (hm' t ht).2
  rw [incr_eq hxy hΛ, incr_eq hxy' hΛ']
  let γ₁ : Path (g x) (g y) := (fpath g' hg' x' y').cast h1 h2
  have key := lift_paths_frontier hK hp (fpath g hg x y) γ₁
    (fun t => (hm _ (aff_mem hxy t)).1) (fun t => (hm' _ (aff_mem hxy' t)).1)
    (fun t => (hm _ (aff_mem hxy t)).2) (fun t => (hm' _ (aff_mem hxy' t)).2)
    ⟨fun u => Λ (aff x y u), hΛ.1.comp_continuous (continuous_aff _ _) (aff_mem hxy)⟩
    ⟨fun u => Λ' (aff x' y' u), hΛ'.1.comp_continuous (continuous_aff _ _) (aff_mem hxy')⟩
    (fun t => hΛ.2 _ (aff_mem hxy t)) (fun t => hΛ'.2 _ (aff_mem hxy' t))
  simpa [aff] using key

/-- `g₁` up to `y₁`, then `g₂` from `x₂` (`g₁ y₁ = g₂ x₂`). -/
noncomputable def glue (g₁ : ℝ → ℝ × ℝ) (y₁ : ℝ) (g₂ : ℝ → ℝ × ℝ) (x₂ : ℝ) (t : ℝ) : ℝ × ℝ :=
  if t ≤ y₁ then g₁ t else g₂ (t + (x₂ - y₁))

section Glue

variable {g₁ g₂ : ℝ → ℝ × ℝ} {x₁ y₁ x₂ y₂ : ℝ}

theorem glue_cont (h₁ : Continuous g₁) (h₂ : Continuous g₂) (h : g₁ y₁ = g₂ x₂) :
    Continuous (glue g₁ y₁ g₂ x₂) :=
  Continuous.if_le h₁ (h₂.comp (continuous_id.add continuous_const)) continuous_id
    continuous_const fun u hu => by simp [hu, h]

theorem glue_left {t : ℝ} (ht : t ≤ y₁) : glue g₁ y₁ g₂ x₂ t = g₁ t := if_pos ht

theorem glue_right (h : g₁ y₁ = g₂ x₂) {t : ℝ} (ht : y₁ ≤ t) :
    glue g₁ y₁ g₂ x₂ t = g₂ (t + (x₂ - y₁)) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · rw [glue_left le_rfl, h]; ring_nf
  · exact if_neg (not_le.2 ht)

theorem glue_mem (h : g₁ y₁ = g₂ x₂) {S : Set (ℝ × ℝ)}
    (h₁ : ∀ t ∈ Icc x₁ y₁, g₁ t ∈ S) (h₂ : ∀ t ∈ Icc x₂ y₂, g₂ t ∈ S) :
    ∀ t ∈ Icc x₁ (y₁ + (y₂ - x₂)), glue g₁ y₁ g₂ x₂ t ∈ S := by
  intro t ht
  rcases le_total t y₁ with h' | h'
  · rw [glue_left h']; exact h₁ t ⟨ht.1, h'⟩
  · rw [glue_right h h']; exact h₂ _ ⟨by linarith, by linarith [ht.2]⟩

theorem incr_glue {F : ℝ × ℝ → ℂ} (hF : Continuous F) (c₁ : Continuous g₁)
    (c₂ : Continuous g₂) (h : g₁ y₁ = g₂ x₂) (hx : x₁ ≤ y₁) (hy : x₂ ≤ y₂)
    (h₁ : ∀ t ∈ Icc x₁ y₁, g₁ t ∈ {z | F z ≠ 0}) (h₂ : ∀ t ∈ Icc x₂ y₂, g₂ t ∈ {z | F z ≠ 0}) :
    incr (fun t => F (glue g₁ y₁ g₂ x₂ t)) x₁ (y₁ + (y₂ - x₂)) =
      incr (fun t => F (g₁ t)) x₁ y₁ + incr (fun t => F (g₂ t)) x₂ y₂ := by
  have hc : Continuous fun t => F (glue g₁ y₁ g₂ x₂ t) := hF.comp (glue_cont c₁ c₂ h)
  have hm := glue_mem h h₁ h₂
  rw [incr_split (g := fun t => F (glue g₁ y₁ g₂ x₂ t)) hx (by linarith) hc.continuousOn
    fun t ht => hm t ht]
  congr 1
  · exact incr_congr hx hc.continuousOn (fun t ht => hm t ⟨ht.1, by linarith [ht.2]⟩)
      fun t ht => by simp only [glue_left ht.2]
  · have e1 : y₁ + (x₂ - y₁) = x₂ := by ring
    have e2 : y₁ + (y₂ - x₂) + (x₂ - y₁) = y₂ := by ring
    have c₂' : Continuous fun t => F (g₂ t) := hF.comp c₂
    have hs := incr_shift (g := fun t => F (g₂ t)) (x := y₁) (y := y₁ + (y₂ - x₂)) (x₂ - y₁)
      (by linarith) (by rw [e1, e2]; exact c₂'.continuousOn) (by rw [e1, e2]; exact h₂)
    rw [e1, e2] at hs
    rw [← hs]
    exact incr_congr (by linarith) hc.continuousOn
      (fun t ht => hm t ⟨by linarith [ht.1], ht.2⟩) fun t ht => by
        simp only [glue_right h ht.1]

end Glue

section Count

variable (X : Arc K)

/-- The winding of `X s - g t` around `[X.a, X.b] × [x, y]`. -/
noncomputable def V (g : ℝ → ℝ × ℝ) (x y : ℝ) : ℂ :=
  incr (fun s => toC (X.f s - g x)) X.a X.b + incr (fun t => toC (X.tgt - g t)) x y -
    incr (fun s => toC (X.f s - g y)) X.a X.b - incr (fun t => toC (X.src - g t)) x y

/-- `g` is a path of `K` on `[x, y]` missing the ends of `X`. -/
def GoodP (g : ℝ → ℝ × ℝ) (x y : ℝ) : Prop :=
  Continuous g ∧ x ≤ y ∧ ∀ t ∈ Icc x y, g t ∈ K ∧ g t ≠ X.src ∧ g t ≠ X.tgt

variable {X}

theorem V_count {Y : Arc K} (hT : Transverse X Y) (hE : EndsApart X Y) :
    V X Y.f Y.a Y.b = -(2 * Real.pi * Complex.I * count X Y) :=
  wind_arcs hT hE

theorem good_arc (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) {Y : Arc K} (hE : EndsApart X Y) :
    GoodP X Y.f Y.a Y.b :=
  ⟨Y.cont, Y.lt.le, fun _ ht => ⟨Y.mem (isClosed_of_disc hK) ht, ne_ends hE ht⟩⟩

theorem V_zero {g : ℝ → ℝ × ℝ} (hg : Continuous g) {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ t ∈ Icc x y, g t ∉ X.trace) : V X g x y = 0 := by
  have hG : Continuous fun z : ℝ × ℝ => toC (X.f z.1 - g z.2) :=
    continuous_toC.comp ((X.cont.comp continuous_fst).sub (hg.comp continuous_snd))
  exact wind_zero hG X.lt.le hxy fun z hz => toC_ne fun he => h z.2 hz.2 ⟨z.1, hz.1, he⟩

theorem V_ends (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) {g g' : ℝ → ℝ × ℝ} {x y x' y' : ℝ}
    (hg : GoodP X g x y) (hg' : GoodP X g' x' y') (h1 : g x = g' x') (h2 : g y = g' y') :
    V X g x y = V X g' x' y' := by
  unfold V
  rw [h1, h2, incr_fun_eq (p := X.tgt) hK X.stop hg.1 hg'.1 hg.2.1 hg'.2.1 h1 h2
      (fun t ht => ⟨(hg.2.2 t ht).1, (hg.2.2 t ht).2.2⟩)
      (fun t ht => ⟨(hg'.2.2 t ht).1, (hg'.2.2 t ht).2.2⟩),
    incr_fun_eq (p := X.src) hK X.start hg.1 hg'.1 hg.2.1 hg'.2.1 h1 h2
      (fun t ht => ⟨(hg.2.2 t ht).1, (hg.2.2 t ht).2.1⟩)
      (fun t ht => ⟨(hg'.2.2 t ht).1, (hg'.2.2 t ht).2.1⟩)]

theorem V_glue {g₁ g₂ : ℝ → ℝ × ℝ} {x₁ y₁ x₂ y₂ : ℝ} (hg₁ : GoodP X g₁ x₁ y₁)
    (hg₂ : GoodP X g₂ x₂ y₂) (h : g₁ y₁ = g₂ x₂) :
    ∃ g x y, GoodP X g x y ∧ g x = g₁ x₁ ∧ g y = g₂ y₂ ∧
      V X g x y = V X g₁ x₁ y₁ + V X g₂ x₂ y₂ := by
  have hm := glue_mem (S := {z | z ∈ K ∧ z ≠ X.src ∧ z ≠ X.tgt}) h hg₁.2.2 hg₂.2.2
  have ha : glue g₁ y₁ g₂ x₂ x₁ = g₁ x₁ := glue_left hg₁.2.1
  have hb : glue g₁ y₁ g₂ x₂ (y₁ + (y₂ - x₂)) = g₂ y₂ := by
    rw [glue_right h (by linarith [hg₂.2.1])]; ring_nf
  refine ⟨_, _, _, ⟨glue_cont hg₁.1 hg₂.1 h, by linarith [hg₁.2.1, hg₂.2.1], hm⟩, ha, hb, ?_⟩
  have t1 := incr_glue (F := fun z => toC (X.tgt - z))
    (continuous_toC.comp (continuous_const.sub continuous_id)) hg₁.1 hg₂.1 h hg₁.2.1 hg₂.2.1
    (fun t ht => toC_ne (hg₁.2.2 t ht).2.2.symm) (fun t ht => toC_ne (hg₂.2.2 t ht).2.2.symm)
  have t2 := incr_glue (F := fun z => toC (X.src - z))
    (continuous_toC.comp (continuous_const.sub continuous_id)) hg₁.1 hg₂.1 h hg₁.2.1 hg₂.2.1
    (fun t ht => toC_ne (hg₁.2.2 t ht).2.1.symm) (fun t ht => toC_ne (hg₂.2.2 t ht).2.1.symm)
  unfold V
  rw [ha, hb, t1, t2, h]
  ring

theorem good_of_joined {u v : ℝ × ℝ} (h : Joined X u v) :
    ∃ g x y, GoodP X g x y ∧ g x = u ∧ g y = v ∧ V X g x y = 0 := by
  obtain ⟨g, hg, x, y, hxy, hx, hy, hm⟩ := h
  refine ⟨g, x, y, ⟨hg, hxy, fun t ht => ⟨(hm t ht).1, fun he => (hm t ht).2 ?_,
    fun he => (hm t ht).2 ?_⟩⟩, hx, hy, V_zero hg hxy fun t ht => (hm t ht).2⟩
  · exact ⟨X.a, ⟨le_rfl, X.lt.le⟩, he.symm⟩
  · exact ⟨X.b, ⟨X.lt.le, le_rfl⟩, he.symm⟩

end Count

end A3P

end

section

open Set Function

namespace A3P

variable {K : Set (ℝ × ℝ)}

theorem not_mem_pair {a b c d : ℝ × ℝ} (h : Disjoint ({a, b} : Set _) {c, d}) :
    c ∉ ({a, b} : Set _) ∧ d ∉ ({a, b} : Set _) :=
  ⟨fun hc => Set.disjoint_left.1 h hc (Or.inl rfl),
    fun hd => Set.disjoint_left.1 h hd (Or.inr rfl)⟩

theorem disjoint_pair {a b c d : ℝ × ℝ} (hc : c ∉ ({a, b} : Set _))
    (hd : d ∉ ({a, b} : Set _)) : Disjoint ({a, b} : Set _) {c, d} := by
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  rcases hx' with rfl | rfl
  exacts [hc hx, hd hx]

theorem count_eq_of_V {X Y Y' : Arc K} (hT : Transverse X Y) (hE : EndsApart X Y)
    (hT' : Transverse X Y') (hE' : EndsApart X Y') (h : V X Y.f Y.a Y.b = V X Y'.f Y'.a Y'.b) :
    count X Y = count X Y' := by
  rw [V_count hT hE, V_count hT' hE'] at h
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact_mod_cast mul_left_cancel₀ hπ (neg_injective h)

theorem V_ne_of_single {X Y : Arc K} (hT : Transverse X Y) (hE : EndsApart X Y) {p : ℝ × ℝ}
    (hp : cross X Y = {p}) : V X Y.f Y.a Y.b ≠ 0 := by
  rw [V_count hT hE, count_single hp]
  rcases sgn_mem hT (by rw [hp]; rfl : p ∈ cross X Y) with h | h <;>
    · rw [h]; push_cast; simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- The swap law: an arc `X` splits the rim into two arcs, and the count against `X` of an arc
depends only on the sides of its ends. -/
theorem swap_law (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) : SwapLaw K := by
  intro X P Q s t hs ht h p q hp hq hTP hTQ hEP hEQ hx
  have hx' : Q.f t ∉ X.trace := h ▸ hx
  set J₁ := join P Q hs ht h
  set J₂ := join Q P ht hs h.symm
  have nP := not_mem_pair hEP
  have nQ := not_mem_pair hEQ
  have hE₁ : EndsApart X J₁ := by
    unfold EndsApart; rw [join_src, join_tgt]; exact disjoint_pair nP.1 nQ.2
  have hE₂ : EndsApart X J₂ := by
    unfold EndsApart; rw [join_src, join_tgt]; exact disjoint_pair nQ.1 nP.2
  have hT₁ : Transverse X J₁ := transverse_join hs ht h X hp hq hx hTP hTQ
  have hT₂ : Transverse X J₂ := transverse_join ht hs h.symm X hq hp hx' hTQ hTP
  apply count_eq_of_V hT₁ hE₁ hT₂ hE₂
  have gP := good_arc hK hEP
  have gQ := good_arc hK hEQ
  have g₁ := good_arc hK hE₁
  have g₂ := good_arc hK hE₂
  have s₁ : J₁.f J₁.a = P.src := join_src P Q hs ht h
  have t₁ : J₁.f J₁.b = Q.tgt := join_tgt P Q hs ht h
  have s₂ : J₂.f J₂.a = Q.src := join_src Q P ht hs h.symm
  have t₂ : J₂.f J₂.b = P.tgt := join_tgt Q P ht hs h.symm
  have zero : ∀ {g : ℝ → ℝ × ℝ} {x y : ℝ} {u v : ℝ × ℝ}, GoodP X g x y → g x = u → g y = v →
      Joined X u v → V X g x y = 0 := by
    intro g x y u v hg hu hv hj
    obtain ⟨ρ, x', y', hρ, hρx, hρy, hρ0⟩ := good_of_joined hj
    rw [V_ends hK hg hρ (hu.trans hρx.symm) (hv.trans hρy.symm), hρ0]
  have chain : ∀ {g : ℝ → ℝ × ℝ} {x y : ℝ} {u m v : ℝ × ℝ}, GoodP X g x y → g x = u →
      g y = v → Joined X u m → Joined X m v → V X g x y = 0 := by
    intro g x y u m v hg hu hv j j'
    obtain ⟨ρ, x₁, y₁, hρ, hρx, hρy, hρ0⟩ := good_of_joined j
    obtain ⟨ρ', x₂, y₂, hρ', hρx', hρy', hρ0'⟩ := good_of_joined j'
    obtain ⟨G, x', y', hG, hGx, hGy, hGV⟩ := V_glue hρ hρ' (hρy.trans hρx'.symm)
    rw [V_ends hK hg hG (by rw [hu, hGx, hρx]) (by rw [hv, hGy, hρy']), hGV, hρ0, hρ0',
      add_zero]
  have vP := V_ne_of_single hTP hEP hp
  have vQ := V_ne_of_single hTQ hEQ hq
  have T1 := joined_three (u₁ := P.src) (u₂ := P.tgt) (u₃ := Q.src) hK X P.start P.stop
    Q.start nP.1 nP.2 nQ.1
  have T2 := joined_three (u₁ := P.src) (u₂ := P.tgt) (u₃ := Q.tgt) hK X P.start P.stop
    Q.stop nP.1 nP.2 nQ.2
  have nPP : ¬ Joined X P.src P.tgt := fun j => vP (zero gP rfl rfl j)
  rcases T1 with j | j1 | j1 <;> [exact absurd j nPP; skip; skip] <;>
    rcases T2 with j | j2 | j2 <;> [exact absurd j nPP; skip; skip; exact absurd j nPP;
      skip; skip]
  · exact absurd (chain gQ rfl rfl j1.symm j2) vQ
  ·
    obtain ⟨ρ, x₁, y₁, hρ, hρx, hρy, hρ0⟩ := good_of_joined j1.symm
    obtain ⟨ρ', x₂, y₂, hρ', hρx', hρy', hρ0'⟩ := good_of_joined j2
    obtain ⟨G, x, y, hG, hGx, hGy, hGV⟩ := V_glue hρ gP hρy
    obtain ⟨G', x', y', hG', hGx', hGy', hGV'⟩ := V_glue gP hρ' hρx'.symm
    rw [V_ends hK g₁ hG' (by rw [s₁, hGx']; rfl) (by rw [t₁, hGy', hρy']), hGV',
      V_ends hK g₂ hG (by rw [s₂, hGx, hρx]) (by rw [t₂, hGy]; rfl), hGV, hρ0, hρ0',
      add_zero, zero_add]
  ·
    rw [zero g₁ s₁ t₁ j2, zero g₂ s₂ t₂ j1.symm]
  · exact absurd (chain gQ rfl rfl j1.symm j2) vQ

end A3P

namespace A3

variable {K : Set (ℝ × ℝ)}

/-- The signs fix the orders up to reversing all three. -/
theorem three_arcs (hK : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) (T : Three' K) :
    ((T.order 0 ↔ T.order 1) ↔ T.σ 0 2 = T.σ 1 2) ∧
      ((T.order 1 ↔ T.order 2) ↔ T.σ 0 1 = T.σ 0 2) :=
  three_arcs_of_swap (A3P.swap_law hK) T

end A3

end
