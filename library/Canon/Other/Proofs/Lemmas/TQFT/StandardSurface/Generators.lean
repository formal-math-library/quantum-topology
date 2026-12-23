import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.UniversalTuple
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Quarters

/-!
# Generators of the fundamental group of the surface of the rounded handlebody

The switches at the points where the equator crosses the axis give loops `upperLoop k` around the
holes on the upper sheet and loops `arcLoop k` across them. They satisfy the relation of the
double of a disc with `g` holes and generate the fundamental group, which is therefore a quotient
of the standard surface group.
-/

noncomputable section

open Set
open scoped Topology unitInterval
open Canon.SurfaceWord Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

variable (g) in
/-- The right end of the `k`-th segment of the axis inside the planar domain; the base point
beyond the last one. -/
def rightEnd (k : ℕ) : Surface g := lift g true (3 * (k : ℝ) + 2, 0)

variable (g) in
/-- The left end of the `k`-th segment of the axis inside the planar domain. -/
def leftEnd : ℕ → Surface g
  | 0 => base g
  | k + 1 => lift g true (3 * (k : ℝ) + 4, 0)

/-- An axis point of the planar domain. -/
theorem inRegion_axis {x : ℝ} (h₁ : |x| ≤ 3 * g + 2)
    (h₂ : ∀ i : Fin g, 1 ≤ |x - 3 * ((i : ℕ) + 1)|) : InRegion g (x, 0) := fun k => by
  cases k with
  | none =>
    have := sq_le_sq.2 (h₁.trans (le_abs_self _))
    simp [factor]; linarith
  | some i =>
    have := h₂ i
    simp [factor]; linarith

/-- A point of a segment is outside the holes. -/
theorem inRegion_segment {k : ℕ} (hk : k ≤ g) {x : ℝ} (h₁ : -(3 * (g : ℝ) + 2) ≤ x)
    (h₂ : k = 0 ∨ 3 * (k : ℝ) + 1 ≤ x) (h₃ : x ≤ 3 * (k : ℝ) + 2) : InRegion g (x, 0) := by
  have hk' : (k : ℝ) ≤ g := by exact_mod_cast hk
  refine inRegion_axis (abs_le.2 ⟨h₁, by linarith⟩) fun i => ?_
  rcases Nat.lt_or_ge (i : ℕ) k with h | h
  · have hi : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h
    rcases h₂ with h₂ | h₂
    · omega
    · rw [abs_of_nonneg] <;> linarith
  · have hi : (k : ℝ) ≤ (i : ℕ) := by exact_mod_cast h
    rw [abs_of_neg] <;> linarith

/-- The lift of a point of the axis on the equator lies in all quarters. -/
theorem lift_axis_mem {x : ℝ} (h : profile g !₂[x, 0, 0] ≤ 0) (q : Bool × Bool) :
    lift g true (x, 0) ∈ quarter g q := by
  rcases h.lt_or_eq with h | h
  · have : lift g true (x, 0) = base g := by
      refine dif_neg fun e => ?_
      have e' : rounded g !₂[x, 0, sign true * √(profile g !₂[x, 0, 0])] = 0 := e
      rw [rounded, profile_congr (q' := !₂[x, 0, 0]) (by simp) (by simp)] at e'
      simp [Real.sqrt_eq_zero'.2 h.le] at e'
      linarith
    exact this ▸ base_mem q
  · have hr : InRegion g (x, 0) := fun k => factor_nonneg h.ge k
    have e := incl_lift (g := g) true hr
    simp [quarter, e, h]

/-- The profile is not positive at the right ends. -/
theorem profile_rightEnd_nonpos (k : ℕ) : profile g !₂[3 * (k : ℝ) + 2, 0, 0] ≤ 0 := by
  refine not_lt.1 fun h => ?_
  have h' := profile_pos_iff.1 h
  rcases Nat.lt_or_ge k g with hk | hk
  · have := h' (some ⟨k, hk⟩)
    simp [factor] at this
    ring_nf at this
    norm_num at this
  · have := h' none
    have hgk : (g : ℝ) ≤ k := by exact_mod_cast hk
    simp only [factor] at this
    simp at this
    nlinarith

/-- The right ends lie in all quarters. -/
theorem rightEnd_mem (k : ℕ) (q : Bool × Bool) : rightEnd g k ∈ quarter g q :=
  lift_axis_mem (profile_rightEnd_nonpos k) q

/-- The left ends lie in all quarters. -/
theorem leftEnd_mem (k : ℕ) (q : Bool × Bool) : leftEnd g k ∈ quarter g q := by
  rcases k with _ | k
  · exact base_mem q
  refine lift_axis_mem (not_lt.1 fun h => ?_) q
  have h' := profile_pos_iff.1 h
  rcases Nat.lt_or_ge k g with hk | hk
  · have := h' (some ⟨k, hk⟩)
    simp [factor] at this
    ring_nf at this
    norm_num at this
  · have := h' none
    have hgk : (g : ℝ) ≤ k := by exact_mod_cast hk
    simp only [factor] at this
    simp at this
    nlinarith

/-- A point in the plane of the axis is joined to a right end inside two quarters. -/
theorem joinedIn_segment {k : ℕ} (hk : k ≤ g) {x : ℝ} (h₁ : -(3 * (g : ℝ) + 2) ≤ x)
    (h₂ : k = 0 ∨ 3 * (k : ℝ) + 1 ≤ x) (h₃ : x ≤ 3 * (k : ℝ) + 2) (s s' τ : Bool) :
    JoinedIn (quarter g (s, τ) ∩ quarter g (s', τ)) (lift g τ (x, 0)) (rightEnd g k) := by
  let f : I → ℝ × ℝ := fun t => ((1 - (t : ℝ)) * x + t * (3 * (k : ℝ) + 2), 0)
  have hf : ∀ t, InRegion g (f t) := fun t => by
    have ht := t.2
    refine inRegion_segment hk ?_ (h₂.imp id fun h => ?_) ?_ <;>
      nlinarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) g, Nat.cast_nonneg (α := ℝ) k]
  refine ⟨{ toFun := fun t => lift g τ (f t)
            continuous_toFun := continuous_lift τ (by fun_prop) hf
            source' := by simp [f]
            target' := ?_ }, fun t => ?_⟩
  · have h0 : profile g !₂[3 * (k : ℝ) + 2, 0, 0] = 0 := le_antisymm (profile_rightEnd_nonpos k)
      (profile_nonneg_of_factor_nonneg
        (inRegion_segment hk (by linarith) (Or.inr (by linarith)) le_rfl))
    simp only [f, rightEnd, Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, lift, h0,
      Real.sqrt_zero, mul_zero]
  · exact ⟨lift_mem (q := (s, τ)) (hf t) (by simp [f]),
      lift_mem (q := (s', τ)) (hf t) (by simp [f])⟩

/-- A point of the arc of a hole is joined to the right end before it inside two quarters. -/
theorem joinedIn_arc (i : Fin g) {x : ℝ} (hx : |x - 3 * ((i : ℕ) + 1)| ≤ 1) (s τ τ' : Bool) :
    JoinedIn (quarter g (s, τ) ∩ quarter g (s, τ'))
      (lift g true (x, sign s * √(1 - (x - 3 * ((i : ℕ) + 1)) ^ 2))) (rightEnd g i) := by
  set c : ℝ := 3 * ((i : ℕ) + 1)
  let f : I → ℝ × ℝ := fun t => ((1 - (t : ℝ)) * x + t * (c - 1),
    sign s * √(1 - ((1 - (t : ℝ)) * x + t * (c - 1) - c) ^ 2))
  have hfac : ∀ t, factor g (some i) !₂[(f t).1, (f t).2, 0] = 0 := fun t => by
    obtain ⟨hl, hr⟩ := abs_le.1 hx
    have ht := t.2
    have hb : |(1 - (t : ℝ)) * x + t * (c - 1) - c| ≤ 1 :=
      abs_le.2 ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    simp [factor, f, mul_pow, ← show c = 3 * (((i : ℕ) : ℝ) + 1) from rfl,
      Real.sq_sqrt (sub_nonneg.2 (sq_le_one_iff_abs_le_one _ |>.2 hb))]
  have hf : ∀ t, InRegion g (f t) := fun t k => by
    rcases eq_or_ne k (some i) with rfl | hk
    · exact (hfac t).ge
    · exact (factor_pos_of_nonpos (hfac t).le hk.symm).le
  refine ⟨{ toFun := fun t => lift g true (f t)
            continuous_toFun := continuous_lift true (by fun_prop) hf
            source' := by simp [f]
            target' := ?_ }, fun t => ?_⟩
  · simp [f, rightEnd, c, show 3 * (((i : ℕ) : ℝ) + 1) - 1 = 3 * ((i : ℕ) : ℝ) + 2 by ring]
    congr 2
    simp; right; ring_nf; simp
  · have hz : incl (lift g true (f t)) 2 = 0 := by
      simp [incl_lift true (hf t), profile_eq_zero (hfac t)]
    have hy : 0 ≤ sign s * incl (lift g true (f t)) 1 := by
      simp [incl_lift true (hf t), f, ← mul_assoc, Real.sqrt_nonneg]
    exact ⟨⟨hy, by simp [hz]⟩, ⟨hy, by simp [hz]⟩⟩

/-- A point of the rim is joined to the base point inside two quarters. -/
theorem joinedIn_rim {x : ℝ} (hx : |x| ≤ 3 * (g : ℝ) + 2) (s τ τ' : Bool) :
    JoinedIn (quarter g (s, τ) ∩ quarter g (s, τ'))
      (lift g true (x, sign s * rim g x)) (base g) := by
  set R : ℝ := 3 * (g : ℝ) + 2
  let f : I → ℝ × ℝ := fun t => ((1 - (t : ℝ)) * x + t * -R,
    sign s * rim g ((1 - (t : ℝ)) * x + t * -R))
  have hb : ∀ t : I, ((1 - (t : ℝ)) * x + t * -R) ^ 2 ≤ R ^ 2 := fun t => by
    obtain ⟨hl, hr⟩ := abs_le.1 hx
    have ht := t.2
    rw [sq_le_sq, abs_of_nonneg (show 0 ≤ R by positivity)]
    exact abs_le.2 ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hf : ∀ t, InRegion g (f t) := fun t => inRegion_rim (hb t)
  refine ⟨{ toFun := fun t => lift g true (f t)
            continuous_toFun := continuous_lift true (by unfold f rim; fun_prop) hf
            source' := by simp [f]
            target' := ?_ }, fun t => ?_⟩
  · convert lift_plane (p := base g) (b := true) (by simp) using 2
    simp [f, plane, rim, R]
    right; ring_nf; simp
  · have hfac : factor g none !₂[(f t).1, (f t).2, 0] = 0 := by
      have := Real.sq_sqrt (sub_nonneg.2 (hb t))
      simp only [R] at this
      simp [factor, f, mul_pow, rim, R]
      ring_nf at this ⊢
      linarith
    have hz : incl (lift g true (f t)) 2 = 0 := by
      simp [incl_lift true (hf t), profile_eq_zero hfac]
    have hy : 0 ≤ sign s * incl (lift g true (f t)) 1 := by
      rw [incl_lift true (hf t)]
      simp [f, ← mul_assoc, rim, Real.sqrt_nonneg]
    exact ⟨⟨hy, by simp [hz]⟩, ⟨hy, by simp [hz]⟩⟩

variable (g)

/-- The switch between two quarters at the `k`-th right end. -/
def crossing (q q' : Bool × Bool) (k : ℕ) : FundamentalGroup (Surface g) (base g) :=
  switch (rightEnd_mem (g := g) k q) (rightEnd_mem k q')

variable {g}

/-- Crossings compose. -/
theorem crossing_mul (q q' q'' : Bool × Bool) (k : ℕ) :
    crossing g q q' k * crossing g q' q'' k = crossing g q q'' k :=
  switch_mul_switch _ _ _

/-- At a left end the crossings from the arc before it and the segment after it compose. -/
theorem crossing_mul_left {k : ℕ} (hk : k < g) :
    crossing g (true, true) (true, false) k * crossing g (true, false) (false, false) (k + 1) =
      crossing g (true, true) (false, true) (k + 1) *
        crossing g (false, true) (false, false) k := by
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hreg : InRegion g (3 * (k : ℝ) + 4, 0) :=
    inRegion_segment (k := k + 1) hk (by linarith) (Or.inr (by push_cast; linarith))
      (by push_cast; linarith)
  have hfac : factor g (some ⟨k, hk⟩) !₂[3 * (k : ℝ) + 4, 0, 0] = 0 := by
    simp [factor]; ring
  have hlift : ∀ τ, lift g τ (3 * (k : ℝ) + 4, 0) = leftEnd g (k + 1) := fun τ => by
    simp [leftEnd, lift, profile_eq_zero hfac]
  have hseg : ∀ s s' τ, switch (rightEnd_mem (g := g) (k + 1) (s, τ))
      (rightEnd_mem (k + 1) (s', τ)) = switch (leftEnd_mem (k + 1) (s, τ))
        (leftEnd_mem (k + 1) (s', τ)) := fun s s' τ =>
    switch_eq_of_joinedIn (hlift τ ▸ joinedIn_segment (k := k + 1) hk (by linarith)
      (Or.inr (by push_cast; linarith)) (by push_cast; linarith) s s' τ) _ _ _ _
  have harc : ∀ s τ τ', switch (rightEnd_mem (g := g) k (s, τ)) (rightEnd_mem k (s, τ')) =
      switch (leftEnd_mem (k + 1) (s, τ)) (leftEnd_mem (k + 1) (s, τ')) := fun s τ τ' => by
    refine switch_eq_of_joinedIn ?_ _ _ _ _
    have h := joinedIn_arc ⟨k, hk⟩ (x := 3 * (k : ℝ) + 4) (by simp; ring_nf; simp) s τ τ'
    convert h using 2
    rw [leftEnd]
    congr 2
    simp; right; ring_nf; simp
  simp only [crossing, hseg, harc, switch_mul_switch]

/-- The crossings at the base point's segment and at the last arc are trivial. -/
theorem crossing_zero (s s' τ : Bool) : crossing g (s, τ) (s', τ) 0 = 1 := by
  refine (switch_eq_of_joinedIn ?_ (base_mem _) (base_mem _) _ _).trans (switch_base _ _)
  have h := joinedIn_segment (g := g) (k := 0) (Nat.zero_le _)
    (x := -(3 * (g : ℝ) + 2)) le_rfl (Or.inl rfl)
    (by simp; linarith [Nat.cast_nonneg (α := ℝ) g]) s s' τ
  convert h using 1
  exact (lift_plane (p := base g) (b := τ) (by simp)).symm.trans (by simp [plane])

/-- Beyond the rim the right ends are the base point. -/
theorem rightEnd_eq_base {k : ℕ} (hk : g < k) : rightEnd g k = base g := by
  refine dif_neg fun e => ?_
  have hneg : profile g !₂[3 * (k : ℝ) + 2, 0, 0] < 0 := by
    refine not_le.1 fun h => ?_
    have := factor_nonneg h none
    have : (g : ℝ) + 1 ≤ k := by exact_mod_cast hk
    simp [factor] at *
    nlinarith
  have e' : rounded g !₂[3 * (k : ℝ) + 2, 0, sign true *
      √(profile g !₂[3 * (k : ℝ) + 2, 0, 0])] = 0 := e
  rw [rounded, profile_congr (q' := !₂[3 * (k : ℝ) + 2, 0, 0]) (by simp) (by simp)] at e'
  simp [Real.sqrt_eq_zero'.2 hneg.le] at e'
  linarith

/-- Beyond the last hole the crossings through the equator are trivial. -/
theorem crossing_eq_one_of_le {k : ℕ} (hk : g ≤ k) (s τ τ' : Bool) :
    crossing g (s, τ) (s, τ') k = 1 := by
  refine (switch_eq_of_joinedIn ?_ (base_mem _) (base_mem _) _ _).trans (switch_base _ _)
  rcases hk.eq_or_lt with rfl | hk
  · have h := joinedIn_rim (g := g) (x := 3 * (g : ℝ) + 2) (by rw [abs_of_nonneg (by positivity)])
      s τ τ'
    refine (JoinedIn.symm ?_)
    convert h using 2
    simp [rightEnd, rim]
  · rw [rightEnd_eq_base hk]
    exact JoinedIn.refl ⟨base_mem _, base_mem _⟩

variable (g)

/-- The loop around the `k`-th hole on the upper sheet. -/
def upperLoop (k : ℕ) : FundamentalGroup (Surface g) (base g) :=
  crossing g (true, true) (false, true) k * (crossing g (true, true) (false, true) (k + 1))⁻¹

/-- The loop across the `k`-th hole. -/
def arcLoop (k : ℕ) : FundamentalGroup (Surface g) (base g) :=
  (crossing g (true, true) (true, false) k)⁻¹

/-- The generators as a tuple. -/
def loops : Tuple (FundamentalGroup (Surface g) (base g)) := ⟨upperLoop g, arcLoop g⟩

variable {g}

/-- The products of the upper loops are the inverse crossings of the upper sheet. -/
theorem prefixProd_upperLoop (k : ℕ) :
    prefixProd (loops g).x k = (crossing g (true, true) (false, true) k)⁻¹ := by
  induction k with
  | zero => rw [prefixProd_zero, crossing_zero, inv_one]
  | succ k ih => rw [prefixProd_succ, ih]; exact inv_mul_cancel_left _ _

/-- The products of the lower loops are the inverse crossings of the lower sheet. -/
theorem prefixProd_lowerLoop {k : ℕ} (hk : k ≤ g) :
    prefixProd (loops g).y k = (crossing g (true, false) (false, false) k)⁻¹ := by
  induction k with
  | zero => rw [prefixProd_zero, crossing_zero, inv_one]
  | succ k ih =>
    have h1 := crossing_mul (g := g) (true, true) (true, false) (false, false) k
    rw [← crossing_mul (g := g) (true, true) (false, true) (false, false) k] at h1
    have h2 := crossing_mul_left hk
    rw [prefixProd_succ, ih (by omega)]
    rw [← eq_inv_mul_iff_mul_eq] at h1 h2
    rw [h1, h2]
    simp only [Tuple.y, loops, upperLoop, arcLoop]
    group

/-- The generators satisfy the relation. -/
theorem relation_loops : (loops g).Relation g := by
  rw [Tuple.Relation, prefixProd_upperLoop, prefixProd_lowerLoop le_rfl, inv_inj]
  have h := crossing_mul (g := g) (true, true) (false, true) (false, false) g
  have h' := crossing_mul (g := g) (true, true) (true, false) (false, false) g
  rw [crossing_eq_one_of_le le_rfl, one_mul] at h'
  rw [crossing_eq_one_of_le le_rfl, mul_one] at h
  rw [h, h']

variable (g) in
/-- The map from the standard surface group. -/
def presentation :
    PresentedGroup {orientableWord g} →* FundamentalGroup (Surface g) (base g) :=
  representationOfTuple (loops g) relation_loops

/-- The loops generate the fundamental group. -/
theorem presentation_surjective : Function.Surjective (presentation g) := by
  rw [← MonoidHom.range_eq_top]
  set S := (presentation g).range
  have hof : ∀ x, (loops g).standard g x ∈ S := fun x =>
    ⟨PresentedGroup.of x, by
      show representationOfTuple (loops g) relation_loops (PresentedGroup.of x) = _
      unfold representationOfTuple
      exact PresentedGroup.toGroup.of _⟩
  have hV : ∀ k ≤ g, prefixProd (loops g).x k ∈ S ∧
      ∀ i < k, (loops g).x i ∈ S ∧ (loops g).s i ∈ S := by
    intro k
    induction k with
    | zero =>
      exact fun _ => ⟨by rw [prefixProd_zero]; exact S.one_mem,
        fun i hi => absurd hi i.not_lt_zero⟩
    | succ k ih =>
      intro hk
      obtain ⟨hp, hi⟩ := ih (by omega)
      have hconj : ∀ {a : FundamentalGroup (Surface g) (base g)},
          prefixProd (loops g).x k * a * (prefixProd (loops g).x k)⁻¹ ∈ S → a ∈ S :=
              fun {a} ha => by
        have := S.mul_mem (S.mul_mem (S.inv_mem hp) ha) hp
        rwa [show (prefixProd (loops g).x k)⁻¹ * (prefixProd (loops g).x k * a *
          (prefixProd (loops g).x k)⁻¹) * prefixProd (loops g).x k = a by group] at this
      have hx : (loops g).x k ∈ S := hconj (by
        simpa [Tuple.standard] using hof (⟨k, hk⟩, 1))
      have hs : (loops g).s k ∈ S := hconj (by
        simpa [Tuple.standard] using hof (⟨k, hk⟩, 0))
      refine ⟨prefixProd_succ (loops g).x k ▸ S.mul_mem hp hx, fun i hik => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hik with h | rfl
      · exact hi i h
      · exact ⟨hx, hs⟩
  have hA : ∀ k ≤ g, crossing g (true, true) (false, true) k ∈ S := fun k hk => by
    simpa [prefixProd_upperLoop] using S.inv_mem (hV k hk).1
  have hF : ∀ k ≤ g, crossing g (true, true) (true, false) k ∈ S := fun k hk => by
    rcases hk.eq_or_lt with rfl | hk
    · rw [crossing_eq_one_of_le le_rfl]; exact S.one_mem
    · simpa [loops, arcLoop] using S.inv_mem ((hV g le_rfl).2 k hk).2
  have hB : ∀ k ≤ g, crossing g (true, false) (false, false) k ∈ S ∧
      crossing g (false, true) (false, false) k ∈ S := by
    have hH : ∀ k ≤ g, crossing g (true, false) (false, false) k ∈ S →
        crossing g (false, true) (false, false) k ∈ S := fun k hk hb => by
      rw [eq_inv_mul_of_mul_eq (crossing_mul (g := g) (true, true) (false, true) (false, false) k),
        ← crossing_mul (g := g) (true, true) (true, false) (false, false) k]
      exact S.mul_mem (S.inv_mem (hA k hk)) (S.mul_mem (hF k hk) hb)
    intro k
    induction k with
    | zero =>
      have h0 : crossing g (true, false) (false, false) 0 ∈ S := by
        rw [crossing_zero]; exact S.one_mem
      exact fun _ => ⟨h0, hH 0 (Nat.zero_le _) h0⟩
    | succ k ih =>
      intro hk
      have hb : crossing g (true, false) (false, false) (k + 1) ∈ S := by
        rw [eq_inv_mul_of_mul_eq (crossing_mul_left hk)]
        exact S.mul_mem (S.inv_mem (hF k (by omega)))
          (S.mul_mem (hA _ hk) (ih (by omega)).2)
      exact ⟨hb, hH _ hk hb⟩
  refine eq_top_of_switch_mem fun q q'' p h h'' => ?_
  have hm : p ∈ quarter g (q.1, q''.2) := ⟨h.1, h''.2⟩
  rw [← switch_mul_switch h hm h'']
  refine S.mul_mem ?_ ?_
  · -- across the equator
    rcases eq_or_ne q.2 q''.2 with e | e
    · revert hm; rw [← e]; exact fun hm => by rw [switch_self]; exact S.one_mem
    have hz : incl p 2 = 0 := by
      obtain ⟨s, τ⟩ := q
      have := h.2; have := h''.2
      cases τ <;> cases hq : q''.2 <;> simp_all [sign] <;> linarith
    obtain ⟨k, hk⟩ := (height_eq_zero_iff p).1 hz
    have hy := h.1
    have hp : ∀ r : ℝ, 0 ≤ r → r ^ 2 = incl p 1 ^ 2 → sign q.1 * r = incl p 1 := fun r hr h2 => by
      have hb : r = sign q.1 * incl p 1 :=
        (pow_left_inj₀ hr hy two_ne_zero).1 (by simp [mul_pow, h2])
      simp [hb, ← mul_assoc]
    cases k with
    | none =>
      have hx : |incl p 0| ≤ 3 * (g : ℝ) + 2 := by
        have := hk; simp [factor] at this
        exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (incl p 1)]) (by positivity)
      have hr : sign q.1 * rim g (incl p 0) = incl p 1 := hp _ (Real.sqrt_nonneg _) (by
        have := hk; simp [factor] at this
        rw [rim, Real.sq_sqrt] <;> nlinarith [sq_nonneg (incl p 1)])
      rw [switch_eq_of_joinedIn (a := base g) (b := p) ?_ (base_mem _) (base_mem _),
        switch_base]
      · exact S.one_mem
      · have := (joinedIn_rim hx q.1 q.2 q''.2).symm
        rwa [hr, show ((incl p 0, incl p 1) : ℝ × ℝ) = plane p from rfl,
          lift_plane (by simp [hz])] at this
    | some i =>
      have hk' : (incl p 0 - 3 * ((i : ℕ) + 1)) ^ 2 + incl p 1 ^ 2 = 1 := by
        have := hk; simp [factor] at this; linarith
      have hx : |incl p 0 - 3 * ((i : ℕ) + 1)| ≤ 1 :=
        (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (incl p 1)])
      have hr := hp _ (Real.sqrt_nonneg (1 - (incl p 0 - 3 * ((i : ℕ) + 1)) ^ 2)) (by
        rw [Real.sq_sqrt] <;> nlinarith [sq_nonneg (incl p 1)])
      have hj := (joinedIn_arc i hx q.1 q.2 q''.2).symm
      rw [hr, show ((incl p 0, incl p 1) : ℝ × ℝ) = plane p from rfl,
        lift_plane (by simp [hz])] at hj
      rw [switch_eq_of_joinedIn hj (rightEnd_mem _ _) (rightEnd_mem _ _)]
      show crossing g (q.1, q.2) (q.1, q''.2) i ∈ S
      have hFi := hF i i.2.le
      have hHi := (hB i i.2.le).2
      rcases q with ⟨_ | _, _ | _⟩ <;> cases hq : q''.2 <;> simp [hq] at e <;>
        first
          | exact hFi
          | exact hHi
          | (simpa [crossing, switch_inv] using S.inv_mem hFi)
          | (simpa [crossing, switch_inv] using S.inv_mem hHi)
  · -- across the vertical plane
    rcases eq_or_ne q.1 q''.1 with e | e
    · revert hm; rw [e]; exact fun hm => by rw [switch_self]; exact S.one_mem
    have hy : incl p 1 = 0 := by
      obtain ⟨s, τ⟩ := q''
      have := h''.1; have := h.1
      cases s <;> cases hq : q.1 <;> simp_all [sign] <;> linarith
    obtain ⟨k, hk, h₁, h₂, h₃⟩ : ∃ k, k ≤ g ∧ -(3 * (g : ℝ) + 2) ≤ incl p 0 ∧
        (k = 0 ∨ 3 * (k : ℝ) + 1 ≤ incl p 0) ∧ incl p 0 ≤ 3 * (k : ℝ) + 2 := by
      have h0 := factor_incl_nonneg p none
      simp [factor, hy] at h0
      obtain ⟨hl, hr⟩ := abs_le.1 (abs_le_of_sq_le_sq h0
        (by positivity : (0 : ℝ) ≤ 3 * g + 2))
      have hex : ∃ k : ℕ, incl p 0 ≤ 3 * (k : ℝ) + 2 := ⟨g, hr⟩
      classical
      refine ⟨Nat.find hex, Nat.find_min' hex hr, hl, ?_, Nat.find_spec hex⟩
      refine or_iff_not_imp_left.2 fun h0' => ?_
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0'
      have hlt := Nat.find_min hex (m := k) (by omega)
      have hkg : k < g := by have := Nat.find_min' hex hr; omega
      have hf := factor_incl_nonneg p (some ⟨k, hkg⟩)
      simp [factor, hy] at hf
      rw [hk]; push_cast
      rw [not_le] at hlt
      rcases le_abs.1 hf with h | h <;> linarith
    have hj := (joinedIn_segment hk h₁ h₂ h₃ q.1 q''.1 q''.2).symm
    rw [← hy, show ((incl p 0, incl p 1) : ℝ × ℝ) = plane p from rfl,
      lift_plane h''.2] at hj
    rw [switch_eq_of_joinedIn hj (rightEnd_mem _ _) (rightEnd_mem _ _)]
    show crossing g (q.1, q''.2) (q''.1, q''.2) k ∈ S
    have hAi := hA k hk
    have hBi := (hB k hk).1
    rcases q'' with ⟨_ | _, _ | _⟩ <;> cases hq : q.1 <;> simp [hq] at e <;>
      first
        | exact hAi
        | exact hBi
        | (simpa [crossing, switch_inv] using S.inv_mem hAi)
        | (simpa [crossing, switch_inv] using S.inv_mem hBi)

end Canon.StandardSurface

end
