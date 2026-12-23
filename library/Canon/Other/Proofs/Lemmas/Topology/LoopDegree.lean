import Canon.Other.Proofs.Lemmas.Topology.LoopSign
import Mathlib.Data.Sign.Basic

/-!
# The winding of a loop in the circle as a signed count

The winding number of a differentiable loop in the circle is the number of preimages of a regular
value, each counted with the sign of the speed there. So two families of loops with corresponding
points off the base point, run through in corresponding directions, have the same total winding.
-/

noncomputable section

open Real Set Filter
open scoped Topology

namespace Canon

/-- The sign of the angular speed of a curve in the circle. -/
def turnSign (g : ℝ → Circle) (t : ℝ) : ℤ :=
  (SignType.sign (deriv (fun s => (g s : ℂ)) t / g t).im : SignType)

/-- Near a point where a real function is an integer `n` with nonzero derivative, its floor is
`n` on one side and `n - 1` on the other. -/
lemma eventually_floor_of_deriv_ne_zero {h : ℝ → ℝ} {z : ℝ} {n : ℤ} {d : ℝ}
    (hd : HasDerivAt h d z) (hz : h z = n) (hd0 : d ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ m : ℤ, h (z - δ) ≠ m ∧ h (z + δ) ≠ m) ∧
      ⌊h (z + δ)⌋ - ⌊h (z - δ)⌋ = (SignType.sign d : SignType) := by
  have hp : Tendsto (fun δ => z + δ) (𝓝[>] (0 : ℝ)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.add continuous_id).tendsto' 0 z (add_zero z)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      simp [(mem_Ioi.1 hδ).ne']
  have hm : Tendsto (fun δ => z - δ) (𝓝[>] (0 : ℝ)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.sub continuous_id).tendsto' 0 z (sub_zero z)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      simp [(mem_Ioi.1 hδ).ne']
  have hs : ∀ᶠ y in 𝓝[≠] z, 0 < slope h z y * d :=
    (hd.tendsto_slope.mul_const d).eventually_const_lt (mul_self_pos.2 hd0)
  have hc : ∀ᶠ y in 𝓝[≠] z, |h y - n| < 1 :=
    nhdsWithin_le_nhds (((hd.continuousAt.sub continuousAt_const).abs).eventually_lt
      continuousAt_const (by simp [hz]))
  filter_upwards [hp.eventually hs, hm.eventually hs, hp.eventually hc, hm.eventually hc,
    self_mem_nhdsWithin] with δ s1 s2 c1 c2 hδ
  rw [mem_Ioi] at hδ
  simp only [slope_def_field, hz, add_sub_cancel_left, sub_sub_cancel_left] at s1 s2
  have h1 : 0 < (h (z + δ) - n) * d := by
    rwa [div_mul_eq_mul_div, div_pos_iff_of_pos_right hδ] at s1
  have h2 : (h (z - δ) - n) * d < 0 := by
    rwa [div_mul_eq_mul_div, div_neg, neg_pos, div_lt_iff₀ hδ, zero_mul] at s2
  have key : ∀ x : ℝ, |x - n| < 1 → (0 < x - n → ⌊x⌋ = n ∧ ∀ m : ℤ, x ≠ m) ∧
      (x - n < 0 → ⌊x⌋ = n - 1 ∧ ∀ m : ℤ, x ≠ m) := by
    refine fun x hx => ⟨fun hp => ?_, fun hn => ?_⟩ <;> obtain ⟨a, b⟩ := abs_lt.1 hx
    · refine ⟨Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩, fun m e => ?_⟩
      rw [e] at hp b
      have : (n : ℤ) < m := by exact_mod_cast (by linarith : (n : ℝ) < m)
      have : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (n : ℤ) + 1)
      omega
    · refine ⟨Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩, fun m e => ?_⟩
      rw [e] at hn a
      have : m < n := by exact_mod_cast (by linarith : (m : ℝ) < n)
      have : n - 1 < m := by exact_mod_cast (by linarith : ((n : ℝ) - 1) < m)
      omega
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · obtain ⟨e1, f1⟩ := (key _ c1).2 (by nlinarith)
    obtain ⟨e2, f2⟩ := (key _ c2).1 (by nlinarith)
    refine ⟨fun m => ⟨f2 m, f1 m⟩, ?_⟩
    simp [e1, e2, sign_neg hneg]
  · obtain ⟨e1, f1⟩ := (key _ c1).1 (by nlinarith)
    obtain ⟨e2, f2⟩ := (key _ c2).2 (by nlinarith)
    refine ⟨fun m => ⟨f2 m, f1 m⟩, ?_⟩
    simp [e1, e2, sign_pos hpos]

/-- The change of the floor of a function between two non-integral values is the signed number of
its integral values in between, if all of these are simple. -/
theorem floor_sub_floor_eq_sum {h : ℝ → ℝ} (hc : Continuous h) (Z : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b → (∀ m : ℤ, h a ≠ m ∧ h b ≠ m) →
      (∀ t, t ∈ Z ↔ t ∈ Ioo a b ∧ ∃ m : ℤ, h t = m) →
      (∀ t ∈ Z, DifferentiableAt ℝ h t ∧ deriv h t ≠ 0) →
      ⌊h b⌋ - ⌊h a⌋ = ∑ t ∈ Z, ((SignType.sign (deriv h t) : SignType) : ℤ) := by
  have flat : ∀ {a b : ℝ}, a ≤ b → (∀ t ∈ Icc a b, ∀ m : ℤ, h t ≠ m) → ⌊h b⌋ = ⌊h a⌋ := by
    intro a b hab hno
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : h b < (⌊h a⌋ : ℝ) := Int.floor_lt.1 hlt
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc' hab hc.continuousOn
        ⟨h1.le, Int.floor_le (h a)⟩
      exact hno t ht _ e
    · have h1 : h a < (⌊h b⌋ : ℝ) := Int.floor_lt.1 hlt
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc hab hc.continuousOn
        ⟨h1.le, Int.floor_le (h b)⟩
      exact hno t ht _ e
  induction Z using Finset.induction_on_max with
  | empty =>
    intro a b hab hends hZ _
    rw [Finset.sum_empty, sub_eq_zero]
    refine flat hab fun t ht m e => ?_
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · exact (hends m).1 e
    rcases eq_or_lt_of_le ht.2 with rfl | h2
    · exact (hends m).2 e
    simpa using (hZ t).2 ⟨⟨h1, h2⟩, m, e⟩
  | insert z s hzs ih =>
    intro a b hab hends hZ hreg
    obtain ⟨⟨haz, hzb⟩, n, hn⟩ := (hZ z).1 (Finset.mem_insert_self _ _)
    obtain ⟨hd, hd0⟩ := hreg z (Finset.mem_insert_self _ _)
    have hgap : ∀ᶠ δ in 𝓝[>] (0 : ℝ), a < z - δ ∧ z + δ < b ∧ ∀ x ∈ s, x < z - δ := by
      have e1 : ∀ᶠ δ in 𝓝 (0 : ℝ), a < z - δ :=
        ((continuous_const.sub continuous_id).tendsto' 0 z (sub_zero z)).eventually_const_lt haz
      have e2 : ∀ᶠ δ in 𝓝 (0 : ℝ), z + δ < b :=
        ((continuous_const.add continuous_id).tendsto' 0 z (add_zero z)).eventually_lt_const hzb
      have e3 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x ∈ s, x < z - δ := (Finset.eventually_all s).2 fun x hx =>
        ((continuous_const.sub continuous_id).tendsto' 0 z (sub_zero z)).eventually_const_lt
          (hzs x hx)
      exact nhdsWithin_le_nhds (e1.and (e2.and e3))
    obtain ⟨δ, ⟨hni, hjump⟩, ⟨ha', hb', hs'⟩, hδ⟩ :=
      ((eventually_floor_of_deriv_ne_zero hd.hasDerivAt hn hd0).and
        (hgap.and self_mem_nhdsWithin)).exists
    have hzns : z ∉ s := fun hz => lt_irrefl _ (hzs z hz)
    have hleft := ih ha'.le (fun m => ⟨(hends m).1, (hni m).1⟩) (fun t => by
      refine ⟨fun ht => ?_, fun ⟨ht, m, hm⟩ => ?_⟩
      · obtain ⟨⟨h1, -⟩, hm⟩ := (hZ t).1 (Finset.mem_insert_of_mem ht)
        exact ⟨⟨h1, hs' t ht⟩, hm⟩
      · refine Finset.mem_of_mem_insert_of_ne
          ((hZ t).2 ⟨⟨ht.1, by linarith [ht.2]⟩, m, hm⟩) (by rintro rfl; linarith [ht.2]))
      fun t ht => hreg t (Finset.mem_insert_of_mem ht)
    have hright : ⌊h b⌋ = ⌊h (z + δ)⌋ := flat hb'.le fun t ht m e => by
      rcases eq_or_lt_of_le ht.2 with rfl | h2
      · exact (hends m).2 e
      rcases Finset.mem_insert.1 ((hZ t).2 ⟨⟨by linarith [ht.1], h2⟩, m, e⟩) with rfl | h3
      · linarith [ht.1]
      · linarith [ht.1, hs' t h3]
    rw [Finset.sum_insert hzns, hright, ← hleft, ← hjump]
    ring

variable {g : ℝ → Circle}

/-- The winding of a loop is the signed number of preimages of a regular value in a period. -/
theorem exists_sum_turnSign (hd : Differentiable ℝ fun t => (g t : ℂ))
    (hp : Function.Periodic g 1) {k : ℤ} (hk : HasLogShift (fun t => (g t : ℂ)) k) {c : Circle}
    {a : ℝ} (ha : g a ≠ c) (hreg : ∀ t, g t = c → deriv (fun s => (g s : ℂ)) t ≠ 0) :
    ∃ Z : Finset ℝ, (∀ t, t ∈ Z ↔ t ∈ Ioo a (a + 1) ∧ g t = c) ∧ k = ∑ t ∈ Z, turnSign g t := by
  obtain ⟨hfin, -⟩ := loopSign_eq_neg_one_pow_ncard hd hp ha hreg
  have hc : Continuous g := Topology.IsInducing.subtypeVal.continuous_iff.2 hd.continuous
  obtain ⟨θ, k', hθ, hl, hk'⟩ := exists_angle hc hp
  obtain rfl : k' = k := (hasLogShift_of_angle hθ hl hk').unique hk
  obtain ⟨α, rfl⟩ : ∃ α, Circle.exp α = c := ⟨Complex.arg c, Circle.exp_arg c⟩
  let h : ℝ → ℝ := fun t => (θ t - α) / (2 * π)
  have hint : ∀ t, (∃ m : ℤ, h t = m) ↔ g t = Circle.exp α := fun t => by
    rw [← hl, Circle.exp_eq_exp]
    refine exists_congr fun m => ?_
    rw [div_eq_iff (by positivity), sub_eq_iff_eq_add']
  have hh : ∀ t ∈ hfin.toFinset, DifferentiableAt ℝ h t ∧ deriv h t ≠ 0 ∧
      turnSign g t = (SignType.sign (deriv h t) : SignType) := by
    intro t ht
    obtain ⟨-, hgt⟩ := hfin.mem_toFinset.1 ht
    obtain ⟨d, hdt, hderiv⟩ := exists_hasDerivAt_angle hθ hl (hd t)
    have hd0 : d ≠ 0 := fun h => hreg t hgt (by rw [hderiv, h]; simp)
    have hh : HasDerivAt h (d / (2 * π)) t := (hdt.sub_const α).div_const _
    refine ⟨hh.differentiableAt, ?_, ?_⟩
    · rw [hh.deriv]; positivity
    · rw [turnSign, hderiv, mul_div_cancel_left₀ _ (Circle.coe_ne_zero _), hh.deriv]
      simp [sign_mul, div_eq_mul_inv, Real.pi_pos]
  have hna : ∀ m : ℤ, h a ≠ m ∧ h (a + 1) ≠ m := fun m =>
    ⟨fun e => ha ((hint a).1 ⟨m, e⟩), fun e => ha ((hp a).symm.trans ((hint _).1 ⟨m, e⟩))⟩
  have hsum := floor_sub_floor_eq_sum (h := h) ((hθ.sub continuous_const).div_const _)
    hfin.toFinset (le_add_of_nonneg_right zero_le_one) hna
    (fun t => by rw [hfin.mem_toFinset, hint]; rfl) fun t ht => ⟨(hh t ht).1, (hh t ht).2.1⟩
  have hk1 : h (a + 1) = h a + k' := by
    simp only [h, hk']
    field_simp
    ring
  refine ⟨hfin.toFinset, fun t => hfin.mem_toFinset, ?_⟩
  rw [Finset.sum_congr rfl fun t ht => (hh t ht).2.2, ← hsum, hk1, Int.floor_add_intCast]
  ring

/-- A change of parameter multiplies the turning sign by the sign of its speed. -/
lemma turnSign_of_eventually_eq_comp {g' : ℝ → Circle} {u : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hg : DifferentiableAt ℝ (fun s => (g' s : ℂ)) (u t))
    (h : ∀ᶠ x in 𝓝 t, g x = g' (u x)) :
    deriv (fun s => (g s : ℂ)) t = ((deriv u t : ℝ) : ℂ) * deriv (fun s => (g' s : ℂ)) (u t) ∧
      turnSign g t = (SignType.sign (deriv u t) : SignType) * turnSign g' (u t) := by
  have e : deriv (fun s => (g s : ℂ)) t =
      ((deriv u t : ℝ) : ℂ) * deriv (fun s => (g' s : ℂ)) (u t) := by
    have h1 := hg.hasDerivAt.scomp t hu.hasDerivAt
    rw [Complex.real_smul] at h1
    exact (h1.congr_of_eventuallyEq (h.mono fun x hx => congrArg Subtype.val hx)).deriv
  refine ⟨e, ?_⟩
  rw [turnSign, turnSign, e, h.self_of_nhds, mul_div_assoc]
  simp [sign_mul, Complex.mul_im]

/-- Two signed families of loops in the circle have the same total winding if over a non-empty
open set of values their points correspond under keys, with corresponding directions. -/
theorem sum_winding_eq_of_match {ι κ X : Type*} [Fintype ι] [Fintype κ] {g : ι → ℝ → Circle}
    {g' : κ → ℝ → Circle} {σ : ι → ℤˣ} {σ' : κ → ℤˣ} {k : ι → ℤ} {k' : κ → ℤ}
    {key : ι → ℝ → X} {key' : κ → ℝ → X} {S : Set Circle} (hS : IsOpen S) (hne : S.Nonempty)
    (hd : ∀ i, Differentiable ℝ fun t => (g i t : ℂ))
    (hd' : ∀ j, Differentiable ℝ fun t => (g' j t : ℂ))
    (hp : ∀ i, Function.Periodic (g i) 1) (hp' : ∀ j, Function.Periodic (g' j) 1)
    (hkp : ∀ i, Function.Periodic (key i) 1) (hkp' : ∀ j, Function.Periodic (key' j) 1)
    (hk : ∀ i, HasLogShift (fun t => (g i t : ℂ)) (k i))
    (hk' : ∀ j, HasLogShift (fun t => (g' j t : ℂ)) (k' j))
    (hinj : ∀ i i' s t, g i s ∈ S → key i s = key i' t → i = i' ∧ ∃ n : ℤ, t = s + n)
    (hinj' : ∀ j j' s t, g' j s ∈ S → key' j s = key' j' t → j = j' ∧ ∃ n : ℤ, t = s + n)
    (hmatch : ∀ i t, g i t ∈ S → ∃ (j : κ) (u : ℝ → ℝ), key' j (u t) = key i t ∧
      DifferentiableAt ℝ u t ∧ (∀ᶠ x in 𝓝 t, g i x = g' j (u x)) ∧
      0 < ((σ i : ℤ) : ℝ) * ((σ' j : ℤ) : ℝ) * deriv u t)
    (hsurj : ∀ j s, g' j s ∈ S → ∃ i t, key i t = key' j s ∧ g i t = g' j s) :
    ∑ i, (σ i : ℤ) * k i = ∑ j, (σ' j : ℤ) * k' j := by
  classical
  obtain ⟨c, hc1, hc⟩ := exists_common_regular_value_mem (ι := ι ⊕ κ) (Sum.elim g g')
    (by rintro (i | i); exacts [hd i, hd' i]) (by rintro (i | i); exacts [hp i, hp' i]) hS hne
  have hex : ∀ f : ℝ → Circle, Differentiable ℝ (fun t => (f t : ℂ)) →
      (∀ t, f t = c → deriv (fun s => (f s : ℂ)) t ≠ 0) → ∃ a, f a ≠ c := fun f _ hreg => by
    by_contra hall
    push Not at hall
    exact hreg 0 (hall 0) (by simp [show (fun s => (f s : ℂ)) = fun _ => (c : ℂ) from
      funext fun s => by rw [hall s]])
  choose a ha using fun i => hex (g i) (hd i) fun t => hc (.inl i) t
  choose a' ha' using fun j => hex (g' j) (hd' j) fun t => hc (.inr j) t
  choose Z hZ hsum using fun i =>
    exists_sum_turnSign (hd i) (hp i) (hk i) (ha i) fun t => hc (.inl i) t
  choose Z' hZ' hsum' using fun j =>
    exists_sum_turnSign (hd' j) (hp' j) (hk' j) (ha' j) fun t => hc (.inr j) t
  have hshift : ∀ (f : ℝ → Circle) b, Function.Periodic f 1 → f b ≠ c → ∀ t, f t = c →
      ∃ n : ℤ, t + n ∈ Ioo b (b + 1) ∧ f (t + n) = c := fun f b hf hb t ht => by
    refine ⟨-⌊t - b⌋, ?_, by rw [← ht]; simpa using hf.int_mul (-⌊t - b⌋) t⟩
    have h1 := Int.floor_le (t - b)
    have h2 := Int.lt_floor_add_one (t - b)
    refine ⟨lt_of_le_of_ne (by push_cast; linarith) fun e => hb ?_, by push_cast; linarith⟩
    rw [e, ← ht]
    simpa using hf.int_mul (-⌊t - b⌋) t
  -- each point over `c` of the first family has one of the second, with the same sign
  have step : ∀ p ∈ Finset.univ.sigma Z, ∃ q ∈ Finset.univ.sigma Z',
      key' q.1 q.2 = key p.1 p.2 ∧
        (σ' q.1 : ℤ) * turnSign (g' q.1) q.2 = (σ p.1 : ℤ) * turnSign (g p.1) p.2 := by
    rintro ⟨i, t⟩ hp0
    obtain ⟨-, ht⟩ := (hZ i t).1 (Finset.mem_sigma.1 hp0).2
    obtain ⟨j, u, hkey, hu, hev, hsgn⟩ := hmatch i t (ht ▸ hc1)
    have hju : g' j (u t) = c := hev.self_of_nhds.symm.trans ht
    obtain ⟨n, hn, hgn⟩ := hshift (g' j) (a' j) (hp' j) (ha' j) (u t) hju
    have hkn : key' j (u t + n) = key' j (u t) := by simpa using (hkp' j).int_mul n (u t)
    refine ⟨⟨j, u t + n⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, (hZ' j _).2 ⟨hn, hgn⟩⟩,
      hkn.trans hkey, ?_⟩
    obtain ⟨-, hts⟩ := turnSign_of_eventually_eq_comp (g := g i) (u := fun x => u x + n)
      (hu.add_const _) (hd' j _) (hev.mono fun x hx => hx.trans (by
        simpa using ((hp' j).int_mul n (u x)).symm))
    rw [hts, deriv_add_const]
    rcases Int.units_eq_one_or (σ i) with e | e <;>
      rcases Int.units_eq_one_or (σ' j) with e' | e' <;>
      simp only [e, e', Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at hsgn ⊢ <;>
      rcases lt_trichotomy (deriv u t) 0 with h | h | h <;>
      simp [sign_pos, h] at hsgn ⊢ <;> linarith
  choose f hf hkey hsgn using step
  simp only [hsum, hsum', Finset.mul_sum]
  rw [Finset.sum_sigma' Finset.univ Z fun i t => (σ i : ℤ) * turnSign (g i) t,
    Finset.sum_sigma' Finset.univ Z' fun j t => (σ' j : ℤ) * turnSign (g' j) t]
  refine Finset.sum_bij f hf (fun p hp p' hp' e => ?_) (fun q hq => ?_) fun p hp => (hsgn p hp).symm
  · have hk : key p.1 p.2 = key p'.1 p'.2 := by rw [← hkey p hp, ← hkey p' hp', e]
    obtain ⟨h1, h1'⟩ := (hZ _ _).1 (Finset.mem_sigma.1 hp).2
    obtain ⟨h2, h2'⟩ := (hZ _ _).1 (Finset.mem_sigma.1 hp').2
    obtain ⟨hi, n, hn⟩ := hinj _ _ _ _ (h1' ▸ hc1) hk
    obtain ⟨i, t⟩ := p
    obtain ⟨i', t'⟩ := p'
    obtain rfl := hi
    have b1 : (n : ℝ) < 1 := by linarith [h1.1, h2.2]
    have b2 : (-1 : ℝ) < n := by linarith [h1.2, h2.1]
    have : n = 0 := by
      have : n < 1 := by exact_mod_cast b1
      have : -1 < n := by exact_mod_cast b2
      omega
    simp_all
  · obtain ⟨j, s⟩ := q
    obtain ⟨h1, h1'⟩ := (hZ' _ _).1 (Finset.mem_sigma.1 hq).2
    obtain ⟨i, t, hkt, hgt⟩ := hsurj j s (h1' ▸ hc1)
    obtain ⟨n, hn, hgn⟩ := hshift (g i) (a i) (hp i) (ha i) t (hgt.trans h1')
    have hmem : (⟨i, t + n⟩ : Σ _ : ι, ℝ) ∈ Finset.univ.sigma Z :=
      Finset.mem_sigma.2 ⟨Finset.mem_univ _, (hZ i _).2 ⟨hn, hgn⟩⟩
    refine ⟨_, hmem, ?_⟩
    have hk1 := hkey _ hmem
    rw [show key i (t + n) = key' j s from
      (show key i (t + n) = key i t by simpa using (hkp i).int_mul n t).trans hkt] at hk1
    obtain ⟨h2, h2'⟩ := (hZ' _ _).1 (Finset.mem_sigma.1 (hf _ hmem)).2
    generalize f ⟨i, t + n⟩ hmem = q at hk1 h2 h2'
    obtain ⟨j', s'⟩ := q
    obtain ⟨rfl, m, hm⟩ := hinj' _ _ _ _ (h2' ▸ hc1) hk1
    have b1 : (m : ℝ) < 1 := by linarith [h1.2, h2.1]
    have b2 : (-1 : ℝ) < m := by linarith [h1.1, h2.2]
    have : m = 0 := by
      have : m < 1 := by exact_mod_cast b1
      have : -1 < m := by exact_mod_cast b2
      omega
    simp_all

end Canon

end
