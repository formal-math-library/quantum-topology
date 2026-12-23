import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.MemberSlides
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.ExchangeLayout

/-!
# The slides of the two members

At the parameters `± 1` the parts of the members which the exchange compares are joined by
slides: over rows where the values and the critical values avoid all windows, from the middle
rows over one strip of the last time to their upper columns, and over the lowest row from the cut
at the origin to an end.

## Main results

* `TangleGeneral.Values.joins_slide_full`, `joins_slide_idle`, `joins_slide_start`: **the parts
  give points of one component.**
-/

open CategoryTheory Simplicial Set CobordismGeneral.Generation CobordismGeneral.Exchange
open CobordismGeneral.Sites.ExchangePlane

noncomputable section

namespace TangleGeneral.Values

/-- A frame of the plane, to read the cuts of a member of the exchange. -/
def planeFraming : FramingSpace (0 + 2) (0 + 3) :=
  ⟨fun i ↦ Pi.single i.castSucc 1, (Pi.linearIndependent_single_one (Fin 3) ℝ).comp _
    (Fin.castSucc_injective _)⟩

variable {ε : ℝ} (hε : |ε| ≤ 1)

/-- The cuts of a member of the exchange. -/
theorem member_cut (v : Fin 4) :
    (memberSheet (j := 0) (c := 0) (Nat.zero_le _) planeFraming ε hε).cutLo v PUnit.unit =
        (1 - ε) / 2 * leftCuts.lo v + (1 + ε) / 2 * rightCuts.lo v ∧
      (memberSheet (j := 0) (c := 0) (Nat.zero_le _) planeFraming ε hε).cutHi v PUnit.unit =
        (1 - ε) / 2 * leftCuts.hi v + (1 + ε) / 2 * rightCuts.hi v :=
  (exchangeSheet_intervals (hc := Nat.zero_le _) (B₀ := planeFraming) (Bs := exchangeRows)
    (σ := ContinuousMap.const PUnit.{1} ε) (hσ := fun _ ↦ hε) PUnit.unit v 0 0).1

/-- The cuts of the member at `1`. -/
theorem cuts_one (v : Fin 4) :
    (1 - (1 : ℝ)) / 2 * leftCuts.lo v + (1 + 1) / 2 * rightCuts.lo v =
        ![-(9 / 2), -(1 / 1024), 13 / 32, 7 / 2] v ∧
      (1 - (1 : ℝ)) / 2 * leftCuts.hi v + (1 + 1) / 2 * rightCuts.hi v =
        ![-(7 / 2), 1 / 1024, 7 / 16, 9 / 2] v := by
  fin_cases v <;> norm_num [rightCuts, Strips.four]

/-- The cuts of the member at `-1`. -/
theorem cuts_neg_one (v : Fin 4) :
    (1 - (-1 : ℝ)) / 2 * leftCuts.lo v + (1 + -1) / 2 * rightCuts.lo v =
        ![-(9 / 2), -(7 / 16), -(1 / 1024), 7 / 2] v ∧
      (1 - (-1 : ℝ)) / 2 * leftCuts.hi v + (1 + -1) / 2 * rightCuts.hi v =
        ![-(7 / 2), -(13 / 32), 1 / 1024, 9 / 2] v := by
  fin_cases v <;> norm_num [leftCuts, Strips.four]

variable {Z : Local.Diagram 3} {τ : ModelTheory Z} (hτ : τ.AllowsSheared) {a b e : ℕ}
  {f f₁ : ⦋a⦌ ⟶ ⦋3⦌} {g g₁ : ⦋b⦌ ⟶ ⦋3⦌} {k k₁ : ⦋e⦌ ⟶ ⦋1⦌}

include hτ

/-- **Slides over rows where the values and the critical values avoid all windows.** The vertices
of the first direction stay; each cut is usable over the whole slide, the rows stay, or lie over
the middle one, or below it left of the middle cut, and zero is off the span unless the strips of
the last time stay. -/
theorem joins_slide_full (h : ε = 1 ∨ ε = -1)
    (hcut : ∀ i, (f.toOrderHom i = 1 ∨ f.toOrderHom i = 2) →
      ((ε = 1 ∧ f.toOrderHom i = 2 ∨ ε = -1 ∧ f.toOrderHom i = 1) ∧
        1 ≤ g.toOrderHom 0 ∧ 1 ≤ g₁.toOrderHom 0) ∨
      (ε = 1 ∧ f.toOrderHom i = 1 ∨ ε = -1 ∧ f.toOrderHom i = 2) ∧
        ((g.toOrderHom (Fin.last b) ≤ 1 ∧ g₁.toOrderHom (Fin.last b) ≤ 1) ∨
          2 ≤ g.toOrderHom 0 ∧ 2 ≤ g₁.toOrderHom 0))
    (hcrit : g = g₁ ∨ (2 ≤ g.toOrderHom 0 ∧ 2 ≤ g₁.toOrderHom 0) ∨
      (g.toOrderHom (Fin.last b) ≤ 1 ∧ g₁.toOrderHom (Fin.last b) ≤ 1) ∧
        (ε = 1 ∧ f.toOrderHom (Fin.last a) ≤ 1 ∨ ε = -1 ∧ 2 ≤ f.toOrderHom 0))
    (hzero : k = k₁ ∨ (2 ≤ g.toOrderHom 0 ∧ 2 ≤ g₁.toOrderHom 0) ∨
      (g.toOrderHom (Fin.last b) ≤ 1 ∧ g₁.toOrderHom (Fin.last b) ≤ 1) ∨
        (ε = 1 ∧ 2 ≤ f.toOrderHom 0 ∨ ε = -1 ∧ f.toOrderHom (Fin.last a) ≤ 1)) :
    ((exchangeLayout (fun _ : ℝ ↦ ε) contDiff_const fun _ ↦ hε).toSheet τ 0).Joins
      ((exchangeLayout (fun _ : ℝ ↦ ε) contDiff_const fun _ ↦ hε).toSheet τ 0)
      f g k f g₁ k₁ := by
  have hlow : ∀ {v : Fin 4}, v ≤ 1 → exchangeRows.hi v ≤ -(1 / 32) := fun hv ↦
    (exchangeRows_bounds _).2.2.1 (Fin.le_def.1 hv)
  have hhigh : ∀ {v : Fin 4}, 2 ≤ v → 1 / 32 ≤ exchangeRows.lo v := fun hv ↦
    (exchangeRows_bounds _).2.2.2.2.2.1 (Fin.le_def.1 hv)
  have hmid : ∀ {v : Fin 4}, 1 ≤ v → -(1 / 16) ≤ exchangeRows.lo v := fun hv ↦
    (exchangeRows_bounds _).2.2.2.1 (Fin.le_def.1 hv)
  set S := memberSheet (j := 0) (c := 0) (Nat.zero_le _) planeFraming ε hε
  intro mk
  refine joins_exchangeLayout hτ hε (f := f) (f' := f) (g := g) (g' := g₁) (k := k) (k' := k₁)
    (fun i ↦ S.cutLo (f.toOrderHom i) PUnit.unit)
    (fun i ↦ S.cutHi (f.toOrderHom i) PUnit.unit)
    (fun i ↦ min (exchangeRows.lo (g.toOrderHom i)) (exchangeRows.lo (g₁.toOrderHom i)))
    (fun i ↦ max (exchangeRows.hi (g.toOrderHom i)) (exchangeRows.hi (g₁.toOrderHom i)))
    (-(1 / 10000)) (1 / 10000) (fun i v hv ↦ ?_) (fun i v hv ↦ ?_)
    (fun _ v _ ↦ ⟨(lastStrips_bounds v).1, (lastStrips_bounds v).2.1⟩) le_rfl le_rfl
    (fun i x y hx hx' hy hy' hy₂ ↦ ?_) (fun i x y hx hx' hy hy' hs ↦ ?_) ?_ fun _ ↦ rfl
  · obtain rfl : v = f.toOrderHom i := hv.elim id id
    exact ⟨(member_cut hε _).1.le, (member_cut hε _).2.ge⟩
  · rcases hv with rfl | rfl
    exacts [⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩]
  · refine side_of_cut h hy₂ hx hx' fun hv ↦ ?_
    rcases hcut i hv with ⟨e', e₀, e₁⟩ | ⟨e', ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩⟩
    · exact Or.inl ⟨e', (le_min (hmid e₀) (hmid e₁)).trans hy⟩
    · exact Or.inr ⟨e', le_abs.2 (Or.inr (by linarith [hy'.trans (max_le (hlow e₀) (hlow e₁))]))⟩
    · exact Or.inr ⟨e', le_abs.2 (Or.inl ((le_min (hhigh e₀) (hhigh e₁)).trans hy))⟩
  · rcases hcrit with rfl | ⟨e₀, e₁⟩ | ⟨⟨e₀, e₁⟩, he⟩
    · simp only [min_self, max_self] at hy hy'
      refine fun hl ↦ absurd (abs_le.2 ⟨hl.1.le, hl.2.le⟩) (not_le.2 ?_)
      rcases mem_exchangeRows ⟨hy, hy'⟩ with e' | ⟨-, e₁, e₂⟩
      · rcases le_abs.1 e' with e' | e'
        · exact lt_abs_time_outer hε e' hs
        · exact absurd hs (slope_neg_of_le hε (by linarith)).ne
      · exact lt_abs_time_inner h e₁ e₂ hs
    · refine fun hl ↦ absurd (abs_le.2 ⟨hl.1.le, hl.2.le⟩) (not_le.2 ?_)
      exact lt_abs_time_upper h ((le_min
        (hhigh (e₀.trans (g.toOrderHom.monotone (Fin.zero_le i))))
        (hhigh (e₁.trans (g₁.toOrderHom.monotone (Fin.zero_le i))))).trans hy) hs
    · have hy₁ : y ≤ -(1 / 32) := hy'.trans
        (max_le (hlow ((g.toOrderHom.monotone (Fin.le_last i)).trans e₀))
          (hlow ((g₁.toOrderHom.monotone (Fin.le_last i)).trans e₁)))
      have hy₀ := (le_min (exchangeRows_bounds (g.toOrderHom i : ℕ)).1
        (exchangeRows_bounds (g₁.toOrderHom i : ℕ)).1).trans hy
      rcases he with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
      · have := hx'.trans (cut_end_bounds.1 ⟨rfl, hv⟩)
        have h2 := time_critical_lt (a := x - 3 / 16 * 1 * y) (b := y) (by linarith) hy₁ hs
        exact fun hl ↦ by
          have := hl.1
          simp only [sheared] at this
          linarith
      · have := (cut_end_bounds.2.1 ⟨rfl, hv⟩).trans hx
        obtain ⟨hs', hv'⟩ := critical_mirror hs
        have h2 := time_critical_lt (b := y) (by linarith) hy₁ hs'
        exact fun hl ↦ by
          have := hl.2
          simp only [sheared] at this
          linarith
  · rcases hzero with hk | ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ | he | he
    · exact Or.inr (Or.inr (Or.inr (Or.inr hk)))
    · exact Or.inr (Or.inr (Or.inl ((le_min (hhigh e₀) (hhigh e₁)).trans' (by norm_num))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((max_le (hlow e₀) (hlow e₁)).trans (by norm_num)))))
    · exact Or.inl (cut_end_bounds.2.2.1 he)
    · exact Or.inr (Or.inl (cut_end_bounds.2.2.2 he))

/-- **The middle row over one strip of the last time slides to its upper column**: the upper strip
for the member at `1`, the lower one for the member at `-1`. -/
theorem joins_slide_idle
    (hk : ε = 1 ∧ (∀ i, k.toOrderHom i = 1) ∨ ε = -1 ∧ ∀ i, k.toOrderHom i = 0)
    (hg : ∀ i, 1 ≤ g.toOrderHom i ∧ g.toOrderHom i ≤ 2)
    (hg₁ : ∀ i, 1 ≤ g₁.toOrderHom i ∧ g₁.toOrderHom i ≤ 2) :
    ((exchangeLayout (fun _ : ℝ ↦ ε) contDiff_const fun _ ↦ hε).toSheet τ 0).Joins
      ((exchangeLayout (fun _ : ℝ ↦ ε) contDiff_const fun _ ↦ hε).toSheet τ 0)
      f g k f g₁ k := by
  have hY : ∀ i v, v = g.toOrderHom i ∨ v = g₁.toOrderHom i →
      -(1 / 16) ≤ exchangeRows.lo v ∧ exchangeRows.hi v ≤ 1 / 16 := fun i v hv ↦ by
    obtain ⟨h, h'⟩ : 1 ≤ v ∧ v ≤ 2 := by
      rcases hv with rfl | rfl
      exacts [hg i, hg₁ i]
    exact ⟨(exchangeRows_bounds _).2.2.2.1 (Fin.le_def.1 h),
      (exchangeRows_bounds _).2.2.2.2.1 (Fin.le_def.1 h')⟩
  rcases hk with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · intro mk
    refine joins_exchangeLayout hτ hε (f := f) (f' := f) (g := g) (g' := g₁) (k := k) (k' := k)
      (fun i ↦ ![-(9 / 2), -(1 / 1024), 13 / 32, 7 / 2] (f.toOrderHom i))
      (fun i ↦ ![-(7 / 2), 1 / 1024, 7 / 16, 9 / 2] (f.toOrderHom i)) (fun _ ↦ -(1 / 16))
      (fun _ ↦ 1 / 16) (1 / 20000) (1 / 10000) (fun i v hv ↦ ?_) hY (fun i v hv ↦ ?_)
      (by norm_num) le_rfl (fun i x y hx hx' hy hy' hy₂ ↦ ?_)
      (fun i x y _ _ hy hy' hs hl ↦ ?_) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) fun _ ↦ rfl
    · obtain rfl : v = f.toOrderHom i := hv.elim id id
      exact ⟨(cuts_one _).1.ge, (cuts_one _).2.le⟩
    · obtain rfl : v = 1 := (hv.elim id id).trans (hk i)
      exact ⟨(lastStrips_bounds _).2.2.2.1 le_rfl, (lastStrips_bounds _).2.1⟩
    · generalize f.toOrderHom i = u at hx hx' ⊢
      fin_cases u <;> simp [exchangeAbove] at hx hx' ⊢ <;> norm_num at hx hx' ⊢
      · have := one_le_sheared_of_le (s := 1) (a := x) (b := y) (by simp) hy₂ (by linarith)
        constructor <;> linarith
      · have := sheared_centre_le (a := x) (b := y) (abs_le.2 ⟨by linarith, by linarith⟩)
          (abs_le.2 ⟨by linarith, by linarith⟩)
        linarith
      · have := lt_sheared_right (a := x) (b := y) ⟨by linarith, by linarith⟩ (by linarith)
          (by linarith)
        constructor <;> linarith
      · have := sheared_le_neg_one_of_le (s := 1) (a := x) (b := y) (by simp) hy₂ (by linarith)
        linarith
    · have hb : |y| ≤ 1 / 16 := abs_le.2 ⟨hy, hy'⟩
      simp only [sheared, mul_one] at hl hs
      rcases time_nonpos_or_lt hb hs with e | e <;> linarith [hl.1, hl.2]
  · intro mk
    refine joins_exchangeLayout hτ hε (f := f) (f' := f) (g := g) (g' := g₁) (k := k) (k' := k)
      (fun i ↦ ![-(9 / 2), -(7 / 16), -(1 / 1024), 7 / 2] (f.toOrderHom i))
      (fun i ↦ ![-(7 / 2), -(13 / 32), 1 / 1024, 9 / 2] (f.toOrderHom i)) (fun _ ↦ -(1 / 16))
      (fun _ ↦ 1 / 16) (-(1 / 10000)) (-(1 / 20000)) (fun i v hv ↦ ?_) hY (fun i v hv ↦ ?_)
      le_rfl (by norm_num) (fun i x y hx hx' hy hy' hy₂ ↦ ?_)
      (fun i x y _ _ hy hy' hs hl ↦ ?_) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) fun _ ↦ rfl
    · obtain rfl : v = f.toOrderHom i := hv.elim id id
      exact ⟨(cuts_neg_one _).1.ge, (cuts_neg_one _).2.le⟩
    · obtain rfl : v = 0 := (hv.elim id id).trans (hk i)
      exact ⟨(lastStrips_bounds _).1, (lastStrips_bounds _).2.2.2.2 rfl⟩
    · generalize f.toOrderHom i = u at hx hx' ⊢
      fin_cases u <;> simp [exchangeAbove] at hx hx' ⊢ <;> norm_num at hx hx' ⊢
      · have := one_le_sheared_of_le (s := -1) (a := x) (b := y) (by simp) hy₂ (by linarith)
        linarith
      · have := lt_sheared_right (a := -x) (b := y) ⟨by linarith, by linarith⟩ (by linarith)
          (by linarith)
        have := sheared_mirror x y
        constructor <;> linarith
      · have := sheared_centre_le (a := -x) (b := y) (abs_le.2 ⟨by linarith, by linarith⟩)
          (abs_le.2 ⟨by linarith, by linarith⟩)
        have := sheared_mirror x y
        linarith
      · have := sheared_le_neg_one_of_le (s := -1) (a := x) (b := y) (by simp) hy₂ (by linarith)
        constructor <;> linarith
    · have hb : |y| ≤ 1 / 16 := abs_le.2 ⟨hy, hy'⟩
      obtain ⟨hs', hv'⟩ := critical_mirror hs
      simp only [sheared] at hl
      rcases time_nonpos_or_lt hb hs' with e | e <;> linarith [hl.1, hl.2]

/-- **Over the lowest row the cut at the origin slides to an end**: the right end for the member
at `1`, the left one for the member at `-1`. -/
theorem joins_slide_start (hg : ∀ i, g.toOrderHom i = 0)
    (hf : ε = 1 ∧ (∀ i, (f.toOrderHom i = f₁.toOrderHom i ∨
            f.toOrderHom i = 1 ∧ f₁.toOrderHom i = 3) ∧ f.toOrderHom i ≠ 2) ∨
      ε = -1 ∧ ∀ i, (f.toOrderHom i = f₁.toOrderHom i ∨
            f.toOrderHom i = 2 ∧ f₁.toOrderHom i = 0) ∧ f.toOrderHom i ≠ 1) :
    ((exchangeLayout (fun _ : ℝ ↦ ε) contDiff_const fun _ ↦ hε).toSheet τ 0).Joins
      ((exchangeLayout (fun _ : ℝ ↦ ε) contDiff_const fun _ ↦ hε).toSheet τ 0)
      f g k f₁ g k := by
  have hY : ∀ i v, v = g.toOrderHom i ∨ v = g.toOrderHom i →
      -2 ≤ exchangeRows.lo v ∧ exchangeRows.hi v ≤ -1 := fun i v hv ↦ by
    obtain rfl : v = 0 := (hv.elim id id).trans (hg i)
    exact ⟨(exchangeRows_bounds _).1, by simp [exchangeRows, Strips.four]⟩
  rcases hf with ⟨rfl, hf⟩ | ⟨rfl, hf⟩
  · intro mk
    refine joins_exchangeLayout hτ hε (f := f) (f' := f₁) (g := g) (g' := g) (k := k) (k' := k)
      (fun i ↦ if f.toOrderHom i = 0 then -(9 / 2) else -(1 / 1024))
      (fun i ↦ if f.toOrderHom i = 0 then -(7 / 2) else 9 / 2) _ _
      (-(1 / 10000)) (1 / 10000) (fun i v hv ↦ ?_) hY
      (fun _ v _ ↦ ⟨(lastStrips_bounds v).1, (lastStrips_bounds v).2.1⟩) le_rfl le_rfl
      (fun i x y hx hx' hy hy' hy₂ ↦ ?_)
      (fun i x y _ _ _ hy' hs _ ↦ absurd hs (slope_neg_of_le hε hy').ne)
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) fun i ↦ ?_
    · obtain ⟨h0, h2⟩ := hf i
      rw [(cuts_one v).1, (cuts_one v).2]
      generalize f.toOrderHom i = u at hv h0 h2 ⊢
      generalize f₁.toOrderHom i = u₁ at hv h0
      rcases h0 with rfl | ⟨rfl, rfl⟩ <;> rcases hv with rfl | rfl <;>
        (try fin_cases v) <;> simp at h2 ⊢ <;> norm_num
    · have h2 := (hf i).2
      simp only at hx hx'
      generalize f.toOrderHom i = u at hx hx' h2 ⊢
      fin_cases u <;> simp [exchangeAbove] at hx hx' h2 ⊢ <;> norm_num at hx hx' ⊢
      · have := one_le_sheared_of_le (s := 1) (a := x) (b := y) (by simp) hy₂ (by linarith)
        constructor <;> linarith
      all_goals
        have := sheared_low_lt (a := x) (b := y) (by linarith) hy'
        constructor <;> linarith
    · rcases (hf i).1 with e' | ⟨e', e''⟩
      · rw [e']
      · rw [e', e'']
        rfl
  · intro mk
    refine joins_exchangeLayout hτ hε (f := f) (f' := f₁) (g := g) (g' := g) (k := k) (k' := k)
      (fun i ↦ if f.toOrderHom i = 3 then 7 / 2 else -(9 / 2))
      (fun i ↦ if f.toOrderHom i = 3 then 9 / 2 else 1 / 1024) _ _
      (-(1 / 10000)) (1 / 10000) (fun i v hv ↦ ?_) hY
      (fun _ v _ ↦ ⟨(lastStrips_bounds v).1, (lastStrips_bounds v).2.1⟩) le_rfl le_rfl
      (fun i x y hx hx' hy hy' hy₂ ↦ ?_)
      (fun i x y _ _ _ hy' hs _ ↦ absurd hs (slope_neg_of_le hε hy').ne)
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) fun i ↦ ?_
    · obtain ⟨h0, h2⟩ := hf i
      rw [(cuts_neg_one v).1, (cuts_neg_one v).2]
      generalize f.toOrderHom i = u at hv h0 h2 ⊢
      generalize f₁.toOrderHom i = u₁ at hv h0
      rcases h0 with rfl | ⟨rfl, rfl⟩ <;> rcases hv with rfl | rfl <;>
        (try fin_cases v) <;> simp at h2 ⊢ <;> norm_num
    · have h2 := (hf i).2
      simp only at hx hx'
      generalize f.toOrderHom i = u at hx hx' h2 ⊢
      fin_cases u <;> simp [exchangeAbove] at hx hx' h2 ⊢ <;> norm_num at hx hx' ⊢
      · have := sheared_low_lt (a := -x) (b := y) (by linarith) hy'
        have := sheared_mirror x y
        constructor <;> linarith
      · have := sheared_low_lt (a := -x) (b := y) (by linarith) hy'
        have := sheared_mirror x y
        constructor <;> linarith
      · have := sheared_le_neg_one_of_le (s := -1) (a := x) (b := y) (by simp) hy₂ (by linarith)
        constructor <;> linarith
    · rcases (hf i).1 with e' | ⟨e', e''⟩
      · rw [e']
      · rw [e', e'']
        rfl

end TangleGeneral.Values

end
