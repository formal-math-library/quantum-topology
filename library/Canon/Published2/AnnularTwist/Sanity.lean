/-
Tests for `Canon.Published2.AnnularTwist`.
-/
import Canon.Published2.AnnularTwist
import Canon.Published2.LiftedCurve.Sanity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Tests for relative twisting numbers

* The lines `t ↦ a t + it` and `t ↦ b t + it` of the plane, with the translation by one: if `b - a`
  tends to `u` at the start and to `v` at the end, the relative twisting number is `⌊v⌋ - ⌊u⌋`.  In
  particular a line that is turned `n` times has relative twisting number `n`.
* For these lines the relative twisting number is antisymmetric, and it is additive up to one.
* Lifts of disjoint closed curves, and two lifts of one simple closed curve, have relative twisting
  number zero.
* The number does not change when `β` is replaced by its translate, and changes its sign when `β` is
  run through backwards.
-/

namespace Published2.AnnularTwist.Sanity

open Filter Set Topology

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {T : E ≃ₜ E} {α β : C(ℝ, E)}

/-! ### General properties -/

/-- A line which does not meet `α` lies on one side of it. -/
theorem mem_forwardSide_iff_of_disjoint {γ : C(ℝ, E)} (h : Disjoint (range α) (range γ)) (s t : ℝ) :
    γ s ∈ forwardSide T α ↔ γ t ∈ forwardSide T α := by
  have key : JoinedIn (range α)ᶜ (γ s) (γ t) :=
    ((isPathConnected_range γ.continuous).joinedIn _ (mem_range_self s) _ (mem_range_self t)).mono
      h.subset_compl_left
  exact ⟨fun h => h.trans key, fun h => h.trans key.symm⟩

/-- If no translate of `β` has its ends on different sides of `α`, the number is zero. -/
theorem relativeTwist_eq_zero (h : ∀ (k : ℤ) (s t : ℝ),
    (T ^ k) (β s) ∈ forwardSide T α ↔ (T ^ k) (β t) ∈ forwardSide T α) :
    relativeTwist T α β = 0 := by
  have h1 : {k : ℤ | (∀ᶠ t in atBot, (T ^ k) (β t) ∉ forwardSide T α) ∧
      ∀ᶠ t in atTop, (T ^ k) (β t) ∈ forwardSide T α} = ∅ :=
    eq_empty_of_forall_notMem fun k hk => by
      obtain ⟨s, hs⟩ := hk.1.exists
      obtain ⟨t, ht⟩ := hk.2.exists
      exact hs ((h k s t).2 ht)
  have h2 : {k : ℤ | (∀ᶠ t in atBot, (T ^ k) (β t) ∈ forwardSide T α) ∧
      ∀ᶠ t in atTop, (T ^ k) (β t) ∉ forwardSide T α} = ∅ :=
    eq_empty_of_forall_notMem fun k hk => by
      obtain ⟨s, hs⟩ := hk.1.exists
      obtain ⟨t, ht⟩ := hk.2.exists
      exact ht ((h k s t).1 hs)
  rw [relativeTwist, h1, h2, ncard_empty, sub_self]

/-- **Lifts of disjoint closed curves** do not turn around each other. -/
theorem relativeTwist_eq_zero_of_disjoint {p : E → X} {c x y : C(Circle, X)}
    (h : Disjoint (range x) (range y)) (L : LiftedCurve p c) (A : LiftedCurve p x)
    (B : LiftedCurve p y) : relativeTwist (L.deck : E ≃ₜ E) A.line B.line = 0 := by
  refine relativeTwist_eq_zero fun k s t => ?_
  have hd : ∀ e, p (((L.deck : E ≃ₜ E) ^ k) e) = p e := congrFun (L.deck ^ k).2
  refine mem_forwardSide_iff_of_disjoint
    (γ := ⟨fun t => ((L.deck : E ≃ₜ E) ^ k) (B.line t), by fun_prop⟩) (disjoint_left.2 ?_) s t
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  refine disjoint_left.1 h (mem_range_self (Circle.exp (2 * Real.pi * a)))
    ⟨Circle.exp (2 * Real.pi * b), ?_⟩
  rw [← A.proj_line, ← B.proj_line, ← hd (B.line b)]
  exact congrArg p hb

/-- **Two lifts of one simple closed curve** to a connected covering do not turn around each other.
-/
theorem relativeTwist_eq_zero_of_isSimple [ConnectedSpace E] {p : E → X} (cov : IsCoveringMap p)
    {c x : C(Circle, X)} (hx : Function.Injective x) (L : LiftedCurve p c) (A B : LiftedCurve p x) :
    relativeTwist (L.deck : E ≃ₜ E) A.line B.line = 0 := by
  refine relativeTwist_eq_zero fun k s t => ?_
  -- the translate of a lift is a lift
  let g : deckTransformations p := L.deck ^ k
  have hg : ∀ e, p ((g : E ≃ₜ E) e) = p e := congrFun g.2
  let B' : LiftedCurve p x :=
    { line := ⟨fun t => (g : E ≃ₜ E) (B.line t), by fun_prop⟩
      deck := g * B.deck * g⁻¹
      proj_line := fun t => (hg _).trans (B.proj_line t)
      line_add_one := fun t => by
        change (g : E ≃ₜ E) (B.line (t + 1)) =
          (g : E ≃ₜ E) ((B.deck : E ≃ₜ E) ((g : E ≃ₜ E).symm ((g : E ≃ₜ E) (B.line t))))
        rw [Homeomorph.symm_apply_apply, B.line_add_one] }
  obtain h | ⟨n, hn⟩ := LiftedCurve.Sanity.disjoint_or_exists_shift cov hx A B'
  · exact mem_forwardSide_iff_of_disjoint h s t
  · -- a point of the line is on no side of it
    have h0 : ∀ t, B'.line t ∉ forwardSide (L.deck : E ≃ₜ E) A.line := fun t h =>
      h.target_mem ⟨t + n, (hn t).symm⟩
    exact iff_of_false (h0 s) (h0 t)

/-- The number does not change when `β` is replaced by its translate. -/
theorem relativeTwist_translate :
    relativeTwist T α ⟨fun t => T (β t), by fun_prop⟩ = relativeTwist T α β := by
  have key (P : ℤ → Prop) : {k | P (k + 1)}.ncard = {k | P k}.ncard :=
    ncard_congr (fun k _ => k + 1) (fun _ h => h) (fun _ _ _ _ h => add_right_cancel h)
      fun k hk => ⟨k - 1, by simpa using hk, sub_add_cancel k 1⟩
  have hT (k : ℤ) (z : E) : (T ^ k) (T z) = (T ^ (k + 1)) z := by
    rw [zpow_add_one]
    rfl
  simp only [relativeTwist, ContinuousMap.coe_mk, hT]
  rw [key fun k => (∀ᶠ t in atBot, (T ^ k) (β t) ∉ forwardSide T α) ∧
      ∀ᶠ t in atTop, (T ^ k) (β t) ∈ forwardSide T α,
    key fun k => (∀ᶠ t in atBot, (T ^ k) (β t) ∈ forwardSide T α) ∧
      ∀ᶠ t in atTop, (T ^ k) (β t) ∉ forwardSide T α]

/-- The number changes its sign when `β` is run through backwards. -/
theorem relativeTwist_reverse :
    relativeTwist T α ⟨fun t => β (-t), by fun_prop⟩ = -relativeTwist T α β := by
  have h1 (P : E → Prop) : (∀ᶠ t in atBot, P (β (-t))) ↔ ∀ᶠ t in atTop, P (β t) := by
    rw [← map_neg_atTop, eventually_map]
    simp
  have h2 (P : E → Prop) : (∀ᶠ t in atTop, P (β (-t))) ↔ ∀ᶠ t in atBot, P (β t) := by
    rw [← map_neg_atBot, eventually_map]
    simp
  simp only [relativeTwist, ContinuousMap.coe_mk, neg_sub]
  congr 3 <;> ext k
  · exact (and_congr (h1 fun z => (T ^ k) z ∉ forwardSide T α)
      (h2 fun z => (T ^ k) z ∈ forwardSide T α)).trans and_comm
  · exact (and_congr (h1 fun z => (T ^ k) z ∈ forwardSide T α)
      (h2 fun z => (T ^ k) z ∉ forwardSide T α)).trans and_comm

/-! ### Lines in the plane -/

/-- The translation of the plane by one. -/
noncomputable def shift : ℂ ≃ₜ ℂ := Homeomorph.addRight 1

/-- The line `t ↦ a t + it` in the plane. -/
noncomputable def graphLine (a : C(ℝ, ℝ)) : C(ℝ, ℂ) :=
  ⟨fun t => a t + t * Complex.I, by fun_prop⟩

theorem shift_zpow_apply (k : ℤ) (z : ℂ) : (shift ^ k) z = z + k := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one]
    refine (ih (shift z)).trans ?_
    change z + 1 + _ = _
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one]
    refine (ih (shift.symm z)).trans ?_
    change z + -1 + _ = _
    push_cast
    ring

/-- The forward side of the line `t ↦ a t + it` consists of the points to the right of it. -/
theorem mem_forwardSide_graphLine {a : C(ℝ, ℝ)} {z : ℂ} :
    z ∈ forwardSide shift (graphLine a) ↔ a z.im < z.re := by
  have h0 : shift (graphLine a 0) = ((a 0 + 1 : ℝ) : ℂ) := by simp [shift, graphLine]
  have hr (w : ℂ) : w ∈ range (graphLine a) ↔ w.re - a w.im = 0 := by
    constructor
    · rintro ⟨t, rfl⟩
      simp [graphLine]
    · intro hw
      exact ⟨w.im, Complex.ext (by simpa [graphLine] using (sub_eq_zero.1 hw).symm)
        (by simp [graphLine])⟩
  constructor
  · intro h
    by_contra! hz
    -- on the way to the other side the path meets the line
    let f : unitInterval → ℝ := fun t => (h.somePath t).re - a (h.somePath t).im
    have hf : Continuous f := by fun_prop
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf (c := 0)
      ⟨1, by simpa [f] using hz⟩ ⟨0, by simp [f, h0]⟩
    exact h.somePath_mem t ((hr _).2 ht)
  · intro hz
    let f : ℝ → ℂ := fun t =>
      (a (t * z.im) + ((1 - t) + t * (z.re - a z.im)) : ℝ) + (t * z.im : ℝ) * Complex.I
    have hf : Continuous f := by fun_prop
    refine JoinedIn.ofLine (f := f) hf.continuousOn (by simp [f, h0]) ?_ ?_
    · exact Complex.ext (by simp [f]) (by simp [f])
    · rintro _ ⟨t, ht, rfl⟩ hw
      rw [hr] at hw
      have h1 : (1 - t) + t * (z.re - a z.im) = 0 := by simpa [f] using hw
      nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_pos.2 hz).le]

/-- **The relative twisting number of two lines of the plane.**  If the distance of the line
`t ↦ b t + it` from the line `t ↦ a t + it`, measured to the right, tends to `u` at the start and to
`v` at the end, the relative twisting number is `⌊v⌋ - ⌊u⌋`. -/
theorem relativeTwist_graphLine {a b : C(ℝ, ℝ)} {u v : ℝ}
    (hu : Tendsto (fun t => b t - a t) atBot (𝓝 u)) (hv : Tendsto (fun t => b t - a t) atTop (𝓝 v))
    (hu' : ∀ k : ℤ, (k : ℝ) ≠ u) (hv' : ∀ k : ℤ, (k : ℝ) ≠ v) :
    relativeTwist shift (graphLine a) (graphLine b) = ⌊v⌋ - ⌊u⌋ := by
  have hmem (k : ℤ) (t : ℝ) : (shift ^ k) (graphLine b t) ∈ forwardSide shift (graphLine a) ↔
      ((-k : ℤ) : ℝ) < b t - a t := by
    rw [shift_zpow_apply, mem_forwardSide_graphLine]
    have h1 : (graphLine b t + k).im = t := by simp [graphLine]
    have h2 : (graphLine b t + k).re = b t + k := by simp [graphLine]
    rw [h1, h2]
    push_cast
    constructor <;> intro h <;> linarith
  have hlt {l : Filter ℝ} [l.NeBot] {w : ℝ} (hw : Tendsto (fun t => b t - a t) l (𝓝 w))
      (hw' : ∀ k : ℤ, (k : ℝ) ≠ w) (k : ℤ) :
      ((∀ᶠ t in l, (k : ℝ) < b t - a t) ↔ k ≤ ⌊w⌋) ∧
        ((∀ᶠ t in l, ¬ (k : ℝ) < b t - a t) ↔ ⌊w⌋ < k) := by
    rw [Int.le_floor, Int.floor_lt]
    obtain h | h := lt_or_gt_of_ne (hw' k)
    · have h1 := hw.eventually_const_lt h
      exact ⟨iff_of_true h1 h.le,
        iff_of_false (fun h2 => (h1.and h2).exists.elim fun _ h => h.2 h.1) h.not_gt⟩
    · have h1 := (hw.eventually_lt_const h).mono fun t h => h.not_gt
      exact ⟨iff_of_false (fun h2 => (h2.and h1).exists.elim fun _ h => h.2 h.1) h.not_ge,
        iff_of_true h1 h⟩
  have key (m n : ℤ) : {k : ℤ | m < -k ∧ -k ≤ n}.ncard = (n - m).toNat := by
    have : {k : ℤ | m < -k ∧ -k ≤ n} = (Finset.Ico (-n) (-m) : Finset ℤ) := by
      ext k
      simp only [mem_ofPred_eq, Finset.coe_Ico, mem_Ico]
      omega
    rw [this, ncard_coe_finset, Int.card_Ico]
    congr 1
    ring
  have h1 : {k : ℤ |
      (∀ᶠ t in atBot, (shift ^ k) (graphLine b t) ∉ forwardSide shift (graphLine a)) ∧
      ∀ᶠ t in atTop, (shift ^ k) (graphLine b t) ∈ forwardSide shift (graphLine a)} =
      {k : ℤ | ⌊u⌋ < -k ∧ -k ≤ ⌊v⌋} := by
    ext k
    simp only [mem_ofPred_eq, hmem]
    exact and_congr (hlt hu hu' _).2 (hlt hv hv' _).1
  have h2 : {k : ℤ |
      (∀ᶠ t in atBot, (shift ^ k) (graphLine b t) ∈ forwardSide shift (graphLine a)) ∧
      ∀ᶠ t in atTop, (shift ^ k) (graphLine b t) ∉ forwardSide shift (graphLine a)} =
      {k : ℤ | ⌊v⌋ < -k ∧ -k ≤ ⌊u⌋} := by
    ext k
    simp only [mem_ofPred_eq, hmem]
    exact (and_congr (hlt hu hu' _).1 (hlt hv hv' _).2).trans and_comm
  rw [relativeTwist, h1, h2, key, key, ← neg_sub ⌊v⌋ ⌊u⌋, Int.toNat_sub_toNat_neg]

/-- A function which grows from `0` to `1`. -/
noncomputable def turn : C(ℝ, ℝ) := ⟨fun t => Real.arctan t / Real.pi + 1 / 2, by fun_prop⟩

theorem tendsto_turn : Tendsto turn atBot (𝓝 0) ∧ Tendsto turn atTop (𝓝 1) := by
  have hπ := Real.pi_ne_zero
  have h1 : -(Real.pi / 2) / Real.pi + 1 / 2 = 0 := by field_simp; ring
  have h2 : Real.pi / 2 / Real.pi + 1 / 2 = 1 := by field_simp; ring
  have h3 := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot
  have h4 := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  exact ⟨h1 ▸ (h3.div_const _).add_const _, h2 ▸ (h4.div_const _).add_const _⟩

section

variable {a b c : C(ℝ, ℝ)} {u v u' v' : ℝ}

/-- **Turning a line.**  If the line `β` is turned `n` times more in the direction of the
translation, as by the `n`-th power of a Dehn twist, then its relative twisting number grows by `n`.
-/
theorem relativeTwist_add_turn (hu : Tendsto (fun t => b t - a t) atBot (𝓝 u))
    (hv : Tendsto (fun t => b t - a t) atTop (𝓝 v)) (hu' : ∀ k : ℤ, (k : ℝ) ≠ u)
    (hv' : ∀ k : ℤ, (k : ℝ) ≠ v) (n : ℤ) :
    relativeTwist shift (graphLine a) (graphLine (b + (n : ℝ) • turn)) =
      relativeTwist shift (graphLine a) (graphLine b) + n := by
  have h1 : Tendsto (fun t => (b + (n : ℝ) • turn) t - a t) atBot (𝓝 u) := by
    have := hu.add (tendsto_turn.1.const_mul (n : ℝ))
    rw [mul_zero, add_zero] at this
    exact this.congr fun t => by simp; ring
  have h2 : Tendsto (fun t => (b + (n : ℝ) • turn) t - a t) atTop (𝓝 (v + n)) := by
    have := hv.add (tendsto_turn.2.const_mul (n : ℝ))
    rw [mul_one] at this
    exact this.congr fun t => by simp; ring
  rw [relativeTwist_graphLine h1 h2 hu' fun k hk => hv' (k - n) (by push_cast; linarith),
    relativeTwist_graphLine hu hv hu' hv', Int.floor_add_intCast]
  ring

/-- The relative twisting number is antisymmetric for lines which run the same way. -/
theorem relativeTwist_comm (hu : Tendsto (fun t => b t - a t) atBot (𝓝 u))
    (hv : Tendsto (fun t => b t - a t) atTop (𝓝 v)) (hu' : ∀ k : ℤ, (k : ℝ) ≠ u)
    (hv' : ∀ k : ℤ, (k : ℝ) ≠ v) :
    relativeTwist shift (graphLine b) (graphLine a) =
      -relativeTwist shift (graphLine a) (graphLine b) := by
  have h (w : ℝ) (hw : ∀ k : ℤ, (k : ℝ) ≠ w) : ⌊-w⌋ = -⌊w⌋ - 1 := by
    have h1 := (Int.floor_le w).lt_of_ne (hw _)
    have h2 := Int.lt_floor_add_one w
    exact Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [relativeTwist_graphLine hu hv hu' hv', relativeTwist_graphLine (u := -u) (v := -v)
    (hu.neg.congr fun t => neg_sub _ _) (hv.neg.congr fun t => neg_sub _ _)
    (fun k hk => hu' (-k) (by push_cast; linarith)) (fun k hk => hv' (-k) (by push_cast; linarith)),
    h u hu', h v hv']
  ring

/-- The relative twisting number is additive up to one. -/
theorem abs_relativeTwist_sub_le (hu : Tendsto (fun t => b t - a t) atBot (𝓝 u))
    (hv : Tendsto (fun t => b t - a t) atTop (𝓝 v))
    (hu' : Tendsto (fun t => c t - b t) atBot (𝓝 u'))
    (hv' : Tendsto (fun t => c t - b t) atTop (𝓝 v')) (h1 : ∀ k : ℤ, (k : ℝ) ≠ u)
    (h2 : ∀ k : ℤ, (k : ℝ) ≠ v) (h1' : ∀ k : ℤ, (k : ℝ) ≠ u') (h2' : ∀ k : ℤ, (k : ℝ) ≠ v')
    (h3 : ∀ k : ℤ, (k : ℝ) ≠ u + u') (h4 : ∀ k : ℤ, (k : ℝ) ≠ v + v') :
    |relativeTwist shift (graphLine a) (graphLine c) -
      (relativeTwist shift (graphLine a) (graphLine b) +
        relativeTwist shift (graphLine b) (graphLine c))| ≤ 1 := by
  rw [relativeTwist_graphLine hu hv h1 h2, relativeTwist_graphLine hu' hv' h1' h2',
    relativeTwist_graphLine (u := u + u') (v := v + v')
      ((hu.add hu').congr fun t => by ring) ((hv.add hv').congr fun t => by ring) h3 h4]
  have := Int.le_floor_add u u'
  have := Int.le_floor_add v v'
  have := Int.le_floor_add_floor u u'
  have := Int.le_floor_add_floor v v'
  exact abs_le.2 ⟨by omega, by omega⟩

end

end Published2.AnnularTwist.Sanity
