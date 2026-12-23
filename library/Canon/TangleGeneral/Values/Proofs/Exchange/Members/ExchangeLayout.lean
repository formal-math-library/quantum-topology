import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.ExchangeSlices
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.ParameterSheet

/-!
# The layouts of the members of the exchange

The intervals of the exchange with its sheared function and two constants, one above and one
below the window, give a layout at every parameter.  A choice of vertices is an admissible part
when inner rows are used only at the ends of the parameter and each cut only over rows where it
may be used.  Parts whose hull has the signs of the values and of the critical values slide to one
another.

## Main definitions

* `TangleGeneral.Values.ModelTheory.AllowsSheared`: the models of sheared functions are allowed.
* `TangleGeneral.Values.exchangeTarget`: the two constants.
* `TangleGeneral.Values.exchangeLayout`: the layouts.

## Main results

* `TangleGeneral.Values.isPiece_exchangeLayout`: the criterion.
* `TangleGeneral.Values.joins_exchangeLayout`: parts whose hull has the signs.
-/

open CategoryTheory Simplicial Set CobordismGeneral.Generation CobordismGeneral.Exchange
open CobordismGeneral.Sites.ExchangePlane (sheared slope)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : E → ℝ}

/-- The models of sheared functions with parameters in `[-1, 1]` are allowed. -/
def ModelTheory.AllowsSheared {Z : Local.Diagram 3} (τ : ModelTheory Z) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Fin 3 → SimplexCategory}
    {G : SolidGrid E K} {σ : E → ℝ},
    IsSolidModel G (exchangeHeight σ) → (∀ p, |σ p| ≤ 1) → τ.Allowed G (exchangeHeight σ)

/-- **The two constants of the exchange**: one above the first strip of the last time, one below
the second. -/
def exchangeTarget (above : Bool) : SlideTarget where
  lo r := if r = 2 then lastStrips.lo (if above then 0 else 1) else -1
  hi r := if r = 2 then lastStrips.hi (if above then 0 else 1) else 1
  lo_lt_hi r := by
    split_ifs <;> norm_num [lastStrips, Strips.two]
  height := if above then 1 else -1
  window := by
    simp only [if_true]
    split_ifs <;> norm_num [lastStrips, Strips.two]
  bound := by split_ifs <;> norm_num
  off := by
    simp only [if_true, mem_Icc, not_and, not_le]
    split_ifs <;> norm_num [lastStrips, Strips.two]

/-- **The layout of the exchange with a parameter.** -/
def exchangeLayout (σ : E → ℝ) (hσ : ContDiff ℝ ∞ σ) (hσ₁ : ∀ p, |σ p| ≤ 1) :
    MemberLayout E 3 3 1 where
  grid := exchangeSolid σ hσ hσ₁ (tripleVec ⦋3⦌ ⦋3⦌ ⦋1⦌)
  height := exchangeHeight σ
  target v := exchangeTarget (exchangeAbove (v : ℕ))

/-- **Families of sheared functions beside a window slide** to the constant on their side. -/
theorem isSlidable_exchangeHeight {K : Fin 3 → SimplexCategory} {G : SolidGrid E K}
    (h : IsSolidModel G (exchangeHeight σ)) (above : Bool) (T₀ T₁ : ℝ)
    (hT₀ : -(1 / 10000) ≤ T₀) (hT₁ : T₁ ≤ 1 / 10000)
    (hG : ∀ p, T₀ ≤ G.lo 2 0 p ∧ G.hi 2 (Fin.last _) p ≤ T₁)
    (hside : ∀ p, ∀ z ∈ G.box p,
      if above then max T₁ (-(1 / 20000)) < sheared (σ p) (z 0) (z 1)
      else sheared (σ p) (z 0) (z 1) < min T₀ (1 / 20000)) :
    IsSlidable G (exchangeTarget above) (exchangeHeight σ) := by
  cases above
  · refine isSlidable_of_bounds h (fun _ ↦ min T₀ (1 / 20000)) (fun _ ↦ 1 / 10000)
      (fun p ↦ ⟨(min_le_left _ _).trans (hG p).1, (hG p).2.trans hT₁⟩) (fun p ↦ ?_)
      (Or.inr fun p ↦ ?_)
    · simp only [exchangeTarget, lastStrips, Strips.two]
      norm_num
    · refine ⟨lt_min (lt_of_lt_of_le ?_ hT₀) (by simp [exchangeTarget]; norm_num), fun z hz ↦ ?_⟩
      · simp [exchangeTarget]
        norm_num
      · simpa [exchangeHeight] using hside p z hz
  · refine isSlidable_of_bounds h (fun _ ↦ -(1 / 10000)) (fun _ ↦ max T₁ (-(1 / 20000)))
      (fun p ↦ ⟨hT₀.trans (hG p).1, (hG p).2.trans (le_max_left _ _)⟩) (fun p ↦ ?_)
      (Or.inl fun p ↦ ?_)
    · simp only [exchangeTarget, lastStrips, Strips.two]
      norm_num
    · refine ⟨max_lt (lt_of_le_of_lt hT₁ ?_) (by simp [exchangeTarget]; norm_num), fun z hz ↦ ?_⟩
      · simp [exchangeTarget]
        norm_num
      · simpa [exchangeHeight] using hside p z hz

variable {Z : Local.Diagram 3} {τ : ModelTheory Z} (hτ : τ.AllowsSheared) {a b e : ℕ}

include hτ

/-- **The criterion.** Inner rows only at the ends of the parameter, each cut only over rows
where it may be used. -/
theorem isPiece_exchangeLayout (hσ : ContDiff ℝ ∞ σ) (hσ₁ : ∀ p, |σ p| ≤ 1)
    (f : ⦋a⦌ ⟶ ⦋3⦌) (g : ⦋b⦌ ⟶ ⦋3⦌) (k : ⦋e⦌ ⟶ ⦋1⦌)
    (hrows : ∀ w, (g.toOrderHom w : ℕ) ∈ Icc 1 2 → ∀ p, σ p = 1 ∨ σ p = -1)
    (hcuts : ∀ v, (f.toOrderHom v : ℕ) ∈ Icc 1 2 → ∀ p,
      IsCutAt (j := 0) (σ p) (f.toOrderHom v) fun r ↦ (tripleMap f g k r).toOrderHom) :
    (exchangeLayout σ hσ hσ₁).IsPiece τ f g k := by
  have hmodel : IsSolidModel ((exchangeSolid σ hσ hσ₁ _).reindex (tripleMap f g k))
      (exchangeHeight σ) := isSolidModel_exchange hσ hσ₁ (tripleMap f g k) hrows hcuts
  refine ⟨hmodel, hτ hmodel hσ₁, fun i ↦ ?_⟩
  let θ := tripleMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ (f.toOrderHom i)) g k
  let θ' := fun r ↦ (θ r).toOrderHom
  have hcut : (f.toOrderHom i : ℕ) ∈ Icc 1 2 → ∀ p,
      IsCutAt (j := 0) (σ p) (f.toOrderHom i) θ' := fun hv p ↦
    isCutAt_comp (hcuts i hv p) fun r ↦
      (tripleMap (SimplexCategory.const ⦋0⦌ ⦋a⦌ i) (𝟙 _) (𝟙 _) r).toOrderHom
  have hslice : IsSolidModel ((exchangeSolid σ hσ hσ₁ _).reindex θ) (exchangeHeight σ) :=
    isSolidModel_exchange hσ hσ₁ θ hrows fun _ ↦ hcut
  obtain ⟨w₀, w₁⟩ := exchangeWindow_bounds θ' (exchangeAbove (f.toOrderHom i : ℕ))
  have b := fun p : E ↦ (exchangeSolid_bounds (K := tripleVec ⦋3⦌ ⦋3⦌ ⦋1⦌) hσ hσ₁ p).2.2
  refine isSlidable_exchangeHeight (G := (exchangeSolid σ hσ hσ₁ _).reindex θ) hslice _
    (exchangeWindow (exchangeAbove (f.toOrderHom i : ℕ)) θ').1
    (exchangeWindow (exchangeAbove (f.toOrderHom i : ℕ)) θ').2 w₀ w₁
    (fun p ↦ ⟨((exchangeWindow_strips θ' _ 0).1.1).trans (b p _).1.ge,
      (b p _).2.le.trans (exchangeWindow_strips θ' _ (Fin.last _)).1.2⟩) fun p z hz ↦ ?_
  have h := exchangeSlice_side (σ := ⟨σ, hσ.continuous⟩) (hσ := hσ₁) θ' (fun _ ↦ rfl) hcut p
    (z := z) (Fin.forall_fin_two.2 ⟨hz 0, hz 1⟩)
  have s₀ := (exchangeWindow_strips θ' (exchangeAbove (f.toOrderHom i : ℕ)) 0).2
  cases hab : exchangeAbove (f.toOrderHom i : ℕ) <;> rw [hab] at h s₀ <;>
    simp only [Bool.false_eq_true, if_false, if_true] at h s₀ ⊢
  · exact h.trans_le (le_min le_rfl (le_trans s₀.1 (by norm_num [lastStrips, Strips.two])))
  · exact lt_of_le_of_lt (max_le le_rfl (le_trans (by norm_num [lastStrips, Strips.two]) s₀.2)) h

variable {ε : ℝ} (hε : |ε| ≤ 1)

/-- **Parts whose hull has the signs** have points in one component: on the hull the values over
each cut are on its side of the window, the critical values over the rows avoid the span of the
last time, and the origin is off the plane unless the last time stays. -/
theorem joins_exchangeLayout {f f' : ⦋a⦌ ⟶ ⦋3⦌} {g g' : ⦋b⦌ ⟶ ⦋3⦌} {k k' : ⦋e⦌ ⟶ ⦋1⦌}
    (X₀ X₁ : Fin (a + 1) → ℝ) (Y₀ Y₁ : Fin (b + 1) → ℝ) (T₀ T₁ : ℝ)
    (hX : ∀ i v, v = f.toOrderHom i ∨ v = f'.toOrderHom i →
      X₀ i ≤ (1 - ε) / 2 * leftCuts.lo v + (1 + ε) / 2 * rightCuts.lo v ∧
        (1 - ε) / 2 * leftCuts.hi v + (1 + ε) / 2 * rightCuts.hi v ≤ X₁ i)
    (hY : ∀ i v, v = g.toOrderHom i ∨ v = g'.toOrderHom i →
      Y₀ i ≤ exchangeRows.lo v ∧ exchangeRows.hi v ≤ Y₁ i)
    (hT : ∀ i v, v = k.toOrderHom i ∨ v = k'.toOrderHom i →
      T₀ ≤ lastStrips.lo v ∧ lastStrips.hi v ≤ T₁)
    (hT₀ : -(1 / 10000) ≤ T₀) (hT₁ : T₁ ≤ 1 / 10000)
    (hside : ∀ i x y, X₀ i ≤ x → x ≤ X₁ i → Y₀ 0 ≤ y → y ≤ Y₁ (Fin.last b) → |y| ≤ 2 →
      if exchangeAbove (f.toOrderHom i : ℕ) then max T₁ (-(1 / 20000)) < sheared ε x y
      else sheared ε x y < min T₀ (1 / 20000))
    (hsecond : ∀ i x y, X₀ 0 ≤ x → x ≤ X₁ (Fin.last a) → Y₀ i ≤ y → y ≤ Y₁ i →
      slope ε (x - 3 / 16 * ε * y) y = 0 → sheared ε x y ∉ Ioo T₀ T₁)
    (hzero : 0 ≤ X₀ 0 ∨ X₁ (Fin.last a) ≤ 0 ∨ 0 ≤ Y₀ 0 ∨ Y₁ (Fin.last b) ≤ 0 ∨ k = k')
    (hw : ∀ i, exchangeAbove (f.toOrderHom i : ℕ) = exchangeAbove (f'.toOrderHom i : ℕ)) :
    ((exchangeLayout (fun _ : ℝ ↦ ε) contDiff_const fun _ ↦ hε).toSheet τ 0).Joins
      ((exchangeLayout (fun _ : ℝ ↦ ε) contDiff_const fun _ ↦ hε).toSheet τ 0) f g k f' g' k' := by
  set L := exchangeLayout (fun _ : ℝ ↦ ε) contDiff_const fun _ ↦ hε
  refine MemberLayout.joins_of_mix (L := L) L (0 : ℝ) (0 : ℝ)
    (fun i ↦ congrArg exchangeTarget (hw i)) ?_
  have hh : (L.mix L f g k f' g' k' 0 0).height = exchangeHeight fun _ : ℝ ↦ ε :=
    funext fun z ↦ by
      change (1 - _) * sheared ε (z.1 0) (z.1 1) + _ * sheared ε (z.1 0) (z.1 1) = _
      simp only [exchangeHeight]
      ring
  have hX' : ∀ i (p : ℝ) v, v = f.toOrderHom i ∨ v = f'.toOrderHom i →
      X₀ i ≤ L.grid.lo 0 v p ∧ L.grid.hi 0 v p ≤ X₁ i := fun i _ v hv ↦ hX i v hv
  have hside' : ∀ i x y, X₀ i ≤ x → x ≤ X₁ i → Y₀ 0 ≤ y → y ≤ Y₁ (Fin.last b) → |y| ≤ 2 →
      sheared ε x y ∉ Ioo T₀ T₁ := fun i x y h₁ h₂ h₃ h₄ h₅ hl ↦ by
    have := hside i x y h₁ h₂ h₃ h₄ h₅
    split_ifs at this
    · exact absurd (this.trans hl.2) (not_lt.2 (le_max_left _ _))
    · exact absurd (hl.1.trans this) (not_lt.2 (min_le_left _ _))
  have hmodel : IsSolidModel (L.mix L f g k f' g' k' 0 0).grid
      (L.mix L f g k f' g' k' 0 0).height := hh ▸
    isSolidModel_slide (E := ℝ) hε Real.smoothTransition.contDiff
      (fun t ↦ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩)
      (tripleMap f g k) (tripleMap f' g' k') X₀ X₁ Y₀ Y₁ T₀ T₁ hX' hY hT hside' hsecond
      hzero
  have hhull : ∀ {l l' L : ℝ} (t : ℝ), (L ≤ l → L ≤ l' → L ≤ (1 - Real.smoothTransition t) * l +
      Real.smoothTransition t * l') ∧ (l ≤ L → l' ≤ L → (1 - Real.smoothTransition t) * l +
        Real.smoothTransition t * l' ≤ L) := fun t ↦
    ⟨fun h h' ↦ by nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t],
      fun h h' ↦ by nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t]⟩
  refine ⟨(L.mix L f g k f' g' k' 0 0).part_id ▸ hmodel, ?_, fun i ↦ ?_⟩
  · rw [(L.mix L f g k f' g' k' 0 0).part_id, hh]
    exact hτ (hh ▸ hmodel) fun _ ↦ hε
  · set θ := tripleMap (SimplexCategory.const ⦋0⦌ ⦋a⦌ i) (𝟙 ⦋b⦌) (𝟙 ⦋e⦌)
    change IsSlidable ((L.mix L f g k f' g' k' 0 0).grid.reindex θ)
      (exchangeTarget (exchangeAbove (f.toOrderHom i : ℕ))) (L.mix L f g k f' g' k' 0 0).height
    rw [hh] at hmodel ⊢
    have bT := fun v (p : ℝ) ↦
      (exchangeSolid_bounds (K := tripleVec ⦋3⦌ ⦋3⦌ ⦋1⦌) contDiff_const (fun _ : ℝ ↦ hε) p).2.2 v
    have bY := fun v (p : ℝ) ↦
      (exchangeSolid_bounds (K := tripleVec ⦋3⦌ ⦋3⦌ ⦋1⦌) contDiff_const (fun _ : ℝ ↦ hε) p).2.1 v
    refine isSlidable_exchangeHeight (hmodel.reindex θ) _ T₀ T₁ hT₀ hT₁ (fun p ↦ ⟨?_, ?_⟩)
      fun p z hz ↦ ?_
    · exact (hhull p).1 ((hT _ _ (Or.inl rfl)).1.trans (bT _ 0).1.ge)
        ((hT _ _ (Or.inr rfl)).1.trans (bT _ 0).1.ge)
    · exact (hhull p).2 ((bT _ 0).2.le.trans (hT _ _ (Or.inl rfl)).2)
        ((bT _ 0).2.le.trans (hT _ _ (Or.inr rfl)).2)
    · refine hside i (z 0) (z 1) ?_ ?_ ?_ ?_ (abs_le.2 ⟨?_, ?_⟩)
      · exact ((hhull p).1 (hX i _ (Or.inl rfl)).1 (hX i _ (Or.inr rfl)).1).trans (hz 0).1.le
      · exact (hz 0).2.le.trans ((hhull p).2 (hX i _ (Or.inl rfl)).2 (hX i _ (Or.inr rfl)).2)
      · exact ((hhull p).1 ((hY _ _ (Or.inl rfl)).1.trans (bY _ 0).1.ge)
          ((hY _ _ (Or.inr rfl)).1.trans (bY _ 0).1.ge)).trans (hz 1).1.le
      · exact (hz 1).2.le.trans ((hhull p).2 ((bY _ 0).2.le.trans (hY _ _ (Or.inl rfl)).2)
          ((bY _ 0).2.le.trans (hY _ _ (Or.inr rfl)).2))
      · exact ((hhull p).1 ((exchangeRows_bounds _).1.trans (bY _ 0).1.ge)
          ((exchangeRows_bounds _).1.trans (bY _ 0).1.ge)).trans (hz 1).1.le
      · exact (hz 1).2.le.trans ((hhull p).2 ((bY _ 0).2.le.trans (exchangeRows_bounds _).2.1)
          ((bY _ 0).2.le.trans (exchangeRows_bounds _).2.1))

end TangleGeneral.Values
