import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.CutRows
import Canon.TangleGeneral.Values.Proofs.Exchange.Folds.FoldHeight

/-!
# The curve of a cancelling pair at the handle

The curve `-u ^ 2 (1 + 8 u)` has a top at zero and a bottom at `-1 / 12`, which meet and cancel
when a multiple of `u + 1 / 12` is subtracted.  In strips around the rows of the handle its two
turns and its values over the cuts are separated by the strips of the last time.  So, in `u` or
in `-u` with the tilt `0` or `-1`, it gives folded models on the faces which avoid the critical
boxes, and all along the cancellation where they avoid the two middle cuts.

## Main definitions

* `TangleGeneral.Values.stripsSolid`: constant intervals.
* `TangleGeneral.Values.foldRows`, `reversedRows`, `foldTimes`, `foldEdge`: the strips.
* `TangleGeneral.Values.pairCurve σ r`: the curve and its cancellation.

## Main results

* `TangleGeneral.Values.isFoldModel_pairCurve`: **the criterion.**
-/

open CategoryTheory Simplicial Set
open CobordismGeneral.Generation (Strips)
open CobordismGeneral.Values (consIndex)
open CobordismLow.Local (pairIndex)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

/-- **Constant intervals** given by strips in the three directions. -/
def stripsSolid (A B C : Strips) {K : Fin 3 → SimplexCategory} : SolidGrid ℝ K where
  lo r y _ := (![A, B, C] r).lo y
  hi r y _ := (![A, B, C] r).hi y
  contDiff_lo _ _ := contDiff_const
  contDiff_hi _ _ := contDiff_const
  lo_lt_hi r _ _ := (![A, B, C] r).lo_lt_hi _
  monotone_lo r _ _ _ h := (![A, B, C] r).monotone_lo (Fin.le_def.1 h)
  monotone_hi r _ _ _ h := (![A, B, C] r).monotone_hi (Fin.le_def.1 h)

/-- The strips of the first direction: two far ends. -/
def foldEdge : Strips :=
  .two (-(9 / 2)) (-(7 / 2)) 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The four rows of a mirrored pair at the handle. -/
def foldRows : Strips :=
  .four ![-2, -(1 / 16), -(1 / 512), 1 / 4] ![-1, -(1 / 32), 1 / 512, 1 / 3]
    (fun y ↦ by fin_cases y <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)

/-- The same rows in the reversed coordinate. -/
def reversedRows : Strips :=
  .four ![-(1 / 3), -(1 / 512), 1 / 32, 1] ![-(1 / 4), 1 / 512, 1 / 16, 2]
    (fun y ↦ by fin_cases y <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)

/-- The three strips of the last time: below both turns and about the top. -/
def foldTimes : Strips :=
  .four ![-(1 / 10), -(1 / 10000), 1 / 20000, 1 / 20000]
    ![-(1 / 20), -(1 / 20000), 1 / 10000, 1 / 10000]
    (fun y ↦ by fin_cases y <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)

/-- **The curve**, at the stage `r` of its cancellation, in the coordinate with sign `σ`. -/
def pairCurve (σ r x : ℝ) : ℝ :=
  -(x ^ 2 * (1 + 8 * (σ * x))) - r * (σ * x + 1 / 12)

/-- It is smooth. -/
theorem contDiff_pairCurve (σ : ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → ℝ} (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ fun z : ℝ × E ↦ pairCurve σ (r z.2) z.1 := by
  unfold pairCurve
  fun_prop

/-- Its derivatives. -/
theorem deriv_pairCurve (σ r x : ℝ) :
    deriv (pairCurve σ r) x = -(2 * x) - 24 * σ * x ^ 2 - r * σ ∧
      deriv (deriv (pairCurve σ r)) x = -2 - 48 * σ * x ∧
      iteratedDeriv 3 (pairCurve σ r) x = -(48 * σ) := by
  have h₁ : deriv (pairCurve σ r) = fun x ↦ -(2 * x) - 24 * σ * x ^ 2 - r * σ := funext fun x ↦ by
    have h := ((((hasDerivAt_pow 2 x).mul
      ((((hasDerivAt_id x).const_mul σ).const_mul 8).const_add 1)).neg).sub
        ((((hasDerivAt_id x).const_mul σ).add_const (1 / 12)).const_mul r))
    refine (h.congr_deriv ?_).deriv
    simp
    ring
  have h₂ : deriv (deriv (pairCurve σ r)) = fun x ↦ -2 - 48 * σ * x := funext fun x ↦ by
    rw [h₁]
    have h := (((hasDerivAt_id x).const_mul 2).neg.sub
      ((hasDerivAt_pow 2 x).const_mul (24 * σ))).sub_const (r * σ)
    refine (h.congr_deriv ?_).deriv
    simp
    ring
  refine ⟨congrFun h₁ x, congrFun h₂ x, ?_⟩
  rw [iteratedDeriv_eq_iterate]
  show deriv (deriv (deriv (pairCurve σ r))) x = _
  rw [h₂, (((hasDerivAt_id' x).const_mul (48 * σ)).const_sub (-2)).deriv]
  simp

variable {σ r x : ℝ}

/-- In the coordinate with the sign the curve is the cancelling curve. -/
theorem pairCurve_eq (hσ : σ = 1 ∨ σ = -1) :
    pairCurve σ r x = -((σ * x) ^ 2 * (1 + 8 * (σ * x))) - r * (σ * x + 1 / 12) := by
  rcases hσ with rfl | rfl <;> simp [pairCurve]

/-- **Its turns**: between `-1 / 12` and `0`, with values just below zero, of the exchange. -/
theorem pairCurve_turn (hσ : σ = 1 ∨ σ = -1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hd : deriv (pairCurve σ r) x = 0) :
    pairCurve σ r x ∈ Ioc (-(1 / 20) : ℝ) 0 ∧ (r = 0 → σ * x = 0 ∨ σ * x = -(1 / 12)) ∧
      σ * x ∈ Icc (-(1 / 12) : ℝ) 0 ∧ r ≤ 1 / 24 ∧
      IsExchangeTurn ((σ - 1) / 2) (pairCurve σ r) x := by
  obtain ⟨h₁, h₂, h₃⟩ := deriv_pairCurve σ r x
  rw [h₁] at hd
  rw [pairCurve_eq hσ]
  obtain ⟨u, hu⟩ : ∃ u, σ * x = u := ⟨_, rfl⟩
  have hr' : r = -(2 * u) - 24 * u ^ 2 := by rcases hσ with rfl | rfl <;> subst hu <;> linarith
  have hu' : -(1 / 12) ≤ u ∧ u ≤ 0 := by
    constructor <;> by_contra! h <;> nlinarith [hr.1, sq_nonneg (u + 1 / 12), sq_nonneg u]
  rw [hu]
  refine ⟨?_, fun h0 ↦ ?_, hu', by nlinarith [sq_nonneg (24 * u + 1)], ?_⟩
  · rw [show -(u ^ 2 * (1 + 8 * u)) - r * (u + 1 / 12) = u * (1 / 6 + 3 * u + 16 * u ^ 2) by
      rw [hr']; ring]
    constructor <;> nlinarith [sq_nonneg (u + 3 / 32), mul_nonneg (neg_nonneg.2 hu'.2)
      (sq_nonneg (u + 3 / 32))]
  · rcases mul_eq_zero.1 (show u * (12 * u + 1) = 0 by linarith) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · unfold IsExchangeTurn
    rw [h₂, h₃]
    rcases lt_trichotomy (0 : ℝ) (-2 - 48 * σ * x) with h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inr ⟨h.symm, ?_⟩)
      rcases hσ with rfl | rfl <;> norm_num
    · refine Or.inr (Or.inl ⟨h, ?_⟩)
      rcases hσ with rfl | rfl <;> norm_num <;> intro e <;> linarith [hu'.2]

/-- **Its values over the rows**: high over the first, low over the last, and when it is not
cancelled separated by the strips over the middle ones. -/
theorem pairCurve_row (hσ : σ = 1 ∨ σ = -1) (hr : r ∈ Icc (0 : ℝ) 1) {i : Fin 4}
    (hx : σ * x ∈ Icc (foldRows.lo i) (foldRows.hi i)) :
    (i = 0 → 1 ≤ pairCurve σ r x) ∧ (i = 3 → pairCurve σ r x < -(1 / 10)) ∧
      (r = 0 → (i = 1 → pairCurve σ r x ∈ Ioo (-(1 / 20) : ℝ) (-(1 / 10000))) ∧
        (i = 2 → pairCurve σ r x ∈ Ioo (-(1 / 20000) : ℝ) (1 / 20000))) := by
  rw [pairCurve_eq hσ]
  obtain ⟨u, hu⟩ : ∃ u, σ * x = u := ⟨_, rfl⟩
  rw [hu] at hx ⊢
  refine ⟨?_, ?_, fun h0 ↦ ⟨?_, ?_⟩⟩
  all_goals rintro rfl
  all_goals simp [foldRows, Strips.four] at hx
  · nlinarith [hr.1, mul_nonneg hr.1 (show 0 ≤ -(u + 1 / 12) by linarith)]
  · nlinarith [mul_nonneg hr.1 (show 0 ≤ u + 1 / 12 by linarith)]
  · subst h0
    constructor <;> nlinarith [hx.1, hx.2]
  · subst h0
    constructor <;> nlinarith [hx.1, hx.2]

/-- Its bounds over all rows. -/
theorem pairCurve_bounds (hσ : σ = 1 ∨ σ = -1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : σ * x ∈ Icc (-2 : ℝ) (1 / 3)) : -(9 / 10) ≤ pairCurve σ r x ∧ pairCurve σ r x ≤ 100 := by
  rw [pairCurve_eq hσ]
  obtain ⟨u, hu'⟩ : ∃ u, σ * x = u := ⟨_, rfl⟩
  rw [hu'] at hu ⊢
  have h₁ : r * (u + 1 / 12) ≤ 5 / 12 := by nlinarith [hr.1, hr.2, hu.2]
  have h₂ : -2 ≤ r * (u + 1 / 12) := by nlinarith [hr.1, hr.2, hu.1]
  have hu2 : u ^ 2 ≤ 4 := by nlinarith [hu.1, hu.2]
  refine ⟨?_, ?_⟩
  · rcases le_or_gt u 0 with h | h
    · nlinarith [mul_nonneg (sq_nonneg (u + 1 / 12)) (show 0 ≤ 1 / 24 - u by linarith)]
    · nlinarith [mul_le_mul (pow_le_pow_left₀ h.le hu.2 2)
        (show 1 + 8 * u ≤ 11 / 3 by linarith [hu.2]) (by linarith) (by norm_num)]
  · nlinarith [mul_le_mul_of_nonneg_left (show -(1 + 8 * u) ≤ 15 by linarith [hu.1]) (sq_nonneg u)]

/-- The strips in either coordinate. -/
theorem mem_foldRows {x : ℝ} (i : Fin 4) :
    (x ∈ Icc (foldRows.lo i) (foldRows.hi i) → (1 : ℝ) * x ∈ Icc (foldRows.lo i) (foldRows.hi i)) ∧
      (x ∈ Icc (reversedRows.lo i) (reversedRows.hi i) →
        (-1 : ℝ) * x ∈
          Icc (foldRows.lo (Fin.rev i : Fin 4)) (foldRows.hi (Fin.rev i : Fin 4))) := by
  refine ⟨by simp, fun h ↦ ?_⟩
  fin_cases i <;> simp [reversedRows, foldRows, Strips.four, Fin.rev] at h ⊢ <;>
    constructor <;> linarith [h.1, h.2]

/-- The strips of the last time against the bands. -/
theorem foldTimes_bounds (y : Fin 3) :
    (-(1 / 10) ≤ foldTimes.lo y ∧ foldTimes.hi y ≤ 1 / 10000) ∧
      (y ≠ 0 → -(1 / 10000) ≤ foldTimes.lo y) ∧ (y = 0 → foldTimes.hi y = -(1 / 20)) ∧
      (y ≠ 2 → foldTimes.hi y ≤ -(1 / 20000)) ∧ (y = 2 → foldTimes.lo y = 1 / 20000) := by
  fin_cases y <;> simp [foldTimes, Strips.four, Fin.ext_iff] <;> norm_num

/-- The intervals of a configuration in the plane at a face. -/
abbrev foldFace (B : Strips) {k : Fin 2 → SimplexCategory} (θ : k ⟶ pairIndex) :
    SolidGrid ℝ ((consIndex (.mk 1) 2).obj k) :=
  (stripsSolid foldEdge B foldTimes (K := (consIndex (.mk 1) 2).obj pairIndex)).reindex
    ((consIndex (.mk 1) 2).map θ)

/-- Over the span of a face the coordinate with the sign keeps to bounds of its strips. -/
theorem mem_foldFace_span (hσ : σ = 1 ∨ σ = -1) {B : Strips} {ρ : Fin 4 → Fin 4}
    (hB : ∀ (i : Fin 4), ∀ x ∈ Icc (B.lo i) (B.hi i),
      σ * x ∈ Icc (foldRows.lo (ρ i : Fin 4)) (foldRows.hi (ρ i : Fin 4)))
    {k : Fin 2 → SimplexCategory} (θ : k ⟶ pairIndex) {c₀ c₁ : ℝ}
    (hc : ∀ y, c₀ ≤ foldRows.lo (ρ ((θ 0).toOrderHom y) : Fin 4) ∧
      foldRows.hi (ρ ((θ 0).toOrderHom y) : Fin 4) ≤ c₁) {p : ℝ} :
    ∀ X ∈ (foldFace B θ).span 1 p, σ * X ∈ Icc c₀ c₁ := fun X hX ↦ by
  obtain ⟨h₁, h₁'⟩ := hB ((θ 0).toOrderHom 0) _ (left_mem_Icc.2 (B.lo_lt_hi _).le)
  obtain ⟨h₂, h₂'⟩ := hB ((θ 0).toOrderHom (Fin.last _)) _ (right_mem_Icc.2 (B.lo_lt_hi _).le)
  obtain ⟨hX₁, hX₂⟩ : X ∈ Ioo (B.lo ((θ 0).toOrderHom 0 : Fin 4))
    (B.hi ((θ 0).toOrderHom (Fin.last _) : Fin 4)) := hX
  have := hc 0
  have := hc (Fin.last _)
  rcases hσ with rfl | rfl <;> constructor <;> linarith

/-- **The criterion.**  The curve gives folded models on a face when over the middle cuts the
face takes times on one side, and all along the cancellation when it has no middle cuts. -/
theorem isFoldModel_pairCurve (hσ : σ = 1 ∨ σ = -1) {B : Strips} {ρ : Fin 4 → Fin 4}
    (hB : ∀ (i : Fin 4), ∀ x ∈ Icc (B.lo i) (B.hi i),
      σ * x ∈ Icc (foldRows.lo (ρ i : Fin 4)) (foldRows.hi (ρ i : Fin 4)))
    {k : Fin 2 → SimplexCategory} (θ : k ⟶ pairIndex) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s)
    (hs₁ : ∀ p, s p ∈ Icc (0 : ℝ) 1)
    (h : ((∀ p, s p = 0) ∧
        ((∀ i, ρ ((θ 0).toOrderHom i) ≠ 1) ∨ (∀ y, (θ 1).toOrderHom y ≠ (0 : Fin 3)) ∨
          ∀ y, (θ 1).toOrderHom y = (0 : Fin 3)) ∧
        ((∀ i, ρ ((θ 0).toOrderHom i) ≠ 2) ∨ (∀ y, (θ 1).toOrderHom y ≠ (2 : Fin 3)) ∨
          ∀ y, (θ 1).toOrderHom y = (2 : Fin 3))) ∨
      ((∀ i, ρ ((θ 0).toOrderHom i) ≠ 1) ∧ (∀ i, ρ ((θ 0).toOrderHom i) ≠ 2) ∧
        ∀ y, (θ 1).toOrderHom y ≠ (1 : Fin 3))) :
    IsFoldModel (foldFace B θ) (fun _ ↦ (σ - 1) / 2) fun z ↦ pairCurve σ (s z.2) z.1 := by
  set G := foldFace B θ with hG
  obtain ⟨⟨l₀, -⟩, labove, -, -, ltop⟩ := foldTimes_bounds ((θ 1).toOrderHom 0)
  obtain ⟨⟨-, u₁⟩, -, ubot, ubelow, -⟩ := foldTimes_bounds ((θ 1).toOrderHom (Fin.last _))
  have hspan : ∀ p : ℝ, G.span 2 p = Ioo (foldTimes.lo ((θ 1).toOrderHom 0 : Fin 3))
      (foldTimes.hi ((θ 1).toOrderHom (Fin.last _) : Fin 3)) := fun _ ↦ rfl
  have hrow : ∀ (y : Fin ((k 0).len + 1)) (p X : ℝ),
      X ∈ G.interval 1 y p → σ * X ∈ Icc (foldRows.lo (ρ ((θ 0).toOrderHom y) : Fin 4))
        (foldRows.hi (ρ ((θ 0).toOrderHom y) : Fin 4)) := fun y p X hX ↦ hB _ X hX
  have hmem : ∀ p, ∀ X ∈ G.span 1 p, σ * X ∈ Icc (-2 : ℝ) (1 / 3) := fun p ↦
    mem_foldFace_span hσ hB θ fun y ↦ by
      have e : ∀ i : Fin 4, -2 ≤ foldRows.lo i ∧ foldRows.hi i ≤ 1 / 3 := fun i ↦ by
        fin_cases i <;> simp [foldRows, Strips.four] <;> norm_num
      exact e _
  have hval : ∀ p, ∀ z ∈ G.box p, -(9 / 10) ≤ pairCurve σ (s p) (z 1) ∧
      pairCurve σ (s p) (z 1) ≤ 100 := fun p z hz ↦
    pairCurve_bounds hσ (hs₁ p) (hmem p _ (hz 1))
  have hedge : ∀ y : Fin 2, -(9 / 2) ≤ foldEdge.lo y ∧ foldEdge.hi y ≤ 4 ∧
      (foldEdge.hi y ≤ -(7 / 2) ∨ 3 ≤ foldEdge.lo y) := fun y ↦ by
    fin_cases y <;> simp [foldEdge, Strips.two] <;> norm_num
  refine ⟨contDiff_const, contDiff_pairCurve σ hs, fun p ↦ ⟨?_, ?_⟩, fun p z hz ↦ ?_,
    fun y p z hz hy hI ↦ ?_, fun y p X _ hX hI ↦ ?_, fun y p X hX hd ↦ ?_,
    fun p X hX hd _ ↦ (pairCurve_turn hσ (hs₁ p) hd).2.2.2.2⟩
  · exact (show (-1 : ℝ) ≤ -(1 / 10) by norm_num).trans l₀
  · exact u₁.trans (by norm_num)
  · obtain ⟨h₁, h₂⟩ := hval p z hz
    obtain ⟨h₃, h₄⟩ := hmem p _ (hz 1)
    obtain ⟨h₅, h₆⟩ : z 0 ∈ Ioo (foldEdge.lo (0 : Fin 2)) (foldEdge.hi (Fin.last 1 : Fin 2)) :=
      hz 0
    have e₁ := (hedge 0).1
    have e₂ := (hedge (Fin.last 1)).2.1
    simp only [foldHeight]
    refine abs_le.2 ⟨by nlinarith [sq_nonneg (z 0 + (σ - 1) / 2 * z 1)], ?_⟩
    rcases hσ with rfl | rfl <;> norm_num at h₃ h₄ ⊢ <;> nlinarith
  · have h₁ := (hval p z hz).1
    obtain ⟨h₃, h₄⟩ := hmem p _ (hz 1)
    obtain ⟨hy₁, hy₂⟩ : z 0 ∈ Icc (foldEdge.lo (y : Fin 2)) (foldEdge.hi (y : Fin 2)) := hy
    have hI' : foldHeight (fun _ ↦ (σ - 1) / 2) (fun z ↦ pairCurve σ (s z.2) z.1) (z, p) <
      foldTimes.hi ((θ 1).toOrderHom (Fin.last _) : Fin 3) := hI.2
    have h1 : 1 ≤ (z 0 + (σ - 1) / 2 * z 1) ^ 2 := by
      have hw : 1 ≤ abs (z 0 + (σ - 1) / 2 * z 1) := by
        refine le_abs.2 ?_
        rcases (hedge y).2.2 with e | e
        · exact Or.inr (by rcases hσ with rfl | rfl <;> linarith)
        · exact Or.inl (by rcases hσ with rfl | rfl <;> linarith)
      rw [← sq_abs]
      exact one_le_pow₀ hw
    simp only [foldHeight] at hI'
    linarith
  · rw [hspan] at hI
    obtain ⟨hlo, hhi⟩ := hI
    obtain ⟨hb₀, hb₃, hb⟩ := pairCurve_row hσ (hs₁ p) (hrow y p X hX)
    dsimp only at hlo hhi
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) (ρ ((θ 0).toOrderHom y))
      with e | e | e | e
    · linarith [hb₀ e]
    · rcases h with ⟨h0, h1, -⟩ | ⟨h1, -⟩
      · obtain ⟨b₁, b₂⟩ := (hb (h0 p)).1 e
        rcases h1.resolve_left (fun h ↦ h y e) with h' | h'
        · linarith [labove (h' 0)]
        · linarith [(ubot (h' (Fin.last _))).le]
      · exact h1 y e
    · rcases h with ⟨h0, -, h1⟩ | ⟨-, h1, -⟩
      · obtain ⟨b₁, b₂⟩ := (hb (h0 p)).2 e
        rcases h1.resolve_left (fun h ↦ h y e) with h' | h'
        · linarith [ubelow (h' (Fin.last _))]
        · linarith [ltop (h' 0)]
      · exact h1 y e
    · linarith [hb₃ e]
  · obtain ⟨⟨h₁, h₂⟩, h₀, -⟩ := pairCurve_turn hσ (hs₁ p) hd
    intro hI
    obtain ⟨hlo, hhi⟩ : pairCurve σ (s p) X ∈ Icc (foldTimes.lo ((θ 1).toOrderHom y : Fin 3))
      (foldTimes.hi ((θ 1).toOrderHom y : Fin 3)) := hI
    obtain ⟨-, ha, hb, hc, ht⟩ := foldTimes_bounds ((θ 1).toOrderHom y)
    rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) ((θ 1).toOrderHom y) with e | e | e
    · linarith [hb e]
    · rcases h with ⟨h0, -⟩ | ⟨-, -, h1⟩
      · have := hc (by rw [e]; decide)
        have := ha (by rw [e]; decide)
        rw [pairCurve_eq hσ, h0 p] at hlo hhi
        rcases h₀ (h0 p) with hu | hu <;> rw [hu] at hlo hhi <;> linarith
      · exact h1 y e
    · linarith [ht e]

end TangleGeneral.Values

end
