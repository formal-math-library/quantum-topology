import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.MiddleCutsPrimed
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.MemberPieces
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.MemberSlides

/-!
# The members of the exchange with the rows cut at zero

With one more row at zero between the two sides of the middle row, choices of vertices over one
strip of the last time are admissible parts: at the parameter one over the lower strip, at minus
one over the upper one, and between the ends, over the lowest row and the row at zero, at the
parameters between zero and these.  Parts whose hull keeps to the sides of the strip slide to one
another.

## Main definitions

* `TangleGeneral.Values.SolidGrid.withRows`, `cutLayout`, `cutSheet`: the rows cut at zero.
* `TangleGeneral.Values.IsBesideStrip`: values on the side of a constant beside a strip.

## Main results

* `TangleGeneral.Values.isPiece_of_hull`: the criterion over one strip.
* `TangleGeneral.Values.isPiece_cut_one`, `isPiece_cut_neg_one`, `isPiece_cut_path`: the parts.
* `TangleGeneral.Values.joins_cutSheet`, `joins_cut_parameter`: slides and the parameter.
-/

open CategoryTheory Simplicial Set CobordismGeneral.Generation
open CobordismGeneral.Exchange
open CobordismGeneral.Sites.ExchangePlane
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : E → ℝ}

/-- The same intervals with given strips in the second direction. -/
def SolidGrid.withRows {K : Fin 3 → SimplexCategory} (G : SolidGrid E K) (Bs : Strips) :
    SolidGrid E K where
  lo r y p := if r = 1 then Bs.lo y else G.lo r y p
  hi r y p := if r = 1 then Bs.hi y else G.hi r y p
  contDiff_lo r y := by
    split_ifs
    exacts [contDiff_const, G.contDiff_lo r y]
  contDiff_hi r y := by
    split_ifs
    exacts [contDiff_const, G.contDiff_hi r y]
  lo_lt_hi r y p := by
    split_ifs
    exacts [Bs.lo_lt_hi y, G.lo_lt_hi r y p]
  monotone_lo r p y y' h := by
    dsimp only
    split_ifs
    exacts [Bs.monotone_lo h, G.monotone_lo r p h]
  monotone_hi r p y y' h := by
    dsimp only
    split_ifs
    exacts [Bs.monotone_hi h, G.monotone_hi r p h]

/-- **The layout of the exchange with the rows cut at zero.** -/
def cutLayout (σ : E → ℝ) (hσ : ContDiff ℝ ∞ σ) (hσ₁ : ∀ p, |σ p| ≤ 1) :
    MemberLayout E 3 3 1 where
  grid := (exchangeSolid σ hσ hσ₁ (tripleVec ⦋3⦌ ⦋3⦌ ⦋1⦌)).withRows cutRows
  height := exchangeHeight σ
  target v := exchangeTarget (exchangeAbove (v : ℕ))

variable {hσ : ContDiff ℝ ∞ σ} {hσ₁ : ∀ p, |σ p| ≤ 1}

/-- Its intervals. -/
theorem cutLayout_apply (p : E) :
    (∀ y, (cutLayout σ hσ hσ₁).grid.lo 0 y p =
        (1 - σ p) / 2 * leftCuts.lo y + (1 + σ p) / 2 * rightCuts.lo y ∧
      (cutLayout σ hσ hσ₁).grid.hi 0 y p =
        (1 - σ p) / 2 * leftCuts.hi y + (1 + σ p) / 2 * rightCuts.hi y) ∧
    (∀ y, (cutLayout σ hσ hσ₁).grid.lo 1 y p = cutRows.lo y ∧
      (cutLayout σ hσ hσ₁).grid.hi 1 y p = cutRows.hi y) ∧
    ∀ y, (cutLayout σ hσ hσ₁).grid.lo 2 y p = lastStrips.lo y ∧
      (cutLayout σ hσ hσ₁).grid.hi 2 y p = lastStrips.hi y := by
  refine ⟨fun y ↦ ⟨?_, ?_⟩, fun y ↦ ⟨?_, ?_⟩, fun y ↦ ⟨?_, ?_⟩⟩ <;>
    simp [cutLayout, SolidGrid.withRows, exchangeSolid, directionStrips] <;> ring

/-- The cuts at the two ends do not depend on the parameter. -/
theorem cuts_end {v : Fin 4} (h : v = 0 ∨ v = 3) (s : ℝ) :
    (1 - s) / 2 * leftCuts.lo v + (1 + s) / 2 * rightCuts.lo v =
        (![-(9 / 2), -(1 / 1024), 13 / 32, 7 / 2] : Fin 4 → ℝ) v ∧
      (1 - s) / 2 * leftCuts.hi v + (1 + s) / 2 * rightCuts.hi v =
        (![-(7 / 2), 1 / 1024, 7 / 16, 9 / 2] : Fin 4 → ℝ) v := by
  rcases h with rfl | rfl <;> simp [leftCuts, rightCuts, Strips.four] <;> constructor <;> ring

/-- The cuts at the parameter one are within four and a half of zero. -/
theorem table_one_bounds (v : Fin 4) :
    -(9 / 2) ≤ (![-(9 / 2), -(1 / 1024), 13 / 32, 7 / 2] : Fin 4 → ℝ) v ∧
      (![-(7 / 2), 1 / 1024, 7 / 16, 9 / 2] : Fin 4 → ℝ) v ≤ 9 / 2 := by
  fin_cases v <;> norm_num

/-- The cuts at the parameter minus one are within four and a half of zero. -/
theorem table_neg_one_bounds (v : Fin 4) :
    -(9 / 2) ≤ (![-(9 / 2), -(7 / 16), -(1 / 1024), 7 / 2] : Fin 4 → ℝ) v ∧
      (![-(7 / 2), -(13 / 32), 1 / 1024, 9 / 2] : Fin 4 → ℝ) v ≤ 9 / 2 := by
  fin_cases v <;> norm_num

/-- **A value beside a strip of the last time**, on the side of the constant there. -/
def IsBesideStrip (u : Fin 2) (above : Bool) (v : ℝ) : Prop :=
  if above then max (lastStrips.hi u) (-(1 / 20000)) < v
  else v < min (lastStrips.lo u) (1 / 20000)

/-- Above both strips. -/
theorem isBesideStrip_above {u : Fin 2} {v : ℝ} (h : 1 / 10000 < v) : IsBesideStrip u true v := by
  simp only [IsBesideStrip, if_true]
  exact max_lt ((lastStrips_bounds _).2.1.trans_lt h) (by linarith)

/-- Below both strips. -/
theorem isBesideStrip_below {u : Fin 2} {v : ℝ} (h : v < -(1 / 10000)) :
    IsBesideStrip u false v := by
  simp only [IsBesideStrip, Bool.false_eq_true, if_false]
  exact lt_min (h.trans_le (lastStrips_bounds _).1) (by linarith)

/-- Above the lower strip. -/
theorem isBesideStrip_lower {v : ℝ} (h : -(1 / 20000) < v) : IsBesideStrip 0 true v := by
  simp only [IsBesideStrip, if_true]
  exact max_lt (((lastStrips_bounds _).2.2.2.2 rfl).trans_lt h) h

/-- Below the upper strip. -/
theorem isBesideStrip_upper {v : ℝ} (h : v < 1 / 20000) : IsBesideStrip 1 false v := by
  simp only [IsBesideStrip, Bool.false_eq_true, if_false]
  exact lt_min (h.trans_le ((lastStrips_bounds _).2.2.2.1 le_rfl)) h

/-- Such values are off the strip. -/
theorem IsBesideStrip.notMem {u : Fin 2} {above : Bool} {v : ℝ} (h : IsBesideStrip u above v) :
    v ∉ Ioo (lastStrips.lo u) (lastStrips.hi u) := by
  intro hv
  cases above <;> simp only [IsBesideStrip, Bool.false_eq_true, if_false, if_true] at h
  · exact lt_irrefl _ (hv.1.trans (h.trans_le (min_le_left _ _)))
  · exact lt_irrefl _ (((le_max_left _ _).trans_lt h).trans hv.2)

/-- At the ends the values are beside both strips. -/
theorem isBesideStrip_end {u : Fin 2} {v : Fin 4} {s x y : ℝ} (hs : |s| ≤ 1) (hy : |y| ≤ 2)
    (h : v = 0 ∧ x ≤ -(7 / 2) ∨ v = 3 ∧ 7 / 2 ≤ x) :
    IsBesideStrip u (exchangeAbove (v : ℕ)) (sheared s x y) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact isBesideStrip_above (by linarith [one_le_sheared_of_le hs hy h])
  · exact isBesideStrip_below (by linarith [sheared_le_neg_one_of_le hs hy h])

variable {Z : Local.Diagram 3} {τ : ModelTheory Z} (hτ : τ.AllowsSheared) {a b e : ℕ}

include hτ

/-- **The criterion over one strip of the last time**: on hulls of the intervals the values over
each cut are beside the strip on the side of the constant there, and the critical values over the
rows are off the strip. -/
theorem isPiece_of_hull {A N B : ℕ} {L : MemberLayout E A N B} (hh : L.height = exchangeHeight σ)
    (hσ : ContDiff ℝ ∞ σ) (hσ₁ : ∀ p, |σ p| ≤ 1) {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋N⦌} {k : ⦋e⦌ ⟶ ⦋B⦌}
    (u : Fin 2) (above : Fin (a + 1) → Bool)
    (ht : ∀ i, L.target (f.toOrderHom i) = exchangeTarget (above i))
    (X₀ X₁ : Fin (a + 1) → ℝ) (Y₀ Y₁ : Fin (b + 1) → ℝ)
    (hX : ∀ i p, X₀ i ≤ (L.part f g k).lo 0 i p ∧ (L.part f g k).hi 0 i p ≤ X₁ i)
    (hY : ∀ w p, Y₀ w ≤ (L.part f g k).lo 1 w p ∧ (L.part f g k).hi 1 w p ≤ Y₁ w)
    (hT : ∀ y p, (L.part f g k).lo 2 y p = lastStrips.lo u ∧
      (L.part f g k).hi 2 y p = lastStrips.hi u)
    (hX' : ∀ i, -(9 / 2) ≤ X₀ i ∧ X₁ i ≤ 9 / 2) (hY' : ∀ w, -2 ≤ Y₀ w ∧ Y₁ w ≤ 2)
    (hside : ∀ i p x y, X₀ i ≤ x → x ≤ X₁ i → Y₀ 0 ≤ y → y ≤ Y₁ (Fin.last b) → |y| ≤ 2 →
      IsBesideStrip u (above i) (sheared (σ p) x y))
    (hsecond : ∀ w p x y, X₀ 0 ≤ x → x ≤ X₁ (Fin.last a) → Y₀ w ≤ y → y ≤ Y₁ w →
      slope (σ p) (x - 3 / 16 * σ p * y) y = 0 →
        sheared (σ p) x y ∉ Ioo (lastStrips.lo u) (lastStrips.hi u)) :
    L.IsPiece τ f g k := by
  set G := L.part f g k
  have hspan : ∀ p, ∀ z ∈ G.box p, (X₀ 0 ≤ z 0 ∧ z 0 ≤ X₁ (Fin.last a)) ∧
      (Y₀ 0 ≤ z 1 ∧ z 1 ≤ Y₁ (Fin.last b)) ∧ |z 1| ≤ 2 := fun p z hz ↦ by
    have y₀ := (hY 0 p).1.trans (hz 1).1.le
    have y₁ := (hz 1).2.le.trans (hY (Fin.last b) p).2
    exact ⟨⟨(hX 0 p).1.trans (hz 0).1.le, (hz 0).2.le.trans (hX (Fin.last a) p).2⟩, ⟨y₀, y₁⟩,
      abs_le.2 ⟨(hY' 0).1.trans y₀, y₁.trans (hY' _).2⟩⟩
  have htime : ∀ p, G.span 2 p = Ioo (lastStrips.lo u) (lastStrips.hi u) := fun p ↦
    congrArg₂ Ioo (hT 0 p).1 (hT _ p).2
  have hmodel : IsSolidModel G (exchangeHeight σ) := by
    refine isSolidModel_exchangeHeight hσ hσ₁ (fun p z hz ↦ ⟨?_, (hspan p z hz).2.2⟩)
      (fun p ↦ ⟨(lastStrips_bounds _).1.trans (hT 0 p).1.ge,
        (hT _ p).2.le.trans (lastStrips_bounds _).2.1⟩)
      (fun i p z hz hx ↦ ?_) (fun w p z hz hy hs ↦ ?_) fun y p _ h ↦ ?_
    · exact abs_le.2 ⟨(hX' 0).1.trans (hspan p z hz).1.1, (hspan p z hz).1.2.trans (hX' _).2⟩
    · rw [htime p]
      exact (hside i p _ _ ((hX i p).1.trans hx.1) (hx.2.trans (hX i p).2) (hspan p z hz).2.1.1
        (hspan p z hz).2.1.2 (hspan p z hz).2.2).notMem
    · rw [htime p]
      exact hsecond w p _ _ (hspan p z hz).1.1 (hspan p z hz).1.2 ((hY w p).1.trans hy.1)
        (hy.2.trans (hY w p).2) hs
    · rw [SolidGrid.interval, (hT y p).1, (hT y p).2] at h
      exact (lastStrips_bounds _).2.2.1 h
  refine ⟨hh ▸ hmodel, hh ▸ hτ hmodel hσ₁, fun i ↦ ?_⟩
  rw [ht i, hh, ← SimplexCategory.const_comp, ← L.part_slice f g k]
  refine isSlidable_exchangeHeight (hmodel.reindex _) (above i) (lastStrips.lo u) (lastStrips.hi u)
    (lastStrips_bounds _).1 (lastStrips_bounds _).2.1
    (fun p ↦ ⟨(hT _ p).1.ge, (hT _ p).2.le⟩) fun p z hz ↦ ?_
  have y₀ := (hY 0 p).1.trans (hz 1).1.le
  have y₁ := (hz 1).2.le.trans (hY (Fin.last b) p).2
  exact hside i p _ _ ((hX i p).1.trans (hz 0).1.le) ((hz 0).2.le.trans (hX i p).2) y₀ y₁
    (abs_le.2 ⟨(hY' 0).1.trans y₀, y₁.trans (hY' _).2⟩)

/-- The criterion for parts of the layout with the rows cut. -/
theorem isPiece_cutLayout (hσ : ContDiff ℝ ∞ σ) (hσ₁ : ∀ p, |σ p| ≤ 1) {f : ⦋a⦌ ⟶ ⦋3⦌}
    {g : ⦋b⦌ ⟶ ⦋3⦌} (u : Fin 2) (X₀ X₁ : Fin 4 → ℝ)
    (hX : ∀ i p, X₀ (f.toOrderHom i) =
        (1 - σ p) / 2 * leftCuts.lo (f.toOrderHom i) +
          (1 + σ p) / 2 * rightCuts.lo (f.toOrderHom i) ∧
      X₁ (f.toOrderHom i) = (1 - σ p) / 2 * leftCuts.hi (f.toOrderHom i) +
          (1 + σ p) / 2 * rightCuts.hi (f.toOrderHom i))
    (hX' : ∀ v, -(9 / 2) ≤ X₀ v ∧ X₁ v ≤ 9 / 2)
    (hside : ∀ i p x y, X₀ (f.toOrderHom i) ≤ x → x ≤ X₁ (f.toOrderHom i) →
      cutRows.lo (g.toOrderHom 0) ≤ y → y ≤ cutRows.hi (g.toOrderHom (Fin.last b)) → |y| ≤ 2 →
        IsBesideStrip u (exchangeAbove (f.toOrderHom i : ℕ)) (sheared (σ p) x y))
    (hsecond : ∀ w p x y, cutRows.lo (g.toOrderHom w) ≤ y → y ≤ cutRows.hi (g.toOrderHom w) →
      slope (σ p) (x - 3 / 16 * σ p * y) y = 0 →
        sheared (σ p) x y ∉ Ioo (lastStrips.lo u) (lastStrips.hi u)) :
    (cutLayout σ hσ hσ₁).IsPiece τ f g (vertexInto 1 u) := by
  have c := fun p ↦ cutLayout_apply (hσ := hσ) (hσ₁ := hσ₁) p
  refine isPiece_of_hull hτ (L := cutLayout σ hσ hσ₁) rfl hσ hσ₁ u
    (fun i ↦ exchangeAbove (f.toOrderHom i : ℕ)) (fun _ ↦ rfl) (fun i ↦ X₀ (f.toOrderHom i))
    (fun i ↦ X₁ (f.toOrderHom i)) (fun w ↦ cutRows.lo (g.toOrderHom w))
    (fun w ↦ cutRows.hi (g.toOrderHom w)) (fun i p ↦ ⟨?_, ?_⟩) (fun w p ↦ ⟨?_, ?_⟩)
    (fun y p ↦ (c p).2.2 u) (fun i ↦ hX' _) (fun w ↦ cutRows_mem _) hside
    fun w p x y _ _ ↦ hsecond w p x y
  · exact (hX i p).1.le.trans ((c p).1 _).1.ge
  · exact ((c p).1 _).2.le.trans (hX i p).2.ge
  · exact ((c p).2.1 _).1.ge
  · exact ((c p).2.1 _).2.le

variable {f f' : ⦋a⦌ ⟶ ⦋3⦌} {g g' : ⦋b⦌ ⟶ ⦋3⦌}

/-- **Parts at one**, over the ends, or over the middle cut and the rows above the lowest, are
admissible at the lower strip of the last time. -/
theorem isPiece_cut_one (hp : ∀ p, σ p = 1)
    (hf : ∀ i, f.toOrderHom i = 0 ∨ f.toOrderHom i = 3 ∨
      f.toOrderHom i = 2 ∧ 1 ≤ (g.toOrderHom 0 : ℕ)) :
    (cutLayout σ hσ hσ₁).IsPiece τ f g (vertexInto 1 0) := by
  refine isPiece_cutLayout hτ hσ hσ₁ 0 ![-(9 / 2), -(1 / 1024), 13 / 32, 7 / 2]
    ![-(7 / 2), 1 / 1024, 7 / 16, 9 / 2] (fun i p ↦ ?_) table_one_bounds
    (fun i p x y hx hx' hy _ hy₂ ↦ ?_) fun w p x y hy hy' hs hl ↦ ?_
  · rw [hp p]
    exact ⟨(cuts_one _).1.symm, (cuts_one _).2.symm⟩
  · rw [hp p]
    rcases hf i with h | h | ⟨h, hg⟩ <;> rw [h] at hx hx' ⊢
    · exact isBesideStrip_end (by simp) hy₂ (Or.inl ⟨rfl, hx'⟩)
    · exact isBesideStrip_end (by simp) hy₂ (Or.inr ⟨rfl, hx⟩)
    · exact isBesideStrip_above (lt_sheared_right ⟨hx, hx'⟩
        (by linarith [((cutRows_bounds _).2.2.2.2.1 hg).trans hy]) (abs_le.1 hy₂).2)
  · rw [hp p] at hs hl
    obtain ⟨e₀, e₁⟩ : lastStrips.lo ((0 : Fin 2) : ℕ) = -(1 / 10000) ∧
        lastStrips.hi ((0 : Fin 2) : ℕ) = -(1 / 20000) := by simp [lastStrips, Strips.two]
    rw [e₀, e₁] at hl
    rcases time_cutRow ⟨hy, hy'⟩ hs with e | e
    exacts [(not_lt.2 e.le) hl.2, (not_lt.2 e.le) hl.1]

/-- **Parts at minus one**, over the ends, or over the first cut and the rows above the lowest,
are admissible at the upper strip of the last time. -/
theorem isPiece_cut_neg_one (hp : ∀ p, σ p = -1)
    (hf : ∀ i, f.toOrderHom i = 0 ∨ f.toOrderHom i = 3 ∨
      f.toOrderHom i = 1 ∧ 1 ≤ (g.toOrderHom 0 : ℕ)) :
    (cutLayout σ hσ hσ₁).IsPiece τ f g (vertexInto 1 1) := by
  refine isPiece_cutLayout hτ hσ hσ₁ 1 ![-(9 / 2), -(7 / 16), -(1 / 1024), 7 / 2]
    ![-(7 / 2), -(13 / 32), 1 / 1024, 9 / 2] (fun i p ↦ ?_) table_neg_one_bounds
    (fun i p x y hx hx' hy _ hy₂ ↦ ?_) fun w p x y hy hy' hs hl ↦ ?_
  · rw [hp p]
    exact ⟨(cuts_neg_one _).1.symm, (cuts_neg_one _).2.symm⟩
  · rw [hp p]
    rcases hf i with h | h | ⟨h, hg⟩ <;> rw [h] at hx hx' ⊢
    · exact isBesideStrip_end (by simp) hy₂ (Or.inl ⟨rfl, hx'⟩)
    · exact isBesideStrip_end (by simp) hy₂ (Or.inr ⟨rfl, hx⟩)
    · change -(7 / 16) ≤ x at hx
      change x ≤ -(13 / 32) at hx'
      refine isBesideStrip_below ?_
      rw [sheared_mirror]
      linarith [lt_sheared_right (a := -x) (b := y) ⟨by linarith, by linarith⟩
        (by linarith [((cutRows_bounds _).2.2.2.2.1 hg).trans hy]) (abs_le.1 hy₂).2]
  · rw [hp p] at hs hl
    obtain ⟨e₀, e₁⟩ : lastStrips.lo ((1 : Fin 2) : ℕ) = 1 / 20000 ∧
        lastStrips.hi ((1 : Fin 2) : ℕ) = 1 / 10000 := by simp [lastStrips, Strips.two]
    rw [e₀, e₁] at hl
    rcases time_cutRow_neg ⟨hy, hy'⟩ hs with e | e
    exacts [(not_lt.2 e.le) hl.1, (not_lt.2 e.le) hl.2]

/-- **Parts between the ends over the lowest row and the row at zero** are admissible at the
lower strip at parameters `≥ 0`, at the upper one at parameters `≤ 0`. -/
theorem isPiece_cut_path {u : Fin 2} (hp : u = 0 ∧ (∀ p, 0 ≤ σ p) ∨ u = 1 ∧ ∀ p, σ p ≤ 0)
    (hf : ∀ i, f.toOrderHom i = 0 ∨ f.toOrderHom i = 3)
    (hg : ∀ w, g.toOrderHom w = 0 ∨ g.toOrderHom w = 2) :
    (cutLayout σ hσ hσ₁).IsPiece τ f g (vertexInto 1 u) := by
  refine isPiece_cutLayout hτ hσ hσ₁ u ![-(9 / 2), -(1 / 1024), 13 / 32, 7 / 2]
    ![-(7 / 2), 1 / 1024, 7 / 16, 9 / 2]
    (fun i p ↦ ⟨(cuts_end (hf i) _).1.symm, (cuts_end (hf i) _).2.symm⟩) table_one_bounds
    (fun i p x y hx hx' _ _ hy₂ ↦ ?_) fun w p x y hy hy' hs hl ↦ ?_
  · rcases hf i with h | h <;> rw [h] at hx hx' ⊢
    exacts [isBesideStrip_end (hσ₁ p) hy₂ (Or.inl ⟨rfl, hx'⟩),
      isBesideStrip_end (hσ₁ p) hy₂ (Or.inr ⟨rfl, hx⟩)]
  · rcases hg w with h | h <;> rw [h] at hy hy'
    · exact (slope_neg_of_le (hσ₁ p) (hy'.trans ((cutRows_bounds _).2.2.1 rfl))).ne hs
    · have hy₁ := hy'.trans ((cutRows_bounds _).2.2.2.1 le_rfl)
      have hy₀ := ((cutRows_bounds _).2.2.2.2.2 le_rfl).trans hy
      rcases hp with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
      · exact lt_irrefl _ ((((lastStrips_bounds _).2.2.2.2 rfl).trans_lt
          (lt_time_middle_critical (hp p) hy₁ (Or.inr hy₀) hs)).trans hl.2)
      · exact lt_irrefl _ (hl.1.trans ((time_middle_critical_lt (hp p) hy₁ (Or.inr hy₀) hs).trans_le
          ((lastStrips_bounds _).2.2.2.1 le_rfl)))

omit hτ in
/-- **The sheet of a member with the rows cut at zero.** -/
abbrev cutSheet (τ : ModelTheory Z) (ε : ℝ) (hε : |ε| ≤ 1) : Sheet (tripleCells Z) 3 3 1 :=
  (cutLayout (fun _ : ℝ ↦ ε) contDiff_const fun _ ↦ hε).toSheet τ 0

omit hτ in
/-- At a parameter a layout gives the sheet of its value. -/
theorem agrees_cutLayout {ε : ℝ} (hε : |ε| ≤ 1) (p : E) (hp : σ p = ε) (k : ⦋e⦌ ⟶ ⦋1⦌) :
    ((cutLayout σ hσ hσ₁).toSheet τ p).Agrees (cutSheet τ ε hε) f g k f g k := by
  subst hp
  exact MemberLayout.agrees (L := cutLayout σ hσ hσ₁) _ p (0 : ℝ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) fun _ ↦ rfl

omit hτ in
/-- Where the rows are those of the exchange the sheets agree. -/
theorem agrees_cutSheet_memberSheet {ε : ℝ} (hε : |ε| ≤ 1) (k : ⦋e⦌ ⟶ ⦋1⦌)
    (h : ∀ w, cutRows.lo (g.toOrderHom w) = exchangeRows.lo (g'.toOrderHom w) ∧
      cutRows.hi (g.toOrderHom w) = exchangeRows.hi (g'.toOrderHom w)) :
    (cutSheet τ ε hε).Agrees (memberSheet τ ε hε) f g k f g' k := by
  have b := exchangeSolid_bounds (E := ℝ) (K := tripleVec ⦋3⦌ ⦋3⦌ ⦋1⦌) contDiff_const
    (fun _ ↦ hε) 0
  have c := cutLayout_apply (σ := fun _ : ℝ ↦ ε) (hσ := contDiff_const) (hσ₁ := fun _ ↦ hε) 0
  intro mk
  refine MemberLayout.agrees (L := cutLayout (fun _ : ℝ ↦ ε) contDiff_const fun _ ↦ hε)
    (exchangeLayout (fun _ : ℝ ↦ ε) contDiff_const fun _ ↦ hε) (0 : ℝ) (0 : ℝ) (f := f) (g := g)
    (k := k) (f' := f) (g' := g') (k' := k) (fun r y ↦ ?_) (fun r y ↦ ?_) (fun _ ↦ rfl)
    fun _ ↦ rfl <;>
    fin_cases r <;> first | rfl | skip
  exacts [((c.2.1 _).1.trans (h y).1).trans (b.2.1 _).1.symm,
    ((c.2.1 _).2.trans (h y).2).trans (b.2.1 _).2.symm]

variable {ε : ℝ} (hε : |ε| ≤ 1)

/-- **Parts whose hull keeps beside one strip** give points of one component. -/
theorem joins_cutSheet (u : Fin 2) (X₀ X₁ : Fin (a + 1) → ℝ) (Y₀ Y₁ : Fin (b + 1) → ℝ)
    (hX : ∀ i v, v = f.toOrderHom i ∨ v = f'.toOrderHom i →
      X₀ i ≤ (1 - ε) / 2 * leftCuts.lo v + (1 + ε) / 2 * rightCuts.lo v ∧
        (1 - ε) / 2 * leftCuts.hi v + (1 + ε) / 2 * rightCuts.hi v ≤ X₁ i)
    (hY : ∀ w v, v = g.toOrderHom w ∨ v = g'.toOrderHom w →
      Y₀ w ≤ cutRows.lo v ∧ cutRows.hi v ≤ Y₁ w)
    (hX' : ∀ i, -(9 / 2) ≤ X₀ i ∧ X₁ i ≤ 9 / 2) (hY' : ∀ w, -2 ≤ Y₀ w ∧ Y₁ w ≤ 2)
    (hside : ∀ i x y, X₀ i ≤ x → x ≤ X₁ i → Y₀ 0 ≤ y → y ≤ Y₁ (Fin.last b) → |y| ≤ 2 →
      IsBesideStrip u (exchangeAbove (f.toOrderHom i : ℕ)) (sheared ε x y))
    (hsecond : ∀ w x y, X₀ 0 ≤ x → x ≤ X₁ (Fin.last a) → Y₀ w ≤ y → y ≤ Y₁ w →
      slope ε (x - 3 / 16 * ε * y) y = 0 →
        sheared ε x y ∉ Ioo (lastStrips.lo u) (lastStrips.hi u))
    (hw : ∀ i, exchangeAbove (f.toOrderHom i : ℕ) = exchangeAbove (f'.toOrderHom i : ℕ)) :
    (cutSheet τ ε hε).Joins (cutSheet τ ε hε) f g (vertexInto 1 u) f' g' (vertexInto 1 u) := by
  set L := cutLayout (fun _ : ℝ ↦ ε) contDiff_const fun _ ↦ hε
  refine MemberLayout.joins_of_mix (L := L) L (0 : ℝ) (0 : ℝ)
    (fun i ↦ congrArg exchangeTarget (hw i)) ?_
  have hh : (L.mix L f g (vertexInto 1 u) f' g' (vertexInto 1 u) 0 0).height =
      exchangeHeight fun _ : ℝ ↦ ε := funext fun z ↦ by
    change (1 - _) * sheared ε (z.1 0) (z.1 1) + _ * sheared ε (z.1 0) (z.1 1) = _
    simp only [exchangeHeight]
    ring
  have hull : ∀ {l l' c : ℝ} (t : ℝ), (c ≤ l → c ≤ l' → c ≤ (1 - Real.smoothTransition t) * l +
      Real.smoothTransition t * l') ∧ (l ≤ c → l' ≤ c → (1 - Real.smoothTransition t) * l +
        Real.smoothTransition t * l' ≤ c) := fun t ↦
    ⟨fun h h' ↦ by nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t],
      fun h h' ↦ by nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t]⟩
  have c := cutLayout_apply (σ := fun _ : ℝ ↦ ε) (hσ := contDiff_const) (hσ₁ := fun _ ↦ hε) 0
  refine isPiece_of_hull hτ hh contDiff_const (fun _ ↦ hε) u
    (fun i ↦ exchangeAbove (f.toOrderHom i : ℕ)) (fun _ ↦ rfl) X₀ X₁ Y₀ Y₁
    (fun i t ↦ ⟨?_, ?_⟩) (fun w t ↦ ⟨?_, ?_⟩) (fun y t ↦ ⟨?_, ?_⟩) hX' hY'
    (fun i _ ↦ hside i) fun w _ ↦ hsecond w
  · exact (hull t).1 ((hX i _ (Or.inl rfl)).1.trans (c.1 _).1.ge)
      ((hX i _ (Or.inr rfl)).1.trans (c.1 _).1.ge)
  · exact (hull t).2 ((c.1 _).2.le.trans (hX i _ (Or.inl rfl)).2)
      ((c.1 _).2.le.trans (hX i _ (Or.inr rfl)).2)
  · exact (hull t).1 ((hY w _ (Or.inl rfl)).1.trans (c.2.1 _).1.ge)
      ((hY w _ (Or.inr rfl)).1.trans (c.2.1 _).1.ge)
  · exact (hull t).2 ((c.2.1 _).2.le.trans (hY w _ (Or.inl rfl)).2)
      ((c.2.1 _).2.le.trans (hY w _ (Or.inr rfl)).2)
  · exact le_antisymm ((hull t).2 (c.2.2 u).1.le (c.2.2 u).1.le)
      ((hull t).1 (c.2.2 u).1.ge (c.2.2 u).1.ge)
  · exact le_antisymm ((hull t).2 (c.2.2 u).2.le (c.2.2 u).2.le)
      ((hull t).1 (c.2.2 u).2.ge (c.2.2 u).2.ge)

/-- **Between the ends the parameter moves to zero** over the lowest row and the row at zero. -/
theorem joins_cut_parameter {u : Fin 2} (hp : u = 0 ∧ 0 ≤ ε ∨ u = 1 ∧ ε ≤ 0) (h₀ : |(0 : ℝ)| ≤ 1)
    (hf : ∀ i, f.toOrderHom i = 0 ∨ f.toOrderHom i = 3)
    (hg : ∀ w, g.toOrderHom w = 0 ∨ g.toOrderHom w = 2) :
    (cutSheet τ ε hε).Joins (cutSheet τ 0 h₀) f g (vertexInto 1 u) f g (vertexInto 1 u) := by
  intro mk h hmk h' hmk'
  have hb : ∀ t : ℝ, 0 ≤ Real.smoothTransition t ∧ Real.smoothTransition t ≤ 1 := fun t ↦
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  set σ' : ℝ → ℝ := fun t ↦ ε * Real.smoothTransition t with hσ'
  have hsm : ContDiff ℝ ∞ σ' := contDiff_const.mul Real.smoothTransition.contDiff
  have hbd : ∀ t, |σ' t| ≤ 1 := fun t ↦ by
    rw [hσ', abs_mul, abs_of_nonneg (hb t).1]
    exact (mul_le_mul hε (hb t).2 (hb t).1 zero_le_one).trans_eq (one_mul 1)
  have hL : (cutLayout σ' hsm hbd).IsPiece τ f g (vertexInto 1 u) :=
    isPiece_cut_path hτ (hp.imp (fun e ↦ ⟨e.1, fun t ↦ mul_nonneg e.2 (hb t).1⟩)
      fun e ↦ ⟨e.1, fun t ↦ mul_nonpos_of_nonpos_of_nonneg e.2 (hb t).1⟩) hf hg
  have hm : ∀ p, ∀ i, ((cutLayout σ' hsm hbd).toSheet τ p).mark (f.toOrderHom i) = mk i :=
    fun _ ↦ hmk
  rw [← agrees_cutLayout (hσ := hsm) (hσ₁ := hbd) hε (1 : ℝ)
      (by simp [hσ', Real.smoothTransition.one_of_one_le le_rfl]) _ hL (hm 1) h hmk,
    ← agrees_cutLayout (hσ := hsm) (hσ₁ := hbd) h₀ (0 : ℝ)
      (by simp [hσ', Real.smoothTransition.zero_of_nonpos le_rfl]) _ hL (hm 0) h' hmk']
  exact MemberLayout.joins (L := cutLayout σ' hsm hbd) (1 : ℝ) 0 hL (hm 1) hL (hm 0)

end TangleGeneral.Values

end
