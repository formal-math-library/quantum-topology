import Canon.TangleGeneral.Values.Proofs.Exchange.Members.MemberPieces
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.MemberSlides

/-!
# The letters of the exchange

Where no inner row is used and each cut only over the highest row, a part moves along the
parameter from one member to the other.  So the parts of the two members over the highest row, and
over the lowest row and the ends of the first direction, are in one component.  Over the lowest
strip of the last time the outer parts next to an end are letters from the upper object to the
lower one, all in the component of the lowest row between the ends.

## Main results

* `TangleGeneral.Values.Sheet.Joins.trans`: joins compose.
* `TangleGeneral.Values.joins_memberSheet_ends`: **parts joined along the parameter.**
* `TangleGeneral.Values.joins_lowerLetter`, `joins_upperLetter`: the letters at `1` and at `-1`.
-/

open CategoryTheory Simplicial Set CobordismGeneral.Generation CobordismGeneral.Exchange
open CobordismGeneral.Sites.ExchangePlane
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}

/-- Joins through a part with the same objects compose. -/
theorem Sheet.Joins.trans {A G E A' G' E' A'' G'' E'' a b e : ℕ} {S : Sheet W A G E}
    {S' : Sheet W A' G' E'} {S'' : Sheet W A'' G'' E''} {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌}
    {k : ⦋e⦌ ⟶ ⦋E⦌} {f' : ⦋a⦌ ⟶ ⦋A'⦌} {g' : ⦋b⦌ ⟶ ⦋G'⦌} {k' : ⦋e⦌ ⟶ ⦋E'⦌}
    {f'' : ⦋a⦌ ⟶ ⦋A''⦌} {g'' : ⦋b⦌ ⟶ ⦋G''⦌} {k'' : ⦋e⦌ ⟶ ⦋E''⦌}
    (J : S.Joins S' f g k f' g' k') (J' : S'.Joins S'' f' g' k' f'' g'' k'')
    (h' : S'.IsPiece f' g' k')
    (hm : ∀ i, S'.mark (f'.toOrderHom i) = S.mark (f.toOrderHom i)) :
    S.Joins S'' f g k f'' g'' k'' :=
  fun h hmk h'' hmk'' ↦
    (J h hmk h' fun i ↦ (hm i).trans (hmk i)).trans (J' h' (fun i ↦ (hm i).trans (hmk i)) h'' hmk'')

/-- The parameter of the exchange along the line, from `1` to `-1`. -/
def exchangePathParameter (t : ℝ) : ℝ :=
  1 - 2 * Real.smoothTransition t

/-- It is smooth. -/
theorem contDiff_exchangePathParameter : ContDiff ℝ ∞ exchangePathParameter :=
  contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)

/-- It is at most one in absolute value. -/
theorem abs_exchangePathParameter_le (t : ℝ) : |exchangePathParameter t| ≤ 1 :=
  abs_le.2 ⟨by simp only [exchangePathParameter]; linarith [Real.smoothTransition.le_one t],
    by simp only [exchangePathParameter]; linarith [Real.smoothTransition.nonneg t]⟩

/-- Its ends. -/
theorem exchangePathParameter_ends :
    exchangePathParameter 0 = 1 ∧ exchangePathParameter 1 = -1 := by
  constructor <;>
    norm_num [exchangePathParameter, Real.smoothTransition.zero_of_nonpos,
      Real.smoothTransition.one_of_one_le]

variable {Z : Local.Diagram 3} {τ : ModelTheory Z} (hτ : τ.AllowsSheared) {a b e : ℕ}
  {f : ⦋a⦌ ⟶ ⦋3⦌} {g : ⦋b⦌ ⟶ ⦋3⦌} {k : ⦋e⦌ ⟶ ⦋1⦌} {h₁ : |(1 : ℝ)| ≤ 1} {h₂ : |(-1 : ℝ)| ≤ 1}

include hτ

/-- **Parts joined along the parameter**: over the highest row, or over the lowest one and the
ends of the first direction, the parts of the two members are in one component. -/
theorem joins_memberSheet_ends (hg : (∀ w, (g.toOrderHom w : ℕ) = 3) ∨
      (∀ w, (g.toOrderHom w : ℕ) = 0) ∧ ∀ v, (f.toOrderHom v : ℕ) ∉ Icc 1 2) :
    (memberSheet τ (-1) h₂).Joins (memberSheet τ 1 h₁) f g k f g k := by
  set L := exchangeLayout exchangePathParameter contDiff_exchangePathParameter
    abs_exchangePathParameter_le
  have hL : L.IsPiece τ f g k := by
    refine isPiece_exchangeLayout hτ _ _ f g k (fun w hw ↦ absurd hw ?_) fun v hv p ↦ ?_
    · rcases hg with hg | ⟨hg, -⟩ <;> simp [hg w]
    · rcases hg with hg | ⟨-, hf⟩
      · exact Or.inl fun y ↦ (hg y).ge
      · exact absurd hv (hf v)
  intro mk h hmk h' hmk'
  refine (congrArg SSet.π₀.mk (MemberLayout.agrees (τ := τ)
      (L := exchangeLayout (fun _ : ℝ ↦ (-1 : ℝ)) contDiff_const fun _ ↦ h₂) (f := f) (g := g)
      (k := k) (f' := f) (g' := g) (k' := k) L (0 : ℝ) (1 : ℝ)
      (fun r y ↦ ?_) (fun r y ↦ ?_) (fun z ↦ ?_) (fun _ ↦ rfl) h hmk hL hmk)).trans
    ((MemberLayout.joins (L := L) (1 : ℝ) 0 hL hmk hL hmk).trans
      (congrArg SSet.π₀.mk (MemberLayout.agrees (τ := τ)
        (L := exchangeLayout (fun _ : ℝ ↦ (1 : ℝ)) contDiff_const fun _ ↦ h₁) (f := f) (g := g)
        (k := k) (f' := f) (g' := g) (k' := k) L (0 : ℝ) (0 : ℝ)
        (fun r y ↦ ?_) (fun r y ↦ ?_) (fun z ↦ ?_) (fun _ ↦ rfl) h' hmk' hL hmk).symm))
  all_goals simp [L, exchangeLayout, exchangeSolid, exchangeHeight, SolidGrid.reindex,
    exchangePathParameter_ends.1, exchangePathParameter_ends.2]

/-- **The letters at `1`**: over the lowest or the highest row, between the left end and the first
cut, they are in the component of the lowest row between the ends. -/
theorem joins_lowerLetter (hε : |(1 : ℝ)| ≤ 1) {v : Fin 4} (hv : v = 0 ∨ v = 3) :
    (memberSheet τ 1 hε).Joins (memberSheet τ 1 hε)
      (between (m := 3) 0 1) (vertexInto 3 v) (vertexInto 1 0)
      (between (m := 3) 0 3) (vertexInto 3 0) (vertexInto 1 0) := by
  have hpiece : ∀ {w : Fin 4} (_ : w = 0 ∨ w = 3) (u : Fin 2),
      (memberSheet τ 1 hε).IsPiece (between (m := 3) 0 1) (vertexInto 3 w) (vertexInto 1 u) :=
    fun {w} hw u ↦ isPiece_exchangeLayout hτ _ _ _ _ _ (fun _ _ _ ↦ Or.inl rfl) fun i hi _ ↦
      isCutAt_tripleMap (by
        rw [Set.mem_Icc] at hi
        fin_cases i
        · exact absurd hi (by decide)
        rcases hw with rfl | rfl
        exacts [Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inl (by decide)⟩), Or.inl (by decide)])
  -- an outer row from one strip of the last time to the other
  have hlast : ∀ {w : Fin 4} (_ : w = 0 ∨ w = 3) (u u' : Fin 2),
      (memberSheet τ 1 hε).Joins (memberSheet τ 1 hε) (between (m := 3) 0 1) (vertexInto 3 w)
        (vertexInto 1 u) (between (m := 3) 0 1) (vertexInto 3 w) (vertexInto 1 u') :=
    fun {w} hw u u' ↦ by
    refine joins_slide_full hε hτ (Or.inl rfl) (fun i hi ↦ ?_) (Or.inl rfl) ?_
    · fin_cases i
      · exact absurd hi (by decide)
      refine Or.inr ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
      rcases hw with rfl | rfl
      exacts [Or.inl (by decide), Or.inr (by decide)]
    · rcases hw with rfl | rfl
      exacts [Or.inr (Or.inr (Or.inl (by decide))), Or.inr (Or.inl (by decide))]
  -- over the upper strip of the last time, from the highest row to the lowest
  have hrows : (memberSheet τ 1 hε).Joins (memberSheet τ 1 hε) (between (m := 3) 0 1)
      (vertexInto 3 3) (vertexInto 1 1) (between (m := 3) 0 1) (vertexInto 3 0)
      (vertexInto 1 1) := by
    refine joins_exchangeLayout hτ hε ![-(9 / 2), -(1 / 1024)] ![-(7 / 2), 1 / 1024]
      (fun _ ↦ -2) (fun _ ↦ 2) (1 / 20000) (1 / 10000) (fun i w hi ↦ ?_)
      (fun _ w _ ↦ ⟨(exchangeRows_bounds _).1, (exchangeRows_bounds _).2.1⟩)
      (fun i w hi ↦ ?_) (by norm_num) le_rfl (fun i x b hx hx' _ _ hb₂ ↦ ?_)
      (fun i x b _ hx' hb _ hd hl ↦ ?_)
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) fun _ ↦ rfl
    · rw [(cuts_one w).1, (cuts_one w).2]
      fin_cases i <;> fin_cases w <;> first | (exact absurd hi (by decide)) | norm_num
    · obtain rfl : w = 1 := hi.elim id id
      exact ⟨(lastStrips_bounds _).2.2.2.1 le_rfl, (lastStrips_bounds _).2.1⟩
    · fin_cases i <;> simp at hx hx' ⊢
      · have := one_le_sheared_of_le (s := 1) (a := x) (b := b) (by simp) hb₂ (by linarith)
        change if true = true then _ else _
        simp only [if_true]
        constructor <;> linarith
      · have := sheared_centre_le_all (a := x) (abs_le.2 ⟨by linarith, by linarith⟩) hb₂
        change if false = true then _ else _
        simp only [Bool.false_eq_true, if_false]
        linarith
    · simp at hx'
      have h₁ : sheared 1 x b ≤ 0 := time_critical_nonpos (by linarith) hd
      linarith [hl.1]
  -- over the lowest row the cut slides to the right end
  have hcut : (memberSheet τ 1 hε).Joins (memberSheet τ 1 hε) (between (m := 3) 0 1)
      (vertexInto 3 0) (vertexInto 1 0) (between (m := 3) 0 3) (vertexInto 3 0) (vertexInto 1 0) :=
    joins_slide_start hε hτ (fun _ ↦ rfl) (Or.inl ⟨rfl, by decide⟩)
  rcases hv with rfl | rfl
  · exact @hcut
  · intro mk
    exact Sheet.Joins.trans (Sheet.Joins.trans (Sheet.Joins.trans (hlast (Or.inr rfl) 0 1)
        @hrows (hpiece (Or.inr rfl) 1) fun _ ↦ rfl) (hlast (Or.inl rfl) 1 0)
      (hpiece (Or.inl rfl) 1) fun _ ↦ rfl) @hcut (hpiece (Or.inl rfl) 0) fun _ ↦ rfl

/-- **The letters at `-1`**: over any row, between the second cut and the right end, they are in
the component of the lowest row between the ends at `1`. -/
theorem joins_upperLetter (hε : |(-1 : ℝ)| ≤ 1) (hε' : |(1 : ℝ)| ≤ 1) (v : Fin 4) :
    (memberSheet τ (-1) hε).Joins (memberSheet τ 1 hε')
      (between (m := 3) 2 3) (vertexInto 3 v) (vertexInto 1 0)
      (between (m := 3) 0 3) (vertexInto 3 0) (vertexInto 1 0) := by
  have hpiece : (memberSheet τ (-1) hε).IsPiece (between (m := 3) 2 3) (vertexInto 3 0)
      (vertexInto 1 0) :=
    isPiece_exchangeLayout hτ _ _ _ _ _ (fun _ _ _ ↦ Or.inr rfl) fun i hi _ ↦ isCutAt_tripleMap (by
      rw [Set.mem_Icc] at hi
      fin_cases i
      · exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl (by decide)⟩)
      · exact absurd hi (by decide))
  have hwhole : (memberSheet τ (-1) hε).IsPiece (between (m := 3) 0 3) (vertexInto 3 0)
      (vertexInto 1 0) :=
    isPiece_exchangeLayout hτ _ _ _ _ _ (fun _ _ _ ↦ Or.inr rfl) fun i hi ↦ absurd hi (by
      rw [Set.mem_Icc]; fin_cases i <;> decide)
  have hrows : (memberSheet τ (-1) hε).Joins (memberSheet τ (-1) hε) (between (m := 3) 2 3)
      (vertexInto 3 v) (vertexInto 1 0) (between (m := 3) 2 3) (vertexInto 3 0)
      (vertexInto 1 0) := by
    refine joins_exchangeLayout hτ hε ![-(1 / 1024), 7 / 2] ![1 / 1024, 9 / 2]
      (fun _ ↦ -2) (fun _ ↦ 2) (-(1 / 10000)) (-(1 / 20000)) (fun i w hi ↦ ?_)
      (fun _ w _ ↦ ⟨(exchangeRows_bounds _).1, (exchangeRows_bounds _).2.1⟩)
      (fun i w hi ↦ ?_) le_rfl (by norm_num) (fun i x b hx hx' _ _ hb₂ ↦ ?_)
      (fun i x b hx _ hb _ hd hl ↦ ?_)
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) fun _ ↦ rfl
    · rw [(cuts_neg_one w).1, (cuts_neg_one w).2]
      fin_cases i <;> fin_cases w <;> first | (exact absurd hi (by decide)) | norm_num
    · obtain rfl : w = 0 := hi.elim id id
      exact ⟨(lastStrips_bounds _).1, (lastStrips_bounds _).2.2.2.2 rfl⟩
    · fin_cases i <;> simp at hx hx' ⊢
      · have := sheared_centre_le_all (a := -x) (abs_le.2 ⟨by linarith, by linarith⟩) hb₂
        change if true = true then _ else _
        simp only [if_true]
        linarith [sheared_mirror x b]
      · have := sheared_le_neg_one_of_le (s := -1) (a := x) (b := b) (by simp) hb₂ (by linarith)
        change if false = true then _ else _
        simp only [Bool.false_eq_true, if_false]
        constructor <;> linarith
    · simp at hx
      obtain ⟨h₁, h₂⟩ := critical_mirror hd
      have := time_critical_nonpos (by linarith) h₁
      simp only [sheared] at hl
      linarith [hl.2]
  have hends : (memberSheet τ (-1) hε).Joins (memberSheet τ 1 hε') (between (m := 3) 0 3)
      (vertexInto 3 0) (vertexInto 1 0) (between (m := 3) 0 3) (vertexInto 3 0) (vertexInto 1 0) :=
    joins_memberSheet_ends hτ (Or.inr ⟨fun _ ↦ rfl, fun i ↦ by
      rw [Set.mem_Icc]; fin_cases i <;> decide⟩)
  intro mk
  exact Sheet.Joins.trans (Sheet.Joins.trans @hrows (joins_slide_start hε hτ
      (f₁ := between (m := 3) 0 3) (fun _ ↦ rfl) (Or.inr ⟨rfl, by decide⟩)) hpiece fun _ ↦ rfl)
    @hends hwhole (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

end TangleGeneral.Values

end
