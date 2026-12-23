import Canon.TangleGeneral.Values.Proofs.Exchange.Members.CutRows
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Letters

/-!
# The middle rows of the members cut in two

The sheets of the members with the rows cut at zero cut their middle rows in two: the triangles
are admissible, their outer sides are those of the members, and over the row at zero the cut
slides to an end, after which that row is the lowest one at the parameter zero.  So the new vertex
is an empty word beside the letter, and the other sides are idle.

## Main results

* `TangleGeneral.Values.joins_cut_ends`: between the ends the rows below zero are one.
* `TangleGeneral.Values.isFirstCut_cutSheet`, `isSecondCut_cutSheet`: **the two cuts.**
-/

open CategoryTheory Simplicial Set CobordismGeneral.Generation CobordismGeneral.Exchange
open CobordismGeneral.Sites.ExchangePlane

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3} {τ : ModelTheory Z} (hτ : τ.AllowsSheared) {a b : ℕ}
  {f f' : ⦋a⦌ ⟶ ⦋3⦌} {g g' : ⦋b⦌ ⟶ ⦋3⦌}

include hτ

/-- **At the parameter zero the rows below zero slide on one another between the ends.** -/
theorem joins_cut_zero (h₀ : |(0 : ℝ)| ≤ 1) (u : Fin 2)
    (hf : ∀ i, f.toOrderHom i = 0 ∨ f.toOrderHom i = 3)
    (hg : ∀ w, g.toOrderHom w ≤ 2 ∧ g'.toOrderHom w ≤ 2) :
    (cutSheet τ 0 h₀).Joins (cutSheet τ 0 h₀) f g (vertexInto 1 u) f g' (vertexInto 1 u) := by
  intro mk
  refine joins_cutSheet hτ h₀ u
    (fun i ↦ ![-(9 / 2), -(1 / 1024), 13 / 32, 7 / 2] (f.toOrderHom i))
    (fun i ↦ ![-(7 / 2), 1 / 1024, 7 / 16, 9 / 2] (f.toOrderHom i))
    (fun _ ↦ -2) (fun _ ↦ 1 / 512) (fun i v hv ↦ ?_) (fun w v hv ↦ ?_)
    (fun _ ↦ table_one_bounds _) (fun _ ↦ ⟨le_rfl, by norm_num⟩)
    (fun i x y hx hx' _ _ hy ↦ ?_) (fun w x y _ _ _ hy' hs hl ↦ ?_) fun _ ↦ rfl
  · obtain rfl : v = f.toOrderHom i := hv.elim id id
    exact ⟨(cuts_end (hf i) 0).1.ge, (cuts_end (hf i) 0).2.le⟩
  · obtain h : v ≤ 2 := by rcases hv with rfl | rfl; exacts [(hg w).1, (hg w).2]
    exact ⟨(cutRows_mem _).1, (cutRows_bounds _).2.2.2.1 (Fin.le_def.1 h)⟩
  · rcases hf i with h | h <;> simp only [h] at hx hx' ⊢
    exacts [isBesideStrip_end h₀ hy (Or.inl ⟨rfl, hx'⟩),
      isBesideStrip_end h₀ hy (Or.inr ⟨rfl, hx⟩)]
  · fin_cases u
    · exact lt_irrefl _ ((((lastStrips_bounds _).2.2.2.2 rfl).trans_lt
        (lt_time_middle_critical le_rfl hy' (Or.inl rfl) hs)).trans hl.2)
    · exact lt_irrefl _ (hl.1.trans ((time_middle_critical_lt le_rfl hy' (Or.inl rfl) hs).trans_le
        ((lastStrips_bounds _).2.2.2.1 le_rfl)))

/-- **Between the ends the lowest row and the row at zero are one**: the parameter moves to zero,
the rows slide, and it moves back. -/
theorem joins_cut_ends {ε : ℝ} (hε : |ε| ≤ 1) {u : Fin 2} (hp : u = 0 ∧ 0 ≤ ε ∨ u = 1 ∧ ε ≤ 0)
    (hf : ∀ i, f.toOrderHom i = 0 ∨ f.toOrderHom i = 3)
    (hg : ∀ w, g.toOrderHom w = 0 ∨ g.toOrderHom w = 2)
    (hg' : ∀ w, g'.toOrderHom w = 0 ∨ g'.toOrderHom w = 2) :
    (cutSheet τ ε hε).Joins (cutSheet τ ε hε) f g (vertexInto 1 u) f g' (vertexInto 1 u) := by
  have h₀ : |(0 : ℝ)| ≤ 1 := by norm_num
  have hle : ∀ {v : Fin 4}, (v = 0 ∨ v = 2) → v ≤ 2 := fun h ↦ by rcases h with rfl | rfl <;> decide
  have hzero : ∀ {g : ⦋b⦌ ⟶ ⦋3⦌} (_ : ∀ w, g.toOrderHom w = 0 ∨ g.toOrderHom w = 2),
      (cutSheet τ 0 h₀).IsPiece f g (vertexInto 1 u) := fun hg ↦
    isPiece_cut_path hτ (hp.imp (fun e ↦ ⟨e.1, fun _ ↦ le_rfl⟩) fun e ↦ ⟨e.1, fun _ ↦ le_rfl⟩)
      hf hg
  intro mk h hmk h' hmk'
  exact (joins_cut_parameter hτ hε hp h₀ hf hg h hmk (hzero hg) hmk).trans
    ((joins_cut_zero hτ h₀ u hf (fun w ↦ ⟨hle (hg w), hle (hg' w)⟩) (hzero hg) hmk (hzero hg')
      hmk).trans (joins_cut_parameter hτ hε hp h₀ hf hg' h' hmk' (hzero hg') hmk).symm)

/-- **Over the row at zero the cuts left of the right end slide on one another** at one. -/
theorem joins_cut_middle {hε : |(1 : ℝ)| ≤ 1}
    (hf : ∀ i, (f.toOrderHom i = 0 ∨ f.toOrderHom i = 2) ∧
        (f'.toOrderHom i = 0 ∨ f'.toOrderHom i = 2) ∨ f.toOrderHom i = 3 ∧ f'.toOrderHom i = 3) :
    (cutSheet τ 1 hε).Joins (cutSheet τ 1 hε) f (vertexInto 3 2) (vertexInto 1 0)
      f' (vertexInto 3 2) (vertexInto 1 0) := by
  intro mk
  refine joins_cutSheet hτ hε 0 (fun i ↦ if f.toOrderHom i = 3 then 7 / 2 else -(9 / 2))
    (fun i ↦ if f.toOrderHom i = 3 then 9 / 2 else 7 / 16) (fun _ ↦ -(1 / 512))
    (fun _ ↦ 1 / 512) (fun i v hv ↦ ?_) (fun w v hv ↦ ?_)
    (fun i ↦ by split_ifs <;> norm_num) (fun _ ↦ by norm_num)
    (fun i x y hx hx' hy hy' hy₂ ↦ ?_) (fun w x y _ _ hy hy' hs hl ↦ ?_) fun i ↦ ?_
  · rw [(cuts_one v).1, (cuts_one v).2]
    rcases hf i with ⟨h | h, h' | h'⟩ | ⟨h, h'⟩ <;> rw [h] at hv ⊢ <;> rw [h'] at hv <;>
      rcases hv with rfl | rfl <;> norm_num [Fin.ext_iff] <;>
      first
      | exact ⟨(table_one_bounds _).1, le_rfl⟩
      | exact ⟨le_rfl, le_rfl⟩
  · obtain rfl : v = 2 := hv.elim id id
    exact ⟨(cutRows_bounds _).2.2.2.2.2 le_rfl, (cutRows_bounds _).2.2.2.1 le_rfl⟩
  · rcases hf i with ⟨h | h, -⟩ | ⟨h, -⟩ <;> rw [h] at hx hx' ⊢
    · exact isBesideStrip_lower (lt_sheared_middle hx' (abs_le.2 ⟨hy, hy'⟩))
    · exact isBesideStrip_lower (lt_sheared_middle hx' (abs_le.2 ⟨hy, hy'⟩))
    · exact isBesideStrip_end hε hy₂ (Or.inr ⟨rfl, hx⟩)
  · exact lt_irrefl _ ((((lastStrips_bounds _).2.2.2.2 rfl).trans_lt
      (lt_time_middle_critical zero_le_one hy' (Or.inr hy) hs)).trans hl.2)
  · rcases hf i with ⟨h | h, h' | h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> rfl

/-- **Over the row at zero the cuts right of the left end slide on one another** at minus one. -/
theorem joins_cut_middle_neg {hε : |(-1 : ℝ)| ≤ 1}
    (hf : ∀ i, f.toOrderHom i = 0 ∧ f'.toOrderHom i = 0 ∨
      (f.toOrderHom i = 1 ∨ f.toOrderHom i = 3) ∧ (f'.toOrderHom i = 1 ∨ f'.toOrderHom i = 3)) :
    (cutSheet τ (-1) hε).Joins (cutSheet τ (-1) hε) f (vertexInto 3 2) (vertexInto 1 1)
      f' (vertexInto 3 2) (vertexInto 1 1) := by
  intro mk
  refine joins_cutSheet hτ hε 1 (fun i ↦ if f.toOrderHom i = 0 then -(9 / 2) else -(7 / 16))
    (fun i ↦ if f.toOrderHom i = 0 then -(7 / 2) else 9 / 2) (fun _ ↦ -(1 / 512))
    (fun _ ↦ 1 / 512) (fun i v hv ↦ ?_) (fun w v hv ↦ ?_)
    (fun i ↦ by split_ifs <;> norm_num) (fun _ ↦ by norm_num)
    (fun i x y hx hx' hy hy' hy₂ ↦ ?_) (fun w x y _ _ hy hy' hs hl ↦ ?_) fun i ↦ ?_
  · rw [(cuts_neg_one v).1, (cuts_neg_one v).2]
    rcases hf i with ⟨h, h'⟩ | ⟨h | h, h' | h'⟩ <;> rw [h] at hv ⊢ <;> rw [h'] at hv <;>
      rcases hv with rfl | rfl <;> norm_num [Fin.ext_iff] <;>
      exact ⟨(show -(7 / 16 : ℝ) ≤ 7 / 2 by norm_num), le_rfl⟩
  · obtain rfl : v = 2 := hv.elim id id
    exact ⟨(cutRows_bounds _).2.2.2.2.2 le_rfl, (cutRows_bounds _).2.2.2.1 le_rfl⟩
  · rcases hf i with ⟨h, -⟩ | ⟨h | h, -⟩ <;> rw [h] at hx hx' ⊢
    · exact isBesideStrip_end hε hy₂ (Or.inl ⟨rfl, hx'⟩)
    · exact isBesideStrip_upper (sheared_middle_lt hx (abs_le.2 ⟨hy, hy'⟩))
    · exact isBesideStrip_upper (sheared_middle_lt hx (abs_le.2 ⟨hy, hy'⟩))
  · exact lt_irrefl _ (hl.1.trans
      ((time_middle_critical_lt (by norm_num) hy' (Or.inr hy) hs).trans_le
        ((lastStrips_bounds _).2.2.2.1 le_rfl)))
  · rcases hf i with ⟨h, h'⟩ | ⟨h | h, h' | h'⟩ <;> rw [h, h'] <;> rfl

/-- **Beside the middle cut the lower part of the middle row is idle** at one. -/
theorem joins_cut_beside {hε : |(1 : ℝ)| ≤ 1}
    (hf : ∀ i, f.toOrderHom i = 2 ∨ f.toOrderHom i = 3)
    (hg : ∀ w, (g.toOrderHom w = 1 ∨ g.toOrderHom w = 2) ∧
      (g'.toOrderHom w = 1 ∨ g'.toOrderHom w = 2)) :
    (cutSheet τ 1 hε).Joins (cutSheet τ 1 hε) f g (vertexInto 1 0) f g' (vertexInto 1 0) := by
  intro mk
  refine joins_cutSheet hτ hε 0 (fun i ↦ ![-(9 / 2), -(1 / 1024), 13 / 32, 7 / 2] (f.toOrderHom i))
    (fun i ↦ ![-(7 / 2), 1 / 1024, 7 / 16, 9 / 2] (f.toOrderHom i)) (fun _ ↦ -(1 / 16))
    (fun _ ↦ 1 / 512) (fun i v hv ↦ ?_) (fun w v hv ↦ ?_) (fun _ ↦ table_one_bounds _)
    (fun _ ↦ by norm_num) (fun i x y hx hx' hy hy' hy₂ ↦ ?_)
    (fun w x y hx _ hy hy' hs hl ↦ ?_) fun _ ↦ rfl
  · obtain rfl : v = f.toOrderHom i := hv.elim id id
    exact ⟨(cuts_one _).1.ge, (cuts_one _).2.le⟩
  · obtain ⟨h, h'⟩ : 1 ≤ v ∧ v ≤ 2 := by
      rcases hv with rfl | rfl
      exacts [by rcases (hg w).1 with e | e <;> rw [e] <;> decide,
        by rcases (hg w).2 with e | e <;> rw [e] <;> decide]
    exact ⟨(cutRows_bounds _).2.2.2.2.1 (Fin.le_def.1 h),
      (cutRows_bounds _).2.2.2.1 (Fin.le_def.1 h')⟩
  · rcases hf i with h | h <;> simp only [h] at hx hx' ⊢
    · exact isBesideStrip_above (lt_sheared_right ⟨hx, hx'⟩ (by linarith) (by linarith))
    · exact isBesideStrip_end hε hy₂ (Or.inr ⟨rfl, hx⟩)
  · have hx₀ : 13 / 32 ≤ x := by
      refine le_trans ?_ hx
      rcases hf 0 with h | h <;> simp only [h]
      exacts [le_rfl, (show (13 / 32 : ℝ) ≤ 7 / 2 by norm_num)]
    have h₁ : 0 ≤ sheared 1 x y := time_nonneg_of_slope (by linarith) hy hs
    have h₂ := (lastStrips_bounds ((0 : Fin 2) : ℕ)).2.2.2.2 rfl
    linarith [hl.2]

/-- **Beside the first cut the lower part of the middle row is idle** at minus one. -/
theorem joins_cut_beside_neg {hε : |(-1 : ℝ)| ≤ 1}
    (hf : ∀ i, f.toOrderHom i = 0 ∨ f.toOrderHom i = 1)
    (hg : ∀ w, (g.toOrderHom w = 1 ∨ g.toOrderHom w = 2) ∧
      (g'.toOrderHom w = 1 ∨ g'.toOrderHom w = 2)) :
    (cutSheet τ (-1) hε).Joins (cutSheet τ (-1) hε) f g (vertexInto 1 1) f g' (vertexInto 1 1) := by
  intro mk
  refine joins_cutSheet hτ hε 1
    (fun i ↦ ![-(9 / 2), -(7 / 16), -(1 / 1024), 7 / 2] (f.toOrderHom i))
    (fun i ↦ ![-(7 / 2), -(13 / 32), 1 / 1024, 9 / 2] (f.toOrderHom i)) (fun _ ↦ -(1 / 16))
    (fun _ ↦ 1 / 512) (fun i v hv ↦ ?_) (fun w v hv ↦ ?_) (fun _ ↦ table_neg_one_bounds _)
    (fun _ ↦ by norm_num) (fun i x y hx hx' hy hy' hy₂ ↦ ?_)
    (fun w x y _ hx' hy hy' hs hl ↦ ?_) fun _ ↦ rfl
  · obtain rfl : v = f.toOrderHom i := hv.elim id id
    exact ⟨(cuts_neg_one _).1.ge, (cuts_neg_one _).2.le⟩
  · obtain ⟨h, h'⟩ : 1 ≤ v ∧ v ≤ 2 := by
      rcases hv with rfl | rfl
      exacts [by rcases (hg w).1 with e | e <;> rw [e] <;> decide,
        by rcases (hg w).2 with e | e <;> rw [e] <;> decide]
    exact ⟨(cutRows_bounds _).2.2.2.2.1 (Fin.le_def.1 h),
      (cutRows_bounds _).2.2.2.1 (Fin.le_def.1 h')⟩
  · rcases hf i with h | h <;> simp only [h] at hx hx' ⊢
    · exact isBesideStrip_end hε hy₂ (Or.inl ⟨rfl, hx'⟩)
    · change -(7 / 16) ≤ x at hx
      change x ≤ -(13 / 32) at hx'
      refine isBesideStrip_below ?_
      rw [sheared_mirror]
      linarith [lt_sheared_right (a := -x) (b := y) ⟨by linarith, by linarith⟩ (by linarith)
        (by linarith)]
  · have hx₀ : x ≤ -(13 / 32) := by
      refine hx'.trans ?_
      rcases hf (Fin.last a) with h | h <;> simp only [h] <;> norm_num
    have h₁ : sheared (-1) x y ≤ 0 := time_nonpos_of_slope (by linarith) hy hs
    have h₂ := (lastStrips_bounds ((1 : Fin 2) : ℕ)).2.2.2.1 le_rfl
    linarith [hl.1]

omit hτ in
/-- The vertices of the ends are `0` and `3`. -/
theorem between_ends (i : Fin 2) :
    (between (m := 3) 0 3).toOrderHom i = 0 ∨ (between (m := 3) 0 3).toOrderHom i = 3 := by
  revert i
  decide

/-- **The sheet of the member at `1` with the rows cut at zero cuts its middle row in two.** -/
theorem isFirstCut_cutSheet (hε : |(1 : ℝ)| ≤ 1) :
    IsFirstCut (memberSheet τ 1 hε) (cutSheet τ 1 hε) where
  mark_eq := rfl
  triangle := isPiece_cut_one hτ (fun _ ↦ rfl) fun i ↦ by
    fin_cases i
    exacts [Or.inl rfl, Or.inr (Or.inr ⟨rfl, le_rfl⟩), Or.inr (Or.inl rfl)]
  curve := isPiece_cut_one hτ (fun _ ↦ rfl) fun i ↦ (between_ends i).imp id Or.inl
  long_eq := agrees_cutSheet_memberSheet hε _ fun w ↦ by
    fin_cases w <;> constructor <;> norm_num [exchangeRows, cutRows, Strips.four] <;> rfl
  first_eq := agrees_cutSheet_memberSheet hε _ fun w ↦ by
    fin_cases w <;> constructor <;> norm_num [exchangeRows, cutRows, Strips.four] <;> rfl
  middle_empty := joins_cut_middle hτ fun i ↦ by
    fin_cases i <;> exact Or.inl ⟨by decide, by decide⟩
  middle_letter := by
    intro mk h hmk h' hmk'
    have hm : ∀ i, (cutSheet τ 1 hε).mark ((between (m := 3) 0 3).toOrderHom i) = mk i := hmk'
    have q : ∀ v : Fin 4, (cutSheet τ 1 hε).IsPiece (between (m := 3) 0 3) (vertexInto 3 v)
        (vertexInto 1 0) := fun _ ↦
      isPiece_cut_one hτ (fun _ ↦ rfl) fun i ↦ (between_ends i).imp id Or.inl
    exact (joins_cut_middle hτ (fun i ↦ by
        fin_cases i
        exacts [Or.inl ⟨Or.inr rfl, Or.inl rfl⟩, Or.inr ⟨rfl, rfl⟩]) h hmk (q 2) hm).trans
      ((joins_cut_ends hτ hε (Or.inl ⟨rfl, zero_le_one⟩) between_ends (fun _ ↦ Or.inr rfl)
        (fun _ ↦ Or.inl rfl) (q 2) hm (q 0) hm).trans
      (congrArg SSet.π₀.mk
        (agrees_cutSheet_memberSheet hε _ (fun _ ↦ ⟨rfl, rfl⟩) (q 0) hm h' hmk')))
  triangle_idle := joins_cut_beside hτ
    (fun i ↦ by fin_cases i; exacts [Or.inl rfl, Or.inr rfl]) fun w ↦ by
      fin_cases w <;> exact ⟨by decide, by decide⟩
  curve_idle := joins_cut_ends hτ hε (Or.inl ⟨rfl, zero_le_one⟩) between_ends (by decide)
    (by decide)

/-- **The sheet of the member at `-1` with the rows cut at zero cuts its middle row in two.** -/
theorem isSecondCut_cutSheet (hε : |(1 : ℝ)| ≤ 1) (hε' : |(-1 : ℝ)| ≤ 1) :
    IsSecondCut (memberSheet τ 1 hε) (memberSheet τ (-1) hε') (cutSheet τ (-1) hε') where
  mark_eq := rfl
  triangle := isPiece_cut_neg_one hτ (fun _ ↦ rfl) fun i ↦ by
    fin_cases i
    exacts [Or.inl rfl, Or.inr (Or.inr ⟨rfl, le_rfl⟩), Or.inr (Or.inl rfl)]
  curve := isPiece_cut_neg_one hτ (fun _ ↦ rfl) fun i ↦ (between_ends i).imp id Or.inl
  long_eq := agrees_cutSheet_memberSheet hε' _ fun w ↦ by
    fin_cases w <;> constructor <;> norm_num [exchangeRows, cutRows, Strips.four] <;> rfl
  first_eq := agrees_cutSheet_memberSheet hε' _ fun w ↦ by
    fin_cases w <;> constructor <;> norm_num [exchangeRows, cutRows, Strips.four] <;> rfl
  middle_letter := by
    intro mk h hmk h' hmk'
    have hm : ∀ i, (cutSheet τ (-1) hε').mark ((between (m := 3) 0 3).toOrderHom i) = mk i := hmk'
    have q : ∀ v : Fin 4, (cutSheet τ (-1) hε').IsPiece (between (m := 3) 0 3) (vertexInto 3 v)
        (vertexInto 1 1) := fun _ ↦
      isPiece_cut_neg_one hτ (fun _ ↦ rfl) fun i ↦ (between_ends i).imp id Or.inl
    have h03 : ∀ i : Fin 2, ((between (m := 3) 0 3).toOrderHom i : ℕ) ∉ Icc 1 2 := fun i ↦ by
      rw [Set.mem_Icc]; fin_cases i <;> decide
    -- the lowest row of a member between the ends
    have r : ∀ {ε : ℝ} (hε : |ε| ≤ 1) (u : Fin 2), (memberSheet τ ε hε).IsPiece
        (between (m := 3) 0 3) (vertexInto 3 0) (vertexInto 1 u) := fun _ u ↦
      isPiece_exchangeLayout hτ _ _ _ _ _ (fun _ hw ↦ absurd hw.1 (Nat.not_succ_le_zero 0))
        fun v hv ↦ absurd hv (h03 v)
    exact (joins_cut_middle_neg hτ (fun i ↦ by
        fin_cases i
        exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Or.inl rfl, Or.inr rfl⟩]) h hmk (q 2) hm).trans
      ((joins_cut_ends hτ hε' (Or.inr ⟨rfl, by norm_num⟩) between_ends (fun _ ↦ Or.inr rfl)
        (fun _ ↦ Or.inl rfl) (q 2) hm (q 0) hm).trans
      ((congrArg SSet.π₀.mk
        (agrees_cutSheet_memberSheet hε' _ (fun _ ↦ ⟨rfl, rfl⟩) (q 0) hm (r hε' 1) hm)).trans
      ((joins_memberSheet_ends hτ (h₁ := hε) (Or.inr ⟨fun _ ↦ rfl, h03⟩) (r hε' 1) hm (r hε 1)
        hm).trans
      (joins_slide_full hε hτ (Or.inl rfl) (fun v hv ↦ absurd hv (by revert v; decide))
        (Or.inl rfl) (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))) (r hε 1) hm h' hmk'))))
  middle_empty := joins_cut_middle_neg hτ fun i ↦ by
    fin_cases i <;> exact Or.inr ⟨by decide, by decide⟩
  triangle_idle := joins_cut_beside_neg hτ
    (fun i ↦ by fin_cases i; exacts [Or.inl rfl, Or.inr rfl]) fun w ↦ by
      fin_cases w <;> exact ⟨by decide, by decide⟩
  curve_idle := joins_cut_ends hτ hε' (Or.inr ⟨rfl, by norm_num⟩) between_ends (by decide)
    (by decide)

end TangleGeneral.Values

end
