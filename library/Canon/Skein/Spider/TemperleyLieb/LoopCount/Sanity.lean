import Canon.Skein.Spider.TemperleyLieb.LoopCount

open Spider Spider.CrossinglessMatching Spider.LoopCount

namespace LoopCountSanity

/-- `⟪D⟫ w`: the value of a web `w` in the linear spider `D` (as in the module). -/
local notation:max "⟪" D "⟫" =>
  SpiderData.compoundWeb (LinearSpiderData.toSpiderData D) (fun _ l => PEmpty.elim l)

/-- The empty web of `W_0` over `ℤ`. -/
noncomputable abbrev e0 : WebSpace ℤ 0 := Finsupp.single (rainbow 0) 1

/-- The coefficient of the empty matching. -/
noncomputable def coeff (x : WebSpace ℤ 0) : ℤ := x (rainbow 0)

/-- The coefficient of `c • ∅` is `c`. -/
theorem coeff_smul_e0 (c : ℤ) : coeff (c • e0) = c := by
  rw [coeff, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- Non-vacuity: `W_0` over `ℤ` is not zero, so the law is an equation with content. -/
theorem e0_ne_zero : e0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

/-- EMPTY CASE (`n = 0`, `δ = 0`): no loop is the empty web, not `0`. -/
theorem loops_zero_at_zero : ⟪a1Spider ℤ 0⟫ (loops 0) ≠ 0 := by
  rw [a1Web_loops, pow_zero, one_smul]; exact e0_ne_zero

/-- At `δ = 0` one loop is worth `0`. -/
theorem loops_one_at_zero : ⟪a1Spider ℤ 0⟫ (loops 1) = 0 := by
  rw [a1Web_loops, pow_one, zero_smul]; rfl

/-- Three loops at `δ = 2`: the coefficient is `8`. -/
theorem coeff_loops_three : coeff (⟪a1Spider ℤ 2⟫ (loops 3)) = 8 := by
  rw [a1Web_loops, coeff_smul_e0]; norm_num

/-- Refutes the count `n + 1` (off by one): three loops at `δ = 2` are not `2 ^ 4 • ∅`. -/
theorem not_succ_count : ⟪a1Spider ℤ 2⟫ (loops 3) ≠ (2 : ℤ) ^ 4 • e0 := by
  intro h
  have := congrArg coeff h
  rw [coeff_loops_three, coeff_smul_e0] at this; norm_num at this

/-- Refutes the count `n - 1`: three loops at `δ = 2` are not `2 ^ 2 • ∅`. -/
theorem not_pred_count : ⟪a1Spider ℤ 2⟫ (loops 3) ≠ (2 : ℤ) ^ 2 • e0 := by
  intro h
  have := congrArg coeff h
  rw [coeff_loops_three, coeff_smul_e0] at this; norm_num at this

/-- Refutes another loop value: three loops at `δ = 2` are not `3 ^ 3 • ∅`. -/
theorem not_other_delta : ⟪a1Spider ℤ 2⟫ (loops 3) ≠ (3 : ℤ) ^ 3 • e0 := by
  intro h
  have := congrArg coeff h
  rw [coeff_loops_three, coeff_smul_e0] at this; norm_num at this

/-- A constant family (every `n` sent to the empty web) fails the law: `n = 1`, `δ = 2`. -/
theorem not_const_family :
    ¬ ∀ n : ℕ, ⟪a1Spider ℤ 2⟫ (loops 0) = (2 : ℤ) ^ n • e0 := by
  intro h
  have := congrArg coeff (h 1)
  rw [a1Web_loops, coeff_smul_e0, coeff_smul_e0] at this; norm_num at this

/-- The loop is a term distinct from the empty web `β_∅` (the law is not `rfl` on terms). -/
theorem loop_ne_empty : loop ≠ loops 0 := by
  intro h; cases h

/-- `loops (n + 1)` is `loop ✶ loops n` (the family is the one built, by definition). -/
theorem loops_succ (n : ℕ) : loops (n + 1) = SpiderTerm.join loop (loops n) := rfl

/-- Over `ℤ`, `2 ^ 3` times a nonzero web is not that web. -/
theorem eight_smul_ne {n : ℕ} (x : WebSpace ℤ n) (hx : x ≠ 0) :
    (2 : ℤ) ^ 3 • x ≠ x := by
  intro h
  have h7 : ((2 : ℤ) ^ 3 - 1) • x = 0 := by rw [sub_smul, one_smul, h, sub_self]
  rcases smul_eq_zero.1 h7 with h8 | h8
  · norm_num at h8
  · exact hx h8

/-- Beside a term: three loops joined to the bare strand `β_x` at `δ = 2` are `8` times `β_x`,
not `β_x` itself (the loops are not dropped). -/
theorem join_loops_bare :
    ⟪a1Spider ℤ 2⟫ (SpiderTerm.join (loops 3) (SpiderTerm.bare (FreeMonoid.of ()))) ≠
      ⟪a1Spider ℤ 2⟫ (SpiderTerm.bare (FreeMonoid.of ())) := by
  rw [a1Web_join_loops]
  exact eight_smul_ne _ (Finsupp.single_ne_zero.2 one_ne_zero)

/-- `SpiderSanity.a1Spider_two_loops`, there
in the presented spider) is worth `δ²` in the tree's `a1Spider`: at `δ = 2`, `4 • ∅`. -/
theorem two_loops_term :
    ⟪a1Spider ℤ 2⟫ (SpiderTerm.join loop loop) = (2 : ℤ) ^ 2 • e0 :=
  (congrArg₂ ((a1Spider ℤ 2).join 1 1 · ·) (a1Web_loop ℤ 2) (a1Web_loop ℤ 2)).trans
    ((join_smul_empty ℤ 2 2 2).trans
      (congrArg (fun c : ℤ => c • e0) (by norm_num : (2 : ℤ) * 2 = 2 ^ 2)))

/-- Three nested loops at `δ = 2`: the coefficient is `8`. -/
theorem coeff_nest_three : coeff (⟪a1Spider ℤ 2⟫ (nest 3)) = 8 := by
  rw [a1Web_nest, coeff_smul_e0]; norm_num

/-- Refutes the count `n + 1` on the nested family: three nested loops at `δ = 2` are not
`2 ^ 4 • ∅`. -/
theorem not_succ_count_nest : ⟪a1Spider ℤ 2⟫ (nest 3) ≠ (2 : ℤ) ^ 4 • e0 := by
  intro h
  have := congrArg coeff h
  rw [coeff_nest_three, coeff_smul_e0] at this; norm_num at this

/-- The nested family is a family of its own: two nested loops are not two loops side by side
(the terms differ; only their values agree). -/
theorem nest_two_ne_loops_two : nest 2 ≠ loops 2 := by
  intro h; cases h

end LoopCountSanity
