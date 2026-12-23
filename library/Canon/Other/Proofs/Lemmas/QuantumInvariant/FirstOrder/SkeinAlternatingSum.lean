import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Matrix
import Canon.Other.Proofs.Lemmas.KnotPolynomial.HExpansion
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.DeadCrossing
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Sym.Sym2

/-!
# Alternating sums of a Jones value over sublinks

The components of a state are labelled. A set of labels keeps those components and turns every
other into a trivial circle, by making all its crossings markers. The Jones skein function with
`A = exp h`, corrected by the linking numbers of the kept labels so that their framings are zero,
is summed over the subsets of a set of labels with alternating signs.

A switch of a crossing changes such a sum by sums over fewer labels and by sums over fewer
crossings.

## Main results

* `Canon.SkeinState.altSum_sub_switchAt_of_eq`: a switch within one label.
* `Canon.SkeinState.altSum_sub_switchAt_of_ne`: a switch between two labels.
-/

noncomputable section

open Finset PowerSeries Canon.KnotPolynomial

namespace Canon

namespace SkeinState

/-- The value `exp (2 h) + exp (-2 h)` of a trivial circle. -/
def circleSeries : ℚ⟦X⟧ := (expUnit 2 : ℚ⟦X⟧) + (expUnit (-2) : ℚ⟦X⟧)

/-- The coefficient `exp (2 h) - exp (-2 h)` of a smoothing. -/
def smoothingSeries : ℚ⟦X⟧ := (expUnit 2 : ℚ⟦X⟧) - (expUnit (-2) : ℚ⟦X⟧)

/-- Products of the exponentials. -/
theorem exp_mul_exp (i j : ℚ) :
    (expUnit i : ℚ⟦X⟧) * (expUnit j : ℚ⟦X⟧) = (expUnit (i + j) : ℚ⟦X⟧) := by
  rw [← Units.val_mul, expUnit_mul]

/-- The values of trivial links obey the Jones skein rule. -/
theorem smoothingSeries_rule (a : ℚ⟦X⟧) (c : ℕ) :
    smoothingSeries * (a * circleSeries ^ (c + 1)) =
      ((↑(expUnit (-4))⁻¹ : ℚ⟦X⟧) - (expUnit (-4) : ℚ⟦X⟧)) * (a * circleSeries ^ c) := by
  have hinv : (expUnit (-4))⁻¹ = expUnit 4 :=
    inv_eq_of_mul_eq_one_right (by rw [expUnit_mul]; norm_num [expUnit_zero])
  have h : smoothingSeries * circleSeries = (expUnit 4 : ℚ⟦X⟧) - (expUnit (-4) : ℚ⟦X⟧) := by
    simp only [smoothingSeries, circleSeries, sub_mul, mul_add, exp_mul_exp]
    norm_num [expUnit_zero]
  rw [hinv, ← h]
  ring

theorem constantCoeff_circleSeries : constantCoeff circleSeries = 2 := by
  simp [circleSeries]; norm_num

theorem isUnit_circleSeries : IsUnit circleSeries :=
  isUnit_iff_constantCoeff.2 (by rw [constantCoeff_circleSeries]; norm_num)

theorem X_dvd_exp_sub_one (i : ℚ) : (PowerSeries.X : ℚ⟦X⟧) ∣ (expUnit i : ℚ⟦X⟧) - 1 :=
  X_dvd_iff.2 (by simp)

theorem X_dvd_smoothingSeries : (PowerSeries.X : ℚ⟦X⟧) ∣ smoothingSeries :=
  X_dvd_iff.2 (by simp [smoothingSeries])

section Alternating

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The alternating sum of a function over the subsets of a finite set. -/
def altern (L : Finset ι) (f : Finset ι → R) : R :=
  ∑ U ∈ L.powerset, (-1) ^ (L \ U).card * f U

theorem altern_insert {c : ι} {L : Finset ι} (hc : c ∉ L) (f : Finset ι → R) :
    altern (insert c L) f = altern L (fun U => f (insert c U)) - altern L f := by
  rw [altern, Finset.sum_powerset_insert hc, altern, altern, add_comm, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hc]
  · refine Finset.sum_congr rfl fun U hU => ?_
    have hcU : c ∉ U := fun h => hc (Finset.mem_powerset.1 hU h)
    rw [Finset.insert_sdiff_of_notMem _ hcU, Finset.card_insert_of_notMem (by simp [hc]),
      pow_succ]
    ring

theorem altern_comp_insert {c : ι} {L : Finset ι} (hc : c ∉ L) (f : Finset ι → R) :
    altern L (fun U => f (insert c U)) = altern (insert c L) f + altern L f := by
  rw [altern_insert hc]; ring

theorem altern_congr {L : Finset ι} {f g : Finset ι → R} (h : ∀ U ⊆ L, f U = g U) :
    altern L f = altern L g :=
  Finset.sum_congr rfl fun U hU => by rw [h U (Finset.mem_powerset.1 hU)]

theorem altern_sub (L : Finset ι) (f g : Finset ι → R) :
    altern L f - altern L g = altern L fun U => f U - g U := by
  simp only [altern, ← Finset.sum_sub_distrib, mul_sub]

theorem altern_mul (L : Finset ι) (k : R) (f : Finset ι → R) :
    altern L (fun U => k * f U) = k * altern L f := by
  simp only [altern, Finset.mul_sum, mul_left_comm]

theorem altern_add (L : Finset ι) (f g : Finset ι → R) :
    altern L (fun U => f U + g U) = altern L f + altern L g := by
  simp only [altern, ← Finset.sum_add_distrib, mul_add]

theorem altern_empty (f : Finset ι → R) : altern ∅ f = f ∅ := by simp [altern]

/-- The alternating sum of a constant over the subsets of a non-empty set is zero. -/
theorem altern_const {L : Finset ι} (hL : L.Nonempty) (k : R) : altern L (fun _ => k) = 0 := by
  obtain ⟨c, hc⟩ := hL
  rw [← Finset.insert_erase hc, altern_insert (Finset.notMem_erase c L), sub_self]

end Alternating

variable {α ι : Type*} [DecidableEq ι]

/-- The crossings of `S` between strands with labels in `U`. -/
def liveIn (cl : α × Bool → ι) (S : Finset α) (U : Finset ι) : Finset α :=
  S.filter fun x => cl (x, false) ∈ U ∧ cl (x, true) ∈ U

/-- The sum of the signs of the crossings between different labels. -/
def mixedWrithe (cl : α × Bool → ι) (S : Finset α) (o : α → Bool) : ℤ :=
  ∑ x ∈ S, if cl (x, false) = cl (x, true) then 0 else crossingSign o x

/-- The sum of the signs of the crossings between the labels `i` and `j`: twice their linking
number in a flat state. -/
def pairWrithe (cl : α × Bool → ι) (S : Finset α) (o : α → Bool) (i j : ι) : ℤ :=
  ∑ x ∈ S, if s(cl (x, false), cl (x, true)) = s(i, j) then crossingSign o x else 0

/-- The value at a set `U` of labels: the others are deleted, each leaving trivial circles, and
the framings of those in `U` are made zero. -/
def term (F : Equiv.Perm (α × Bool) → Finset α → (α → Bool) → ℚ⟦X⟧)
    (σ : Equiv.Perm (α × Bool)) (S : Finset α) (o : α → Bool) (cl : α × Bool → ι)
    (U : Finset ι) : ℚ⟦X⟧ :=
  F σ (liveIn cl S U) o * (expUnit (3 * mixedWrithe cl (liveIn cl S U) o : ℤ) : ℚ⟦X⟧)

/-- The alternating sum of the values over the subsets of `L`. -/
def altSum (F : Equiv.Perm (α × Bool) → Finset α → (α → Bool) → ℚ⟦X⟧)
    (σ : Equiv.Perm (α × Bool)) (S : Finset α) (o : α → Bool) (cl : α × Bool → ι)
    (L : Finset ι) : ℚ⟦X⟧ :=
  altern L (term F σ S o cl)

/-- The labels with `b` renamed `c`. -/
def mergeLabel (cl : α × Bool → ι) (c b : ι) (w : α × Bool) : ι :=
  if cl w = b then c else cl w

theorem mem_liveIn {cl : α × Bool → ι} {S : Finset α} {U : Finset ι} {y : α} :
    y ∈ liveIn cl S U ↔ y ∈ S ∧ cl (y, false) ∈ U ∧ cl (y, true) ∈ U :=
  Finset.mem_filter

variable {a : ℚ⟦X⟧} {n : ℕ}
  {F : Equiv.Perm (α × Bool) → Finset α → (α → Bool) → ℚ⟦X⟧}
  {σ : Equiv.Perm (α × Bool)} {S : Finset α} {o : α → Bool} {x : α} {cl : α × Bool → ι}

theorem card_liveIn_le (U : Finset ι) : (liveIn cl S U).card ≤ S.card :=
  Finset.card_filter_le _ _

variable [DecidableEq α] [Finite α]

/-- Dropping labels keeps a state flat. -/
theorem IsFlat.liveIn (h : IsFlat σ S) (hcl : ∀ w, cl (σ w) = cl w) (U : Finset ι) :
    IsFlat σ (liveIn cl S U) := by
  have := Fintype.ofFinite (α × Bool)
  have e : SkeinState.liveIn cl S U =
      SkeinState.avoiding S (Finset.univ.filter fun w => cl w ∉ U) := by
    ext y; simp [mem_liveIn, mem_avoiding]
  rw [e]
  exact h.avoiding fun w => by simp [hcl]

/-- The value at `U` depends on the pattern at the crossings that are live for `U` only. -/
theorem term_congr (hF : IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => a * circleSeries ^ c) n F) (hS : IsFlat σ S) (hn : S.card ≤ n)
    (hcl : ∀ w, cl (σ w) = cl w) {U : Finset ι} {o' : α → Bool}
    (h : ∀ y ∈ liveIn cl S U, o' y = o y) : term F σ S o' cl U = term F σ S o cl U := by
  rw [term, term, hF.dependsOn σ _ (hS.liveIn hcl U) ((card_liveIn_le U).trans hn) (x := o')
    (y := o) (fun y hy => h y hy)]
  refine congrArg (fun k : ℤ => F σ _ o * (expUnit (3 * k : ℤ) : ℚ⟦X⟧))
    (Finset.sum_congr rfl fun y hy => ?_)
  rw [crossingSign, crossingSign, h y hy]

omit [DecidableEq ι] [Finite α] in
/-- The labels are constant along the components after a smoothing within one label. -/
theorem cl_smoothPerm (hcl : ∀ w, cl (σ w) = cl w) (hx : cl (x, false) = cl (x, true))
    (w : α × Bool) : cl (smoothPerm σ x w) = cl w := by
  by_cases hw : w.1 = x
  · obtain ⟨y, b⟩ := w
    obtain rfl : y = x := hw
    rw [smoothPerm_apply_visit, hcl]
    cases b <;> simp [hx]
  · rw [smoothPerm_apply_of_ne hw, hcl]

omit [Finite α] in
/-- The renamed labels are constant along the components after a smoothing between the two
labels. -/
theorem mergeLabel_smoothPerm (hcl : ∀ w, cl (σ w) = cl w) {c b : ι}
    (hx : s(cl (x, false), cl (x, true)) = s(c, b)) (w : α × Bool) :
    mergeLabel cl c b (smoothPerm σ x w) = mergeLabel cl c b w := by
  have hc : ∀ d, mergeLabel cl c b (x, d) = c := fun d => by
    rcases Sym2.eq_iff.1 hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases d <;>
      simp [mergeLabel, h₁, h₂]
  have hσ : ∀ u, mergeLabel cl c b (σ u) = mergeLabel cl c b u := fun u => by
    simp [mergeLabel, hcl]
  by_cases hw : w.1 = x
  · obtain ⟨y, d⟩ := w
    obtain rfl : y = x := hw
    rw [smoothPerm_apply_visit, hσ, hc, hc]
  · rw [smoothPerm_apply_of_ne hw, hσ]

/-- The values at a crossing within one label, before and after switching it. -/
theorem term_sub_switchAt_of_eq (hF : IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => a * circleSeries ^ c) n F) (hS : IsFlat σ S) (hn : S.card ≤ n)
    (hcl : ∀ w, cl (σ w) = cl w) (hx : x ∈ S) (ho : o x = false)
    (hxeq : cl (x, false) = cl (x, true)) {U : Finset ι} (hU : cl (x, false) ∈ U) :
    term F σ S o cl U - term F σ S (switchAt o x) cl U =
      ((expUnit (-8) : ℚ⟦X⟧) - 1) * term F σ S (switchAt o x) cl U +
        (expUnit (-4) : ℚ⟦X⟧) * smoothingSeries * term F (smoothPerm σ x) (S.erase x) o cl U := by
  have hxl : x ∈ liveIn cl S U := mem_liveIn.2 ⟨hx, hU, hxeq ▸ hU⟩
  have hlive : liveIn cl (S.erase x) U = (liveIn cl S U).erase x := by
    ext y; simp [mem_liveIn, and_assoc]
  have hmix : mixedWrithe cl (liveIn cl S U) (switchAt o x) =
      mixedWrithe cl (liveIn cl S U) o := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases eq_or_ne y x with rfl | hne
    · simp [hxeq]
    · simp [crossingSign, switchAt_apply_of_ne hne]
  have hmix' : mixedWrithe cl ((liveIn cl S U).erase x) o =
      mixedWrithe cl (liveIn cl S U) o := by
    rw [mixedWrithe, mixedWrithe, ← Finset.add_sum_erase _ _ hxl, if_pos hxeq, zero_add]
  have hsk := hF.skein σ _ (hS.liveIn hcl U) ((card_liveIn_le U).trans hn) x hxl o ho
  rw [show (expUnit (-4))⁻¹ = expUnit 4 from
    inv_eq_of_mul_eq_one_right (by rw [expUnit_mul]; norm_num [expUnit_zero])] at hsk
  simp only [smoothTerm, Units.val_neg] at hsk
  have h44 : (expUnit (-4) : ℚ⟦X⟧) * (expUnit 4 : ℚ⟦X⟧) = 1 :=
      by rw [exp_mul_exp]; norm_num [expUnit_zero]
  have h88 : (expUnit (-4) : ℚ⟦X⟧) * (expUnit (-4) : ℚ⟦X⟧) = (expUnit (-8) : ℚ⟦X⟧) :=
      by rw [exp_mul_exp]; norm_num
  simp only [term, hlive, hmix, hmix']
  linear_combination ((expUnit (-4) : ℚ⟦X⟧) *
      (expUnit (3 * mixedWrithe cl (liveIn cl S U) o : ℤ) : ℚ⟦X⟧)) * hsk -
    F σ (liveIn cl S U) o * (expUnit (3 * mixedWrithe cl (liveIn cl S U) o : ℤ) : ℚ⟦X⟧) * h44 +
    F σ (liveIn cl S U) (switchAt o x) *
      (expUnit (3 * mixedWrithe cl (liveIn cl S U) o : ℤ) : ℚ⟦X⟧) * h88

/-- A switch of a crossing within the label `c`, in alternating sums. -/
theorem altSum_sub_switchAt_of_eq (hF : IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => a * circleSeries ^ c) n F) (hS : IsFlat σ S) (hn : S.card ≤ n)
    (hcl : ∀ w, cl (σ w) = cl w) (hx : x ∈ S) (ho : o x = false) {c : ι} {L₀ : Finset ι}
    (hc : c ∉ L₀) (hf : cl (x, false) = c) (ht : cl (x, true) = c) :
    altSum F σ S o cl (insert c L₀) - altSum F σ S (switchAt o x) cl (insert c L₀) =
      ((expUnit (-8) : ℚ⟦X⟧) - 1) * (altSum F σ S (switchAt o x) cl (insert c L₀) +
          altSum F σ S (switchAt o x) cl L₀) +
        (expUnit (-4) : ℚ⟦X⟧) * smoothingSeries *
          (altSum F (smoothPerm σ x) (S.erase x) o cl (insert c L₀) +
          altSum F (smoothPerm σ x) (S.erase x) o cl L₀) := by
  have hoff : altern L₀ (fun U => term F σ S o cl U - term F σ S (switchAt o x) cl U) = 0 := by
    refine (altern_congr (g := fun _ => (0 : ℚ⟦X⟧)) fun U hU => ?_).trans (by
      simp [altern])
    refine sub_eq_zero.2 (term_congr hF hS hn hcl fun y hy => ?_).symm
    refine switchAt_apply_of_ne ?_
    rintro rfl
    exact hc (hU (hf ▸ (mem_liveIn.1 hy).2.1))
  simp only [altSum]
  rw [altern_sub, altern_insert hc, hoff, sub_zero, ← altern_comp_insert hc,
    ← altern_comp_insert hc, ← altern_mul, ← altern_mul, ← altern_add]
  exact altern_congr fun U _ => term_sub_switchAt_of_eq hF hS hn hcl hx ho (hf.trans ht.symm)
    (hf ▸ Finset.mem_insert_self c U)

/-- The values at a crossing between two labels, before and after switching it. -/
theorem term_sub_switchAt_of_ne (hF : IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => a * circleSeries ^ c) n F) (hS : IsFlat σ S) (hn : S.card ≤ n)
    (hcl : ∀ w, cl (σ w) = cl w) (hx : x ∈ S) (ho : o x = false) {c b : ι} (hcb : c ≠ b)
    (hxl : s(cl (x, false), cl (x, true)) = s(c, b)) {U : Finset ι} :
    term F σ S o cl (insert c (insert b U)) -
        term F σ S (switchAt o x) cl (insert c (insert b U)) =
      ((expUnit (-2) : ℚ⟦X⟧) - 1) * term F σ S (switchAt o x) cl (insert c (insert b U)) +
        (expUnit (2 + 3 * pairWrithe cl S (switchAt o x) c b : ℤ) : ℚ⟦X⟧) * smoothingSeries *
          term F (smoothPerm σ x) (S.erase x) o (mergeLabel cl c b) (insert c U) := by
  set V := insert c (insert b U) with hV
  set Y := liveIn cl S V with hY
  have hne : cl (x, false) ≠ cl (x, true) := fun h => hcb <| by
    rcases Sym2.eq_iff.1 hxl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [← h₁, ← h₂, h]
    · rw [← h₁, ← h₂, h]
  have hxY : x ∈ Y := by
    refine mem_liveIn.2 ⟨hx, ?_⟩
    rcases Sym2.eq_iff.1 hxl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [hV, h₁, h₂]
  have hmem : ∀ u, mergeLabel cl c b u ∈ insert c U ↔ cl u ∈ V := fun u => by
    by_cases h : cl u = b <;> simp [mergeLabel, hV, h]
  have hlive : liveIn (mergeLabel cl c b) (S.erase x) (insert c U) = Y.erase x := by
    ext y
    simp only [hY, mem_liveIn, hmem, Finset.mem_erase]
    tauto
  have hsign : ∀ y, y ≠ x → crossingSign o y = crossingSign (switchAt o x) y := fun y hy => by
    simp [crossingSign, switchAt_apply_of_ne hy]
  have hsx : crossingSign o x = 1 ∧ crossingSign (switchAt o x) x = -1 := by
    simp [crossingSign, ho]
  have hmix : mixedWrithe cl Y o = mixedWrithe cl Y (switchAt o x) + 2 := by
    rw [mixedWrithe, mixedWrithe, ← Finset.add_sum_erase _ _ hxY, ← Finset.add_sum_erase _ _ hxY,
      if_neg hne, if_neg hne, hsx.1, hsx.2, Finset.sum_congr rfl fun y hy => by
        rw [hsign y (Finset.ne_of_mem_erase hy)]]
    ring
  have hpair : pairWrithe cl S (switchAt o x) c b = pairWrithe cl Y (switchAt o x) c b := by
    refine (Finset.sum_subset (show Y ⊆ S from Finset.filter_subset _ _) fun y hy hyY =>
      if_neg fun h => hyY (mem_liveIn.2 ⟨hy, ?_⟩)).symm
    rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [hV, h₁, h₂]
  have hmix' : mixedWrithe (mergeLabel cl c b) (Y.erase x) o =
      mixedWrithe cl Y (switchAt o x) - pairWrithe cl Y (switchAt o x) c b := by
    rw [mixedWrithe, mixedWrithe, pairWrithe, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ hxY, if_neg hne, if_pos hxl, sub_self, zero_add]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hsign y (Finset.ne_of_mem_erase hy)]
    by_cases hp : s(cl (y, false), cl (y, true)) = s(c, b)
    · rw [if_pos hp]
      rcases Sym2.eq_iff.1 hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        simp [mergeLabel, h₁, h₂, hcb, hcb.symm]
    · rw [if_neg hp, sub_zero]
      simp only [Sym2.eq_iff, not_or, not_and] at hp
      by_cases h₁ : cl (y, false) = b <;> by_cases h₂ : cl (y, true) = b
      · simp [mergeLabel, h₁, h₂]
      · have hne₂ : cl (y, true) ≠ c := hp.2 h₁
        simp [mergeLabel, h₁, h₂, hne₂.symm, Ne.symm h₂]
      · have hne₁ : cl (y, false) ≠ c := fun h => hp.1 h h₂
        simp [mergeLabel, h₁, h₂, hne₁]
      · simp [mergeLabel, h₁, h₂]
  have hsk := hF.skein σ _ (hS.liveIn hcl V) ((card_liveIn_le V).trans hn) x hxY o ho
  rw [show (expUnit (-4))⁻¹ = expUnit 4 from
    inv_eq_of_mul_eq_one_right (by rw [expUnit_mul]; norm_num [expUnit_zero])] at hsk
  simp only [smoothTerm, Units.val_neg] at hsk
  simp only [term, hlive, ← hY, hmix, hmix', hpair]
  set M := mixedWrithe cl Y (switchAt o x)
  set p := pairWrithe cl Y (switchAt o x) c b
  have e₁ : (expUnit (3 * (M + 2) : ℤ) : ℚ⟦X⟧) = (expUnit 2 : ℚ⟦X⟧) * (expUnit 4 : ℚ⟦X⟧) *
      (expUnit (3 * M : ℤ) : ℚ⟦X⟧) := by
    rw [exp_mul_exp, exp_mul_exp]; push_cast; congr 2; ring
  have e₂ : (expUnit (2 + 3 * p : ℤ) : ℚ⟦X⟧) * (expUnit (3 * (M - p) : ℤ) : ℚ⟦X⟧) =
      (expUnit 2 : ℚ⟦X⟧) * (expUnit (3 * M : ℤ) : ℚ⟦X⟧) := by
    rw [exp_mul_exp, exp_mul_exp]; push_cast; congr 2; ring
  have h24 : (expUnit 2 : ℚ⟦X⟧) * (expUnit (-4) : ℚ⟦X⟧) = (expUnit (-2) : ℚ⟦X⟧) :=
      by rw [exp_mul_exp]; norm_num
  linear_combination ((expUnit 2 : ℚ⟦X⟧) * (expUnit (3 * M : ℤ) : ℚ⟦X⟧)) * hsk + F σ Y o * e₁ -
    smoothingSeries * F (smoothPerm σ x) (Y.erase x) o * e₂ +
    F σ Y (switchAt o x) * (expUnit (3 * M : ℤ) : ℚ⟦X⟧) * h24

/-- A switch of a crossing between the labels `c` and `b`, in alternating sums. -/
theorem altSum_sub_switchAt_of_ne (hF : IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => a * circleSeries ^ c) n F) (hS : IsFlat σ S) (hn : S.card ≤ n)
    (hcl : ∀ w, cl (σ w) = cl w) (hx : x ∈ S) (ho : o x = false) {c b : ι} {L₀ : Finset ι}
    (hcb : c ≠ b) (hc : c ∉ L₀) (hb : b ∉ L₀)
    (hxl : s(cl (x, false), cl (x, true)) = s(c, b)) :
    altSum F σ S o cl (insert c (insert b L₀)) -
        altSum F σ S (switchAt o x) cl (insert c (insert b L₀)) =
      ((expUnit (-2) : ℚ⟦X⟧) - 1) * (altSum F σ S (switchAt o x) cl (insert c (insert b L₀)) +
          altSum F σ S (switchAt o x) cl (insert c L₀) +
          altSum F σ S (switchAt o x) cl (insert b L₀) + altSum F σ S (switchAt o x) cl L₀) +
        (expUnit (2 + 3 * pairWrithe cl S (switchAt o x) c b : ℤ) : ℚ⟦X⟧) * smoothingSeries *
          (altSum F (smoothPerm σ x) (S.erase x) o (mergeLabel cl c b) (insert c L₀) +
            altSum F (smoothPerm σ x) (S.erase x) o (mergeLabel cl c b) L₀) := by
  set δ := fun U => term F σ S o cl U - term F σ S (switchAt o x) cl U with hδ
  have hzero : ∀ V : Finset ι, c ∉ V ∨ b ∉ V → δ V = 0 := fun V hV => by
    refine sub_eq_zero.2 (term_congr hF hS hn hcl fun y hy => switchAt_apply_of_ne ?_).symm
    rintro rfl
    have := (mem_liveIn.1 hy).2
    rcases Sym2.eq_iff.1 hxl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at this <;>
      rcases hV with hV | hV <;> tauto
  have hcbL : c ∉ insert b L₀ := by simp [hcb, hc]
  simp only [altSum]
  rw [altern_sub, altern_insert hcbL, altern_insert hb, altern_insert hb,
    altern_congr (f := fun U => δ (insert c U)) (g := fun _ => 0)
      (fun U hU => hzero _ (Or.inr fun h => (Finset.mem_insert.1 h).elim hcb.symm
        fun h' => hb (hU h'))),
    altern_congr (f := fun U => δ (insert b U)) (g := fun _ => 0)
      (fun U hU => hzero _ (Or.inl fun h => (Finset.mem_insert.1 h).elim hcb
        fun h' => hc (hU h'))),
    altern_congr (f := δ) (g := fun _ => 0) (fun U hU => hzero _ (Or.inl fun h => hc (hU h)))]
  have hsum : altern (insert c (insert b L₀)) (term F σ S (switchAt o x) cl) +
      altern (insert c L₀) (term F σ S (switchAt o x) cl) +
      altern (insert b L₀) (term F σ S (switchAt o x) cl) +
      altern L₀ (term F σ S (switchAt o x) cl) =
        altern L₀ (fun U => term F σ S (switchAt o x) cl (insert c (insert b U))) := by
    rw [altern_comp_insert hb (fun U => term F σ S (switchAt o x) cl (insert c U)),
      altern_comp_insert hcbL, altern_comp_insert hc]
    ring
  rw [hsum, ← altern_comp_insert hc, ← altern_mul, ← altern_mul, ← altern_add]
  simp only [altern, mul_zero, Finset.sum_const_zero, sub_zero]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [← term_sub_switchAt_of_ne hF hS hn hcl hx ho hcb hxl]

end SkeinState

end Canon
