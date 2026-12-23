import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.SkeinAlternatingSum

/-!
# The lowest term of an alternating sum over sublinks

An alternating sum over `m` labels is a multiple of `h ^ m`. If each label is one component and
all the linking numbers vanish except those with one component, the coefficient of `h ^ m` is `0`
for `m` other than two, and for two components it is a multiple of the square of their linking
number.

## Main results

* `Canon.SkeinState.X_pow_dvd_altSum`
* `Canon.SkeinState.coeff_altSum_of_star`
-/

noncomputable section

open Finset PowerSeries Canon.KnotPolynomial

namespace Canon

namespace SkeinState

/-- The degree one coefficient of a product. -/
theorem coeff_one_mul (p q : ℚ⟦X⟧) :
    coeff 1 (p * q) = constantCoeff p * coeff 1 q + coeff 1 p * constantCoeff q := by
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ]

/-- The degree two coefficient of a product. -/
theorem coeff_two_mul (p q : ℚ⟦X⟧) :
    coeff 2 (p * q) = constantCoeff p * coeff 2 q + coeff 1 p * coeff 1 q +
      coeff 2 p * constantCoeff q := by
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, add_assoc]

/-- The coefficient at the order of a multiple of a power of the variable. -/
theorem coeff_self_X_pow_mul (k : ℕ) (r : ℚ⟦X⟧) : coeff k (X ^ k * r) = constantCoeff r := by
  simpa using coeff_X_pow_mul r k 0

/-- The coefficient one step above the order of the second factor. -/
theorem coeff_succ_mul_of_X_pow_dvd {k : ℕ} (p : ℚ⟦X⟧) {q : ℚ⟦X⟧} (h : X ^ k ∣ q) :
    coeff (k + 1) (p * q) = constantCoeff p * coeff (k + 1) q + coeff 1 p * coeff k q := by
  obtain ⟨r, rfl⟩ := h
  rw [mul_left_comm, add_comm k 1, coeff_X_pow_mul, coeff_X_pow_mul, coeff_one_mul,
    coeff_self_X_pow_mul]

/-- The coefficient at the order of the second factor. -/
theorem coeff_mul_of_X_pow_dvd {k : ℕ} (p : ℚ⟦X⟧) {q : ℚ⟦X⟧} (h : X ^ k ∣ q) :
    coeff k (p * q) = constantCoeff p * coeff k q := by
  obtain ⟨r, rfl⟩ := h
  rw [mul_left_comm, coeff_self_X_pow_mul, coeff_self_X_pow_mul, map_mul]

/-- The coefficient two steps above the order of the second factor. -/
theorem coeff_add_two_mul_of_X_pow_dvd {k : ℕ} {p q : ℚ⟦X⟧} (h : X ^ k ∣ q)
    (h₀ : constantCoeff p = 0) (h₁ : coeff 1 p = 0) :
    coeff (k + 2) (p * q) = coeff 2 p * coeff k q := by
  obtain ⟨r, rfl⟩ := h
  rw [mul_left_comm, add_comm k 2, coeff_X_pow_mul, coeff_two_mul, h₀, h₁, coeff_self_X_pow_mul]
  ring

variable {α ι : Type*} [DecidableEq ι] [DecidableEq α] [Finite α] {a : ℚ⟦X⟧} {n : ℕ}
  {F : Equiv.Perm (α × Bool) → Finset α → (α → Bool) → ℚ⟦X⟧}
  {σ : Equiv.Perm (α × Bool)} {S : Finset α} {o : α → Bool} {x : α} {cl : α × Bool → ι}

omit [DecidableEq α] [Finite α] in
/-- The crossings between two labels of a set are live for it. -/
theorem pairWrithe_liveIn {U : Finset ι} {i j : ι} (hi : i ∈ U) (hj : j ∈ U) :
    pairWrithe cl (liveIn cl S U) o i j = pairWrithe cl S o i j := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hyY =>
    if_neg fun h => hyY (mem_liveIn.2 ⟨hy, ?_⟩)
  rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂, hi, hj]

omit [DecidableEq α] [Finite α] in
/-- Without linking among the labels of `U`, the signs of their mixed crossings add up to zero. -/
theorem mixedWrithe_liveIn_eq_zero {U : Finset ι}
    (hpair : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → pairWrithe cl S o i j = 0) :
    mixedWrithe cl (liveIn cl S U) o = 0 := by
  rw [mixedWrithe, ← Finset.sum_fiberwise_of_maps_to (t := (liveIn cl S U).image
    fun y => s(cl (y, false), cl (y, true))) (g := fun y => s(cl (y, false), cl (y, true)))
    fun y hy => Finset.mem_image_of_mem _ hy]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨-, hz₁, hz₂⟩ := mem_liveIn.1 hz
  rw [Finset.sum_filter]
  by_cases he : cl (z, false) = cl (z, true)
  · refine Finset.sum_eq_zero fun y _ => ?_
    rw [he]
    by_cases h : s(cl (y, false), cl (y, true)) = s(cl (z, true), cl (z, true))
    · rw [if_pos h, if_pos (by rcases Sym2.eq_iff.1 h with h₁ | h₁ <;> rw [h₁.1, h₁.2])]
    · rw [if_neg h]
  · refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) ((pairWrithe_liveIn hz₁ hz₂).trans
      (hpair _ hz₁ _ hz₂ he))
    by_cases h : s(cl (y, false), cl (y, true)) = s(cl (z, false), cl (z, true))
    · rw [if_pos h, if_pos h, if_neg fun h' => he ?_]
      rcases Sym2.eq_iff.1 h with h₁ | h₁
      · rw [← h₁.1, h', h₁.2]
      · rw [← h₁.2, ← h', h₁.1]
    · rw [if_neg h, if_neg h]

/-- Some pattern makes all the values at the subsets of `L` those of trivial links and all the
linking numbers of `L` zero. -/
theorem exists_trivial_pattern (hF : IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => a * circleSeries ^ c) n F) (hS : IsFlat σ S) (hn : S.card ≤ n)
    (hcl : ∀ w, cl (σ w) = cl w) (L : Finset ι) :
    ∃ o₀ : α → Bool, ∀ o, (∀ y ∈ liveIn cl S L, o y = o₀ y) →
      (∀ U ⊆ L, term F σ S o cl U = a * circleSeries ^ numCycles σ) ∧
        ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pairWrithe cl S o i j = 0 := by
  classical
  have := Fintype.ofFinite α
  let rk : α × Bool → ℕ := fun w => L.toList.idxOf (cl w)
  have hrk : ∀ v w, σ.SameCycle v w → rk v = rk w := fun v w h => by
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      simpa [rk, hcl] using ih
  obtain ⟨ts, hts⟩ := exists_isTraversal σ
  let key : List (α × Bool) → ℕ := fun b => (b.head?.map rk).getD 0
  have hkey : ∀ b ∈ ts, ∀ w ∈ b, key b = rk w := fun b hb w hw => by
    obtain ⟨u, l, rfl⟩ := List.exists_cons_of_ne_nil (hts.isBlock b hb).1
    exact hrk u w ((hts.isBlock _ hb).sameCycle (List.mem_cons_self ..) hw)
  set ts' := ts.mergeSort fun b b' => decide (key b ≤ key b')
  have hperm : ts'.Perm ts := List.mergeSort_perm _ _
  have hts' : IsTraversal σ ts' := hts.perm hperm.symm
  have hsort : ts'.Pairwise fun b b' => key b ≤ key b' :=
    (List.pairwise_mergeSort (le := fun b b' => decide (key b ≤ key b'))
      (fun _ _ _ h h' => by simp only [decide_eq_true_eq] at h h' ⊢; omega)
      (fun b b' => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) ts).imp
      fun h => by simpa using h
  have hl : ts'.flatten.Pairwise fun v w => rk v ≤ rk w := by
    refine List.pairwise_flatten.2
      ⟨fun b hb => ?_, hsort.imp_of_mem fun {b b'} hb hb' h v hv w hw => ?_⟩
    · exact List.pairwise_of_forall_mem_list fun v hv w hw =>
        ((hkey b (hperm.mem_iff.1 hb) v hv).symm.trans (hkey b (hperm.mem_iff.1 hb) w hw)).le
    · rw [← hkey b (hperm.mem_iff.1 hb) v hv, ← hkey b' (hperm.mem_iff.1 hb') w hw]
      exact h
  refine ⟨ascendingPattern ts'.flatten, fun o ho => ?_⟩
  have hasc : IsAscending (liveIn cl S L) o ts'.flatten :=
    (isAscending_ascendingPattern _ hts'.nodup).congr ho
  have hupper : ∀ y ∈ liveIn cl S L, ∀ d, rk (y, !d) < rk (y, d) → o y = d := fun y hy d hd => by
    obtain ⟨l₁, l₂, hll⟩ := List.append_of_mem (hts'.complete (y, d))
    have hmem := hts'.complete (y, !d)
    have h' := hasc
    rw [hll] at hl hmem h'
    simp only [List.mem_append, List.mem_cons, Prod.mk.injEq, Bool.not_eq_self, and_false,
      false_or] at hmem
    rcases hmem with h | h
    · exact (List.pairwise_append.1 h').2.2 _ h _ (List.mem_cons_self ..) rfl hy
    · exact absurd (List.rel_of_pairwise_cons (List.pairwise_append.1 hl).2.1 h) hd.not_ge
  have hzero : ∀ i ∈ L, ∀ j ∈ L, L.toList.idxOf i < L.toList.idxOf j →
      pairWrithe cl S o i j = 0 := by
    intro i hi j hj hij
    have hne : i ≠ j := fun e => hij.ne (by rw [e])
    have h := (hS.liveIn hcl L).intersection_eq_zero
      (A := Finset.univ.filter fun w => cl w = i) (B := Finset.univ.filter fun w => cl w = j)
      (fun w => by simp [hcl]) (fun w => by simp [hcl])
      (Finset.disjoint_filter.2 fun w _ h h' => hne (h.symm.trans h'))
    rw [← pairWrithe_liveIn hi hj, ← neg_eq_zero, ← h, pairWrithe, Finset.sum_filter,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← Finset.sum_neg_distrib]
    rw [← Finset.sum_subset (Finset.subset_univ (liveIn cl S L)) fun y _ hy => by simp [hy]]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hup : ∀ d, cl (y, !d) = i → cl (y, d) = j → o y = d := fun d h₁ h₂ =>
      hupper y hy d (by simpa [rk, h₁, h₂] using hij)
    by_cases hp : s(cl (y, false), cl (y, true)) = s(i, j)
    · rw [if_pos hp]
      rcases Sym2.eq_iff.1 hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · simp [h₁, h₂, hne, hy, crossingSign, hup true h₁ h₂]
      · simp [h₁, h₂, hne, hy, crossingSign, hup false h₂ h₁]
    · rw [if_neg hp, neg_zero]
      simp only [Sym2.eq_iff, not_or, not_and] at hp
      by_cases h₁ : cl (y, false) = j <;> by_cases h₂ : cl (y, true) = j <;>
        simp_all
  have hpair : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pairWrithe cl S o i j = 0 := fun i hi j hj hne => by
    rcases Nat.lt_trichotomy (L.toList.idxOf i) (L.toList.idxOf j) with h | h | h
    · exact hzero i hi j hj h
    · exact absurd ((List.idxOf_inj (Finset.mem_toList.2 hi)).1 h) hne
    · rw [← hzero j hj i hi h]
      simp [pairWrithe, Sym2.eq_swap]
  refine ⟨fun U hU => ?_, hpair⟩
  have hmix : mixedWrithe cl (liveIn cl S U) o = 0 :=
    mixedWrithe_liveIn_eq_zero fun i hi j hj => hpair i (hU hi) j (hU hj)
  have hsub : liveIn cl S U ⊆ liveIn cl S L := fun y hy =>
    mem_liveIn.2 ⟨(mem_liveIn.1 hy).1, hU (mem_liveIn.1 hy).2.1, hU (mem_liveIn.1 hy).2.2⟩
  rw [term, hmix, hF.value σ _ ts' o (hS.liveIn hcl U) ((card_liveIn_le U).trans hn) hts'
    (hasc.mono hsub)]
  simp [expUnit_zero]

/-- The value `1 - exp (-4 h)` of the two smoothing factors. -/
theorem exp_neg_eight_add_smoothing_mul_circle :
    ((expUnit (-8) : ℚ⟦X⟧) - 1) + (expUnit (-4) : ℚ⟦X⟧) * smoothingSeries * circleSeries = 0 := by
  have h₁ : (expUnit (-4) : ℚ⟦X⟧) * (expUnit 4 : ℚ⟦X⟧) = 1 :=
      by rw [exp_mul_exp]; norm_num [expUnit_zero]
  have h₂ : (expUnit (-4) : ℚ⟦X⟧) * (expUnit (-4) : ℚ⟦X⟧) = (expUnit (-8) : ℚ⟦X⟧) :=
      by rw [exp_mul_exp]; norm_num
  have h₃ : smoothingSeries * circleSeries = (expUnit 4 : ℚ⟦X⟧) - (expUnit (-4) : ℚ⟦X⟧) := by
    simp only [smoothingSeries, circleSeries, sub_mul, mul_add, exp_mul_exp]
    norm_num [expUnit_zero]
  linear_combination (expUnit (-4) : ℚ⟦X⟧) * h₃ + h₁ - h₂

/-- The series by which a switch between two labels multiplies the sum without them. -/
def mixedFactor (p : ℤ) : ℚ⟦X⟧ :=
  ((expUnit (-2) : ℚ⟦X⟧) - 1) * circleSeries + (expUnit (2 + 3 * p : ℤ) : ℚ⟦X⟧) * smoothingSeries

theorem mixedFactor_coeff (p : ℤ) : constantCoeff (mixedFactor p) = 0 ∧
    coeff 1 (mixedFactor p) = 0 ∧ coeff 2 (mixedFactor p) = 12 * (p + 1) ∧
      X ^ 2 ∣ mixedFactor p := by
  have h0 : constantCoeff (mixedFactor p) = 0 := by
    simp [mixedFactor, circleSeries, smoothingSeries]
  have h1 : coeff 1 (mixedFactor p) = 0 := by
    simp [mixedFactor, circleSeries, smoothingSeries, coeff_one_mul, coeff_expUnit]
    ring
  refine ⟨h0, h1, ?_, X_pow_dvd_iff.2 fun k hk => ?_⟩
  · simp [mixedFactor, circleSeries, smoothingSeries, coeff_two_mul, coeff_expUnit]
    ring
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    exacts [(coeff_zero_eq_constantCoeff_apply _).trans h0, h1]

/-- At labels that avoid a crossing within one component, smoothing it puts in one more circle. -/
theorem altSum_smoothPerm_of_sameCycle (hF : IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => a * circleSeries ^ c) n F) (hS : IsFlat σ S) (hn : S.card ≤ n)
    (hcl : ∀ w, cl (σ w) = cl w) (hx : x ∈ S) (hxeq : cl (x, false) = cl (x, true))
    (hxs : σ.SameCycle (x, false) (x, true)) {L : Finset ι} (hL : cl (x, false) ∉ L) :
    altSum F (smoothPerm σ x) (S.erase x) o cl L = circleSeries * altSum F σ S o cl L := by
  have := Fintype.ofFinite (α × Bool)
  rw [altSum, altSum, ← altern_mul]
  refine altern_congr fun U hU => ?_
  have hlive : liveIn cl (S.erase x) U = liveIn cl S U := by
    ext y
    simp only [mem_liveIn, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩,
      fun h => ⟨⟨fun e => hL (hU (e ▸ h.2.1)), h.1⟩, h.2⟩⟩
  have key := hF.smoothPerm_mul_eq isUnit_circleSeries (x := x) (hS.liveIn hcl U)
    (hlive ▸ (hS.smooth hx).liveIn (cl_smoothPerm hcl hxeq) U) ((card_liveIn_le U).trans hn)
    (C := Finset.univ.filter fun w => cl w = cl (x, false)) (fun w => by simp [hcl])
    (fun b => by cases b <;> simp [hxeq])
    (fun y hy b h => hL (hU (by
      have := (mem_liveIn.1 hy).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      cases b
      · exact h ▸ this.1
      · exact h ▸ this.2))) o
  rw [(smoothPerm_of_sameCycle hxs).1, pow_succ, mul_assoc] at key
  rw [term, term, hlive, (isUnit_circleSeries.pow _).mul_left_cancel key, mul_assoc]

/-- At labels that avoid a crossing between two of them, smoothing it takes one circle away. -/
theorem altSum_eq_circle_mul_smoothPerm (hF : IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => a * circleSeries ^ c) n F) (hS : IsFlat σ S) (hn : S.card ≤ n)
    (hcl : ∀ w, cl (σ w) = cl w) (hx : x ∈ S) {c b : ι} (hcb : c ≠ b)
    (hxl : s(cl (x, false), cl (x, true)) = s(c, b)) {L : Finset ι} (hc : c ∉ L) (hb : b ∉ L) :
    altSum F σ S o cl L =
      circleSeries * altSum F (smoothPerm σ x) (S.erase x) o (mergeLabel cl c b) L := by
  have := Fintype.ofFinite (α × Bool)
  rw [altSum, altSum, ← altern_mul]
  refine altern_congr fun U hU => ?_
  have hmem : ∀ w, mergeLabel cl c b w ∈ U ↔ cl w ∈ U := fun w => by
    by_cases h : cl w = b
    · simp [mergeLabel, h, show c ∉ U from fun h => hc (hU h), show b ∉ U from fun h => hb (hU h)]
    · simp [mergeLabel, h]
  have hxU : cl (x, false) ∉ U ∧ cl (x, true) ∉ U := by
    rcases Sym2.eq_iff.1 hxl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      exact ⟨fun h => by rw [h₁] at h; first | exact hc (hU h) | exact hb (hU h),
        fun h => by rw [h₂] at h; first | exact hc (hU h) | exact hb (hU h)⟩
  have hlive : liveIn (mergeLabel cl c b) (S.erase x) U = liveIn cl S U := by
    ext y
    simp only [mem_liveIn, Finset.mem_erase, hmem]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => hxU.1 (e ▸ h.2.1), h.1⟩, h.2⟩⟩
  have hmix : mixedWrithe (mergeLabel cl c b) (liveIn cl S U) o =
      mixedWrithe cl (liveIn cl S U) o := by
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨-, h₁, h₂⟩ := mem_liveIn.1 hy
    simp [mergeLabel, show cl (y, false) ≠ b from fun e => hb (hU (e ▸ h₁)),
      show cl (y, true) ≠ b from fun e => hb (hU (e ▸ h₂))]
  have hns : ¬ σ.SameCycle (x, false) (x, true) := fun h => hcb <| by
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have : cl (x, false) = cl (x, true) := by
      rw [← hk]
      clear hk
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hcl, ih]
    rcases Sym2.eq_iff.1 hxl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [← h₁, ← h₂, this]
    · rw [← h₁, ← h₂, this]
  have key := hF.smoothPerm_mul_eq isUnit_circleSeries (x := x) (hS.liveIn hcl U)
    (hlive ▸ (hS.smooth hx).liveIn (mergeLabel_smoothPerm hcl hxl) U)
    ((card_liveIn_le U).trans hn)
    (C := Finset.univ.filter fun w => cl w ∉ U) (fun w => by simp [hcl])
    (fun d => by cases d <;> simp [hxU])
    (fun y hy d => by cases d <;> simp [(mem_liveIn.1 hy).2]) o
  rw [← (smoothPerm_of_not_sameCycle hns).1, pow_succ, mul_assoc] at key
  rw [term, term, hlive, hmix, ← (isUnit_circleSeries.pow _).mul_left_cancel key, mul_assoc]

omit [Finite α] in
/-- A switch of a crossing leaves the linking numbers of other pairs alone. -/
theorem pairWrithe_switchAt_of_ne {i j : ι}
    (h : s(cl (x, false), cl (x, true)) ≠ s(i, j)) :
    pairWrithe cl S (switchAt o x) i j = pairWrithe cl S o i j := by
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : s(cl (y, false), cl (y, true)) = s(i, j)
  · rw [if_pos hy, if_pos hy, crossingSign, crossingSign,
      switchAt_apply_of_ne (fun e => h (by rw [← e]; exact hy))]
  · rw [if_neg hy, if_neg hy]

/-- The alternating sum over `m` labels is a multiple of `h ^ m`. -/
theorem X_pow_dvd_altSum (hF : IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => a * circleSeries ^ c) n F) (hS : IsFlat σ S) (hn : S.card ≤ n)
    (hcl : ∀ w, cl (σ w) = cl w) (L : Finset ι) :
    X ^ L.card ∣ altSum F σ S o cl L := by
  induction hN : S.card using Nat.strong_induction_on generalizing σ S o cl L with
  | _ N ihN =>
  induction hm : L.card using Nat.strong_induction_on generalizing o L with
  | _ m ihm =>
  obtain ⟨o₀, ho₀⟩ := exists_trivial_pattern hF hS hn hcl L
  induction hk : ((liveIn cl S L).filter fun y => o y ≠ o₀ y).card using Nat.strong_induction_on
    generalizing o with
  | _ k ihk =>
  rcases ((liveIn cl S L).filter fun y => o y ≠ o₀ y).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rcases L.eq_empty_or_nonempty with rfl | hL
    · simp [← hm]
    · rw [altSum, altern_congr fun U hU => (ho₀ o fun y hy => by
        simpa using (Finset.filter_eq_empty_iff.1 he) hy).1 U hU, altern_const hL]
      exact dvd_zero _
  obtain ⟨hxl, hxne⟩ := Finset.mem_filter.1 hx
  obtain ⟨hxS, hfL, htL⟩ := mem_liveIn.1 hxl
  have hlt : ((liveIn cl S L).filter fun y => switchAt o x y ≠ o₀ y).card < k := by
    rw [← hk]
    refine Finset.card_lt_card ⟨fun y hy => ?_, fun hsub => ?_⟩
    · obtain ⟨hy₁, hy₂⟩ := Finset.mem_filter.1 hy
      rcases eq_or_ne y x with rfl | hne
      · exact hx
      · exact Finset.mem_filter.2 ⟨hy₁, by rwa [switchAt_apply_of_ne hne] at hy₂⟩
    · refine (Finset.mem_filter.1 (hsub hx)).2 ?_
      revert hxne
      rw [switchAt_apply_self]
      cases o x <;> cases o₀ x <;> simp
  have hrec := ihk _ hlt (o := switchAt o x) rfl
  suffices key : ∀ p : α → Bool, p x = false →
      (X ^ m ∣ altSum F σ S p cl L ↔ X ^ m ∣ altSum F σ S (switchAt p x) cl L) by
    cases hox : o x
    · exact (key o hox).2 hrec
    · have := (key (switchAt o x) (by simp [hox])).1 hrec
      rwa [switchAt_switchAt] at this
  intro p hp
  have hlow : ∀ L' : Finset ι, L'.card < m → X ^ L'.card ∣ altSum F σ S (switchAt p x) cl L' :=
    fun L' h => ihm _ h L' rfl
  have hsmall : ∀ (cl' : α × Bool → ι), (∀ w, cl' (smoothPerm σ x w) = cl' w) → ∀ L' : Finset ι,
      X ^ L'.card ∣ altSum F (smoothPerm σ x) (S.erase x) p cl' L' := fun cl' h L' =>
    ihN _ (hN ▸ Finset.card_erase_lt_of_mem hxS) (hS.smooth hxS) (Finset.card_erase_le.trans hn) h
      L' rfl
  have hpm : ∀ {i k : ℕ}, i + 1 = m → k = i → ∀ {u q : ℚ⟦X⟧}, X ∣ u → X ^ k ∣ q → X ^ m ∣ u * q :=
    fun {i k} h₁ h₂ {u q} hu hq => by
      rw [← h₁, pow_succ']; exact mul_dvd_mul hu (h₂ ▸ hq)
  by_cases hxeq : cl (x, false) = cl (x, true)
  · set c := cl (x, false)
    have hc : c ∉ L.erase c := Finset.notMem_erase _ _
    have hcard : (L.erase c).card + 1 = m := by rw [← hm, Finset.card_erase_add_one hfL]
    have e := altSum_sub_switchAt_of_eq hF hS hn hcl hxS hp hc rfl hxeq.symm
    rw [Finset.insert_erase hfL] at e
    have e' : altSum F σ S p cl L = (expUnit (-8) : ℚ⟦X⟧) * altSum F σ S (switchAt p x) cl L +
        (((expUnit (-8) : ℚ⟦X⟧) - 1) * altSum F σ S (switchAt p x) cl (L.erase c) +
          ((expUnit (-4) : ℚ⟦X⟧) * smoothingSeries * altSum F (smoothPerm σ x) (S.erase x) p cl L +
            (expUnit (-4) : ℚ⟦X⟧) * smoothingSeries *
              altSum F (smoothPerm σ x) (S.erase x) p cl (L.erase c))) := by
      linear_combination e
    have hzq : (X : ℚ⟦X⟧) ∣ (expUnit (-4) : ℚ⟦X⟧) * smoothingSeries :=
        X_dvd_smoothingSeries.mul_left _
    rw [e', dvd_add_left (dvd_add (hpm hcard rfl (X_dvd_exp_sub_one _) (hlow _ (by omega)))
      (dvd_add ((hm ▸ hsmall cl (cl_smoothPerm hcl hxeq) L).mul_left _)
        (hpm hcard rfl hzq (hsmall cl (cl_smoothPerm hcl hxeq) _)))),
      IsUnit.dvd_mul_left (Units.isUnit _)]
  · set c := cl (x, false)
    set b := cl (x, true)
    set L₀ := (L.erase c).erase b
    have hbL : b ∈ L.erase c := Finset.mem_erase.2 ⟨Ne.symm hxeq, htL⟩
    have hins : insert c (insert b L₀) = L := by
      rw [Finset.insert_erase hbL, Finset.insert_erase hfL]
    have hb : b ∉ L₀ := Finset.notMem_erase _ _
    have hc : c ∉ L₀ := fun h => Finset.notMem_erase c L (Finset.mem_of_mem_erase h)
    have hcard : L₀.card + 2 = m := by
      rw [← hm, ← hins, Finset.card_insert_of_notMem (by simp [hc, hxeq]),
        Finset.card_insert_of_notMem hb]
    have e := altSum_sub_switchAt_of_ne hF hS hn hcl hxS hp hxeq hc hb rfl
    rw [hins, altSum_eq_circle_mul_smoothPerm hF hS hn hcl hxS hxeq rfl hc hb (o := switchAt p x),
      show altSum F (smoothPerm σ x) (S.erase x) (switchAt p x) (mergeLabel cl c b) L₀ =
          altSum F (smoothPerm σ x) (S.erase x) p (mergeLabel cl c b) L₀ from
        altern_congr fun U _ => term_congr hF (hS.smooth hxS) (Finset.card_erase_le.trans hn)
          (mergeLabel_smoothPerm hcl rfl) fun y hy => switchAt_apply_of_ne
            (Finset.ne_of_mem_erase (mem_liveIn.1 hy).1)] at e
    set P := pairWrithe cl S (switchAt p x) c b
    have hzq : (X : ℚ⟦X⟧) ∣ (expUnit (2 + 3 * P : ℤ) : ℚ⟦X⟧) * smoothingSeries :=
      X_dvd_smoothingSeries.mul_left _
    have hcl' := mergeLabel_smoothPerm (x := x) hcl (c := c) (b := b) rfl
    have hc1 : (insert c L₀).card = L₀.card + 1 := Finset.card_insert_of_notMem hc
    have hb1 : (insert b L₀).card = L₀.card + 1 := Finset.card_insert_of_notMem hb
    have e' : altSum F σ S p cl L = (expUnit (-2) : ℚ⟦X⟧) * altSum F σ S (switchAt p x) cl L +
        (((expUnit (-2) : ℚ⟦X⟧) - 1) * altSum F σ S (switchAt p x) cl (insert c L₀) +
          (((expUnit (-2) : ℚ⟦X⟧) - 1) * altSum F σ S (switchAt p x) cl (insert b L₀) +
            ((expUnit (2 + 3 * P : ℤ) : ℚ⟦X⟧) * smoothingSeries *
                altSum F (smoothPerm σ x) (S.erase x) p (mergeLabel cl c b) (insert c L₀) +
              mixedFactor P *
                altSum F (smoothPerm σ x) (S.erase x) p (mergeLabel cl c b) L₀))) := by
      rw [mixedFactor]; linear_combination e
    rw [e', dvd_add_left (dvd_add (hpm (by omega) hc1 (X_dvd_exp_sub_one _) (hlow _ (by omega)))
      (dvd_add (hpm (by omega) hb1 (X_dvd_exp_sub_one _) (hlow _ (by omega)))
        (dvd_add (hpm (by omega) hc1 hzq (hsmall _ hcl' _)) ?_))),
      IsUnit.dvd_mul_left (Units.isUnit _)]
    rw [← hcard, add_comm, pow_add]
    exact mul_dvd_mul (mixedFactor_coeff P).2.2.2 (hsmall _ hcl' _)

omit [DecidableEq α] [Finite α] in
theorem pairWrithe_comm (i j : ι) : pairWrithe cl S o i j = pairWrithe cl S o j i := by
  simp [pairWrithe, Sym2.eq_swap]

omit [Finite α] in
/-- The linking numbers with the merge of `c` and `b` are sums. -/
theorem pairWrithe_mergeLabel (hx : x ∈ S) {c b j : ι} (hcb : c ≠ b) (hjc : j ≠ c) (hjb : j ≠ b)
    (hxl : s(cl (x, false), cl (x, true)) = s(c, b)) :
    pairWrithe (mergeLabel cl c b) (S.erase x) o c j =
      pairWrithe cl S o c j + pairWrithe cl S o b j := by
  rw [pairWrithe, pairWrithe, pairWrithe, ← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ hx]
  have h₁ : s(cl (x, false), cl (x, true)) ≠ s(c, j) := by
    simp [hxl, hjb.symm, hjc.symm]
  have h₂ : s(cl (x, false), cl (x, true)) ≠ s(b, j) := by
    simp [hxl, hjc.symm, hcb]
  rw [if_neg h₁, if_neg h₂, add_zero, zero_add]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [mergeLabel, Sym2.eq_iff]
  by_cases h₃ : cl (y, false) = b <;> by_cases h₄ : cl (y, true) = b <;>
    simp [h₃, h₄, hjc.symm, hjb.symm, hcb.symm]

omit [Finite α] in
/-- A merge leaves the linking numbers of the other pairs alone. -/
theorem pairWrithe_mergeLabel_of_ne (hx : x ∈ S) {c b i j : ι} (hic : i ≠ c) (hib : i ≠ b)
    (hjc : j ≠ c) (hjb : j ≠ b) (hxl : s(cl (x, false), cl (x, true)) = s(c, b)) :
    pairWrithe (mergeLabel cl c b) (S.erase x) o i j = pairWrithe cl S o i j := by
  rw [pairWrithe, pairWrithe, ← Finset.add_sum_erase _ _ hx,
    if_neg (by simp [hxl, hic.symm, hjc.symm]), zero_add]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [mergeLabel, Sym2.eq_iff]
  by_cases h₃ : cl (y, false) = b <;> by_cases h₄ : cl (y, true) = b <;>
    simp [h₃, h₄, hic.symm, hib.symm, hjc.symm, hjb.symm]

/-- The coefficient of an alternating sum at its order, over the value of the trivial links, if
the linking numbers vanish outside a star. -/
def starCoeff (cl : α × Bool → ι) (S : Finset α) (o : α → Bool) (L : Finset ι) : ℚ :=
  if L.card = 2 then 3 / 4 * ∑ i ∈ L, ∑ j ∈ L.erase i, (pairWrithe cl S o i j : ℚ) ^ 2 else 0

omit [DecidableEq α] [Finite α] in
theorem starCoeff_of_card_ne {L : Finset ι} (h : L.card ≠ 2) : starCoeff cl S o L = 0 := if_neg h

omit [DecidableEq α] [Finite α] in
theorem starCoeff_pair {i j : ι} (h : i ≠ j) :
    starCoeff cl S o {i, j} = 3 / 2 * (pairWrithe cl S o i j : ℚ) ^ 2 := by
  rw [starCoeff, if_pos (Finset.card_pair h), Finset.sum_pair h]
  simp [Finset.erase_insert_eq_erase, h, h.symm, pairWrithe_comm j i,
    Finset.erase_eq_of_notMem]
  ring

omit [DecidableEq α] [Finite α] in
theorem starCoeff_congr {L : Finset ι} {S' : Finset α} {o' : α → Bool} {cl' : α × Bool → ι}
    (h : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pairWrithe cl S o i j = pairWrithe cl' S' o' i j) :
    starCoeff cl S o L = starCoeff cl' S' o' L := by
  simp only [starCoeff]
  split_ifs
  · exact congrArg _ (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
      rw [h i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm])
  · rfl

omit [DecidableEq α] [Finite α] in
theorem starCoeff_eq_zero {L : Finset ι}
    (h : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pairWrithe cl S o i j = 0) : starCoeff cl S o L = 0 := by
  rw [starCoeff_congr (cl' := cl) (S' := ∅) (o' := o) fun i hi j hj hij => by
    rw [h i hi j hj hij]; simp [pairWrithe]]
  simp [starCoeff, pairWrithe]

/-- The sum over no label is the value of the trivial link. -/
theorem coeff_altSum_empty (hF : IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => a * circleSeries ^ c) n F) (hS : IsFlat σ S) (hn : S.card ≤ n)
    (hcl : ∀ w, cl (σ w) = cl w) :
    coeff 0 (altSum F σ S o cl ∅) = constantCoeff a * 2 ^ numCycles σ := by
  obtain ⟨ts, hts⟩ := exists_isTraversal σ
  have he : liveIn cl S ∅ = ∅ := by ext y; simp [mem_liveIn]
  rw [altSum, altern_empty, term, hF.value σ _ ts o (hS.liveIn hcl ∅) ((card_liveIn_le ∅).trans hn)
    hts (by rw [he]; exact (isAscending_ascendingPattern ∅ hts.nodup).congr (by simp)),
    coeff_zero_eq_constantCoeff_apply]
  simp [he, mixedWrithe, constantCoeff_circleSeries, expUnit_zero]

omit [Finite α] in
/-- A switch of a crossing within one label, or at the centre `r`, leaves alone the linking numbers
of the pairs without `r`. -/
theorem pairWrithe_switchAt_of_star {r i j : ι}
    (h : cl (x, false) = cl (x, true) ∨ cl (x, false) = r ∨ cl (x, true) = r) (hij : i ≠ j)
    (hi : i ≠ r) (hj : j ≠ r) :
    pairWrithe cl S (switchAt o x) i j = pairWrithe cl S o i j := by
  refine pairWrithe_switchAt_of_ne fun e => ?_
  rcases Sym2.eq_iff.1 e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at h <;>
    rcases h with h | h | h
  exacts [hij h, hi h, hj h, hij h.symm, hj h, hi h]

omit [DecidableEq α] [Finite α] in
/-- Some crossing that differs from a pattern without linking is within one label or at a centre
of the star. -/
theorem exists_switch_of_star {o₀ : α → Bool} {L : Finset ι}
    (ho₀ : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pairWrithe cl S o₀ i j = 0) {r : ι}
    (hstar : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → i ≠ r → j ≠ r → pairWrithe cl S o i j = 0)
    (hex : ∃ y ∈ liveIn cl S L, o y ≠ o₀ y) :
    ∃ y r', y ∈ liveIn cl S L ∧ o y ≠ o₀ y ∧
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → i ≠ r' → j ≠ r' → pairWrithe cl S o i j = 0) ∧
      (cl (y, false) = cl (y, true) ∨ cl (y, false) = r' ∨ cl (y, true) = r') := by
  by_cases hall : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pairWrithe cl S o i j = 0
  · obtain ⟨y, hy, hyo⟩ := hex
    exact ⟨y, _, hy, hyo, fun i hi j hj h _ _ => hall i hi j hj h, Or.inr (Or.inl rfl)⟩
  push Not at hall
  obtain ⟨i, hi, j, hj, hij, hne⟩ := hall
  obtain ⟨y, hy, hyo, hyp⟩ : ∃ y ∈ liveIn cl S L, o y ≠ o₀ y ∧
      s(cl (y, false), cl (y, true)) = s(i, j) := by
    by_contra hcon
    push Not at hcon
    refine hne (Eq.trans (Finset.sum_congr rfl fun y hy => ?_) (ho₀ i hi j hj hij))
    by_cases hp : s(cl (y, false), cl (y, true)) = s(i, j)
    · have hyl : y ∈ liveIn cl S L := mem_liveIn.2 ⟨hy, by
        rcases Sym2.eq_iff.1 hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂, hi, hj]⟩
      rw [if_pos hp, if_pos hp, crossingSign, crossingSign,
        not_not.1 fun h => hcon y hyl h hp]
    · rw [if_neg hp, if_neg hp]
  refine ⟨y, r, hy, hyo, hstar, Or.inr ?_⟩
  by_contra hcon
  push Not at hcon
  rcases Sym2.eq_iff.1 hyp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hne (hstar i hi j hj hij (h₁ ▸ hcon.1) (h₂ ▸ hcon.2))
  · exact hne (hstar i hi j hj hij (h₂ ▸ hcon.2) (h₁ ▸ hcon.1))

/-- A switch within one component leaves the coefficient at the order alone. -/
theorem coeff_altSum_switchAt_of_sameCycle (hF : IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => a * circleSeries ^ c) n F) (hS : IsFlat σ S) (hn : S.card ≤ n)
    (hcl : ∀ w, cl (σ w) = cl w) (hx : x ∈ S) (ho : o x = false) {L : Finset ι}
    (hL : cl (x, false) ∈ L) (hxeq : cl (x, false) = cl (x, true))
    (hxs : σ.SameCycle (x, false) (x, true)) :
    coeff L.card (altSum F σ S o cl L) = coeff L.card (altSum F σ S (switchAt o x) cl L) := by
  have hc : cl (x, false) ∉ L.erase (cl (x, false)) := Finset.notMem_erase _ _
  have e := altSum_sub_switchAt_of_eq hF hS hn hcl hx ho hc rfl hxeq.symm
  rw [Finset.insert_erase hL, altSum_smoothPerm_of_sameCycle hF hS hn hcl hx hxeq hxs hc,
    show altSum F σ S o cl (L.erase (cl (x, false))) =
        altSum F σ S (switchAt o x) cl (L.erase (cl (x, false))) from
      altern_congr fun U hU => (term_congr hF hS hn hcl fun y hy => switchAt_apply_of_ne (by
        rintro rfl
        exact hc (hU (mem_liveIn.1 hy).2.1))).symm] at e
  have e' : altSum F σ S o cl L = (expUnit (-8) : ℚ⟦X⟧) * altSum F σ S (switchAt o x) cl L +
      (expUnit (-4) : ℚ⟦X⟧) * smoothingSeries * altSum F (smoothPerm σ x) (S.erase x) o cl L := by
    linear_combination e + altSum F σ S (switchAt o x) cl (L.erase (cl (x, false))) *
      exp_neg_eight_add_smoothing_mul_circle
  rw [e', map_add, coeff_mul_of_X_pow_dvd _ (X_pow_dvd_altSum hF hS hn hcl L),
    coeff_mul_of_X_pow_dvd _ (X_pow_dvd_altSum hF (hS.smooth hx) (Finset.card_erase_le.trans hn)
      (cl_smoothPerm hcl hxeq) L)]
  simp [smoothingSeries]

/-- The labels of one component each give, after a merge of two of them, again such labels. -/
theorem sameCycle_mergeLabel (hns : ¬ σ.SameCycle (x, false) (x, true)) {c b : ι}
    (hf : cl (x, false) = c) (ht : cl (x, true) = b) {L₀ : Finset ι}
    (hone : ∀ v w, cl v = cl w → cl v ∈ insert c (insert b L₀) → σ.SameCycle v w)
    {v w : α × Bool} (hvw : mergeLabel cl c b v = mergeLabel cl c b w)
    (hv : mergeLabel cl c b v ∈ insert c L₀) : (smoothPerm σ x).SameCycle v w := by
  obtain ⟨-, hxτ, hτ⟩ := smoothPerm_of_not_sameCycle hns
  have hto : ∀ u, mergeLabel cl c b u = c →
      (smoothPerm σ x).SameCycle u (x, false) := fun u hu => by
    by_cases hub : cl u = b
    · exact (hτ _ _ (hone u (x, true) (hub.trans ht.symm) (by simp [hub]))).trans hxτ.symm
    · have huc : cl u = c := by simpa [mergeLabel, hub] using hu
      exact hτ _ _ (hone u (x, false) (huc.trans hf.symm) (by simp [huc]))
  by_cases h : mergeLabel cl c b v = c
  · exact (hto v h).trans (hto w (hvw ▸ h)).symm
  · have hval : ∀ u, mergeLabel cl c b u = mergeLabel cl c b v →
        cl u = mergeLabel cl c b v := fun u hu => by
      by_cases hub : cl u = b
      · exact absurd (hu.symm.trans (by simp [mergeLabel, hub])) h
      · simpa [mergeLabel, hub] using hu
    refine hτ _ _ (hone v w ((hval v rfl).trans (hval w hvw.symm).symm) ?_)
    rw [hval v rfl]
    simp [(Finset.mem_insert.1 hv).resolve_left h]

/-- The change of the coefficient at the order by a switch between two of the labels, if the
formula holds for fewer labels and for fewer crossings. -/
theorem coeff_altSum_sub_switchAt_of_ne (hF : IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => a * circleSeries ^ c) n F) (hS : IsFlat σ S) (hn : S.card ≤ n)
    (hcl : ∀ w, cl (σ w) = cl w) (hx : x ∈ S) (ho : o x = false) {c b : ι} {L₀ : Finset ι}
    (hcb : c ≠ b) (hc : c ∉ L₀) (hb : b ∉ L₀) (hf : cl (x, false) = c) (ht : cl (x, true) = b)
    (hns : ¬ σ.SameCycle (x, false) (x, true))
    (hlow : ∀ d, d = c ∨ d = b → coeff (L₀.card + 1) (altSum F σ S (switchAt o x) cl (insert d L₀))
      = starCoeff cl S (switchAt o x) (insert d L₀) * (constantCoeff a * 2 ^ numCycles σ))
    (hsmall : ∀ L' ⊆ insert c L₀, L'.Nonempty →
      coeff L'.card (altSum F (smoothPerm σ x) (S.erase x) o (mergeLabel cl c b) L') =
        starCoeff (mergeLabel cl c b) (S.erase x) o L' *
          (constantCoeff a * 2 ^ numCycles (smoothPerm σ x)))
    (hzero : ∀ i ∈ L₀, ∀ j ∈ L₀, i ≠ j → pairWrithe cl S o i j = 0)
    (hside : ∀ j ∈ L₀, pairWrithe cl S o c j = 0 ∨ pairWrithe cl S o b j = 0) :
    coeff (L₀.card + 2) (altSum F σ S o cl (insert c (insert b L₀))) -
        coeff (L₀.card + 2) (altSum F σ S (switchAt o x) cl (insert c (insert b L₀))) =
      (starCoeff cl S o (insert c (insert b L₀)) -
          starCoeff cl S (switchAt o x) (insert c (insert b L₀))) *
        (constantCoeff a * 2 ^ numCycles σ) := by
  set τ := smoothPerm σ x
  set cl' := mergeLabel cl c b with hcl'def
  set K := constantCoeff a * 2 ^ numCycles σ with hK
  have hxl : s(cl (x, false), cl (x, true)) = s(c, b) := by rw [hf, ht]
  have hS' : IsFlat τ (S.erase x) := hS.smooth hx
  have hn' : (S.erase x).card ≤ n := Finset.card_erase_le.trans hn
  have hcl' : ∀ w, cl' (τ w) = cl' w := mergeLabel_smoothPerm hcl hxl
  have hKτ : 2 * (constantCoeff a * 2 ^ numCycles τ) = K := by
    rw [hK, ← (smoothPerm_of_not_sameCycle hns).1, pow_succ]; ring
  have hne : ∀ i ∈ L₀, i ≠ c ∧ i ≠ b := fun i hi =>
    ⟨fun e => hc (e ▸ hi), fun e => hb (e ▸ hi)⟩
  have hcard : (insert c (insert b L₀)).card = L₀.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hc, hcb]), Finset.card_insert_of_notMem hb]
  have hcard' : ∀ d, d = c ∨ d = b → (insert d L₀).card = L₀.card + 1 := fun d hd =>
    Finset.card_insert_of_notMem (by rcases hd with rfl | rfl <;> assumption)
  have e := altSum_sub_switchAt_of_ne hF hS hn hcl hx ho hcb hc hb hxl
  rw [altSum_eq_circle_mul_smoothPerm hF hS hn hcl hx hcb hxl hc hb (o := switchAt o x),
    show altSum F τ (S.erase x) (switchAt o x) cl' L₀ = altSum F τ (S.erase x) o cl' L₀ from
      altern_congr fun U _ => term_congr hF hS' hn' hcl' fun y hy =>
        switchAt_apply_of_ne (Finset.ne_of_mem_erase (mem_liveIn.1 hy).1)] at e
  set P := pairWrithe cl S (switchAt o x) c b with hP
  have e' : altSum F σ S o cl (insert c (insert b L₀)) =
      (expUnit (-2) : ℚ⟦X⟧) * altSum F σ S (switchAt o x) cl (insert c (insert b L₀)) +
      (((expUnit (-2) : ℚ⟦X⟧) - 1) * altSum F σ S (switchAt o x) cl (insert c L₀) +
        (((expUnit (-2) : ℚ⟦X⟧) - 1) * altSum F σ S (switchAt o x) cl (insert b L₀) +
          ((expUnit (2 + 3 * P : ℤ) : ℚ⟦X⟧) * smoothingSeries *
            altSum F τ (S.erase x) o cl' (insert c L₀) +
            mixedFactor P * altSum F τ (S.erase x) o cl' L₀))) := by
    rw [mixedFactor]; linear_combination e
  obtain ⟨m0, m1, m2, -⟩ := mixedFactor_coeff P
  have hd : X ^ (L₀.card + 2) ∣ altSum F σ S (switchAt o x) cl (insert c (insert b L₀)) :=
    hcard ▸ X_pow_dvd_altSum hF hS hn hcl _
  have hdd : ∀ d, d = c ∨ d = b →
      X ^ (L₀.card + 1) ∣ altSum F σ S (switchAt o x) cl (insert d L₀) := fun d hd =>
    hcard' d hd ▸ X_pow_dvd_altSum hF hS hn hcl _
  have hd0 : X ^ (L₀.card + 1) ∣ altSum F τ (S.erase x) o cl' (insert c L₀) :=
    hcard' c (Or.inl rfl) ▸ X_pow_dvd_altSum hF hS' hn' hcl' _
  have hf3 := hsmall (insert c L₀) Finset.Subset.rfl (Finset.insert_nonempty _ _)
  rw [hcard' c (Or.inl rfl)] at hf3
  rw [e', map_add, map_add, map_add, map_add, coeff_mul_of_X_pow_dvd _ hd,
    coeff_succ_mul_of_X_pow_dvd _ (hdd c (Or.inl rfl)),
    coeff_succ_mul_of_X_pow_dvd _ (hdd b (Or.inr rfl)), coeff_succ_mul_of_X_pow_dvd _ hd0,
    coeff_add_two_mul_of_X_pow_dvd (X_pow_dvd_altSum hF hS' hn' hcl' L₀) m0 m1, m2,
    hlow c (Or.inl rfl), hlow b (Or.inr rfl), hf3]
  simp only [smoothingSeries, map_sub, map_mul, map_one, constantCoeff_expUnit, coeff_expUnit,
    coeff_one_mul, sub_self, mul_zero, zero_mul, zero_add, add_zero, one_mul, pow_one,
    Nat.factorial_one, Nat.cast_one, div_one, coeff_one, one_ne_zero, if_false, sub_zero]
  obtain hL₀ | hL₀ | hL₀ : L₀.card = 0 ∨ L₀.card = 1 ∨ 2 ≤ L₀.card := by omega
  · have hPp : pairWrithe cl S o c b = P + 2 := by
      rw [hP, pairWrithe, pairWrithe, ← Finset.add_sum_erase _ _ hx,
        ← Finset.add_sum_erase _ _ hx, if_pos hxl, if_pos hxl,
        Finset.sum_congr rfl fun y hy => by
          rw [crossingSign, ← switchAt_apply_of_ne (o := o) (Finset.ne_of_mem_erase hy),
            ← crossingSign]]
      simp [crossingSign, ho]
      ring
    obtain rfl := Finset.card_eq_zero.1 hL₀
    simp only [insert_empty_eq, Finset.card_empty, starCoeff_pair hcb, hPp, ← hP,
      coeff_altSum_empty hF hS' hn' hcl',
      starCoeff_of_card_ne (L := ({c} : Finset ι)) (by simp),
      starCoeff_of_card_ne (L := ({b} : Finset ι)) (by simp)]
    push_cast
    linear_combination (6 * ((P : ℚ) + 1)) * hKτ
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hL₀
    obtain ⟨hjc, hjb⟩ := hne j (Finset.mem_singleton_self j)
    have hsw : ∀ d, pairWrithe cl S (switchAt o x) d j = pairWrithe cl S o d j := fun d =>
      pairWrithe_switchAt_of_ne (by simp [hf, ht, hjc.symm, hjb.symm])
    rw [hsmall {j} (Finset.subset_insert _ _) (Finset.singleton_nonempty j),
      starCoeff_of_card_ne (L := {j}) (by simp),
      starCoeff_of_card_ne (L := insert c (insert b {j})) (by omega),
      starCoeff_of_card_ne (L := insert c (insert b {j})) (by omega), starCoeff_pair hjc.symm,
      starCoeff_pair hjc.symm, starCoeff_pair hjb.symm, hcl'def,
      pairWrithe_mergeLabel hx hcb hjc hjb hxl, hsw, hsw]
    push_cast
    rcases hside j (Finset.mem_singleton_self j) with h | h <;> simp only [h, Int.cast_zero]
    · linear_combination (3 * (pairWrithe cl S o b j : ℚ) ^ 2) * hKτ
    · linear_combination (3 * (pairWrithe cl S o c j : ℚ) ^ 2) * hKτ
  · rw [hsmall L₀ (Finset.subset_insert _ _) (Finset.card_pos.1 (by omega)),
      starCoeff_of_card_ne (L := insert c (insert b L₀)) (by omega),
      starCoeff_of_card_ne (L := insert c (insert b L₀)) (by omega),
      starCoeff_of_card_ne (L := insert c L₀) (by rw [hcard' c (Or.inl rfl)]; omega),
      starCoeff_of_card_ne (L := insert b L₀) (by rw [hcard' b (Or.inr rfl)]; omega),
      starCoeff_of_card_ne (L := insert c L₀) (by rw [hcard' c (Or.inl rfl)]; omega),
      starCoeff_eq_zero (cl := cl') (L := L₀) fun i hi j hj hij => by
        rw [hcl'def, pairWrithe_mergeLabel_of_ne hx (hne i hi).1 (hne i hi).2 (hne j hj).1
          (hne j hj).2 hxl, hzero i hi j hj hij]]
    ring

/-- The coefficient at the order, for labels of one component each whose linking numbers vanish
outside a star with centre `r`. -/
theorem coeff_altSum_of_star (hF : IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => a * circleSeries ^ c) n F) (hS : IsFlat σ S) (hn : S.card ≤ n)
    (hcl : ∀ w, cl (σ w) = cl w) {L : Finset ι} (hL : L.Nonempty)
    (hone : ∀ v w, cl v = cl w → cl v ∈ L → σ.SameCycle v w) {r : ι}
    (hstar : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → i ≠ r → j ≠ r → pairWrithe cl S o i j = 0) :
    coeff L.card (altSum F σ S o cl L) =
      starCoeff cl S o L * (constantCoeff a * 2 ^ numCycles σ) := by
  induction hN : S.card using Nat.strong_induction_on generalizing σ S o cl L r with
  | _ N ihN =>
  induction hm : L.card using Nat.strong_induction_on generalizing o L r with
  | _ m ihm =>
  obtain ⟨o₀, ho₀⟩ := exists_trivial_pattern hF hS hn hcl L
  induction hk : ((liveIn cl S L).filter fun y => o y ≠ o₀ y).card using Nat.strong_induction_on
    generalizing o r with
  | _ k ihk =>
  by_cases hex : ∃ y ∈ liveIn cl S L, o y ≠ o₀ y
  swap
  · push Not at hex
    have hgood := ho₀ o hex
    rw [altSum, altern_congr fun U hU => hgood.1 U hU, altern_const hL, map_zero,
      starCoeff_eq_zero hgood.2, zero_mul]
  obtain ⟨x, r', hxl, hxne, hstar', hcase⟩ :=
    exists_switch_of_star (ho₀ o₀ fun _ _ => rfl).2 hstar hex
  obtain ⟨hxS, hfL, htL⟩ := mem_liveIn.1 hxl
  have hlt : ((liveIn cl S L).filter fun y => switchAt o x y ≠ o₀ y).card < k := by
    rw [← hk]
    refine Finset.card_lt_card ⟨fun y hy => ?_, fun hsub => ?_⟩
    · obtain ⟨hy₁, hy₂⟩ := Finset.mem_filter.1 hy
      rcases eq_or_ne y x with rfl | hne
      · exact Finset.mem_filter.2 ⟨hxl, hxne⟩
      · exact Finset.mem_filter.2 ⟨hy₁, by rwa [switchAt_apply_of_ne hne] at hy₂⟩
    · refine (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hxl, hxne⟩))).2 ?_
      revert hxne
      rw [switchAt_apply_self]
      cases o x <;> cases o₀ x <;> simp
  have hrec := ihk _ hlt (o := switchAt o x) (r := r') (fun i hi j hj hij hi' hj' =>
    (pairWrithe_switchAt_of_star hcase hij hi' hj').trans (hstar' i hi j hj hij hi' hj')) rfl
  suffices key : ∀ p : α → Bool, p x = false →
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → i ≠ r' → j ≠ r' → pairWrithe cl S p i j = 0) →
      coeff m (altSum F σ S p cl L) - coeff m (altSum F σ S (switchAt p x) cl L) =
        (starCoeff cl S p L - starCoeff cl S (switchAt p x) L) *
          (constantCoeff a * 2 ^ numCycles σ) by
    cases hox : o x
    · linear_combination key o hox hstar' + hrec
    · have h := key (switchAt o x) (by simp [hox]) fun i hi j hj hij hi' hj' =>
        (pairWrithe_switchAt_of_star hcase hij hi' hj').trans (hstar' i hi j hj hij hi' hj')
      rw [switchAt_switchAt] at h
      linear_combination hrec - h
  intro p hp hps
  by_cases hxeq : cl (x, false) = cl (x, true)
  · rw [← hm, coeff_altSum_switchAt_of_sameCycle hF hS hn hcl hxS hp hfL hxeq
      (hone _ _ hxeq hfL), starCoeff_congr (o' := switchAt p x) (cl' := cl) (S' := S)
        fun i _ j _ hij => (pairWrithe_switchAt_of_ne fun e => hij ?_).symm]
    · ring
    · rw [← hxeq] at e
      rcases Sym2.eq_iff.1 e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact h₁.symm.trans h₂
      · exact h₂.symm.trans h₁
  set L₀ := (L.erase (cl (x, false))).erase (cl (x, true)) with hL₀
  have hins : insert (cl (x, false)) (insert (cl (x, true)) L₀) = L := by
    rw [Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hxeq, htL⟩), Finset.insert_erase hfL]
  have hsub : ∀ i ∈ L₀, i ∈ L ∧ i ≠ cl (x, false) ∧ i ≠ cl (x, true) := fun i hi => by
    obtain ⟨hib, hic, hiL⟩ := by simpa [hL₀] using hi
    exact ⟨hiL, hic, hib⟩
  have hb : cl (x, true) ∉ L₀ := fun h => (hsub _ h).2.2 rfl
  have hc : cl (x, false) ∉ L₀ := fun h => (hsub _ h).2.1 rfl
  have hcard : L₀.card + 2 = m := by
    rw [← hm, ← hins, Finset.card_insert_of_notMem (by simp [hc, hxeq]),
      Finset.card_insert_of_notMem hb]
  have hns : ¬ σ.SameCycle (x, false) (x, true) := fun h => hxeq <| by
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    rw [← hi]
    clear hi
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hcl, ih]
  have hcr : cl (x, false) = r' ∨ cl (x, true) = r' := hcase.resolve_left hxeq
  have hr : ∀ i ∈ L₀, i ≠ r' := fun i hi => by
    rcases hcr with h | h <;> rw [← h]
    exacts [(hsub i hi).2.1, (hsub i hi).2.2]
  have hzero : ∀ i ∈ L₀, ∀ j ∈ L₀, i ≠ j → pairWrithe cl S p i j = 0 := fun i hi j hj hij =>
    hps i (hsub i hi).1 j (hsub j hj).1 hij (hr i hi) (hr j hj)
  have step := coeff_altSum_sub_switchAt_of_ne hF hS hn hcl hxS hp hxeq hc hb rfl rfl hns
    (fun d hd => ?_) (fun L' hL' hne => ?_) hzero (fun j hj => ?_)
  · rwa [hins, hcard] at step
  · have hdL : d ∈ L := by rcases hd with rfl | rfl <;> assumption
    have hd₀ : d ∉ L₀ := by rcases hd with rfl | rfl <;> assumption
    have hsubL : insert d L₀ ⊆ L := Finset.insert_subset hdL fun i hi => (hsub i hi).1
    rw [← Finset.card_insert_of_notMem hd₀]
    exact ihm _ (by rw [Finset.card_insert_of_notMem hd₀]; omega) (Finset.insert_nonempty _ _)
      (fun v w h hv => hone v w h (hsubL hv)) (r := r') (fun i hi j hj hij hi' hj' =>
        (pairWrithe_switchAt_of_star hcase hij hi' hj').trans
          (hps i (hsubL hi) j (hsubL hj) hij hi' hj')) rfl
  · refine ihN _ (hN ▸ Finset.card_erase_lt_of_mem hxS) (hS.smooth hxS)
      (Finset.card_erase_le.trans hn) (mergeLabel_smoothPerm hcl rfl) hne
      (fun v w h hv => sameCycle_mergeLabel hns rfl rfl (fun v w h hv => hone v w h (hins ▸ hv)) h
        (hL' hv)) (r := cl (x, false)) (fun i hi j hj hij hi' hj' => ?_) rfl
    have hi₀ := (Finset.mem_insert.1 (hL' hi)).resolve_left hi'
    have hj₀ := (Finset.mem_insert.1 (hL' hj)).resolve_left hj'
    rw [pairWrithe_mergeLabel_of_ne hxS (hsub i hi₀).2.1 (hsub i hi₀).2.2 (hsub j hj₀).2.1
      (hsub j hj₀).2.2 rfl, hzero i hi₀ j hj₀ hij]
  · rcases hcr with h | h
    · exact Or.inr (hps _ htL j (hsub j hj).1 (hsub j hj).2.2.symm
        (h ▸ Ne.symm hxeq) (hr j hj))
    · exact Or.inl (hps _ hfL j (hsub j hj).1 (hsub j hj).2.1.symm
        (h ▸ hxeq) (hr j hj))

end SkeinState

end Canon
