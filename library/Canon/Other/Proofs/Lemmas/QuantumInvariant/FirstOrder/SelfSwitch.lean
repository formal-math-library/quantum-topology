import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.LowestTerm

/-!
# The first-order change of an alternating sum at a switch within a component

In a state of components whose linking numbers vanish, switching a crossing of one component
changes the alternating sum over `m` labels by a multiple of `h ^ (m + 1)`. The coefficient there
is that of the smoothing, where the component splits in two: a multiple of the linking number of
the two parts for one label, of the square of the linking number of a part with the other label for
two, and zero for more.

## Main results

* `Canon.SkeinState.X_pow_succ_dvd_altSum_sub_switchAt`
* `Canon.SkeinState.coeff_altSum_sub_switchAt_self`
-/

noncomputable section

open Finset PowerSeries Canon.KnotPolynomial

namespace Canon

namespace SkeinState

section Alternating

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [CommRing R]

/-- The alternating sum over the image of a set. -/
theorem altern_map (e : ι ↪ κ) (L : Finset ι) (f : Finset κ → R) :
    altern (L.map e) f = altern L fun U => f (U.map e) := by
  induction L using Finset.induction_on generalizing f with
  | empty => simp [altern_empty]
  | insert c L hc ih =>
    rw [Finset.map_insert, altern_insert (by simpa using hc), altern_insert hc, ih, ih]
    simp only [Finset.map_insert]

end Alternating

variable {α ι : Type*} [DecidableEq ι] [DecidableEq α] [Finite α] {a : ℚ⟦X⟧} {n : ℕ}
  {F : Equiv.Perm (α × Bool) → Finset α → (α → Bool) → ℚ⟦X⟧}
  {σ : Equiv.Perm (α × Bool)} {S : Finset α} {o : α → Bool} {x : α} {cl : α × Bool → ι} {c : ι}

open scoped Classical in
/-- The labels after a smoothing within one label: the component through `(x, true)` gets the new
label `none`. -/
def splitLabel (σ : Equiv.Perm (α × Bool)) (x : α) (cl : α × Bool → ι) (w : α × Bool) : Option ι :=
  if (smoothPerm σ x).SameCycle w (x, true) then none else some (cl w)

omit [DecidableEq ι] [Finite α] in
theorem splitLabel_smoothPerm (hcl : ∀ w, cl (σ w) = cl w)
    (hx : cl (x, false) = cl (x, true)) (w : α × Bool) :
    splitLabel σ x cl (smoothPerm σ x w) = splitLabel σ x cl w := by
  have h := Equiv.Perm.sameCycle_apply_left (f := smoothPerm σ x) (x := w) (y := (x, true))
  by_cases hw : (smoothPerm σ x).SameCycle w (x, true) <;>
    simp [splitLabel, hw, h, cl_smoothPerm hcl hx]

omit [DecidableEq ι] in
/-- The new label occurs within the old one only. -/
theorem eq_of_splitLabel_eq_none (hcl : ∀ w, cl (σ w) = cl w) (hf : cl (x, false) = c)
    (ht : cl (x, true) = c) {w : α × Bool} (hw : splitLabel σ x cl w = none) : cl w = c := by
  have h : (smoothPerm σ x).SameCycle w (x, true) := by
    by_contra h; simp [splitLabel, h] at hw
  obtain ⟨k, hk⟩ := h.symm.exists_nat_pow_eq
  rw [← hk, ← ht]
  clear hk h hw
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cl_smoothPerm hcl (hf.trans ht.symm), ih]

omit [DecidableEq ι] in
theorem splitLabel_eq_some_iff (hcl : ∀ w, cl (σ w) = cl w) (hf : cl (x, false) = c)
    (ht : cl (x, true) = c) {w : α × Bool} {i : ι} (hi : i ≠ c) :
    splitLabel σ x cl w = some i ↔ cl w = i := by
  rcases h : splitLabel σ x cl w with - | j
  · simp [eq_of_splitLabel_eq_none hcl hf ht h, hi.symm]
  · have hj : cl w = j := by
      simp only [splitLabel] at h
      split_ifs at h
      simpa using h
    simp [hj]

omit [DecidableEq ι] in
theorem eq_iff_splitLabel (hcl : ∀ w, cl (σ w) = cl w) (hf : cl (x, false) = c)
    (ht : cl (x, true) = c) {w : α × Bool} :
    cl w = c ↔ splitLabel σ x cl w = some c ∨ splitLabel σ x cl w = none := by
  rcases h : splitLabel σ x cl w with - | j
  · simp [eq_of_splitLabel_eq_none hcl hf ht h]
  · have hj : cl w = j := by
      simp only [splitLabel] at h
      split_ifs at h
      simpa using h
    simp [hj]

omit [DecidableEq ι] in
/-- Each new label is one component of the smoothing. -/
theorem sameCycle_splitLabel (hcl : ∀ w, cl (σ w) = cl w) (hf : cl (x, false) = c)
    (ht : cl (x, true) = c) {L : Finset ι} (hcL : c ∈ L)
    (hone : ∀ v w, cl v = cl w → cl v ∈ L → σ.SameCycle v w) {v w : α × Bool}
    (hvw : splitLabel σ x cl v = splitLabel σ x cl w)
    (hv : ∀ i, splitLabel σ x cl v = some i → i ∈ L) : (smoothPerm σ x).SameCycle v w := by
  have := Fintype.ofFinite (α × Bool)
  classical
  set τ := smoothPerm σ x with hτ
  rcases h : splitLabel σ x cl v with - | i
  · have hmem : ∀ u, splitLabel σ x cl u = none → τ.SameCycle u (x, true) := fun u hu => by
      by_contra h'; simp [splitLabel, ← hτ, h'] at hu
    exact (hmem v h).trans (hmem w (hvw ▸ h)).symm
  · have hw : splitLabel σ x cl w = some i := hvw ▸ h
    have hnot : ∀ u, splitLabel σ x cl u = some i → cl u = i ∧ ¬ τ.SameCycle u (x, true) :=
      fun u hu => by
        simp only [splitLabel, ← hτ] at hu
        split_ifs at hu with h'
        exact ⟨by simpa using hu, h'⟩
    by_cases hi : i = c
    · rw [hi] at h hw hnot
      have hto : ∀ u, splitLabel σ x cl u = some c → τ.SameCycle u (x, false) := fun u hu => by
        obtain ⟨hu₁, hu₂⟩ := hnot u hu
        refine Or.resolve_left ?_ hu₂
        obtain ⟨k, hk⟩ :=
          (hone (x, true) u (ht.trans hu₁.symm) (ht ▸ hcL)).exists_nat_pow_eq
        rw [← hk]
        clear hk hu₁ hu₂ hu
        induction k with
        | zero => exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          set u := (σ ^ k) (x, true)
          have hσ : σ u = smoothPerm τ x u := by rw [hτ, smoothPerm_smoothPerm]
          rw [hσ]
          by_cases hu : u.1 = x
          · obtain ⟨y, b⟩ := u
            obtain rfl : y = x := hu
            rw [smoothPerm_apply_visit, Equiv.Perm.sameCycle_apply_left,
              Equiv.Perm.sameCycle_apply_left]
            cases b
            · exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
            · exact Or.inr (Equiv.Perm.SameCycle.refl _ _)
          · rwa [smoothPerm_apply_of_ne hu, Equiv.Perm.sameCycle_apply_left,
              Equiv.Perm.sameCycle_apply_left]
      exact (hto v h).trans (hto w hw).symm
    · refine SameCycle.congr_of_notMem (C := Finset.univ.filter fun u => cl u = c)
        (fun u => by simp [hcl]) (fun u hu => smoothPerm_apply_of_ne fun e => ?_)
        (by simp [(hnot v h).1, hi])
        (hone v w ((hnot v h).1.trans (hnot w hw).1.symm) ((hnot v h).1 ▸ hv i h))
      obtain ⟨y, b⟩ := u
      obtain rfl : y = x := e
      cases b <;> simp [hf, ht] at hu

omit [DecidableEq ι] in
/-- The two parts share out the linking numbers of the component that splits. -/
theorem pairWrithe_splitLabel_add [DecidableEq ι] (hcl : ∀ w, cl (σ w) = cl w) (hx : x ∈ S)
    (hf : cl (x, false) = c) (ht : cl (x, true) = c) {j : ι} (hj : j ≠ c) :
    pairWrithe (splitLabel σ x cl) (S.erase x) o (some c) (some j) +
        pairWrithe (splitLabel σ x cl) (S.erase x) o none (some j) =
      pairWrithe cl S o c j := by
  rw [pairWrithe, pairWrithe, pairWrithe, ← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ hx,
    if_neg (by simp [hf, ht, hj.symm]), zero_add]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Sym2.eq_iff, eq_iff_splitLabel hcl hf ht, ← splitLabel_eq_some_iff hcl hf ht hj]
  generalize splitLabel σ x cl (y, false) = p
  generalize splitLabel σ x cl (y, true) = q
  have : some c ≠ some j := by simpa using hj.symm
  by_cases h₁ : p = some c <;> by_cases h₂ : q = some c <;>
    by_cases h₃ : p = none <;> by_cases h₄ : q = none <;> simp_all

omit [DecidableEq ι] in
/-- The linking numbers of the other labels stay. -/
theorem pairWrithe_splitLabel [DecidableEq ι] (hcl : ∀ w, cl (σ w) = cl w) (hx : x ∈ S)
    (hf : cl (x, false) = c) (ht : cl (x, true) = c) {i j : ι} (hi : i ≠ c) (hj : j ≠ c) :
    pairWrithe (splitLabel σ x cl) (S.erase x) o (some i) (some j) = pairWrithe cl S o i j := by
  rw [pairWrithe, pairWrithe, ← Finset.add_sum_erase _ _ hx,
    if_neg (by simp [hf, ht, hi.symm, hj.symm]), zero_add]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Sym2.eq_iff, splitLabel_eq_some_iff hcl hf ht hi,
    splitLabel_eq_some_iff hcl hf ht hj]

/-- The sum after a smoothing within the label `c`, by sums with the two parts as labels. -/
theorem altSum_smoothPerm_eq_splitLabel
    (hcl : ∀ w, cl (σ w) = cl w) (hf : cl (x, false) = c) (ht : cl (x, true) = c) {L₀ : Finset ι}
    (hc : c ∉ L₀) :
    let M := pairWrithe (splitLabel σ x cl) (S.erase x) o (some c) none
    let A := altSum F (smoothPerm σ x) (S.erase x) o (splitLabel σ x cl)
    let L' := L₀.map Function.Embedding.some
    altSum F (smoothPerm σ x) (S.erase x) o cl (insert c L₀) =
      (expUnit (-3 * M : ℤ) : ℚ⟦X⟧) * (A (insert none (insert (some c) L')) +
        A (insert (some c) L') +
        A (insert none L') + A L') - A L' := by
  intro M A L'
  set cl' := splitLabel σ x cl with hcl'
  have hne : ∀ i ∈ L₀, i ≠ c := fun i hi e => hc (e ▸ hi)
  have hout : ∀ U ⊆ L₀, term F (smoothPerm σ x) (S.erase x) o cl U =
      term F (smoothPerm σ x) (S.erase x) o cl' (U.map Function.Embedding.some) := fun U hU => by
    have hmem : ∀ w, cl w ∈ U ↔ cl' w ∈ U.map Function.Embedding.some := fun w => by
      simp only [Finset.mem_map, Function.Embedding.some_apply]
      exact ⟨fun h => ⟨_, h, ((splitLabel_eq_some_iff hcl hf ht (hne _ (hU h))).2 rfl).symm⟩,
        fun ⟨i, hi, e⟩ => (splitLabel_eq_some_iff hcl hf ht (hne _ (hU hi))).1 e.symm ▸ hi⟩
    have hlive : liveIn cl (S.erase x) U =
        liveIn cl' (S.erase x) (U.map Function.Embedding.some) := by
      ext y; simp only [mem_liveIn, hmem]
    rw [term, term, ← hlive]
    refine congrArg (fun k : ℤ => F _ _ o * (expUnit (3 * k : ℤ) : ℚ⟦X⟧))
      (Finset.sum_congr rfl fun y hy => ?_)
    obtain ⟨-, h₁, h₂⟩ := mem_liveIn.1 hy
    rw [hcl', (splitLabel_eq_some_iff hcl hf ht (hne _ (hU h₁))).2 rfl,
      (splitLabel_eq_some_iff hcl hf ht (hne _ (hU h₂))).2 rfl]
    simp
  have hin : ∀ U ⊆ L₀, term F (smoothPerm σ x) (S.erase x) o cl (insert c U) =
      (expUnit (-3 * M : ℤ) : ℚ⟦X⟧) * term F (smoothPerm σ x) (S.erase x) o cl'
        (insert none (insert (some c) (U.map Function.Embedding.some))) := fun U hU => by
    set V := insert none (insert (some c) (U.map Function.Embedding.some)) with hV
    have hmem : ∀ w, cl w ∈ insert c U ↔ cl' w ∈ V := fun w => by
      simp only [hV, Finset.mem_insert, Finset.mem_map, Function.Embedding.some_apply,
        eq_iff_splitLabel hcl hf ht]
      constructor
      · rintro ((h | h) | h)
        exacts [Or.inr (Or.inl h), Or.inl h,
          Or.inr (Or.inr ⟨_, h, ((splitLabel_eq_some_iff hcl hf ht (hne _ (hU h))).2 rfl).symm⟩)]
      · rintro (h | h | ⟨i, hi, e⟩)
        exacts [Or.inl (Or.inr h), Or.inl (Or.inl h),
          Or.inr ((splitLabel_eq_some_iff hcl hf ht (hne _ (hU hi))).1 e.symm ▸ hi)]
    have hlive : liveIn cl (S.erase x) (insert c U) = liveIn cl' (S.erase x) V := by
      ext y; simp only [mem_liveIn, hmem]
    have hmix : mixedWrithe cl (liveIn cl' (S.erase x) V) o =
        mixedWrithe cl' (liveIn cl' (S.erase x) V) o - M := by
      rw [show M = pairWrithe cl' (S.erase x) o (some c) none from rfl,
        ← pairWrithe_liveIn (U := V) (by simp [hV]) (by simp [hV]), pairWrithe, mixedWrithe,
        mixedWrithe, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hsome : ∀ w i, cl' w = some i → cl w = i := fun w i h => by
        by_cases hi : i = c
        · subst hi; exact (eq_iff_splitLabel hcl hf ht).2 (Or.inl h)
        · exact (splitLabel_eq_some_iff hcl hf ht hi).1 h
      have hnone : ∀ w, cl' w = none → cl w = c := fun w h => eq_of_splitLabel_eq_none hcl hf ht h
      rcases h₁ : cl' (y, false) with - | i <;> rcases h₂ : cl' (y, true) with - | j
      · simp [hnone _ h₁, hnone _ h₂]
      · rcases eq_or_ne c j with rfl | h
        · simp_all [hnone _ h₁, hsome _ _ h₂]
        · simp_all [hnone _ h₁, hsome _ _ h₂, h.symm]
      · rcases eq_or_ne i c with rfl | h
        · simp_all [hsome _ _ h₁, hnone _ h₂]
        · simp_all [hsome _ _ h₁, hnone _ h₂]
      · simp [hsome _ _ h₁, hsome _ _ h₂]
    rw [term, term, hlive, hmix, mul_left_comm, exp_mul_exp]
    push_cast
    congr 3
    ring
  have hcs : some c ∉ L' := by simp [L', hc]
  have hn : none ∉ insert (some c) L' := by simp [L']
  rw [altSum, altern_insert hc, altern_congr hin, altern_mul, altern_congr hout]
  simp only [A, altSum]
  rw [← altern_map Function.Embedding.some L₀ (fun U => term F (smoothPerm σ x) (S.erase x) o cl'
      (insert none (insert (some c) U))), ← altern_map Function.Embedding.some L₀
      (term F (smoothPerm σ x) (S.erase x) o cl'),
    altern_comp_insert hcs (fun U => term F (smoothPerm σ x) (S.erase x) o cl' (insert none U)),
    altern_comp_insert hn, altern_comp_insert (show none ∉ L' by simp [L'])]
  ring

/-- A switch within one component changes the alternating sum over components without linking by a
multiple of `h ^ (m + 1)`. -/
theorem X_pow_succ_dvd_altSum_sub_switchAt (hF : IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => a * circleSeries ^ c) n F) (hS : IsFlat σ S) (hn : S.card ≤ n)
    (hcl : ∀ w, cl (σ w) = cl w) (hx : x ∈ S) (ho : o x = false) (hf : cl (x, false) = c)
    (ht : cl (x, true) = c) {L : Finset ι} (hcL : c ∈ L)
    (hone : ∀ v w, cl v = cl w → cl v ∈ L → σ.SameCycle v w) :
    X ^ (L.card + 1) ∣ altSum F σ S o cl L - altSum F σ S (switchAt o x) cl L := by
  refine X_pow_dvd_iff.2 fun k hk => ?_
  rcases Nat.lt_or_ge k L.card with hlt | hge
  · rw [map_sub, (X_pow_dvd_iff.1 (X_pow_dvd_altSum hF hS hn hcl L)) k hlt,
      (X_pow_dvd_iff.1 (X_pow_dvd_altSum hF hS hn hcl L)) k hlt, sub_zero]
  · obtain rfl : k = L.card := by omega
    rw [map_sub, coeff_altSum_switchAt_of_sameCycle hF hS hn hcl hx ho (hf ▸ hcL)
      (hf.trans ht.symm) (hone _ _ (hf.trans ht.symm) (hf ▸ hcL)), sub_self]

/-- The coefficient of `h ^ (m + 1)` in the change by a switch within a component, for `m`
components without linking. -/
theorem coeff_altSum_sub_switchAt_self (hF : IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => a * circleSeries ^ c) n F) (hS : IsFlat σ S) (hn : S.card ≤ n)
    (hcl : ∀ w, cl (σ w) = cl w) (hx : x ∈ S) (ho : o x = false) (hf : cl (x, false) = c)
    (ht : cl (x, true) = c) {L : Finset ι} (hcL : c ∈ L)
    (hone : ∀ v w, cl v = cl w → cl v ∈ L → σ.SameCycle v w)
    (hpair : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pairWrithe cl S o i j = 0) :
    coeff (L.card + 1) (altSum F σ S o cl L - altSum F σ S (switchAt o x) cl L) =
      (if L.card = 1 then
          -24 * (pairWrithe (splitLabel σ x cl) (S.erase x) o (some c) none : ℚ)
        else if L.card = 2 then
          24 * ∑ j ∈ L.erase c,
            (pairWrithe (splitLabel σ x cl) (S.erase x) o none (some j) : ℚ) ^ 2
        else 0) * (constantCoeff a * 2 ^ numCycles σ) := by
  obtain ⟨L₀, hc, rfl⟩ : ∃ L₀, c ∉ L₀ ∧ L = insert c L₀ :=
    ⟨L.erase c, Finset.notMem_erase c L, (Finset.insert_erase hcL).symm⟩
  rw [Finset.erase_insert hc, Finset.card_insert_of_notMem hc]
  have hxeq : cl (x, false) = cl (x, true) := hf.trans ht.symm
  have hxs : σ.SameCycle (x, false) (x, true) := hone _ _ hxeq (hf ▸ hcL)
  have hne : ∀ i ∈ L₀, i ≠ c := fun i hi e => hc (e ▸ hi)
  have hn' : (S.erase x).card ≤ n := Finset.card_erase_le.trans hn
  have hS' := hS.smooth hx
  set τ := smoothPerm σ x
  set cl' := splitLabel σ x cl with hcl'def
  have hcl' : ∀ w, cl' (τ w) = cl' w := splitLabel_smoothPerm hcl hxeq
  set M := pairWrithe cl' (S.erase x) o (some c) none
  set A := altSum F τ (S.erase x) o cl'
  set L' := L₀.map Function.Embedding.some with hL'
  have hcs : some c ∉ L' := by simp [hL', hc]
  have hcn : none ∉ L' := by simp [hL']
  have hcard' : L'.card = L₀.card := Finset.card_map _
  have hKτ : constantCoeff a * 2 ^ numCycles τ = 2 * (constantCoeff a * 2 ^ numCycles σ) := by
    rw [(smoothPerm_of_sameCycle hxs).1, pow_succ]; ring
  have hd : X ^ (L₀.card + 1) ∣ altSum F σ S (switchAt o x) cl (insert c L₀) :=
    Finset.card_insert_of_notMem hc ▸ X_pow_dvd_altSum hF hS hn hcl _
  have hd₀ : X ^ (L₀.card + 1) ∣ altSum F τ (S.erase x) o cl (insert c L₀) :=
    Finset.card_insert_of_notMem hc ▸ X_pow_dvd_altSum hF hS' hn' (cl_smoothPerm hcl hxeq) _
  have hzero : coeff (L₀.card + 1) (altSum F σ S (switchAt o x) cl (insert c L₀)) = 0 := by
    have hp : ∀ i ∈ insert c L₀, ∀ j ∈ insert c L₀, i ≠ j →
        pairWrithe cl S (switchAt o x) i j = 0 := fun i hi j hj hij => by
      rw [pairWrithe_switchAt_of_ne, hpair i hi j hj hij]
      rw [hf, ht]
      intro e
      rcases Sym2.eq_iff.1 e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [hij (h₁.symm.trans h₂), hij (h₂.symm.trans h₁)]
    rw [← Finset.card_insert_of_notMem hc, coeff_altSum_of_star hF hS hn hcl
      (Finset.insert_nonempty _ _) hone (r := c) fun i hi j hj hij _ _ => hp i hi j hj hij,
      starCoeff_eq_zero hp, zero_mul]
  have e := altSum_sub_switchAt_of_eq hF hS hn hcl hx ho hc hf ht
  rw [altSum_smoothPerm_of_sameCycle hF hS hn hcl hx hxeq hxs (L := L₀) (hf ▸ hc),
    show altSum F σ S o cl L₀ = altSum F σ S (switchAt o x) cl L₀ from
      altern_congr fun U hU => (term_congr hF hS hn hcl fun y hy => switchAt_apply_of_ne (by
        rintro rfl
        exact hc (hf ▸ hU (mem_liveIn.1 hy).2.1))).symm] at e
  have e' : altSum F σ S o cl (insert c L₀) - altSum F σ S (switchAt o x) cl (insert c L₀) =
      ((expUnit (-8) : ℚ⟦X⟧) - 1) * altSum F σ S (switchAt o x) cl (insert c L₀) +
        (expUnit (-4) : ℚ⟦X⟧) * smoothingSeries * altSum F τ (S.erase x) o cl (insert c L₀) := by
    linear_combination e + altSum F σ S (switchAt o x) cl L₀ *
      exp_neg_eight_add_smoothing_mul_circle
  rw [e', map_add, coeff_succ_mul_of_X_pow_dvd _ hd, coeff_succ_mul_of_X_pow_dvd _ hd₀, hzero]
  simp only [smoothingSeries, map_sub, map_mul, map_one, constantCoeff_expUnit, coeff_expUnit,
    coeff_one_mul, sub_self, mul_zero, zero_mul, zero_add, add_zero, one_mul, pow_one,
    Nat.factorial_one, Nat.cast_one, div_one]
  -- the sum over the smoothing
  have hone' : ∀ v w, cl' v = cl' w → (∀ i, cl' v = some i → i ∈ insert c L₀) →
      τ.SameCycle v w := fun v w => sameCycle_splitLabel hcl hf ht hcL hone
  have hpair' : ∀ i ∈ L', ∀ j ∈ L', i ≠ j → pairWrithe cl' (S.erase x) o i j = 0 := by
    simp only [hL', Finset.mem_map, Function.Embedding.some_apply]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
    rw [hcl'def, pairWrithe_splitLabel hcl hx hf ht (hne i hi) (hne j hj)]
    exact hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
      fun e => hij (by rw [e])
  have hstar : ∀ d, d = some c ∨ d = none → coeff (L₀.card + 1) (A (insert d L')) =
      starCoeff cl' (S.erase x) o (insert d L') * (constantCoeff a * 2 ^ numCycles τ) :=
    fun d hd => by
      have hd' : d ∉ L' := by rcases hd with rfl | rfl <;> assumption
      rw [← hcard', ← Finset.card_insert_of_notMem hd']
      refine coeff_altSum_of_star hF hS' hn' hcl' (Finset.insert_nonempty _ _)
        (fun v w hvw hv => hone' v w hvw fun i hi => ?_) (r := d) fun i hi j hj hij hi' hj' =>
          hpair' i ((Finset.mem_insert.1 hi).resolve_left hi') j
            ((Finset.mem_insert.1 hj).resolve_left hj') hij
      rw [hi] at hv
      rcases hd with rfl | rfl
      · simpa [hL'] using hv
      · exact Finset.mem_insert_of_mem (by simpa [hL'] using hv)
  have hA : ∀ U : Finset (Option ι), X ^ U.card ∣ A U := fun U =>
    X_pow_dvd_altSum hF hS' hn' hcl' U
  have hsplit : altSum F τ (S.erase x) o cl (insert c L₀) =
      (expUnit (-3 * M : ℤ) : ℚ⟦X⟧) * A (insert none (insert (some c) L')) +
        ((expUnit (-3 * M : ℤ) : ℚ⟦X⟧) * A (insert (some c) L') +
          ((expUnit (-3 * M : ℤ) : ℚ⟦X⟧) * A (insert none L') +
          ((expUnit (-3 * M : ℤ) : ℚ⟦X⟧) - 1) * A L')) := by
    rw [altSum_smoothPerm_eq_splitLabel hcl hf ht hc]
    ring
  have hAn : coeff (L₀.card + 1) (A (insert none (insert (some c) L'))) = 0 :=
    X_pow_dvd_iff.1 (hA _) _ (by
      rw [Finset.card_insert_of_notMem (by simp [hcn]), Finset.card_insert_of_notMem hcs, hcard']
      omega)
  have hdn : X ^ (L₀.card + 1) ∣ A (insert none (insert (some c) L')) :=
    (pow_dvd_pow _ (by
      rw [Finset.card_insert_of_notMem (by simp [hcn]), Finset.card_insert_of_notMem hcs, hcard']
      omega)).trans (hA _)
  have hd₁ : ∀ d, d ∉ L' → X ^ (L₀.card + 1) ∣ A (insert d L') := fun d hd => by
    rw [← hcard', ← Finset.card_insert_of_notMem hd]; exact hA _
  rw [hsplit, map_add, map_add, map_add, coeff_mul_of_X_pow_dvd _ hdn,
    coeff_mul_of_X_pow_dvd _ (hd₁ _ hcs), coeff_mul_of_X_pow_dvd _ (hd₁ _ hcn),
    coeff_succ_mul_of_X_pow_dvd _ (hcard' ▸ hA L'), hAn, hstar _ (Or.inl rfl),
    hstar _ (Or.inr rfl)]
  simp only [map_sub, map_one, constantCoeff_expUnit, coeff_expUnit, sub_self, zero_mul,
    mul_zero, zero_add, one_mul, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    coeff_one, one_ne_zero, if_false, sub_zero]
  obtain hL₀ | hL₀ | hL₀ : L₀.card = 0 ∨ L₀.card = 1 ∨ 2 ≤ L₀.card := by omega
  · obtain rfl := Finset.card_eq_zero.1 hL₀
    simp only [hL', Finset.map_empty, insert_empty_eq, Finset.card_empty]
    rw [coeff_altSum_empty hF hS' hn' hcl', hKτ, starCoeff_of_card_ne (by simp),
      starCoeff_of_card_ne (by simp), if_pos trivial]
    push_cast
    ring
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hL₀
    have hj := hne j (Finset.mem_singleton_self j)
    have hsum := pairWrithe_splitLabel_add hcl hx hf ht hj (o := o)
    rw [hpair c hcL j (by simp) hj.symm, ← hcl'def] at hsum
    simp only [hL', Finset.map_singleton, Function.Embedding.some_apply, Finset.card_singleton,
      Finset.sum_singleton]
    rw [← Finset.card_singleton (some j), coeff_altSum_of_star hF hS' hn' hcl'
        (Finset.singleton_nonempty _) (fun v w hvw hv => hone' v w hvw fun i hi => by
          rw [hi] at hv; simp_all) (r :=
              some j) (fun i hi _ _ _ h _ => absurd (by simpa using hi) h),
      starCoeff_of_card_ne (L := {some j}) (by simp),
      starCoeff_pair (show (some c : Option ι) ≠ some j by simpa using hj.symm),
      starCoeff_pair (show (none : Option ι) ≠ some j by simp),
      show pairWrithe cl' (S.erase x) o (some c) (some j) =
        -pairWrithe cl' (S.erase x) o none (some j) by linarith, hKτ]
    norm_num
    ring
  · rw [← hcard', coeff_altSum_of_star hF hS' hn' hcl' (Finset.card_pos.1 (by omega))
        (fun v w hvw hv => hone' v w hvw fun i hi => by
          rw [hi] at hv; simp only [hL', Finset.mem_map] at hv; aesop)
        (r := some c) (fun i hi j hj hij _ _ => hpair' i hi j hj hij),
      starCoeff_eq_zero hpair', starCoeff_of_card_ne (L := insert (some c) L')
        (by rw [Finset.card_insert_of_notMem hcs]; omega),
      starCoeff_of_card_ne (L := insert none L') (by rw [Finset.card_insert_of_notMem hcn]; omega),
      if_neg (by omega), if_neg (by omega)]
    ring

end SkeinState

end Canon
