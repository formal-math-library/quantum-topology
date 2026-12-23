import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Blocks
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.DoubledCycles
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HenningsFramingChange

/-!
# The slide of a closed braid at a positive crossing

At a positive crossing of two components the slide of the upper one over the lower one is drawn by
the block cable, the lower component doubled, with one of the two letters of the grid of the
crossing left out; the joined component gets one positive curl. Its bead value is that of the
closed braid.

## Main results

* `Canon.BraidBeads.cycleTrace_blockSlide`
-/

noncomputable section

open scoped TensorProduct
open Function Coalgebra

namespace Canon.BraidBeads

open BraidWord BraidGroup CableFormula BeadCalculus

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement R v) {μ : H →ₗ[k] k}

/-- The bead of a curl may be moved along the cycle of its strand. -/
theorem cycleTrace_mul_curlBead_sameCycle {ι : Type*} [DecidableEq ι] [Fintype ι]
    (hμ : ∀ a b, μ (a * b) = μ (b * a)) {σ : Equiv.Perm ι} (o : Bool) (y : ⨂[k] _ : ι, H)
    {p q : ι} (h : σ.SameCycle p q) :
    cycleTrace μ σ (y * single k p (curlBead hv o)) =
      cycleTrace μ σ (y * single k q (curlBead hv o)) := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ih, pow_succ', Equiv.Perm.mul_apply]
    conv_rhs => rw [cycleTrace_mul_comm hμ, rename_single, Equiv.symm_apply_apply,
      (commute_single_curlBead hv _ o y).eq]

/-- Rotation of a closed word with a curl. -/
theorem cycleTrace_curl_append_comm {n : ℕ} [NeZero n] (hμ : ∀ a b, μ (a * b) = μ (b * a))
    (o : Bool) (u w : BraidWord n) (p : Fin n) :
    cycleTrace μ (toPerm (ofWord (w ++ u : BraidWord n)))⁻¹
        (closingBeads hv (Fin n) * (wordBeads hv (w ++ u : BraidWord n) *
          single k p (curlBead hv o))) =
      cycleTrace μ (toPerm (ofWord (u ++ w : BraidWord n)))⁻¹
        (closingBeads hv (Fin n) * (wordBeads hv (u ++ w : BraidWord n) *
          single k (toPerm (ofWord u) p) (curlBead hv o))) := by
  simp only [wordBeads_append, ofWord_append, map_mul]
  set πu := toPerm (ofWord u)
  set πw := toPerm (ofWord w)
  rw [← cycleTrace_rename hμ (πw * πu)⁻¹ πu]
  have e₁ : πu.permCongr (πw * πu)⁻¹ = (πu * πw)⁻¹ := by
    ext x
    simp [Equiv.Perm.inv_def, Equiv.Perm.mul_def]
  set c := single k (πu p) (curlBead hv o)
  have hc : ∀ y, Commute c y := fun y => commute_single_curlBead hv _ o y
  rw [e₁, map_mul (rename πu), map_mul (rename πu), rename_closingBeads, rename_single,
    map_mul (rename πu)]
  set W := rename πu (rename πw (wordBeads hv u))
  set U := wordBeads hv u
  set V := rename πu (wordBeads hv w)
  have hcl : Commute (closingBeads hv (Fin n)) W := by
    simp only [W, wordBeads, rename_strandBeads]
    exact commute_closingBeads hv _ _
      (fun _ => CableFormula.add_two_le_of_mem_natLetters (w := u))
      (((Equiv.injective _).comp (Equiv.injective _)).comp_injOn injOn_topName)
  have e₂ : rename ((πu * πw)⁻¹).symm U = W := by
    simp only [W, U, wordBeads, rename_strandBeads]
    rfl
  calc cycleTrace μ (πu * πw)⁻¹ (closingBeads hv (Fin n) * (W * V * c))
      = cycleTrace μ (πu * πw)⁻¹
          (rename ((πu * πw)⁻¹).symm U * (closingBeads hv (Fin n) * (V * c))) := by
        rw [e₂, ← mul_assoc W, ← hcl.eq]
        simp only [mul_assoc]
    _ = cycleTrace μ (πu * πw)⁻¹ (closingBeads hv (Fin n) * (V * c) * U) :=
        (cycleTrace_mul_comm hμ _ _ _).symm
    _ = _ := by
        rw [mul_assoc, mul_assoc, (hc U).eq, ← mul_assoc V]

section Blocks

variable {n N : ℕ}

variable {κ : Type*} {d : Doubling n κ}

omit [HopfAlgebra k H] in
/-- The names after the block cable of a word. -/
theorem Doubling.NamesBlocks.endNames_blockLetters [DecidableEq κ] :
    ∀ (w : BraidWord n) {s : Fin n → ℕ} {ρ : Equiv.Perm (Fin n)} {ν : ℕ → κ},
      d.NamesBlocks s ρ ν →
        d.NamesBlocks (s ∘ toPerm (ofWord w)) (ρ * toPerm (ofWord w))
          (endNames (blockLetters w s) ν)
  | [], _, _, _, h => by
    simpa only [ofWord_nil, map_one, Equiv.Perm.coe_one, comp_id, mul_one, blockLetters_nil,
      endNames_nil] using h
  | a :: w, s, ρ, ν, h => by
    rw [blockLetters_cons, endNames_append, toPerm_ofWord_cons, Equiv.Perm.coe_mul, ← mul_assoc,
      ← comp_assoc]
    exact NamesBlocks.endNames_blockLetters w (h.endNames_blockGrid a)

variable [NeZero n] [NeZero N]

/-- The slide at the first letter of a word. -/
theorem cycleTrace_blockSlide_cons (hμ : ∀ a b, μ (a * b) = μ (b * a))
    (hl : ∀ z, leftHit μ z = μ z • HopfAlgebra.antipode k (balancedElement hv))
    (hr : ∀ z, rightHit μ z = μ z • balancedElement hv) (e : Fin (n - 1)) (r : BraidWord n)
    (s : Fin n → ℕ)
    (hs : ∀ p, s p =
      if (toPerm (ofWord ((e, true) :: r : BraidWord n))).SameCycle (left e) p then 2 else 1)
    (hne : ¬(toPerm (ofWord ((e, true) :: r : BraidWord n))).SameCycle (left e) (right e))
    (hN : ∑ p, s p = N) {d : ℕ} (hd : d = 0 ∨ d = 1) :
    cycleTrace μ (toPerm (ofWord (toWord N ((blockGrid s (e, true)).eraseIdx d ++
        blockLetters r (s ∘ Equiv.swap (left e) (right e))))))⁻¹
      (closingBeads hv (Fin N) * (wordBeads hv (toWord N ((blockGrid s (e, true)).eraseIdx d ++
        blockLetters r (s ∘ Equiv.swap (left e) (right e)))) *
          single k (topName (blockStart s (right e))) (curlBead hv true))) =
      closedWordValue hv μ ((e, true) :: r : BraidWord n) := by
  classical
  subst hN
  set N := ∑ p, s p with hNdef
  set π := toPerm (ofWord ((e, true) :: r : BraidWord n)) with hπ
  set sw := Equiv.swap (left e) (right e) with hsw
  set st := blockStart s (left e) with hst
  have hsl : s (left e) = 2 := by rw [hs, if_pos (Equiv.Perm.SameCycle.refl _ _)]
  have hsr : s (right e) = 1 := by rw [hs, if_neg hne]
  have hright : blockStart s (right e) = st + 2 := by rw [blockStart_right, hsl]
  have hgrid : blockGrid s (e, true) = [(st + 1, true), (st, true)] := by
    simp [blockGrid, gridLetters, rowLetters, hsl, hsr, List.range_succ, ← hst]
  obtain ⟨pos, herase, hpos⟩ : ∃ pos, (blockGrid s (e, true)).eraseIdx d = [(pos, true)] ∧
      (d = 0 ∧ pos = st ∨ d = 1 ∧ pos = st + 1) := by
    rcases hd with rfl | rfl
    · exact ⟨st, by rw [hgrid]; rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨st + 1, by rw [hgrid]; rfl, .inr ⟨rfl, rfl⟩⟩
  rw [herase]
  set W := toWord N ([(pos, true)] ++ blockLetters r (s ∘ sw)) with hW
  have hst3 : st + 3 ≤ N := by
    have := add_le_sum s (right e)
    omega
  have hle : ∀ a ∈ [(pos, true)] ++ blockLetters r (s ∘ sw), a.1 + 2 ≤ N := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · rw [List.mem_singleton.1 ha]
      dsimp only
      omega
    · exact (add_two_le_of_mem_blockLetters ha).trans (sum_comp_swap s e).le
  have hnat : natLetters W = [(pos, true)] ++ blockLetters r (s ∘ sw) := natLetters_toWord hle
  -- the names below the first letter
  set ν₁ : ℕ → Fin N := topName ∘ Equiv.swap pos (pos + 1) with hν₁
  set s' := s ∘ sw with hs'
  have hsum' : ∑ p, s' p = N := sum_comp_swap s e
  have hinj : ∀ {p q : Fin n} {i j : ℕ}, i < s' p → j < s' q →
      ν₁ (blockStart s' p + i) = ν₁ (blockStart s' q + j) → p = q ∧ i = j := by
    intro p q i j hi hj e'
    have hp := add_le_sum s' p
    have hq := add_le_sum s' q
    have := injOn_topName (Set.mem_Iio.2 (by
        simp only [Equiv.swap_apply_def]; split_ifs <;> omega))
      (Set.mem_Iio.2 (by simp only [Equiv.swap_apply_def]; split_ifs <;> omega)) e'
    have e'' := (Equiv.swap pos (pos + 1)).injective this
    rcases lt_trichotomy p q with h | rfl | h
    · have := blockStart_add_le s' h; omega
    · exact ⟨rfl, by omega⟩
    · have := blockStart_add_le s' h; omega
  have hs'sw : ∀ p, s' (sw p) = s p := fun p => by simp [hs', hsw]
  let D : Doubling n (Fin N) :=
    { first := fun p => ν₁ (blockStart s' (sw p))
      second := fun p => ν₁ (blockStart s' (sw p) + 1)
      doubled := fun p => decide (π.SameCycle (left e) p)
      first_injective := fun p q h => sw.injective (hinj (i := 0) (j := 0)
        (by rw [hs'sw, hs]; split_ifs <;> omega) (by rw [hs'sw, hs]; split_ifs <;> omega) h).1
      second_injOn := fun p hp q hq h => sw.injective (hinj
        (by rw [hs'sw, hs, if_pos (by simpa using hp)]; omega)
        (by rw [hs'sw, hs, if_pos (by simpa using hq)]; omega) h).1
      first_ne_second := fun p q hq h => by
        have := (hinj (i := 0) (by rw [hs'sw, hs]; split_ifs <;> omega)
          (by rw [hs'sw, hs, if_pos (by simpa using hq)]; omega) h).2
        omega }
  have hD : ∀ p, D.doubled p = true ↔ π.SameCycle (left e) p := fun p => decide_eq_true_iff
  have hNB : D.NamesBlocks s' sw ν₁ := by
    refine ⟨fun p => ?_, fun p => ?_, fun p _ => ?_⟩
    · rw [hs', comp_apply, hs]
      simp only [hD]
    · simp [D, hsw]
    · simp [D, hsw]
  have hsurj : D.IsSurjective := by
    intro x
    obtain ⟨p, i, hi, hx⟩ := exists_blockStart_add s'
      ⟨Equiv.swap pos (pos + 1) (x : ℕ), by
        rw [hsum', Equiv.swap_apply_def]
        have := x.isLt
        split_ifs <;> omega⟩
    have hx' : x = ν₁ (blockStart s' p + i) := by
      rw [hν₁, comp_apply, hx, Equiv.swap_apply_self, topName_val]
    refine ⟨sw p, ?_⟩
    rcases i with _ | i
    · exact .inl (by simpa [D, hsw] using hx')
    · have h2 : π.SameCycle (left e) (sw p) := by
        by_contra h
        rw [hs', comp_apply, hs, if_neg h] at hi
        omega
      refine .inr ⟨(hD _).2 h2, ?_⟩
      rw [hs', comp_apply, hs, if_pos h2] at hi
      obtain rfl : i = 0 := by omega
      simpa [D, hsw] using hx'
  -- the names at the bottom
  have hπr : sw * toPerm (ofWord r) = π := by rw [hπ, toPerm_ofWord_cons]
  have hsπ : s' ∘ toPerm (ofWord r) = s := by
    funext p
    have hcomp : s' (toPerm (ofWord r) p) = s (π p) := by rw [← hπr]; rfl
    rw [comp_apply, hcomp, hs, hs]
    exact if_congr Equiv.Perm.sameCycle_apply_right rfl rfl
  have hbot := hNB.endNames_blockLetters r
  rw [hsπ, hπr] at hbot
  have hτ : ∀ q i, i < s q →
      (toPerm (ofWord W))⁻¹ (endNames (blockLetters r s') ν₁ (blockStart s q + i)) =
        topName (blockStart s q + i) := fun q i hi => by
    have hlt : blockStart s q + i < N := by have := add_le_sum s q; omega
    have h := endNames_natLetters W (topName (n := N)) ⟨_, hlt⟩
    rw [hnat, endNames_append, topName_val] at h
    rw [show endNames (blockLetters r s') ν₁ (blockStart s q + i) =
      toPerm (ofWord W) ⟨_, hlt⟩ from h]
    simp [topName, Fin.ext_iff, Nat.mod_eq_of_lt hlt]
  have hsl' : s' (left e) = 1 := by simp [hs', hsw, hsr]
  -- the names of the three places of the letter
  have hf₁ : D.first (left e) = topName (Equiv.swap pos (pos + 1) (st + 1)) := by
    simp only [D, hν₁, comp_apply, hsw, Equiv.swap_apply_left]
    rw [blockStart_right, hsl', hs', hsw, blockStart_comp_swap_left]
  have hf₂ : D.second (left e) = topName (Equiv.swap pos (pos + 1) (st + 2)) := by
    simp only [D, hν₁, comp_apply, hsw, Equiv.swap_apply_left]
    rw [blockStart_right, hsl', hs', hsw, blockStart_comp_swap_left]
  have hf₃ : D.first (right e) = topName (Equiv.swap pos (pos + 1) st) := by
    simp only [D, hν₁, comp_apply, hsw, Equiv.swap_apply_right]
    rw [hs', hsw, blockStart_comp_swap_left]
  set X := if d = 0 then D.second (left e) else D.first (left e) with hX
  set T := Equiv.swap X (D.first (right e)) with hT
  have hsh : ∀ q i, i < s q → topName (blockStart s q + i) =
      T (if i = 0 then D.first q else D.second q) := by
    intro q i hi
    rcases eq_or_ne q (left e) with rfl | hql
    · rw [hsl] at hi
      rcases hpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases i <;>
        simp only [hT, hX, Nat.add_zero, ← hst, if_true, one_ne_zero, if_false]
      all_goals simp only [hf₁, hf₂, hf₃, Equiv.swap_apply_def, Nat.add_right_cancel_iff,
        Nat.left_eq_add, one_ne_zero, if_false, if_true, Nat.add_eq_left, OfNat.ofNat_ne_zero,
        Nat.succ_ne_self, add_assoc, Nat.reduceAdd]
      all_goals simp (config := { decide := true }) [topName, Fin.ext_iff,
        Nat.mod_eq_of_lt (show st < N by omega), Nat.mod_eq_of_lt (show st + 1 < N by omega),
        Nat.mod_eq_of_lt (show st + 2 < N by omega)]
    rcases eq_or_ne q (right e) with rfl | hqr
    · rw [hsr] at hi
      interval_cases i
      rcases hpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [hT, hX, Nat.add_zero, hright, if_true, one_ne_zero, if_false,
          Equiv.swap_apply_right, hf₁, hf₂, hf₃, Equiv.swap_apply_def, Nat.add_right_cancel_iff,
          Nat.left_eq_add, Nat.add_eq_left, OfNat.ofNat_ne_zero, Nat.succ_ne_self,
          add_assoc, Nat.reduceAdd]
    have hout := blockStart_outside s e hql hqr hi
    have hsame : blockStart s' q = blockStart s q := blockStart_comp_swap s e hqr
    have hswq : sw q = q := Equiv.swap_apply_of_ne_of_ne hql hqr
    have hval : (if i = 0 then D.first q else D.second q) =
        topName (blockStart s q + i) := by
      have hswap : Equiv.swap pos (pos + 1) (blockStart s q + i) = blockStart s q + i := by
        rw [hsl, hsr, ← hst] at hout
        exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      rcases i with _ | i
      · simp only [if_true, D, hν₁, comp_apply, hswq, hsame, Nat.add_zero] at hswap ⊢
        rw [hswap]
      · obtain rfl : i = 0 := by rw [hs] at hi; split_ifs at hi <;> omega
        simp only [Nat.zero_add, one_ne_zero, if_false, D, hν₁, comp_apply, hswq, hsame] at hswap ⊢
        rw [hswap]
    rw [hT, Equiv.swap_apply_of_ne_of_ne, hval]
    · rw [hval, hX]
      intro h
      have hb := add_le_sum s q
      rw [hsl, hsr, ← hst] at hout
      split_ifs at h <;> simp only [hf₁, hf₂] at h <;>
        have := injOn_topName (Set.mem_Iio.2 (by omega))
          (Set.mem_Iio.2 (by simp only [Equiv.swap_apply_def]; split_ifs <;> omega)) h <;>
        simp only [Equiv.swap_apply_def] at this <;> split_ifs at this <;> omega
    · rw [hval, hf₃]
      intro h
      have hb := add_le_sum s q
      rw [hsl, hsr, ← hst] at hout
      have := injOn_topName (Set.mem_Iio.2 (by omega))
        (Set.mem_Iio.2 (by simp only [Equiv.swap_apply_def]; split_ifs <;> omega)) h
      simp only [Equiv.swap_apply_def] at this
      split_ifs at this <;> omega
  have hτ₁ : ∀ p, (toPerm (ofWord W))⁻¹ (D.first p) = T (D.first (π⁻¹ p)) := fun p => by
    have h0 : 0 < s (π⁻¹ p) := by rw [hs]; split_ifs <;> omega
    have := hτ (π⁻¹ p) 0 h0
    rw [hsh _ 0 h0, Nat.add_zero, hbot.first, if_pos rfl] at this
    simpa using this
  have hτ₂ : ∀ p, D.doubled p = true →
      (toPerm (ofWord W))⁻¹ (D.second p) = T (D.second (π⁻¹ p)) := fun p hp => by
    have hp' : D.doubled (π⁻¹ p) = true := by
      rw [hD, ← Equiv.Perm.sameCycle_inv, Equiv.Perm.sameCycle_apply_right,
        Equiv.Perm.sameCycle_inv]
      exact (hD p).1 hp
    have h1 : 1 < s (π⁻¹ p) := by rw [hs, if_pos ((hD _).1 hp')]; omega
    have := hτ (π⁻¹ p) 1 h1
    rw [hsh _ 1 h1, hbot.second _ (by simpa using hp), if_neg one_ne_zero] at this
    simpa using this
  -- the curl moves to the strand of the upper component
  have hne' : ¬(π⁻¹).SameCycle (left e) (right e) := by rwa [Equiv.Perm.sameCycle_inv]
  have hcurl : (toPerm (ofWord W))⁻¹.SameCycle (topName (blockStart s (right e)))
      (D.first (right e)) := by
    set σ := π⁻¹
    set τ := (toPerm (ofWord W))⁻¹
    have hper := minimalPeriod_pos σ (right e)
    have hXne : ∀ q, σ.SameCycle (right e) q → D.first q ≠ X := fun q hq h => by
      rw [hX] at h
      split_ifs at h
      · exact D.first_ne_second q _ ((hD _).2 (Equiv.Perm.SameCycle.refl _ _)) h
      · exact hne' (D.first_injective h ▸ hq.symm)
    have hiter : ∀ m, m < minimalPeriod σ (right e) →
        (τ ^ m) (D.first (right e)) = D.first ((σ ^ m) (right e)) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hτ₁, pow_succ', Equiv.Perm.mul_apply]
        refine Equiv.swap_apply_of_ne_of_ne ?_ (D.first_injective.ne fun h => ?_)
        · exact hXne _ ⟨(m + 1 : ℕ), by rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply]⟩
        · have hp : IsPeriodicPt σ (m + 1) (right e) := by
            show σ^[m + 1] (right e) = right e
            rw [← Equiv.Perm.coe_pow, pow_succ', Equiv.Perm.mul_apply, h]
          have := hp.minimalPeriod_le (by omega)
          omega
    refine Equiv.Perm.SameCycle.symm ⟨((minimalPeriod σ (right e) : ℕ) : ℤ), ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hper
    rw [zpow_natCast, hm, pow_succ', Equiv.Perm.mul_apply, hiter m (by omega), hτ₁,
      ← Equiv.Perm.mul_apply, ← pow_succ', ← hm, Equiv.Perm.coe_pow, iterate_minimalPeriod]
    have := hsh (right e) 0 (by omega)
    simpa using this.symm
  rw [← mul_assoc, cycleTrace_mul_curlBead_sameCycle hv hμ true _ hcurl]
  set Y := rename sw (wordBeads hv r)
  have hword : wordBeads hv W =
      D.double k H Y * BraidBeads.letterBeads hv true (topName pos) (topName (pos + 1)) := by
    rw [wordBeads, hnat, List.singleton_append, strandBeads,
      hNB.strandBeads_blockLetters hv r]
  have hz : wordBeads hv ((e, true) :: r : BraidWord n) = Y * legs k (left e) (right e) R := by
    rw [wordBeads_cons]
    simp [Y, hsw, BraidBeads.letterBeads, crossingElement]
  have hlegs : BraidBeads.letterBeads hv true (topName (n := N) pos) (topName (pos + 1)) =
      legs k (if d = 0 then D.first (left e) else D.second (left e))
        (if d = 0 then D.first (right e) else D.first (left e)) R := by
    rcases hpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [BraidBeads.letterBeads, crossingElement, hf₁, hf₂, hf₃, add_assoc]
  set c := single k (D.first (right e)) (curlBead hv true)
  have hc : ∀ y, Commute c y := fun y => commute_single_curlBead hv _ true y
  have hcD : c = D.double k H (single k (right e) (curlBead hv true)) := by
    rw [D.double_single, D.bead_of_not_doubled fun h => hne ((hD _).1 h)]
  have hclose : closingBeads hv (Fin N) = D.double k H (closingBeads hv (Fin n)) :=
    (D.double_tprod_const (isPivotalElement_balancedElement hv).isGroupLikeElem.antipode hsurj).symm
  set F := closingBeads hv (Fin n) * Y * single k (right e) (curlBead hv true)
  have hF : cycleTrace μ π⁻¹ (F * single k (right e) v * legs k (left e) (right e) R) =
      closedWordValue hv μ ((e, true) :: r : BraidWord n) := by
    rw [closedWordValue, ← hπ, hz, mul_assoc (closingBeads hv _ * Y), ← map_mul,
      show curlBead hv true * v = 1 from hv.isUnit.val_inv_mul, map_one, mul_one, mul_assoc]
  rw [hword, hlegs, ← mul_assoc (closingBeads hv (Fin N)), mul_assoc _ _ c, ← (hc _).eq,
    ← mul_assoc, hclose, hcD, ← map_mul, ← map_mul, ← hF]
  rcases hd with rfl | rfl
  · simp only [if_true, hX, hT] at hτ₁ hτ₂ ⊢
    exact D.cycleTrace_double_slide_left hv hμ hl hne'
      (fun p => by rw [hD, Equiv.Perm.sameCycle_inv]) hsurj hτ₁ hτ₂ F
  · simp only [one_ne_zero, if_false, hX, hT] at hτ₁ hτ₂ ⊢
    exact D.cycleTrace_double_slide_right hv hμ hr hne'
      (fun p => by rw [hD, Equiv.Perm.sameCycle_inv]) hsurj hτ₁ hτ₂ F

/-- **The slide identity.** The block cable of a closed word with the strands of the component
below at a positive crossing doubled, one of the two letters of the grid of the crossing left out
and one positive curl on the joined component, has the value of the word. -/
theorem cycleTrace_blockSlide (hμ : ∀ a b, μ (a * b) = μ (b * a))
    (hl : ∀ z, leftHit μ z = μ z • HopfAlgebra.antipode k (balancedElement hv))
    (hr : ∀ z, rightHit μ z = μ z • balancedElement hv) (u w : BraidWord n) (e : Fin (n - 1))
    (s : Fin n → ℕ)
    (hs : ∀ p, s p = if (toPerm (ofWord (u ++ (e, true) :: w : BraidWord n))).SameCycle
      (toPerm (ofWord u) (left e)) p then 2 else 1)
    (hne : ¬(toPerm (ofWord (u ++ (e, true) :: w : BraidWord n))).SameCycle
      (toPerm (ofWord u) (left e)) (toPerm (ofWord u) (right e)))
    (hN : ∑ p, s p = N) {d : ℕ} (hd : d = 0 ∨ d = 1) :
    cycleTrace μ (toPerm (ofWord (toWord N (blockLetters u s ++
          ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++
            blockLetters w (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e)))))))⁻¹
      (closingBeads hv (Fin N) * (wordBeads hv (toWord N (blockLetters u s ++
          ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++
            blockLetters w (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e))))) *
        twistBeads hv [(topName (blockStart s (toPerm (ofWord u) (right e))), true)])) =
      closedWordValue hv μ (u ++ (e, true) :: w : BraidWord n) := by
  classical
  set πu := toPerm (ofWord u) with hπu
  set π := toPerm (ofWord (u ++ (e, true) :: w : BraidWord n)) with hπ
  set sw := Equiv.swap (left e) (right e) with hsw
  set πw := toPerm (ofWord w) with hπw
  have hπe : π = πu * (sw * πw) := by
    rw [hπ, ofWord_append, map_mul, toPerm_ofWord_cons]
  have hπz : toPerm (ofWord ((e, true) :: (w ++ u : BraidWord n) : BraidWord n)) =
      πu⁻¹ * π * πu := by
    rw [toPerm_ofWord_cons, ofWord_append, map_mul, hπe]
    group
    rfl
  have hcyc : ∀ p, (toPerm (ofWord ((e, true) :: (w ++ u : BraidWord n) : BraidWord n))).SameCycle
      (left e) p ↔ π.SameCycle (πu (left e)) (πu p) := fun p => by
    rw [hπz]
    simpa using Equiv.Perm.sameCycle_conj (f := π) (g := πu⁻¹) (x := left e) (y := p)
  have hs₁ : ∀ p, (s ∘ πu) p =
      if (toPerm (ofWord ((e, true) :: (w ++ u : BraidWord n) : BraidWord n))).SameCycle (left e) p
        then 2 else 1 := fun p => by
    rw [comp_apply, hs, if_congr (hcyc p) rfl rfl]
  have hsum : ∑ p, (s ∘ πu) p = N := (Equiv.sum_comp πu s).trans hN
  have hback : s ∘ πu ∘ sw ∘ πw = s := by
    have hsπ : s ∘ π = s := funext fun p => by
      rw [comp_apply, hs, hs]
      exact if_congr Equiv.Perm.sameCycle_apply_right rfl rfl
    conv_rhs => rw [← hsπ, hπe]
    rfl
  -- rotate the cable
  have hrw : blockLetters (w ++ u : BraidWord n) (s ∘ πu ∘ sw) =
      blockLetters w (s ∘ πu ∘ sw) ++ blockLetters u s := by
    rw [blockLetters_append, ← hπw]
    exact congrArg (fun t => blockLetters w (s ∘ πu ∘ sw) ++ blockLetters u t) hback
  have hle : ∀ a ∈ blockLetters u s, a.1 + 2 ≤ N := fun a ha =>
    hN ▸ add_two_le_of_mem_blockLetters ha
  have hp : toPerm (ofWord (toWord N (blockLetters u s)))
      (topName (blockStart (s ∘ πu) (right e))) = topName (blockStart s (πu (right e))) := by
    have h1 : 0 < s (πu (right e)) := by rw [hs, if_neg hne]; omega
    have h := bottomPos_blockLetters u s (πu (right e)) 0 h1
    rw [bottomPos, Equiv.symm_apply_eq, ← hπu, Equiv.symm_apply_apply, Nat.add_zero,
      Nat.add_zero] at h
    have hlt : blockStart (s ∘ πu) (right e) < N := by
      have := add_le_sum (s ∘ πu) (right e)
      rw [hsum, comp_apply] at this
      omega
    have h' := endNames_natLetters (toWord N (blockLetters u s)) (topName (n := N)) ⟨_, hlt⟩
    rw [natLetters_toWord hle, endNames_eq_comp_natPerm, comp_apply, topName_val, ← h] at h'
    rw [show topName (n := N) (blockStart (s ∘ πu) (right e)) = ⟨_, hlt⟩ from
      Fin.ext (by simp [topName, Nat.mod_eq_of_lt hlt])]
    exact h'.symm
  rw [show ∀ a b : List (ℕ × Bool), toWord N (a ++ b) = toWord N a ++ toWord N b from
      fun _ _ => List.filterMap_append,
    show twistBeads hv [(topName (n := N) (blockStart s (πu (right e))), true)] =
      single k (topName (blockStart s (πu (right e)))) (curlBead hv true) by simp [twistBeads],
    ← hp, ← cycleTrace_curl_append_comm hv hμ,
    ← show ∀ a b : List (ℕ × Bool), toWord N (a ++ b) = toWord N a ++ toWord N b from
      fun _ _ => List.filterMap_append,
    List.append_assoc, ← hrw]
  refine (cycleTrace_blockSlide_cons hv hμ hl hr e (w ++ u : BraidWord n) (s ∘ πu) hs₁
    (fun h => hne ((hcyc _).1 h)) hsum hd).trans ?_
  exact closedWordValue_append_comm hv hμ ((e, true) :: w : BraidWord n) u

end Blocks

/-- The slide identity for the functional of an ad-invariant left integral. -/
theorem cycleTrace_blockSlide_of_isLeftIntegral {F A : Type*} [Field F] [Ring A] [HopfAlgebra F A]
    [FiniteDimensional F A] {S : A ⊗[F] A} {c : A} (hc : IsRibbonElement S c) {χ : A →ₗ[F] F}
    (hχ : IsLeftIntegral χ) (had : IsAdInvariant χ) {n N : ℕ} [NeZero n] [NeZero N]
    (u w : BraidWord n) (e : Fin (n - 1)) (s : Fin n → ℕ)
    (hs : ∀ p, s p = if (toPerm (ofWord (u ++ (e, true) :: w : BraidWord n))).SameCycle
      (toPerm (ofWord u) (left e)) p then 2 else 1)
    (hne : ¬(toPerm (ofWord (u ++ (e, true) :: w : BraidWord n))).SameCycle
      (toPerm (ofWord u) (left e)) (toPerm (ofWord u) (right e)))
    (hN : ∑ p, s p = N) {d : ℕ} (hd : d = 0 ∨ d = 1) :
    let μ := χ ∘ₗ LinearMap.mulLeft F (HopfAlgebra.antipode F (balancedElement hc))
    cycleTrace μ (toPerm (ofWord (toWord N (blockLetters u s ++
          ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++
            blockLetters w (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e)))))))⁻¹
      (closingBeads hc (Fin N) * (wordBeads hc (toWord N (blockLetters u s ++
          ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++
            blockLetters w (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e))))) *
        twistBeads hc [(topName (blockStart s (toPerm (ofWord u) (right e))), true)])) =
      closedWordValue hc μ (u ++ (e, true) :: w : BraidWord n) :=
  cycleTrace_blockSlide hc (circleFunctional_cyclic hc had)
    (hc.leftHit_circleFunctional hχ had) (hc.rightHit_circleFunctional hχ) u w e s hs hne hN hd

end Canon.BraidBeads

end
