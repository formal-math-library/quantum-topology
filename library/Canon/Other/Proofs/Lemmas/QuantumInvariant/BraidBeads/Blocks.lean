import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Visits
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Diagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Doubling

/-!
# The beads of a block cable

With blocks of one or two parallels the beads of the block cable of a word are the doubled beads of
the word: a crossing becomes the grid of crossings of its blocks.

## Main definitions

* `Canon.BraidBeads.Doubling.NamesBlocks`: the names of the places of the blocks.

## Main results

* `Canon.BraidBeads.Doubling.NamesBlocks.strandBeads_blockLetters`
-/

noncomputable section

open scoped TensorProduct
open Function Coalgebra

namespace Canon.BraidBeads

open BraidWord BraidGroup CableFormula BeadCalculus

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

theorem endNames_eq_comp_natPerm {α : Type*} : ∀ (w : List (ℕ × Bool)) (ν : ℕ → α),
    endNames w ν = ν ∘ natPerm (w.map Prod.fst)
  | [], ν => rfl
  | a :: w, ν => by
    rw [endNames, endNames_eq_comp_natPerm w, List.map_cons, natPerm_cons, Equiv.Perm.coe_mul]
    rfl

namespace Doubling

variable {n : ℕ} {κ : Type*} [DecidableEq κ] (d : Doubling n κ)

/-- The positions hold the strands named by `ρ`, the places of their blocks the parallels. -/
structure NamesBlocks (s : Fin n → ℕ) (ρ : Equiv.Perm (Fin n)) (ν : ℕ → κ) : Prop where
  size : ∀ p, s p = if d.doubled (ρ p) then 2 else 1
  first : ∀ p, ν (blockStart s p) = d.first (ρ p)
  second : ∀ p, d.doubled (ρ p) → ν (blockStart s p + 1) = d.second (ρ p)

variable {d}

omit [DecidableEq κ] in
/-- Below a letter the blocks hold the names of the exchanged strands. -/
theorem NamesBlocks.endNames_blockGrid {s : Fin n → ℕ} {ρ : Equiv.Perm (Fin n)} {ν : ℕ → κ}
    (h : d.NamesBlocks s ρ ν) (a : Fin (n - 1) × Bool) :
    d.NamesBlocks (s ∘ Equiv.swap (left a.1) (right a.1))
      (ρ * Equiv.swap (left a.1) (right a.1)) (endNames (blockGrid s a) ν) := by
  set σ := Equiv.swap (left a.1) (right a.1)
  have key : ∀ (p : Fin n) (i : ℕ), i < s (σ p) →
      endNames (blockGrid s a) ν (blockStart (s ∘ σ) p + i) = ν (blockStart s (σ p) + i) := by
    intro p i hi
    have e := bottomPos_blockGrid s a (σ p) hi
    rw [bottomPos, Equiv.symm_apply_eq] at e
    simp only [σ, Equiv.swap_apply_self] at e ⊢
    rw [endNames_eq_comp_natPerm, comp_apply, ← e]
  refine ⟨fun p => h.size (σ p), fun p => ?_, fun p hp => ?_⟩
  · have := key p 0 (by rw [h.size]; split_ifs <;> omega)
    simpa [h.first] using this
  · change d.doubled (ρ (σ p)) at hp
    rw [key p 1 (by rw [h.size, if_pos hp]; omega)]
    exact h.second _ hp

variable (hv : IsRibbonElement R v)

/-- The beads of the grid of one letter are the doubled beads of the letter. -/
theorem NamesBlocks.strandBeads_blockGrid {s : Fin n → ℕ} {ρ : Equiv.Perm (Fin n)} {ν : ℕ → κ}
    (h : d.NamesBlocks s ρ ν) (a : Fin (n - 1) × Bool) :
    strandBeads hv (blockGrid s a) ν =
      d.double k H (letterBeads hv a.2 (ρ (left a.1)) (ρ (right a.1))) := by
  obtain ⟨e, o⟩ := a
  set p := ρ (left e) with hp
  set q := ρ (right e) with hq
  have hpq : p ≠ q := ρ.injective.ne (left_ne_right e)
  set st := blockStart s (left e) with hst
  have hp₁ : ν st = d.first p := h.first _
  have hp₂ : d.doubled p → ν (st + 1) = d.second p := h.second _
  have hq₁ : ν (st + s (left e)) = d.first q := by
    rw [hst, ← blockStart_right]; exact h.first _
  have hq₂ : d.doubled q → ν (st + s (left e) + 1) = d.second q := by
    rw [hst, ← blockStart_right]; exact h.second _
  have hsl := h.size (left e)
  have hsr := h.size (right e)
  rw [← hp] at hsl
  rw [← hq] at hsr
  have n11 : d.first p ≠ d.first q := d.first_injective.ne hpq
  have n12 : d.doubled q → d.first p ≠ d.second q := d.first_ne_second p q
  have n21 : d.doubled p → d.second p ≠ d.first q := fun hd => (d.first_ne_second q p hd).symm
  have n22 : d.doubled p → d.doubled q → d.second p ≠ d.second q := fun h₁ h₂ e' =>
    hpq (d.second_injOn h₁ h₂ e')
  have hR := hv.isUniversalRMatrix
  -- the inverse of a product of legs
  have hinv : ∀ {x y : κ}, x ≠ y →
      legs k x y (crossingElement hv false) * legs k x y R = 1 := fun hxy => by
    rw [← legs_mul hxy]
    simp [crossingElement]
  have hinv' : d.double k H (legs k q p R) * d.double k H (legs k q p (crossingElement hv false)) =
      1 := by
    rw [← map_mul, ← legs_mul hpq.symm]
    simp [crossingElement]
  have hneg : ∀ X, X * d.double k H (legs k q p R) = 1 →
      X = d.double k H (legs k q p (crossingElement hv false)) := fun X hX =>
    left_inv_eq_right_inv hX hinv'
  have hlegs : ∀ (x y : κ) (z : H ⊗[k] H), legs k x y z =
      LinearMap.mul' k (⨂[k] _ : κ, H)
        (TensorProduct.map (single k x).toLinearMap (single k y).toLinearMap z) := fun _ _ _ => rfl
  have hcancel : ∀ {x y : κ} (X Y : ⨂[k] _ : κ, H), x ≠ y →
      X * legs k x y (crossingElement hv false) * (legs k x y R * Y) = X * Y := fun X Y hxy => by
    rw [mul_assoc, ← mul_assoc (legs k _ _ (crossingElement hv false)), hinv hxy, one_mul]
  -- a leg on one strand and the doubled legs on a block
  have hsnd : ∀ (x : κ) (r : Fin n) (hr : d.doubled r), x ≠ d.first r → x ≠ d.second r →
      LinearMap.mul' k (⨂[k] _ : κ, H)
        (TensorProduct.map (single k x).toLinearMap (d.bead k H r).toLinearMap R) =
        legs k x (d.second r) R * legs k x (d.first r) R := fun x r hr _ hx₂ => by
    rw [d.bead_of_doubled hr, hlegs, hlegs]
    exact hR.map_comul_snd _ _ _ (commute_single hx₂) (commute_single (d.first_ne_second r r hr))
  have hfst : ∀ (r : Fin n) (hr : d.doubled r) (r' : Fin n), r ≠ r' →
      LinearMap.mul' k (⨂[k] _ : κ, H)
        (TensorProduct.map (d.bead k H r).toLinearMap (d.bead k H r').toLinearMap R) =
        LinearMap.mul' k (⨂[k] _ : κ, H)
          (TensorProduct.map (single k (d.first r)).toLinearMap (d.bead k H r').toLinearMap R) *
        LinearMap.mul' k (⨂[k] _ : κ, H)
          (TensorProduct.map (single k (d.second r)).toLinearMap (d.bead k H r').toLinearMap R) :=
    fun r hr r' hne => by
      rw [d.bead_of_doubled hr]
      exact hR.map_comul_fst _ _ _ _ (d.commute_single_bead (d.first_ne_second r' r hr).symm
        fun hr' e' => hne (d.second_injOn hr hr' e'))
  by_cases dp : d.doubled p <;> by_cases dq : d.doubled q
  · -- two blocks of two
    rw [if_pos dp] at hsl
    rw [if_pos dq] at hsr
    have hgrid : blockGrid s (e, o) = [(st + 1, o), (st + 2, o), (st, o), (st + 1, o)] := by
      simp [blockGrid, gridLetters, rowLetters, hsl, hsr, List.range_succ, ← hst]
    have f0 := hp₁
    have f1 := hp₂ dp
    have f2 : ν (st + 2) = d.first q := by rw [← hq₁, hsl]
    have f3 : ν (st + 2 + 1) = d.second q := by rw [← hq₂ dq, hsl]
    cases o
    · rw [hgrid, letterBeads, if_neg (by simp)]
      refine hneg _ ?_
      rw [double_legs, hfst q dq p hpq.symm, hsnd _ p dp n11.symm (n21 dp).symm,
        hsnd _ p dp (n12 dq).symm (n22 dp dq).symm]
      have hc : ∀ Z : ⨂[k] _ : κ, H,
          legs k (d.first q) (d.first p) R * (legs k (d.second q) (d.second p) R * Z) =
            legs k (d.second q) (d.second p) R * (legs k (d.first q) (d.first p) R * Z) :=
        fun Z => by
          rw [← mul_assoc, (commute_legs (d.first_ne_second q q dq) (d.first_ne_second q p dp)
            (d.first_ne_second p q dq) (d.first_ne_second p p dp) R R).eq, mul_assoc]
      simp only [strandBeads, letterBeads, Bool.false_eq_true, if_false, comp_apply, one_mul,
        Equiv.swap_apply_def, Nat.left_eq_add, Nat.add_right_cancel_iff, Nat.add_eq_left,
        OfNat.ofNat_ne_zero, one_ne_zero, if_true, Nat.succ_ne_self, Nat.reduceEqDiff, f0, f1, f2,
        f3, add_assoc, Nat.reduceAdd]
      rw [mul_assoc _ (legs k (d.first q) (d.first p) R) _, hc, hcancel _ _ (n21 dp).symm,
        hcancel _ _ (n22 dp dq).symm, hcancel _ _ n11.symm, hinv (n12 dq).symm]
    · rw [hgrid, letterBeads, if_pos rfl, double_legs, crossingElement, if_pos rfl,
        hfst p dp q hpq, hsnd _ q dq n11 (n12 dq), hsnd _ q dq (n21 dp) (n22 dp dq)]
      simp [strandBeads, letterBeads, Equiv.swap_apply_def, f0, f1, f2, f3, crossingElement,
        mul_assoc, add_assoc]
  · -- a block of two on the left
    rw [if_pos dp] at hsl
    rw [if_neg dq] at hsr
    have hgrid : blockGrid s (e, o) = [(st + 1, o), (st, o)] := by
      simp [blockGrid, gridLetters, rowLetters, hsl, hsr, List.range_succ, ← hst]
    have f0 := hp₁
    have f1 := hp₂ dp
    have f2 : ν (st + 2) = d.first q := by rw [← hq₁, hsl]
    cases o
    · rw [hgrid, letterBeads, if_neg (by simp)]
      refine hneg _ ?_
      rw [double_legs, d.bead_of_not_doubled dq, hsnd _ p dp n11.symm (n21 dp).symm]
      simp only [strandBeads, letterBeads, Bool.false_eq_true, if_false, comp_apply, one_mul,
        Equiv.swap_apply_def, Nat.left_eq_add, Nat.add_right_cancel_iff,
        OfNat.ofNat_ne_zero, one_ne_zero, if_true, f0, f1, f2,
        add_assoc, Nat.reduceAdd]
      rw [hcancel _ _ (n21 dp).symm, hinv n11.symm]
    · rw [hgrid, letterBeads, if_pos rfl, double_legs, crossingElement, if_pos rfl,
        hfst p dp q hpq, d.bead_of_not_doubled dq, ← hlegs, ← hlegs]
      simp [strandBeads, letterBeads, Equiv.swap_apply_def, f0, f1, f2, crossingElement,
        add_assoc]
  · -- a block of two on the right
    rw [if_neg dp] at hsl
    rw [if_pos dq] at hsr
    have hgrid : blockGrid s (e, o) = [(st, o), (st + 1, o)] := by
      simp [blockGrid, gridLetters, rowLetters, hsl, hsr, List.range_succ, ← hst]
    have f0 := hp₁
    have f1 : ν (st + 1) = d.first q := by rw [← hq₁, hsl]
    have f2 : ν (st + 2) = d.second q := by rw [← hq₂ dq, hsl]
    cases o
    · rw [hgrid, letterBeads, if_neg (by simp)]
      refine hneg _ ?_
      rw [double_legs, hfst q dq p hpq.symm, d.bead_of_not_doubled dp, ← hlegs, ← hlegs]
      simp only [strandBeads, letterBeads, Bool.false_eq_true, if_false, comp_apply, one_mul,
        Equiv.swap_apply_def, Nat.add_eq_left,
        OfNat.ofNat_ne_zero, if_true, Nat.succ_ne_self, f0, f1, f2,
        add_assoc, Nat.reduceAdd]
      rw [hcancel _ _ n11.symm, hinv (n12 dq).symm]
    · rw [hgrid, letterBeads, if_pos rfl, double_legs, crossingElement, if_pos rfl,
        d.bead_of_not_doubled dp, hsnd _ q dq n11 (n12 dq)]
      simp [strandBeads, letterBeads, Equiv.swap_apply_def, f0, f1, f2, crossingElement,
        add_assoc]
  · -- two single strands
    rw [if_neg dp] at hsl
    rw [if_neg dq] at hsr
    have hgrid : blockGrid s (e, o) = [(st, o)] := by
      simp [blockGrid, gridLetters, rowLetters, hsl, hsr, List.range_succ, ← hst]
    have f1 : ν (st + 1) = d.first q := by rw [← hq₁, hsl]
    cases o <;>
      simp [hgrid, strandBeads, letterBeads, double_legs, d.bead_of_not_doubled dp,
        d.bead_of_not_doubled dq, hlegs, hp₁, f1]

/-- The beads of a block cable are the doubled beads of the word. -/
theorem NamesBlocks.strandBeads_blockLetters [NeZero n] :
    ∀ (w : BraidWord n) {s : Fin n → ℕ} {ρ : Equiv.Perm (Fin n)} {ν : ℕ → κ},
      d.NamesBlocks s ρ ν →
        strandBeads hv (blockLetters w s) ν = d.double k H (rename ρ (wordBeads hv w))
  | [], _, _, _, _ => by simp [wordBeads, natLetters]
  | a :: w, s, ρ, ν, h => by
    rw [blockLetters_cons, strandBeads_append,
      NamesBlocks.strandBeads_blockLetters w (h.endNames_blockGrid a),
      h.strandBeads_blockGrid hv a, ← map_mul, wordBeads_cons, map_mul (rename ρ), rename_rename]
    congr 2
    cases a.2 <;> simp [letterBeads, rename_legs]

end Doubling

end Canon.BraidBeads

end
