/-
Tests of the maps that add and remove the last strand of horizontal chord diagrams and of the action
on the free algebra of the chords on the last strand.
-/
import Canon.KashiwaraVergne.TanExp
import Canon.Lemmas.KashiwaraVergne.FreeLie
import Canon.Published2.CombedChords

/-!
# Tests of the last strand of horizontal chord diagrams

`u_ij` are the generators of the algebra `A_h(n)` of horizontal chord diagrams.

* `addStrand_chord`, `removeStrand_chord`, `removeStrand_chord_last`, `removeStrand_addStrand`: the
  values of the two maps on chords; removing the added strand gives the diagram back.
* `chordDerivation_mul`, `chordDerivation_left`, `chordDerivation_right`, `chordDerivation_of_ne`,
  `chordDerivation_sum`: the Leibniz rule, the values on the variables, and the sum of the variables
  is sent to zero.
* `chordDerivation_eq_tupleDer`: on series the derivation is `KV.tupleDer` of `KV.infBraid`.
* `chord_mul_lastFree`: in `A_h(n + 1)` the derivation is the commutator with the chord.
* `lastStrandAction_lastFree`: a diagram with all its chords on the last strand acts as the left
  multiplication by the polynomial that it comes from.
* `sub_lastFree_mem`: modulo the diagrams with a chord between the first `n` strands at the
  bottom, the action is the multiplication of `A_h(n + 1)`.
-/

namespace Published2.CombedChordsSanity

open ChordDiagram HorizontalAlgebra CombedChords

noncomputable section

variable {k : Type*} [CommRing k] {n : ℕ}

/-- Adding a strand sends the chord `u_ij` to the chord that joins the same strands. -/
theorem addStrand_chord (i j : Fin n) (h : i ≠ j) :
    addStrand k n (chord k i j h) =
      chord k i.castSucc j.castSucc fun e => h (Fin.castSucc_injective n e) :=
  inclSucc_chord i j h

/-- Removing the last strand keeps the chords between the other strands. -/
theorem removeStrand_chord (i j : Fin n) (h : i.castSucc ≠ j.castSucc) :
    removeStrand k n (chord k i.castSucc j.castSucc h) = chord k i j fun e => h (congrArg _ e) :=
  restrict_chord _ _ i j h

/-- Removing the last strand kills the chords on the last strand. -/
theorem removeStrand_chord_last (i : Fin n) (h : i.castSucc ≠ Fin.last n) :
    removeStrand k n (chord k i.castSucc (Fin.last n) h) = 0 :=
  restrict_chord_of_notMem _ _ _ _ h (Or.inr fun ⟨a, ha⟩ => (Fin.castSucc_lt_last a).ne ha)

/-- Adding a strand and removing it again changes nothing. -/
theorem removeStrand_addStrand (x : HorizontalAlgebra k n) :
    removeStrand k n (addStrand k n x) = x := by
  have h : (removeStrand k n).comp (addStrand k n) = AlgHom.id k _ := by
    refine algHom_ext fun c => ?_
    obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
    change removeStrand k n (addStrand k n (chord k i j hij)) = chord k i j hij
    rw [addStrand_chord, removeStrand_chord]
  exact AlgHom.congr_fun h x

/-- The Leibniz rule. -/
theorem chordDerivation_mul (i j : Fin n) (a b : FreeAlgebra k (Fin n)) :
    chordDerivation k i j (a * b) = a * chordDerivation k i j b + chordDerivation k i j a * b :=
  strandDerivation_mul i j a b

/-- `x_i` is sent to `[x_i, x_j]`. -/
theorem chordDerivation_left (i j : Fin n) :
    chordDerivation k i j (FreeAlgebra.ι k i) =
      FreeAlgebra.ι k i * FreeAlgebra.ι k j - FreeAlgebra.ι k j * FreeAlgebra.ι k i := by
  rw [chordDerivation, strandDerivation_ι, strandValue_left]

/-- `x_j` is sent to `[x_j, x_i]`. -/
theorem chordDerivation_right (i j : Fin n) :
    chordDerivation k i j (FreeAlgebra.ι k j) =
      FreeAlgebra.ι k j * FreeAlgebra.ι k i - FreeAlgebra.ι k i * FreeAlgebra.ι k j := by
  rw [chordDerivation, strandDerivation_ι, strandValue_right]

/-- The other variables are sent to zero. -/
theorem chordDerivation_of_ne {i j l : Fin n} (hi : l ≠ i) (hj : l ≠ j) :
    chordDerivation k i j (FreeAlgebra.ι k l) = 0 := by
  rw [chordDerivation, strandDerivation_ι, strandValue_of_ne hi hj]

/-- The sum of all variables is sent to zero: the derivation is special. -/
theorem chordDerivation_sum (i j : Fin n) :
    chordDerivation k i j (∑ l, FreeAlgebra.ι k l) = 0 := by
  rw [map_sum]
  by_cases h : i = j
  · subst h
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l = i
    · rw [hl, chordDerivation_left, sub_self]
    · exact chordDerivation_of_ne hl hl
  · rw [Finset.sum_eq_add i j h (fun l _ hl => chordDerivation_of_ne hl.1 hl.2)
      (fun hi => absurd (Finset.mem_univ _) hi) (fun hj => absurd (Finset.mem_univ _) hj),
      chordDerivation_left, chordDerivation_right]
    abel

/-- On noncommutative series over a field the derivation is the tangential derivation of the tuple
`t^(i,j)`. -/
theorem chordDerivation_eq_tupleDer {K : Type*} [Field K] (i j : Fin n)
    (a : FreeAlgebra K (Fin n)) (h : i ≠ j) :
    KV.tupleDer (KV.infBraid K n i j) (FreeAlgebra.lift K KV.Ass.gen a) =
      FreeAlgebra.lift K KV.Ass.gen (chordDerivation K i j a) := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_smul, map_one,
      KV.tupleDer_one]
    have h1 := chordDerivation_mul i j (1 : FreeAlgebra K (Fin n)) 1
    rw [one_mul, mul_one, one_mul, left_eq_add] at h1
    rw [h1, map_zero]
  | grade1 l =>
    rw [FreeAlgebra.lift_ι_apply, KV.tupleDer_gen, KV.infBraid]
    by_cases hi : l = i
    · subst hi
      rw [if_pos rfl, chordDerivation_left, map_sub, map_mul, map_mul, FreeAlgebra.lift_ι_apply,
        FreeAlgebra.lift_ι_apply]
    · by_cases hj : l = j
      · subst hj
        rw [if_neg hi, if_pos rfl, chordDerivation_right, map_sub, map_mul, map_mul,
          FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      · rw [if_neg hi, if_neg hj, chordDerivation_of_ne hi hj, mul_zero, zero_mul, sub_zero,
          map_zero]
  | mul a b ha hb =>
    rw [map_mul, KV.tupleDer_mul, ha, hb, chordDerivation_mul, map_add, map_mul, map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

variable (k n) in
/-- The map `ChordDiagram.HorizontalAlgebra.strandFree` from the free algebra onto the diagrams
whose chords all end on the last of `n + 1` strands: `x_i` goes to the chord on the strand `i`. -/
def lastFree : FreeAlgebra k (Fin n) →ₐ[k] HorizontalAlgebra k (n + 1) :=
  strandFree k (Fin.last n)

/-- The variable `x_i` goes to the chord joining the strand `i` to the last strand. -/
theorem lastFree_ι (i : Fin n) : lastFree k n (FreeAlgebra.ι k i) = lastChord k n i :=
  strandFree_last_ι i

/-- The commutator of the chord `u_ij` with the chord joining the strand `i` to the last strand. -/
theorem chord_mul_lastChord (i j : Fin n) (h : i ≠ j) :
    addStrand k n (chord k i j h) * lastChord k n i =
      lastChord k n i * addStrand k n (chord k i j h) +
        (lastChord k n i * lastChord k n j - lastChord k n j * lastChord k n i) := by
  have h4 := chord_mul_add (k := k) i.castSucc (Fin.last n) j.castSucc (Fin.castSucc_lt_last i).ne
    (fun e => h (Fin.castSucc_injective n e)) (Fin.castSucc_lt_last j).ne'
  rw [chord_comm k (Fin.last n) j.castSucc, mul_add, add_mul] at h4
  rw [addStrand_chord, ← add_sub_assoc, eq_sub_iff_add_eq]
  exact h4.symm

/-- In `A_h(n + 1)` the commutator of a chord `u_ij` between the first `n` strands with a diagram
whose chords all end on the last strand is given by the derivation attached to the chord. -/
theorem chord_mul_lastFree (i j : Fin n) (h : i ≠ j) (a : FreeAlgebra k (Fin n)) :
    addStrand k n (chord k i j h) * lastFree k n a =
      lastFree k n a * addStrand k n (chord k i j h) +
        lastFree k n (chordDerivation k i j a) := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    have h1 := chordDerivation_mul i j (1 : FreeAlgebra k (Fin n)) 1
    rw [one_mul, mul_one, one_mul, left_eq_add] at h1
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one (A := FreeAlgebra k (Fin n)), map_smul, h1,
      smul_zero, map_zero, add_zero]
    exact (Algebra.commutes _ _).symm
  | grade1 l =>
    by_cases hi : l = i
    · subst hi
      rw [chordDerivation_left, map_sub, map_mul, map_mul, lastFree_ι, lastFree_ι]
      exact chord_mul_lastChord l j h
    · by_cases hj : l = j
      · subst hj
        rw [chordDerivation_right, map_sub, map_mul, map_mul, lastFree_ι, lastFree_ι,
          chord_comm k i l]
        exact chord_mul_lastChord l i h.symm
      · rw [chordDerivation_of_ne hi hj, map_zero, add_zero, lastFree_ι, addStrand_chord]
        have hc {a b : Fin n} (e : a ≠ b) : a.castSucc ≠ b.castSucc :=
          fun e' => e (Fin.castSucc_injective n e')
        exact chord_mul_chord_of_disjoint _ _ _ _ _ _ (hc (Ne.symm hi)) (Fin.castSucc_lt_last i).ne
          (hc (Ne.symm hj)) (Fin.castSucc_lt_last j).ne
  | mul a b ha hb =>
    rw [map_mul, ← mul_assoc, ha, add_mul, mul_assoc, hb, chordDerivation_mul, map_add, map_mul,
      map_mul, mul_add, mul_assoc, add_assoc]
  | add a b ha hb =>
    rw [map_add, mul_add, ha, hb, map_add, map_add, add_mul]
    abel

/-- A diagram with all its chords on the last strand acts as the left multiplication by the
polynomial that it comes from. -/
theorem lastStrandAction_lastFree (a b : FreeAlgebra k (Fin n)) :
    lastStrandAction k n (lastFree k n a) b = a * b := by
  have h : (lastStrandAction k n).comp (lastFree k n) =
      Algebra.lmul k (FreeAlgebra k (Fin n)) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    change lastStrandAction k n (lastFree k n (FreeAlgebra.ι k i)) = _
    rw [lastFree_ι]
    exact lastStrandAction_chord_last i _
  exact LinearMap.congr_fun (AlgHom.congr_fun h a) b

/-- The action is the left multiplication of `A_h(n + 1)` modulo the left ideal generated by the
chords between the first `n` strands. -/
theorem sub_lastFree_mem (x : HorizontalAlgebra k (n + 1)) (a : FreeAlgebra k (Fin n)) :
    x * lastFree k n a - lastFree k n (lastStrandAction k n x a) ∈
      Ideal.span (Set.range fun c : Chord n => addStrand k n (ι k c)) := by
  induction x using induction_on generalizing a with
  | algebraMap r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, Algebra.smul_def, sub_self]
    exact zero_mem _
  | ι c =>
    obtain ⟨p, q, h, rfl⟩ := Chord.exists_eq_mk c
    change chord k p q h * _ - lastFree k n (lastStrandAction k n (chord k p q h) a) ∈ _
    induction p using Fin.lastCases with
    | last =>
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 h.symm
      rw [chord_comm, lastStrandAction_chord_last, LinearMap.mulLeft_apply, map_mul,
        lastFree_ι]
      exact sub_self (lastChord k n j * lastFree k n a) ▸ zero_mem _
    | cast i =>
      induction q using Fin.lastCases with
      | last =>
        rw [lastStrandAction_chord_last, LinearMap.mulLeft_apply, map_mul, lastFree_ι]
        exact sub_self (lastChord k n i * lastFree k n a) ▸ zero_mem _
      | cast j =>
        have hij : i ≠ j := fun e => h (congrArg _ e)
        rw [lastStrandAction_chord_castSucc, ← addStrand_chord i j hij, chord_mul_lastFree,
          add_sub_cancel_right]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨Chord.mk i j hij, rfl⟩)
  | add x y hx hy =>
    rw [add_mul, map_add, LinearMap.add_apply, map_add, add_sub_add_comm]
    exact add_mem (hx a) (hy a)
  | mul x y hx hy =>
    have h := add_mem (Ideal.mul_mem_left _ x (hy a)) (hx (lastStrandAction k n y a))
    rw [mul_sub, sub_add_sub_cancel, ← mul_assoc] at h
    rwa [map_mul]

end

end Published2.CombedChordsSanity
