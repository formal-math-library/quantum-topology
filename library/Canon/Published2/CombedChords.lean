/-
The last strand of horizontal chord diagrams: adding it, removing it, and the action on the free
algebra of the chords that end on it.
-/
import Canon.Lemmas.ChordDiagram.HorizontalCombed

/-!
# The last strand of horizontal chord diagrams

Let `A_h(n)` be the algebra of horizontal chord diagrams on `n` strands
(`ChordDiagram.HorizontalAlgebra k n`), with the generators `u_ij`.  The chords that end on the last
of `n + 1` strands generate a free algebra in the `n` variables `x_i = u_(i,n+1)`, and the diagrams
without chords on the last strand act on it by derivations: `A_h(n + 1)` is put together from this
free algebra and `A_h(n)` as a semidirect product.

## Main definitions

* `Published2.CombedChords.addStrand k n`: the algebra map `A_h(n) → A_h(n + 1)` that adds a last
  strand without chords.
* `Published2.CombedChords.removeStrand k n`: the algebra map `A_h(n + 1) → A_h(n)` that removes the
  last strand.
* `Published2.CombedChords.chordDerivation k i j`: the derivation of the free algebra by which the
  chord `u_ij` acts.
* `Published2.CombedChords.lastStrandAction k n`: the action of `A_h(n + 1)` on the free algebra in
  which the chords on the last strand act by left multiplication.
-/

namespace Published2.CombedChords

open ChordDiagram HorizontalAlgebra

variable (k : Type*) [CommRing k] (n : ℕ)

/-- The algebra map `A_h(n) → A_h(n + 1)` that **adds a strand** without chords on the right of the
`n` strands of a horizontal chord diagram: the chord `u_ij` goes to the chord `u_ij`.

See more: cdm-vassiliev-book p.364
Convention: one strand is added at a time, where the source adds any number. -/
noncomputable def addStrand : HorizontalAlgebra k n →ₐ[k] HorizontalAlgebra k (n + 1) :=
  inclSucc k n

/-- The algebra map `A_h(n + 1) → A_h(n)` that **removes the last strand** of a horizontal chord
diagram: a diagram without chords on the last strand goes to the same diagram on the first `n`
strands, and a diagram with a chord on the last strand goes to zero.

See more: massuyeau-formal-descriptions-turaev p.33
Convention: the source states the map on the Drinfeld–Kohno Lie algebras, of which the algebras of horizontal chord diagrams are the universal enveloping algebras. -/
noncomputable def removeStrand : HorizontalAlgebra k (n + 1) →ₐ[k] HorizontalAlgebra k n :=
  restrict k Fin.castSucc (Fin.castSucc_injective n)

variable {n}

/-- The **derivation attached to the chord `u_ij`**: the derivation of the free associative algebra
in the variables `x_1, …, x_n` with `x_i ↦ [x_i, x_j]` and `x_j ↦ [x_j, x_i]` that vanishes on the
other variables.  It is the derivation `t^(i,j)` of the source.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.9
Convention: the derivation acts on the free associative algebra, the enveloping algebra of the free Lie algebra of the source; for `i = j` it is zero. -/
noncomputable def chordDerivation (i j : Fin n) :
    FreeAlgebra k (Fin n) →ₗ[k] FreeAlgebra k (Fin n) :=
  strandDerivation k i j

/-- The operator on the free algebra in `n` variables of the chord joining two of the `n + 1`
strands. -/
private noncomputable def operator (p q : Fin (n + 1)) : Module.End k (FreeAlgebra k (Fin n)) :=
  Fin.lastCases
    (Fin.lastCases 0 (fun j => LinearMap.mulLeft k (FreeAlgebra.ι k j)) q)
    (fun i => Fin.lastCases (LinearMap.mulLeft k (FreeAlgebra.ι k i))
      (fun j => chordDerivation k i j) q) p

variable {k}

private theorem operator_last (i : Fin n) :
    operator k i.castSucc (Fin.last n) = LinearMap.mulLeft k (FreeAlgebra.ι k i) := by
  rw [operator, Fin.lastCases_castSucc, Fin.lastCases_last]

private theorem operator_castSucc (i j : Fin n) :
    operator k i.castSucc j.castSucc = strandDerivation k i j := by
  rw [operator, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  rfl

private theorem operator_comm (p q : Fin (n + 1)) : operator k p q = operator k q p := by
  induction p using Fin.lastCases with
  | last =>
    induction q using Fin.lastCases with
    | last => rfl
    | cast j => rw [operator_last, operator, Fin.lastCases_last, Fin.lastCases_castSucc]
  | cast i =>
    induction q using Fin.lastCases with
    | last => rw [operator_last, operator, Fin.lastCases_last, Fin.lastCases_castSucc]
    | cast j => rw [operator_castSucc, operator_castSucc, strandDerivation_comm]

private theorem operator_mul_add {p q r : Fin (n + 1)} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    operator k p q * (operator k p r + operator k q r) =
      (operator k p r + operator k q r) * operator k p q := by
  refine LinearMap.ext fun w => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply]
  induction p using Fin.lastCases with
  | last =>
    induction q using Fin.lastCases with
    | last => exact absurd rfl hpq
    | cast j =>
      induction r using Fin.lastCases with
      | last => exact absurd rfl hpr
      | cast l =>
        rw [operator_comm (Fin.last n), operator_comm (Fin.last n), operator_last, operator_last,
          operator_castSucc]
        simp only [LinearMap.mulLeft_apply]
        rw [add_comm, ι_mul_strandDerivation_add, add_comm]
  | cast i =>
    induction q using Fin.lastCases with
    | last =>
      induction r using Fin.lastCases with
      | last => exact absurd rfl hqr
      | cast l =>
        rw [operator_comm (Fin.last n), operator_last, operator_last, operator_castSucc]
        simp only [LinearMap.mulLeft_apply]
        rw [ι_mul_strandDerivation_add]
    | cast j =>
      induction r using Fin.lastCases with
      | last =>
        rw [operator_last, operator_last, operator_castSucc]
        simp only [LinearMap.mulLeft_apply]
        rw [← add_mul, ← add_mul, strandDerivation_add_mul]
      | cast l =>
        rw [operator_castSucc, operator_castSucc, operator_castSucc]
        exact strandDerivation_comp_add (fun h => hpq (congrArg _ h)) (fun h => hpr (congrArg _ h))
          (fun h => hqr (congrArg _ h)) w

private theorem operator_mul_operator_last {i j l : Fin n} (hi : l ≠ i) (hj : l ≠ j) :
    operator k i.castSucc j.castSucc * operator k l.castSucc (Fin.last n) =
      operator k l.castSucc (Fin.last n) * operator k i.castSucc j.castSucc := by
  rw [operator_last, operator_castSucc]
  exact LinearMap.ext fun w => strandDerivation_ι_mul_of_ne hi hj w

private theorem operator_mul_comm {p q r s : Fin (n + 1)} (hpq : p ≠ q) (hrs : r ≠ s) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    operator k p q * operator k r s = operator k r s * operator k p q := by
  have hc {a b : Fin n} (h : a.castSucc ≠ b.castSucc) : a ≠ b := fun e => h (congrArg _ e)
  induction p using Fin.lastCases with
  | last =>
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hpq.symm
    obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 hpr.symm
    obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.2 hps.symm
    rw [operator_comm (Fin.last n)]
    exact (operator_mul_operator_last (hc hqr) (hc hqs)).symm
  | cast i =>
    induction q using Fin.lastCases with
    | last =>
      obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 hqr.symm
      obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.2 hqs.symm
      exact (operator_mul_operator_last (hc hpr) (hc hps)).symm
    | cast j =>
      induction r using Fin.lastCases with
      | last =>
        obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.2 hrs.symm
        rw [operator_comm (Fin.last n)]
        exact operator_mul_operator_last (hc hps).symm (hc hqs).symm
      | cast l =>
        induction s using Fin.lastCases with
        | last => exact operator_mul_operator_last (hc hpr).symm (hc hqr).symm
        | cast m =>
          rw [operator_castSucc, operator_castSucc]
          exact LinearMap.ext fun w => strandDerivation_comp_comm (hc hpr).symm (hc hqr).symm
            (hc hps).symm (hc hqs).symm w

variable (k n) in
/-- The **action of the chords on `n + 1` strands on the free algebra** in the variables
`x_1, …, x_n`, as a representation of `A_h(n + 1)`: the chord joining the strand `i` to the last
strand acts as the left multiplication by `x_i`, and a chord `u_ij` joining two of the first `n`
strands acts as the derivation `chordDerivation k i j`.  It comes from the decomposition of the
Drinfeld–Kohno Lie algebra on `n + 1` strands into the ideal generated by the chords on the last
strand, which is free on these chords, and the Lie algebra on `n` strands.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.10 -/
noncomputable def lastStrandAction :
    HorizontalAlgebra k (n + 1) →ₐ[k] Module.End k (FreeAlgebra k (Fin n)) :=
  liftFamily (operator k) operator_comm (fun _ _ _ => operator_mul_add)
    (fun _ _ _ _ => operator_mul_comm)

/-- The chord joining the strand `i` to the last strand acts as the left multiplication by `x_i`. -/
theorem lastStrandAction_chord_last (i : Fin n) (h : i.castSucc ≠ Fin.last n) :
    lastStrandAction k n (chord k i.castSucc (Fin.last n) h) =
      LinearMap.mulLeft k (FreeAlgebra.ι k i) :=
  (liftFamily_chord _ _ _ _ _ _ h).trans (operator_last i)

/-- A chord between the first `n` strands acts as the derivation attached to it. -/
theorem lastStrandAction_chord_castSucc (i j : Fin n) (h : i.castSucc ≠ j.castSucc) :
    lastStrandAction k n (chord k i.castSucc j.castSucc h) = chordDerivation k i j :=
  (liftFamily_chord _ _ _ _ _ _ h).trans (operator_castSucc i j)

end Published2.CombedChords
