import Canon.Other.Proofs.Lemmas.KnotPolynomial.ClosureTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.CupCapAlgebra
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Strands

/-!
# The bracket matrix of a word on reversed positions

With the positions reversed, the matrix of a word in the bracket's vertex model is the product of
the crossings of neighbouring positions in the cup-cap algebra. The weighted trace of a closure
then passes through the weighted traces over the first `k` positions, which give an element of
the cup-cap algebra of the remaining ones.
-/

noncomputable section

open Matrix Finset

namespace Canon.LoopOperator

variable {R : Type*} [CommRing R] (A : Rˣ) {N n : ℕ}

/-- The letters of a word with the positions reversed. -/
def revLevels (n : ℕ) (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  w.map fun l => (n - 2 - l.1, l.2)

/-- The product of the crossings of a word. -/
def levelProd (n : ℕ) (w : List (ℕ × Bool)) : Matrix (Fin n → Bool) (Fin n → Bool) R :=
  (w.map fun x => crossingAt A n x.1 x.2).prod

/-- The product of the crossings of a concatenation. -/
theorem levelProd_append (v w : List (ℕ × Bool)) :
    levelProd A n (v ++ w) = levelProd A n v * levelProd A n w := by
  simp [levelProd]

/-- The letters of the positions in reverse order. -/
def revLabels (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)

/-- The value of reversed letters. -/
theorem revLabels_apply (t : Fin n → Bool) (q : Fin n) : revLabels n t q = t q.rev := by
  simp [revLabels, Equiv.arrowCongr]

/-- The vertex weights of a crossing, read from right to left, are the crossing of two letters. -/
theorem crossingLetters_eq_crossingWeight (o : Bool) (a b a' b' : Bool) :
    crossingLetters A o (a, b) (a', b') =
      if o then QHolonomicity.crossingWeight A o a b b' a'
      else QHolonomicity.crossingWeight A o b a a' b' := by
  have h := A.mul_inv
  cases o <;> cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [crossingLetters, QHolonomicity.crossingWeight, cupVector] <;> grind

/-- A letter's matrix is the crossing at the reversed position. -/
theorem reindex_letterMatrix (i : Fin (n - 1)) (o : Bool) :
    (MelvinMorton.letterMatrix (n := n) (QHolonomicity.crossingWeight A) (i, o)).submatrix
      (revLabels n) (revLabels n) = crossingAt A n (n - 2 - i) o := by
  have hi := i.isLt
  have hp : n - 2 - (i : ℕ) + 1 < n := by omega
  rw [crossingAt, dif_pos hp]
  have hl : (BraidGroup.left i).rev = (⟨n - 2 - (i : ℕ) + 1, hp⟩ : Fin n) := by
    ext; simp [BraidGroup.left, Fin.val_rev]; omega
  have hr : (BraidGroup.right i).rev = (⟨n - 2 - (i : ℕ), by omega⟩ : Fin n) := by
    ext; simp [BraidGroup.right, Fin.val_rev]; omega
  ext s t
  rw [twoSlot_apply (by simp), crossingLetters_eq_crossingWeight]
  simp only [Matrix.submatrix_apply, MelvinMorton.letterMatrix, Matrix.of_apply, revLabels_apply,
    hl, hr]
  have key : (∀ p, p ≠ BraidGroup.left i → p ≠ BraidGroup.right i → t p.rev = s p.rev) ↔
      ∀ r : Fin n, r ≠ ⟨n - 2 - i, by omega⟩ → r ≠ ⟨n - 2 - i + 1, hp⟩ → s r = t r := by
    refine ⟨fun h r hx hy => ?_, fun h p hx hy => ?_⟩
    swap
    · exact (h p.rev (fun e => hy (Fin.rev_injective (e.trans hr.symm)))
        (fun e => hx (Fin.rev_injective (e.trans hl.symm)))).symm
    · have := h r.rev (fun e => hy (by rw [← hl, ← e, Fin.rev_rev]))
        (fun e => hx (by rw [← hr, ← e, Fin.rev_rev]))
      simpa using this.symm
  simp only [key]
  convert rfl

/-- The bracket matrix of a word, with the positions reversed. -/
theorem reindex_bracketMatrix : ∀ (w : BraidWord n),
    (ClosureTrace.bracketMatrix A w).submatrix (revLabels n) (revLabels n) =
      levelProd A n (revLevels n (w.map (Prod.map Fin.val id)))
  | [] => by
    simp [ClosureTrace.bracketMatrix, MelvinMorton.wordMatrix, levelProd, revLevels]
  | (i, o) :: w => by
    have ih := reindex_bracketMatrix w
    simp only [ClosureTrace.bracketMatrix, MelvinMorton.wordMatrix, List.map_cons,
      List.prod_cons] at ih ⊢
    rw [Matrix.submatrix_mul _ _ _ _ _ (revLabels n).bijective, ih, reindex_letterMatrix]
    rfl

/-- The weighted trace of a closure on reversed positions. -/
theorem axisTrace_bracketMatrix (w : BraidWord n) :
    ClosureTrace.axisTrace A (ClosureTrace.bracketMatrix A w) =
      (diagonal (positionWeight A n) *
        levelProd A n (revLevels n (w.map (Prod.map Fin.val id)))).trace := by
  rw [← reindex_bracketMatrix, ClosureTrace.axisTrace, Matrix.trace,
    ← (revLabels n).sum_comp]
  refine sum_congr rfl fun t _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.submatrix_apply]
  refine congrArg (· * _) ?_
  rw [positionWeight, ← Equiv.prod_comp Fin.revPerm]
  refine prod_congr rfl fun q _ => ?_
  rw [revLabels_apply, Fin.revPerm_apply, Fin.rev_rev]
  cases t q <;>
    simp [QHolonomicity.Loops.turnWeight, traceWeight, inv_neg, ← inv_pow]

/-- The first crossing is in the cup-cap algebra. -/
theorem crossingAt_zero (n : ℕ) (o : Bool) : crossingAt A (n + 2) 0 o =
    ((if o then A else A⁻¹ : Rˣ) : R) • 1 -
      ((if o then A⁻¹ else A : Rˣ) : R) • cupCap A n := by
  rw [crossingAt, dif_pos (by omega)]
  refine ext_cons₂ fun a a' b b' s t => ?_
  rw [twoSlot_apply (by simp)]
  have hr : (∀ r : Fin (n + 2), r ≠ ⟨0, by omega⟩ → r ≠ ⟨0 + 1, by omega⟩ →
      (Fin.cons a (Fin.cons a' s) : Fin (n + 2) → Bool) r =
        (Fin.cons b (Fin.cons b' t) : Fin (n + 2) → Bool) r) ↔
      s = t := by
    refine ⟨fun h => funext fun j => ?_, fun h r h0 h1 => ?_⟩
    · simpa using h j.succ.succ (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
    · subst h
      obtain ⟨r, rfl⟩ : ∃ j : Fin (n + 1), r = j.succ :=
        ⟨r.pred (fun e => h0 (e.trans rfl)), (Fin.succ_pred _ _).symm⟩
      obtain ⟨r, rfl⟩ : ∃ j : Fin n, r = j.succ :=
        ⟨r.pred (fun e => h1 (by rw [e]; rfl)), (Fin.succ_pred _ _).symm⟩
      simp
  simp only [hr]
  simp only [crossingLetters, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, cupCap_cons,
    smul_eq_mul, show (⟨0, by omega⟩ : Fin (n + 2)) = 0 from rfl,
    show (⟨0 + 1, by omega⟩ : Fin (n + 2)) = Fin.succ 0 from rfl, Fin.cons_succ, Fin.cons_zero]
  by_cases h : s = t
  · simp [h, Matrix.one_apply, Fin.cons_inj]
  · simp [h, Fin.cons_inj]

/-- A crossing shifted to the right is the next crossing. -/
theorem shiftRight_crossingAt {n p : ℕ} (hp : p + 1 < n) (o : Bool) :
    shiftRight (crossingAt A n p o) = crossingAt A (n + 1) (p + 1) o := by
  rw [crossingAt, dif_pos hp, crossingAt, dif_pos (by omega)]
  refine ext_cons fun a b s t => ?_
  rw [shiftRight_cons, twoSlot_apply (by simp), twoSlot_apply (by simp)]
  simp only [show (⟨p + 1, by omega⟩ : Fin (n + 1)) = Fin.succ ⟨p, by omega⟩ from rfl,
    show (⟨p + 1 + 1, by omega⟩ : Fin (n + 1)) = Fin.succ ⟨p + 1, hp⟩ from rfl, Fin.cons_succ,
    ← ite_and]
  have key : (∀ r : Fin (n + 1), r ≠ Fin.succ ⟨p, by omega⟩ → r ≠ Fin.succ ⟨p + 1, hp⟩ →
      (Fin.cons a s : Fin (n + 1) → Bool) r = (Fin.cons b t : Fin (n + 1) → Bool) r) ↔
      a = b ∧ ∀ r : Fin n, r ≠ ⟨p, by omega⟩ → r ≠ ⟨p + 1, hp⟩ → s r = t r := by
    refine ⟨fun e => ⟨?_, fun r h1 h2 => ?_⟩, fun e r h1 h2 => ?_⟩
    · simpa using e 0 (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
    · simpa using e r.succ (fun q => h1 (Fin.succ_injective _ q))
        (fun q => h2 (Fin.succ_injective _ q))
    · refine Fin.cases ?_ (fun j => ?_) r h1 h2
      · intro _ _; simpa using e.1
      · intro g1 g2
        simpa using e.2 j (fun q => g1 (by rw [q])) (fun q => g2 (by rw [q]))
  simp only [key]
  convert rfl

/-- Every crossing is in the cup-cap algebra. -/
theorem crossingAt_mem : ∀ (n p : ℕ) (o : Bool), crossingAt A n p o ∈ cupCapAlgebra A n
  | 0, p, o => by rw [crossingAt, dif_neg (by omega)]; exact one_mem _
  | 1, p, o => by rw [crossingAt, dif_neg (by omega)]; exact one_mem _
  | n + 2, 0, o => by
    rw [crossingAt_zero]
    exact sub_mem (Subalgebra.smul_mem _ (one_mem _) _) (Subalgebra.smul_mem _ (cupCap_mem A n) _)
  | n + 2, p + 1, o => by
    by_cases h : p + 1 < n + 1
    · rw [← shiftRight_crossingAt A h]
      exact shiftRight_mem A (crossingAt_mem (n + 1) p o)
    · rw [crossingAt, dif_neg (by omega)]; exact one_mem _

/-- The product of a word is in the cup-cap algebra. -/
theorem levelProd_mem (n : ℕ) (w : List (ℕ × Bool)) : levelProd A n w ∈ cupCapAlgebra A n :=
  Subalgebra.list_prod_mem _ fun x hx => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    exact crossingAt_mem A n l.1 l.2

/-- Each square of a crossing in the sense of the algebra is that of a positive crossing at some
level. -/
theorem exists_of_mem_crossingSquares : ∀ n, ∀ x ∈ crossingSquares A n,
    ∃ p, p + 1 < n ∧ x = crossingAt A n p true * crossingAt A n p true
  | 0, x, hx => hx.elim
  | 1, x, hx => hx.elim
  | n + 2, x, hx => by
    rcases hx with ⟨y, hy, rfl⟩ | rfl
    · obtain ⟨p, hp, rfl⟩ := exists_of_mem_crossingSquares (n + 1) y hy
      exact ⟨p + 1, by omega, by rw [map_mul, shiftRight_crossingAt A hp]⟩
    · exact ⟨0, by omega, by rw [crossingAt_zero]; rfl⟩

/-- The word of the squares of positive crossings at some levels. -/
def squareLevels (l : List ℕ) : List (ℕ × Bool) := l.flatMap fun p => [(p, true), (p, true)]

/-- The products of squares are the products of square words. -/
theorem exists_levelProd_squareLevels {n : ℕ} {P : Matrix (Fin n → Bool) (Fin n → Bool) R}
    (hP : P ∈ Submonoid.closure (crossingSquares A n)) :
    ∃ l : List ℕ, (∀ p ∈ l, p + 1 < n) ∧ P = levelProd A n (squareLevels l) := by
  induction hP using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := exists_of_mem_crossingSquares A n x hx
    exact ⟨[p], by simpa using hp, by simp [squareLevels, levelProd]⟩
  | one => exact ⟨[], by simp, by simp [squareLevels, levelProd]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨l', hl', rfl⟩ := hy
    exact ⟨l ++ l', fun p hp => (List.mem_append.1 hp).elim (hl p) (hl' p), by
      rw [squareLevels, squareLevels, squareLevels, List.flatMap_append, levelProd_append]⟩

/-- The weighted trace over the first `k` positions. -/
def loopTrace : ∀ k : ℕ, Matrix (Fin (N + k) → Bool) (Fin (N + k) → Bool) R →ₗ[R]
    Matrix (Fin N → Bool) (Fin N → Bool) R
  | 0 => LinearMap.id
  | k + 1 => (loopTrace k).comp (firstTrace (n := N + k) A)

/-- A matrix on the last positions, seen among all. -/
def shiftBy : ∀ k : ℕ, Matrix (Fin N → Bool) (Fin N → Bool) R →
    Matrix (Fin (N + k) → Bool) (Fin (N + k) → Bool) R
  | 0, M => M
  | k + 1, M => shiftRight (n := N + k) (shiftBy k M)

/-- The trace over the first positions keeps the cup-cap algebra. -/
theorem loopTrace_mem : ∀ k, ∀ Y ∈ cupCapAlgebra A (N + k),
    loopTrace A k Y ∈ cupCapAlgebra A N
  | 0, _, hY => hY
  | k + 1, Y, hY => loopTrace_mem k _ (firstTrace_mem A (N + k) Y hY)

/-- The weighted trace is that of the trace over the first position. -/
theorem trace_diagonal_mul_firstTrace (n : ℕ)
    (M : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) R) :
    (diagonal (positionWeight A (n + 1)) * M).trace =
      (diagonal (positionWeight A n) * firstTrace A M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, firstTrace_apply, mul_sum,
    sum_cons]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => ?_
  simp only [positionWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- The weighted trace against a matrix on the last positions passes to the trace over the
first. -/
theorem trace_diagonal_mul_loopTrace (P : Matrix (Fin N → Bool) (Fin N → Bool) R) :
    ∀ (k : ℕ) (M : Matrix (Fin (N + k) → Bool) (Fin (N + k) → Bool) R),
      (diagonal (positionWeight A (N + k)) * (M * shiftBy k P)).trace =
        (diagonal (positionWeight A N) * (loopTrace A k M * P)).trace
  | 0, _ => rfl
  | k + 1, M => by
    refine (trace_diagonal_mul_firstTrace A (N + k) _).trans ?_
    have e : firstTrace A (M * shiftRight (n := N + k) (shiftBy k P)) =
        firstTrace A M * shiftBy k P := by
      simpa using firstTrace_shiftRight_mul_mul A 1 (shiftBy k P) M
    exact (congrArg (fun x => (diagonal (positionWeight A (N + k)) * x).trace) e).trans
      (trace_diagonal_mul_loopTrace P k (firstTrace A M))

/-- A word on the last positions. -/
theorem shiftBy_levelProd : ∀ (k : ℕ) (w : List (ℕ × Bool)), (∀ x ∈ w, x.1 + 1 < N) →
    shiftBy k (levelProd A N w) = levelProd A (N + k) (w.map fun x => (x.1 + k, x.2))
  | 0, w, _ => by simp [shiftBy]
  | k + 1, w, hw => by
    rw [shiftBy, shiftBy_levelProd k w hw]
    simp only [levelProd, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun x hx => ?_)
    exact shiftRight_crossingAt A (by have := hw x hx; show x.1 + k + 1 < N + k; omega) x.2

/-- The squares of crossings between strands, as letters counted from outside. -/
def outerSquares (N : ℕ) (l : List ℕ) : List (ℕ × Bool) :=
  squareLevels (l.map fun p => N - 2 - p)

/-- The weighted trace of a closure with squares among the last positions is that of the trace
over the loops times the squares. -/
theorem axisTrace_bracketMatrix_squares {k : ℕ} (w : BraidWord (N + k)) (l : List ℕ)
    (hl : ∀ p ∈ l, p + 1 < N) (b : BraidWord (N + k))
    (hb : b.map (Prod.map Fin.val id) = outerSquares N l) :
    ClosureTrace.axisTrace A (ClosureTrace.bracketMatrix A (w ++ b)) =
      (diagonal (positionWeight A N) * (loopTrace A k
        (levelProd A (N + k) (revLevels (N + k) (w.map (Prod.map Fin.val id)))) *
          levelProd A N (squareLevels l))).trace := by
  have hsq : ∀ x ∈ squareLevels l, x.1 + 1 < N := fun x hx => by
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
    simp at hx
    subst hx
    exact hl p hp
  rw [axisTrace_bracketMatrix, List.map_append, revLevels, List.map_append, levelProd_append,
    ← trace_diagonal_mul_loopTrace, shiftBy_levelProd A k _ hsq, hb]
  congr 4
  simp only [outerSquares, squareLevels, List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun p hp => ?_
  have := hl p hp
  simp only [List.map_cons, List.map_nil, show N + k - 2 - (N - 2 - p) = p + k by omega]

end Canon.LoopOperator
