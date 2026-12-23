import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.LetterList
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.LoopCrossings
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Positivity

/-!
# Letters of crossings between labelled strands

A crossing between labels of loops and sites is a letter. After identifying labellings of the
positions with pairs of labellings of loops and sites, a product of crossings seen by the strands
is the product of their letters, and the trace over the loops of its entries in a product state is
the weighted trace of the compression.
-/

noncomputable section

open Matrix Finset PowerSeries
open scoped Kronecker

namespace Canon.LoopOperator

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- A two-slot operator does not depend on the order of its slots. -/
theorem twoSlot_comm {R : Type*} [CommRing R] {x y : σ} (h : x ≠ y)
    (M : Matrix (Bool × Bool) (Bool × Bool) R) :
    twoSlot R x y M = twoSlot R y x (M.submatrix Prod.swap Prod.swap) := by
  ext f g
  rw [twoSlot_apply h, twoSlot_apply h.symm]
  exact if_congr ⟨fun e r h1 h2 => e r h2 h1, fun e r h1 h2 => e r h2 h1⟩ rfl rfl

/-- A two-slot operator at renamed slots. -/
theorem twoSlot_submatrix {R : Type*} [CommRing R] (e : σ ≃ τ) {x y : σ} (h : x ≠ y)
    (M : Matrix (Bool × Bool) (Bool × Bool) R) :
    (twoSlot R x y M).submatrix (fun u : τ → Bool => u ∘ e) (fun u : τ → Bool => u ∘ e) =
      twoSlot R (e x) (e y) M := by
  ext f g
  rw [Matrix.submatrix_apply, twoSlot_apply h, twoSlot_apply (e.injective.ne h)]
  refine if_congr ⟨fun he r h1 h2 => ?_, fun he r h1 h2 => ?_⟩ rfl rfl
  · simpa using he (e.symm r) (fun q => h1 (by simp [← q])) (fun q => h2 (by simp [← q]))
  · exact he (e r) (e.injective.ne h1) (e.injective.ne h2)

/-- A two-slot operator over series, coefficient by coefficient. -/
theorem twoSlot_map_coeff {x y : σ} (h : x ≠ y)
    (M : Matrix (Bool × Bool) (Bool × Bool) ℂ⟦X⟧) (d : ℕ) :
    (twoSlot ℂ⟦X⟧ x y M).map (coeff d) = twoSlot ℂ x y (M.map (coeff d)) := by
  ext f g
  rw [Matrix.map_apply, twoSlot_apply h, twoSlot_apply h]
  split_ifs <;> simp

variable {k : ℕ}

/-- Labellings of loops and sites as pairs. -/
def joinLabels (k : ℕ) (σ : Type*) : LoopState k × (σ → Bool) ≃ (Fin k ⊕ σ → Bool) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm

omit [Fintype σ] [DecidableEq σ] in
/-- The value of joined labellings at a loop. -/
theorem joinLabels_inl (x : LoopState k × (σ → Bool)) (a : Fin k) :
    joinLabels k σ x (.inl a) = x.1 a := rfl

omit [Fintype σ] [DecidableEq σ] in
/-- The value of joined labellings at a site. -/
theorem joinLabels_inr (x : LoopState k × (σ → Bool)) (s : σ) :
    joinLabels k σ x (.inr s) = x.2 s := rfl

/-- A slot operator of a loop is a constant. -/
theorem submatrix_slotMap_inl (a : Fin k) (E : Matrix Bool Bool ℂ) :
    (slotMap ℂ (Sum.inl a : Fin k ⊕ σ) E).submatrix (joinLabels k σ) (joinLabels k σ) =
      constHom σ (slotHom a E) := by
  ext x y
  show _ = ((slotMap ℂ a E) ⊗ₖ (1 : Matrix (σ → Bool) (σ → Bool) ℂ)) x y
  simp only [Matrix.submatrix_apply, slotMap, Matrix.of_apply, update_eq_iff,
    Matrix.kroneckerMap_apply, Matrix.one_apply, joinLabels_inl, mul_ite, mul_one, mul_zero,
    ← ite_and]
  refine if_congr ⟨fun h => ⟨funext fun s => h (.inr s) (by simp), fun r hr =>
    h (.inl r) (by simpa using hr)⟩, fun h r hr => ?_⟩ rfl rfl
  rcases r with r | s
  · exact h.2 r (by simpa using hr)
  · exact congrFun h.1 s

/-- A slot operator of a site is that of the site. -/
theorem submatrix_slotMap_inr (s : σ) (E : Matrix Bool Bool ℂ) :
    (slotMap ℂ (Sum.inr s : Fin k ⊕ σ) E).submatrix (joinLabels k σ) (joinLabels k σ) =
      siteHom (LoopState k) s E := by
  ext x y
  show _ = ((1 : Matrix (LoopState k) (LoopState k) ℂ) ⊗ₖ slotMap ℂ s E) x y
  simp only [Matrix.submatrix_apply, slotMap, Matrix.of_apply, update_eq_iff,
    Matrix.kroneckerMap_apply, Matrix.one_apply, joinLabels_inr, ite_mul, one_mul, zero_mul,
    ← ite_and]
  refine if_congr ⟨fun h => ⟨funext fun a => h (.inl a) (by simp), fun r hr =>
    h (.inr r) (by simpa using hr)⟩, fun h r hr => ?_⟩ rfl rfl
  rcases r with a | r
  · exact congrFun h.1 a
  · exact h.2 r (by simpa using hr)

/-- A two-slot operator of a loop and a site is the operator of the pair. -/
theorem submatrix_twoSlot (a : Fin k) (s : σ) (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (twoSlot ℂ (Sum.inl a : Fin k ⊕ σ) (Sum.inr s) M).submatrix (joinLabels k σ) (joinLabels k σ) =
      pairOperator a s M := by
  simp only [twoSlot, pairOperator, Fintype.sum_bool, Matrix.submatrix_add,
    Matrix.submatrix_mul _ _ _ _ _ (joinLabels k σ).bijective, submatrix_slotMap_inl,
    submatrix_slotMap_inr, Pi.add_apply]
  rfl

/-- A two-slot operator of two loops is a constant. -/
theorem submatrix_twoSlot_inl (a b : Fin k) (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (twoSlot ℂ (Sum.inl a : Fin k ⊕ σ) (Sum.inl b) M).submatrix (joinLabels k σ) (joinLabels k σ) =
      constHom σ (twoSlot ℂ a b M) := by
  simp only [twoSlot, Fintype.sum_bool, Matrix.submatrix_add,
    Matrix.submatrix_mul _ _ _ _ _ (joinLabels k σ).bijective, submatrix_slotMap_inl,
    Pi.add_apply, map_add, map_mul]
  rfl

/-- The kinds of letters between a loop and a site: a sign, and whether the loop is on the
left. -/
def letterKind (x : Bool × Bool) : Matrix (Bool × Bool) (Bool × Bool) ℂ⟦X⟧ :=
  if x.2 then strandLetters seriesParameter x.1
  else (strandLetters seriesParameter x.1).submatrix Prod.swap Prod.swap

/-- A crossing of labels as a letter. -/
def crossingLetter : (Fin k ⊕ σ) × (Fin k ⊕ σ) × Bool → Letter k σ (Bool × Bool)
  | (.inl a, .inl b, o) => .inl (twoSlot ℂ⟦X⟧ a b (strandLetters seriesParameter o))
  | (.inl a, .inr s, o) => .inr (a, s, o, true)
  | (.inr s, .inl a, o) => .inr (a, s, o, false)
  | (.inr _, .inr _, _) => .inl 1

/-- A crossing of two labels, not both sites, is its letter. -/
theorem matrixSeries_twoSlot (x y : Fin k ⊕ σ) (o : Bool) (hxy : x ≠ y)
    (h : x.isLeft ∨ y.isLeft) :
    matrixSeries _ ℂ ((twoSlot ℂ⟦X⟧ x y (strandLetters seriesParameter o)).submatrix
      (joinLabels k σ) (joinLabels k σ)) = letterSeries letterKind (crossingLetter (x, y, o)) := by
  refine PowerSeries.ext fun d => ?_
  have e : coeff d (matrixSeries _ ℂ
      ((twoSlot ℂ⟦X⟧ x y (strandLetters seriesParameter o)).submatrix
        (joinLabels k σ) (joinLabels k σ))) =
      (twoSlot ℂ x y ((strandLetters seriesParameter o).map (coeff d))).submatrix
        (joinLabels k σ) (joinLabels k σ) := by
    rw [← twoSlot_map_coeff hxy]
    ext i j
    simp [coeff_matrixSeries]
  rw [e]
  rcases x with a | s <;> rcases y with b | t
  · rw [submatrix_twoSlot_inl, crossingLetter, coeff_letterSeries_inl,
      ← twoSlot_map_coeff (fun q => hxy (congrArg _ q))]
    refine congrArg _ ?_
    ext i j
    simp [coeff_matrixSeries]
  · rw [submatrix_twoSlot, crossingLetter, coeff_letterSeries_inr]
    rfl
  · rw [twoSlot_comm hxy, submatrix_twoSlot, crossingLetter, coeff_letterSeries_inr]
    rfl
  · simp at h

/-- The labellings of the positions as pairs of labellings of loops and strands. -/
def splitPositions (N k : ℕ) : LoopState k × (Fin N → Bool) ≃ (Fin (N + k) → Bool) :=
  (joinLabels k (Fin N)).trans ((slotEquiv N k).arrowCongr (Equiv.refl Bool)).symm

/-- The positions of joined labellings. -/
theorem splitPositions_apply {N : ℕ} (x : LoopState k × (Fin N → Bool)) (p : Fin (N + k)) :
    splitPositions N k x p = joinLabels k (Fin N) x (slotEquiv N k p) := rfl

/-- A two-slot operator at positions, on pairs of labellings. -/
theorem submatrix_splitPositions {R : Type*} [CommRing R] {N : ℕ} {x y : Fin (N + k)}
    (h : x ≠ y) (M : Matrix (Bool × Bool) (Bool × Bool) R) :
    (twoSlot R x y M).submatrix (splitPositions N k) (splitPositions N k) =
      (twoSlot R (slotEquiv N k x) (slotEquiv N k y) M).submatrix
        (joinLabels k (Fin N)) (joinLabels k (Fin N)) := by
  rw [← twoSlot_submatrix (slotEquiv N k) h, Matrix.submatrix_submatrix]
  rfl

/-- The trace over the loops, entry by entry. -/
theorem loopTrace_apply {R : Type*} [CommRing R] (A : Rˣ) {N : ℕ} :
    ∀ (k : ℕ) (M : Matrix (Fin (N + k) → Bool) (Fin (N + k) → Bool) R) (s t : Fin N → Bool),
      loopTrace A k M s t = ∑ a : LoopState k, positionWeight A k a *
        M (splitPositions N k (a, s)) (splitPositions N k (a, t))
  | 0, M, s, t => by
    have e : ∀ (a : LoopState 0) (u : Fin N → Bool), splitPositions N 0 (a, u) = u :=
      fun a u => funext fun p => by
      have hp : slotEquiv N 0 p = Sum.inr p := by
        rw [← (slotEquiv N 0).eq_symm_apply]
        ext
        simp [slotEquiv, finSumFinEquiv]
      rw [splitPositions_apply, hp]
      rfl
    rw [Fintype.sum_unique]
    show M s t = _
    simp only [positionWeight, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact (congrArg₂ M (e _ s) (e _ t)).symm
  | k + 1, M, s, t => by
    have e : ∀ (a : Bool) (b : LoopState k) (u : Fin N → Bool),
        (splitPositions N (k + 1) (Fin.cons a b, u) : Fin (N + k + 1) → Bool) =
          Fin.cons a (splitPositions N k (b, u)) := by
      intro a b u
      refine funext fun p => Fin.cases ?_ (fun q => ?_) p
      · rw [Fin.cons_zero]
        have hp : slotEquiv N (k + 1) (0 : Fin (N + k + 1)) = Sum.inl 0 := by
          rw [← (slotEquiv N (k + 1)).eq_symm_apply]
          ext
          simp [slotEquiv, finSumFinEquiv]
        exact (splitPositions_apply _ _).trans (by rw [hp]; rfl)
      · rw [Fin.cons_succ, splitPositions_apply]
        have hp : slotEquiv N (k + 1) q.succ = Sum.map Fin.succ id (slotEquiv N k q) := by
          obtain ⟨z, rfl⟩ := (slotEquiv N k).symm.surjective q
          rw [Equiv.apply_symm_apply, ← (slotEquiv N (k + 1)).eq_symm_apply]
          ext
          rcases z with z | z <;> simp [slotEquiv, finSumFinEquiv]
          omega
        refine (splitPositions_apply (N := N) (k := k + 1) (Fin.cons a b, u) q.succ).trans ?_
        rw [hp]
        refine Eq.trans ?_ (splitPositions_apply (b, u) q).symm
        rcases slotEquiv N k q with z | z
        · exact Fin.cons_succ (α := fun _ => Bool) a b z
        · rfl
    show loopTrace A k (firstTrace (n := N + k) A M) s t = _
    rw [loopTrace_apply A k, sum_cons, Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [firstTrace_apply, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [e, e]
    simp only [positionWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

end Canon.LoopOperator
