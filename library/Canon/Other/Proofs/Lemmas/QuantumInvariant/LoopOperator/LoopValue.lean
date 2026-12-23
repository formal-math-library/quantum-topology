import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Bundles
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Labels
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.SiteSubsets

/-!
# The value of the loops in a product state of the strands

The weighted trace over the loops of the operator of the loop word is an operator on the strands.
Its expectation in a product state, one vector per hole, is a series in `h` that depends on the
numbers of strands; it is read off the compression of the product of the letters of the crossings.

## Main definitions

* `Canon.LoopOperator.loopValue`: that series.

## Main results

* `Canon.LoopOperator.sum_state_loopTrace`: it is the expectation of the traced operator;
* `Canon.LoopOperator.X_pow_dvd_sum_loopValue`: to a given order it obeys a recursion in
  the number of strands of each hole, the same for all sets of loops.
-/

noncomputable section

open Matrix Finset PowerSeries

namespace Canon.LoopOperator

/-- The two-letter operators of a crossing are one at `h = 0`. -/
theorem map_constantCoeff_letterKind (x : Bool × Bool) :
    (letterKind x).map constantCoeff = 1 := by
  have h0 : constantCoeff (↑seriesParameter⁻¹ : ℂ⟦X⟧) = -1 := by
    have h := congrArg constantCoeff seriesParameter.inv_mul
    rw [map_mul, coe_seriesParameter, map_add, map_neg, map_one, constantCoeff_X] at h
    linear_combination -h
  have hA : constantCoeff (seriesParameter : ℂ⟦X⟧) = -1 := by simp [coe_seriesParameter]
  rcases x with ⟨o, l⟩
  ext ⟨i, j⟩ ⟨a, b⟩
  cases o <;> cases l <;> cases i <;> cases j <;> cases a <;> cases b <;>
    simp [letterKind, strandLetters, crossingLetters, swapLetters, cupVector, Matrix.mul_apply,
      Fintype.sum_prod_type, h0, hA]

variable {g k : ℕ} (S : Fin k → Finset (Fin g)) {σ σ' : Type*} [Fintype σ] [DecidableEq σ]
  [Fintype σ'] [DecidableEq σ']

/-- The product of the letters of the crossings of given bundles. -/
def bundleProd (bundle : Fin g → List σ) :
    (Matrix (LoopState k × (σ → Bool)) (LoopState k × (σ → Bool)) ℂ)⟦X⟧ :=
  ((allCrossings S bundle).map fun x => letterSeries letterKind (crossingLetter x)).prod

/-- The weighted trace over the loops of the compression by the vectors of the strands. -/
def bundleValue (v : σ → Bool → ℂ) (bundle : Fin g → List σ) : ℂ⟦X⟧ :=
  ∑ a : LoopState k, positionWeight seriesParameter k a *
    PowerSeries.mk fun d => compress v (coeff d (bundleProd S bundle)) a a

/-- The value of the loops with `n e` strands at the hole `e`, all in the state `v e`. -/
def loopValue (v : Fin g → Bool → ℂ) (n : Fin g → ℕ) : ℂ⟦X⟧ :=
  bundleValue S (fun x : BundleStrand n => v x.1) (bundleList n)

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] in
/-- A crossing of renamed strands is the renamed letter. -/
theorem crossingLetter_map (f : σ' → σ) (x : (Fin k ⊕ σ') × (Fin k ⊕ σ') × Bool) :
    crossingLetter (x.1.map id f, x.2.1.map id f, x.2.2) = (crossingLetter x).relabel f := by
  rcases x with ⟨a | s, b | t, o⟩ <;> rfl

/-- The value does not depend on the names of the strands. -/
theorem bundleValue_map {v : σ → Bool → ℂ} (hv : ∀ s, star (v s) ⬝ᵥ v s = 1) {f : σ' → σ}
    (hf : f.Injective) (bundle : Fin g → List σ') :
    bundleValue S v (fun e => (bundle e).map f) = bundleValue S (v ∘ f) bundle := by
  refine sum_congr rfl fun a _ => congrArg _ (PowerSeries.ext fun d => ?_)
  simp only [coeff_mk, bundleProd, allCrossings_map, List.map_map, Function.comp_def,
    crossingLetter_map]
  have h := compress_prod_relabel (v := v) (f := f) hv hf letterKind
    ((allCrossings S bundle).map crossingLetter) d
  simp only [List.map_map, Function.comp_def] at h
  rw [h]

/-- Bundles among the strands of `n` have the value of the numbers of their members. -/
theorem bundleValue_filter {v : Fin g → Bool → ℂ} (hv : ∀ e, star (v e) ⬝ᵥ v e = 1)
    (n n' : Fin g → ℕ) (keep : BundleStrand n → Bool)
    (hn : ∀ e, ((bundleList n e).filter keep).length = n' e) :
    bundleValue S (fun x : BundleStrand n => v x.1) (fun e => (bundleList n e).filter keep) =
      loopValue S v n' := by
  have hfst : ∀ e, ∀ x ∈ (bundleList n e).filter keep, x.1 = e := fun e x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hx).1
    rfl
  set f : BundleStrand n' → BundleStrand n := fun x =>
    ((bundleList n x.1).filter keep)[(x.2 : ℕ)]'((hn x.1).symm ▸ x.2.2) with hfdef
  have hf1 : ∀ x, (f x).1 = x.1 := fun x => hfst _ _ (List.getElem_mem _)
  have hf : f.Injective := by
    rintro ⟨e, i⟩ ⟨e', i'⟩ he
    obtain rfl : e = e' := by
      have := congrArg Sigma.fst he
      rwa [hf1, hf1] at this
    have hd : ((bundleList n e).filter keep).Nodup :=
      ((List.nodup_finRange _).map fun a b h => by simpa using h).filter _
    have : (i : ℕ) = i' := hd.getElem_inj_iff.1 he
    rw [Fin.ext this]
  have hb : (fun e => (bundleList n e).filter keep) = fun e => (bundleList n' e).map f := by
    refine funext fun e => List.ext_getElem
      (by rw [hn, List.length_map, bundleList, List.length_map, List.length_finRange])
      fun i h h' => ?_
    simp [bundleList, hfdef]
  rw [hb, bundleValue_map S (fun x => hv _) hf, loopValue]
  exact congrArg (bundleValue S · _) (funext fun x => congrArg v (hf1 x))

/-- The hole number of a strand label, among the strands of the hole `e`. -/
def strandInHole {n : Fin g → ℕ} (e : Fin g) : Fin k ⊕ BundleStrand n → Option (Fin (n e))
  | .inl _ => none
  | .inr x => if h : x.1 = e then some (Fin.cast (congrArg n h) x.2) else none

/-- The numbers `n` with `m` at the hole `e`. -/
def withStrands (n : Fin g → ℕ) (e : Fin g) (m : ℕ) : Fin g → ℕ := Function.update n e m

/-- To order `d`, the alternating sum of the values over the numbers of strands kept among more
than `d` chosen ones of a hole is zero. -/
theorem X_pow_dvd_sum_loopValue (n : Fin g → ℕ) (e : Fin g) (U : Finset (Fin (n e))) (d : ℕ)
    (hd : d < U.card)
    {v : Fin g → Bool → ℂ} (hv : ∀ i, star (v i) ⬝ᵥ v i = 1) :
    PowerSeries.X ^ (d + 1) ∣ ∑ V ∈ U.powerset,
      (-1 : ℂ⟦X⟧) ^ (U.card - V.card) *
        loopValue S v (withStrands n e (n e - U.card + V.card)) := by
  classical
  set w : BundleStrand n → Bool → ℂ := fun x => v x.1
  let tag : (Fin k ⊕ BundleStrand n) × (Fin k ⊕ BundleStrand n) × Bool → Option (Fin (n e)) :=
    fun x => (strandInHole e x.1).or (strandInHole e x.2.1)
  let G : (Fin k ⊕ BundleStrand n) × (Fin k ⊕ BundleStrand n) × Bool → _ :=
    fun x => letterSeries letterKind (crossingLetter x)
  have hG : ∀ x, tag x ≠ none → constantCoeff (G x) = 1 := by
    rintro ⟨a | s, b | t, o⟩ h
    · simp [tag, strandInHole] at h
    all_goals
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp only [G, crossingLetter, coeff_letterSeries_inr, coeff_letterSeries_inl,
        coeff_zero_eq_constantCoeff, map_constantCoeff_letterKind, pairOperator_one]
    simp
  have hkeep : ∀ V : Finset (Fin (n e)),
      keepProd G tag U V (allCrossings S (bundleList n)) = bundleProd S
        fun i => (bundleList n i).filter fun x => match strandInHole (k := k) e (.inr x) with
          | none => true
          | some t => decide (t ∉ U ∨ t ∈ V) := fun V => by
    rw [bundleProd, allCrossings_filter, keepProd, keepCrossings]
    refine congrArg (fun l : List _ => (l.map G).prod) (List.filter_congr fun x hx => ?_)
    have hl := isLeft_of_mem_allCrossings S _ x hx
    obtain ⟨a | s, b | t, o⟩ := x
    · rfl
    · have e0 : strandInHole (n := n) e (.inl a : Fin k ⊕ BundleStrand n) = none := rfl
      simp only [tag, e0, Option.none_or, Sum.elim_inl, Sum.elim_inr, Bool.true_and]
      rcases strandInHole (k := k) e (.inr t) <;> simp
    · have e0 : strandInHole (n := n) e (.inl b : Fin k ⊕ BundleStrand n) = none := rfl
      simp only [tag, e0, Option.or_none, Sum.elim_inl, Sum.elim_inr, Bool.and_true]
      rcases strandInHole (k := k) e (.inr s) <;> simp
    · simp at hl
  have hval : ∀ V ∈ U.powerset,
      bundleValue S w (fun i => (bundleList n i).filter fun x =>
        match strandInHole (k := k) e (.inr x) with
          | none => true
          | some t => decide (t ∉ U ∨ t ∈ V)) =
        loopValue S v (withStrands n e (n e - U.card + V.card)) := fun V hV => by
    refine bundleValue_filter S hv n _ _ fun i => ?_
    rw [bundleList, List.filter_map, List.length_map]
    by_cases hi : i = e
    · subst hi
      simp only [withStrands, Function.update_self, Function.comp_def, strandInHole, dif_pos,
        Fin.cast_refl, id_eq]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      have hdisj : Disjoint Uᶜ V :=
        Finset.disjoint_left.2 fun t h1 h2 => mem_compl.1 h1 (mem_powerset.1 hV h2)
      rw [show n i - U.card = Uᶜ.card by rw [Finset.card_compl, Fintype.card_fin],
        ← card_union_of_disjoint hdisj]
      congr 1
      ext t
      simp
    · simp [withStrands, Function.comp_def, strandInHole, hi]
  rw [Finset.sum_congr rfl fun V hV => congrArg _ (hval V hV).symm]
  simp only [bundleValue, mul_sum]
  rw [Finset.sum_comm]
  refine dvd_sum fun a _ => ?_
  simp only [mul_left_comm ((-1 : ℂ⟦X⟧) ^ _)]
  rw [← mul_sum]
  refine dvd_mul_of_dvd_right (X_pow_dvd_iff.2 fun c hc => ?_) _
  have h := congrArg (fun x => compress w x a a) (coeff_alternatingProd G tag hG
    (allCrossings S (bundleList n)) U c (lt_of_lt_of_le hc hd))
  simp only [alternatingProd, map_sum, map_zsmul, hkeep] at h
  have hC : ∀ j : ℕ, (-1 : ℂ⟦X⟧) ^ j = C ((-1 : ℂ) ^ j) := fun j => by simp
  simp only [hC, map_sum, coeff_C_mul, coeff_mk]
  simp only [compress, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sum_apply, Matrix.smul_apply] at h
  simpa [zsmul_eq_mul, compress] using h

omit [Fintype σ'] [DecidableEq σ'] in
/-- The entries of the compression. -/
theorem compress_apply {κ : Type*} [Fintype κ] [DecidableEq κ] (v : σ → Bool → ℂ)
    (x : Matrix (κ × (σ → Bool)) (κ × (σ → Bool)) ℂ) (a b : κ) :
    compress v x a b = ∑ s : σ → Bool, ∑ t : σ → Bool,
      star (∏ q, v q (s q)) * (∏ q, v q (t q)) * x (a, s) (b, t) := by
  simp only [compress, Matrix.mul_apply, Fintype.sum_prod_type, appendState,
    Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_zero, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', mem_univ, if_true]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

/-- A submatrix along a bijection respects products of lists. -/
theorem submatrix_list_prod {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (f : κ ≃ ι) : ∀ l : List (Matrix ι ι R),
    l.prod.submatrix f f = (l.map fun M => M.submatrix f f).prod
  | [] => by simp
  | M :: l => by
    simp [Matrix.submatrix_mul _ _ _ _ _ f.bijective, submatrix_list_prod f l]

/-- The strands of a crossing differ. -/
theorem ne_of_mem_strandCrossings {m : ℕ} : ∀ (π : Equiv.Perm (Fin m)) (w : List (ℕ × Bool)),
    ∀ q ∈ strandCrossings π w, q.1 ≠ q.2.1
  | _, [] => by simp [strandCrossings]
  | π, (p, o) :: w => by
    intro q hq
    by_cases h : p + 1 < m
    · simp only [strandCrossings, dif_pos h, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact π.injective.ne (by simp)
      · exact ne_of_mem_strandCrossings _ w q hq
    · simp only [strandCrossings, dif_neg h] at hq
      exact ne_of_mem_strandCrossings π w q hq

/-- The loop word has an even number of letters. -/
theorem even_length_loopLevels (n : Fin g → ℕ) : Even (loopLevels S n).length := by
  rw [loopLevels]
  generalize List.finRange g = es
  induction es with
  | nil => simp
  | cons e es ih =>
  rw [List.flatMap_cons, List.length_append]
  refine Even.add ?_ ih
  simp only [holeLevels, List.length_append, List.length_flatMap, riseLevels, passLevels,
    returnLevels, List.length_map, List.length_reverse, List.length_range, List.map_reverse,
    List.sum_reverse, List.map_const', List.sum_replicate, smul_eq_mul]
  refine ⟨((outerLoops S e).map fun a => loopsPassed S e a + strandsBefore n e).sum +
    n e * (outerLoops S e).length, ?_⟩
  generalize outerLoops S e = l
  rw [List.sum_map_add (f := fun a => loopsPassed S e a + strandsBefore n e) (g := fun _ => n e)]
  simp [List.map_const', List.sum_replicate]
  ring

/-- The expectation of the weighted trace over the loops is the value of the loops. -/
theorem sum_state_loopTrace (v : Fin g → Bool → ℂ) (hv : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (n : Fin g → ℕ) (d : ℕ) :
    ∑ s : Fin (∑ i, n i) → Bool, ∑ t : Fin (∑ i, n i) → Bool,
      star (∏ q, v ((strandNumber n).symm q).1 (s q)) * (∏ q, v ((strandNumber n).symm q).1 (t q)) *
        coeff d (loopTrace seriesParameter k (levelProd seriesParameter ((∑ i, n i) + k)
          (revLevels ((∑ i, n i) + k) (loopLevels S n))) s t) =
      coeff d (loopValue S v n) := by
  set N := ∑ i, n i
  set w := revLevels (N + k) (loopLevels S n)
  have hw : ∀ x ∈ w, x.1 + 1 < N + k := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    have := lt_of_mem_loopLevels S n hl
    simp only
    omega
  have hprod : levelProd seriesParameter (N + k) w = ((strandCrossings 1 w).map fun x =>
      twoSlot ℂ⟦X⟧ x.1 x.2.1 (strandLetters seriesParameter x.2.2)).prod := by
    have h := renameOp_mul_prod_crossingAt (R := ℂ⟦X⟧) seriesParameter 1 w hw
    rw [renameOp_one, one_mul, (strandCrossings_loopLevels S n).2, renameOp_one, mul_one,
      Even.neg_one_pow (by simpa [w, revLevels] using even_length_loopLevels S n), one_smul] at h
    exact h
  set Z := (levelProd seriesParameter (N + k) w).submatrix (splitPositions N k) (splitPositions N k)
  have hZ : matrixSeries _ ℂ Z = bundleProd S fun i => (bundleList n i).map (strandNumber n) := by
    rw [show Z = _ from congrArg (fun M : Matrix _ _ ℂ⟦X⟧ => M.submatrix _ _) hprod,
      submatrix_list_prod, map_list_prod, bundleProd, allCrossings_map,
      ← strandCrossings_loopLevels_bundles S n]
    simp only [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
    have hne := ne_of_mem_strandCrossings _ _ q hq
    have hl : (slotEquiv N k q.1).isLeft ∨ (slotEquiv N k q.2.1).isLeft := by
      have hmem : (slotEquiv N k q.1, slotEquiv N k q.2.1, q.2.2) ∈
          allCrossings S fun i => (bundleList n i).map (strandNumber n) := by
        rw [allCrossings_map, ← strandCrossings_loopLevels_bundles S n]
        exact List.mem_map_of_mem hq
      exact isLeft_of_mem_allCrossings S _ _ hmem
    simp only [Function.comp_apply]
    rw [submatrix_splitPositions hne]
    exact matrixSeries_twoSlot _ _ _ ((slotEquiv N k).injective.ne hne) hl
  have hloop : loopValue S v n = bundleValue S (fun q => v ((strandNumber n).symm q).1)
      fun i => (bundleList n i).map (strandNumber n) := by
    rw [bundleValue_map S (fun q => hv _) (strandNumber n).injective, loopValue]
    simp [Function.comp_def]
  rw [hloop, bundleValue, ← hZ, map_sum]
  simp only [loopTrace_apply, map_sum, Finset.mul_sum, coeff_mul, coeff_mk, compress_apply, Z]
  rw [Finset.sum_comm_cycle]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm_cycle]
  refine sum_congr rfl fun p _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  erw [coeff_matrixSeries]
  rw [Matrix.submatrix_apply]
  exact mul_left_comm _ _ _

end Canon.LoopOperator
