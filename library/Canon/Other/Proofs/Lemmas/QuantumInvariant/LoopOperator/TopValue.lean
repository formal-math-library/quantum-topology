import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.LoopValue
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The leading part of the value of the loops

With `K e * m` strands at the hole `e`, the value of the loops has as leading part a product over
the loops of traces: a loop picks up at each hole that it passes beyond the exponentials of the
first-order means of the crossings with the strands.

## Main definitions

* `Canon.LoopOperator.holeExp`: what a loop picks up at a hole.

## Main results

* `Canon.LoopOperator.hasTop_loopValue`.
-/

noncomputable section

open Matrix Finset PowerSeries Filter
open scoped Matrix.Norms.L2Operator

namespace Canon.LoopOperator

variable {k : ℕ}

/-- The operators at the slots, all at once. -/
def slotTensor {R : Type*} [CommRing R] (f : Fin k → Matrix Bool Bool R) :
    Matrix (LoopState k) (LoopState k) R :=
  Matrix.of fun s t => ∏ a, f a (s a) (t a)

/-- Operators at all slots multiply slot by slot. -/
theorem slotTensor_mul {R : Type*} [CommRing R] (f f' : Fin k → Matrix Bool Bool R) :
    slotTensor (f * f') = slotTensor f * slotTensor f' := by
  ext s t
  simp only [slotTensor, Pi.mul_apply, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib]

/-- The identity at all slots. -/
theorem slotTensor_one {R : Type*} [CommRing R] :
    slotTensor (1 : Fin k → Matrix Bool Bool R) = 1 := by
  ext s t
  simp [slotTensor, Matrix.one_apply, Finset.prod_boole, funext_iff]

/-- An operator at one slot. -/
theorem slotTensor_update {R : Type*} [CommRing R] (a : Fin k) (E : Matrix Bool Bool R) :
    slotTensor (Function.update 1 a E) = slotMap R a E := by
  ext s t
  rw [slotTensor, Matrix.of_apply, slotMap, Matrix.of_apply,
    ← Finset.mul_prod_erase univ _ (mem_univ a), Function.update_self]
  have e : ∀ b ∈ univ.erase a, (Function.update 1 a E : Fin k → Matrix Bool Bool R) b (s b) (t b) =
      if s b = t b then 1 else 0 := fun b hb => by
    simp [Function.update_of_ne (ne_of_mem_erase hb), Matrix.one_apply]
  rw [Finset.prod_congr rfl e, Finset.prod_boole]
  simp [update_eq_iff]

/-- A two-slot operator under a change of coefficients. -/
theorem twoSlot_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (a b : Fin k)
    (M : Matrix (Bool × Bool) (Bool × Bool) R) :
    (twoSlot R a b M).map φ = twoSlot R' a b (M.map φ) := by
  have h : ∀ (c : Fin k) (E : Matrix Bool Bool R),
      φ.mapMatrix (slotMap R c E) = slotMap R' c (E.map φ) := fun c E => by
    ext s t
    simp [slotMap, RingHom.mapMatrix_apply, apply_ite φ]
  rw [← RingHom.mapMatrix_apply, twoSlot, map_sum, twoSlot]
  refine sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [map_mul, h, h]
  refine congrArg₂ _ rfl (congrArg _ ?_)
  ext i j
  simp [Matrix.single, apply_ite φ]

/-- The sequence of matrices of series has the leading part `G` entry by entry. -/
def EntryTop {ι : Type*} (F : ℕ → Matrix ι ι ℂ⟦X⟧) (G : Matrix ι ι ℂ⟦X⟧) : Prop :=
  ∀ i j, HasTop (fun m => F m i j) (G i j)

namespace EntryTop

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F F' : ℕ → Matrix ι ι ℂ⟦X⟧}
  {G G' : Matrix ι ι ℂ⟦X⟧}

omit [DecidableEq ι] in
/-- Products. -/
theorem mul (h : EntryTop F G) (h' : EntryTop F' G') :
    EntryTop (fun m => F m * F' m) (G * G') := fun i j => by
  simp only [Matrix.mul_apply]
  exact HasTop.sum _ fun l _ => (h i l).mul (h' l j)

omit [Fintype ι] [DecidableEq ι] in
/-- A constant sequence has its values at `0`. -/
theorem const (M : Matrix ι ι ℂ⟦X⟧) :
    EntryTop (fun _ => M) (M.map fun x => C (constantCoeff x)) :=
  fun _ _ => HasTop.const _

omit [Fintype ι] in
/-- A constant sequence that is one at `0`. -/
theorem const_one (M : Matrix ι ι ℂ⟦X⟧) (h : M.map constantCoeff = 1) :
    EntryTop (fun _ => M) 1 := by
  intro i j
  have e : constantCoeff (M i j) = (1 : Matrix ι ι ℂ) i j := congrFun (congrFun h i) j
  rw [show (1 : Matrix ι ι ℂ⟦X⟧) i j = C (constantCoeff (M i j)) by
    by_cases hij : i = j
    · subst hij; simp [e]
    · simp [e, hij]]
  exact HasTop.const _

/-- A constant product of matrices that are one at `0`. -/
theorem const_list_prod (l : List (Matrix ι ι ℂ⟦X⟧)) (h : ∀ M ∈ l, M.map constantCoeff = 1) :
    EntryTop (fun _ => l.prod) 1 := by
  induction l with
  | nil =>
    simpa using const_one (1 : Matrix ι ι ℂ⟦X⟧) (Matrix.map_one _ (map_zero _) (map_one _))
  | cons M l ih =>
    simpa using (const_one M (h M (by simp))).mul (ih fun N hN => h N (by simp [hN]))

/-- The series of matrices has the leading part entry by entry. -/
theorem hasTop_matrixSeries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ℕ → Matrix ι ι ℂ⟦X⟧} {G : Matrix ι ι ℂ⟦X⟧} (h : EntryTop F G) :
    HasTop (fun m => matrixSeries ι ℂ (F m)) (matrixSeries ι ℂ G) := fun d => by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simpa [coeff_matrixSeries] using h i j d

end EntryTop

/-- Operators at all slots, entry by entry. -/
theorem entryTop_slotTensor {F : Fin k → ℕ → Matrix Bool Bool ℂ⟦X⟧}
    {G : Fin k → Matrix Bool Bool ℂ⟦X⟧} (h : ∀ a, EntryTop (F a) (G a)) :
    EntryTop (fun m => slotTensor fun a => F a m) (slotTensor G) :=
  fun s t => by
  simp only [slotTensor, Matrix.of_apply]
  exact HasTop.finset_prod univ (F := fun a m => F a m (s a) (t a))
    (G := fun a => G a (s a) (t a)) fun a _ => h a (s a) (t a)

/-- The mean of a crossing of a loop and a strand in a vector at the strand. -/
def kindMean (v : Bool → ℂ) (x : Bool × Bool) : Matrix Bool Bool ℂ⟦X⟧ :=
  Matrix.of fun i j =>
    ∑ p : Bool, ∑ q : Bool, C (expectation v (Matrix.single p q 1)) * letterKind x (i, p) (j, q)

/-- The mean is one at `0` for a unit vector. -/
theorem map_constantCoeff_kindMean {v : Bool → ℂ} (hv : star v ⬝ᵥ v = 1) (x : Bool × Bool) :
    (kindMean v x).map constantCoeff = 1 := by
  have h : ∀ a b, constantCoeff (letterKind x a b) =
      (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) a b :=
    fun a b => congrFun (congrFun (map_constantCoeff_letterKind x) a) b
  simp only [dotProduct, Fintype.sum_bool, Pi.star_apply, Complex.star_def] at hv
  ext i j
  cases i <;> cases j <;>
    simp [kindMean, h, expectation, Matrix.mulVec, dotProduct, Matrix.single] <;>
    linear_combination hv

/-- The first-order mean of a crossing of a loop and a strand. -/
def kindRate (v : Bool → ℂ) (x : Bool × Bool) : Matrix Bool Bool ℂ :=
  (kindMean v x).map (coeff 1)

/-- The exponential series of `r` times the first-order mean. -/
def kindExp (v : Bool → ℂ) (x : Bool × Bool) (r : ℝ) : Matrix Bool Bool ℂ⟦X⟧ :=
  Matrix.of fun i j => mk fun d => coeff d (expSeries (r • kindRate v x)) i j

/-- The powers of the mean have the exponential as leading part. -/
theorem entryTop_kindMean_pow {v : Bool → ℂ} (hv : star v ⬝ᵥ v = 1) (x : Bool × Bool) (K : ℕ) :
    EntryTop (fun m => kindMean v x ^ (K * m)) (kindExp v x K) := by
  intro i j
  set Q : (Matrix Bool Bool ℂ)⟦X⟧ :=
    mk fun d => coeff (d + 1) (matrixSeries Bool ℂ (kindMean v x))
  have e : matrixSeries Bool ℂ (kindMean v x) = 1 + PowerSeries.X * Q := by
    refine PowerSeries.ext fun d => ?_
    rcases d with _ | d
    · ext i j
      simpa [coeff_matrixSeries, coeff_zero_eq_constantCoeff] using
        congrFun (congrFun (map_constantCoeff_kindMean hv x) i) j
    · simp [Q, coeff_succ_X_mul]
  have e0 : constantCoeff Q = kindRate v x := by
    ext i j
    simp [Q, kindRate, coeff_matrixSeries]
  have h := (HasTop.one_add_X_mul_pow Q K).map
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  rw [e0] at h
  have e1 : ∀ m, matrixSeries Bool ℂ (kindMean v x ^ (K * m)) =
      (1 + PowerSeries.X * Q) ^ (K * m) := fun m => by rw [map_pow, e]
  refine HasTop.congr' (F := fun m => PowerSeries.mk fun d =>
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j))
        (coeff d ((1 + PowerSeries.X * Q) ^ (K * m)))) ?_
    (Eventually.of_forall fun m => PowerSeries.ext fun d => ?_)
  · exact h
  · simp only [coeff_mk, LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply]
    rw [← e1, coeff_matrixSeries]

variable {g : ℕ} (S : Fin k → Finset (Fin g)) {σ : Type*}

/-- The mean of a crossing of labels. -/
def crossingMean (w : σ → Bool → ℂ) :
    (Fin k ⊕ σ) × (Fin k ⊕ σ) × Bool → Matrix (LoopState k) (LoopState k) ℂ⟦X⟧
  | (.inl a, .inl b, o) => twoSlot ℂ⟦X⟧ a b (strandLetters seriesParameter o)
  | (.inl a, .inr s, o) => slotMap ℂ⟦X⟧ a (kindMean (w s) (o, true))
  | (.inr s, .inl a, o) => slotMap ℂ⟦X⟧ a (kindMean (w s) (o, false))
  | (.inr _, .inr _, _) => 1

/-- The mean of the letter of a crossing. -/
theorem letterMean_crossingLetter (w : σ → Bool → ℂ) (x : (Fin k ⊕ σ) × (Fin k ⊕ σ) × Bool) :
    letterMean letterKind w (crossingLetter x) = matrixSeries _ ℂ (crossingMean w x) := by
  rcases x with ⟨a | s, b | t, o⟩
  · rfl
  all_goals
    refine PowerSeries.ext fun d => Matrix.ext fun i j => ?_
    simp only [crossingLetter, letterMean, crossingMean, map_one, coeff_mk, coeff_matrixSeries]
  · show slotMap ℂ a _ i j = _
    simp [slotMap, apply_ite (coeff (R := ℂ) d), pairMean, kindMean, Matrix.sum_apply, siteBlock]
  · show slotMap ℂ b _ i j = _
    simp [slotMap, apply_ite (coeff (R := ℂ) d), pairMean, kindMean, Matrix.sum_apply, siteBlock]

/-- The product of the means of a loop with whole bundles. -/
theorem prod_crossingMean_bundles (w : σ → Bool → ℂ) (v : Fin g → Bool → ℂ)
    (bundle : Fin g → List σ) (hb : ∀ e, ∀ y ∈ bundle e, w y = v e) (a : Fin k) (x : Bool × Bool) :
    ∀ L : List (Fin g),
      ((L.flatMap bundle).map fun y => slotMap ℂ⟦X⟧ a (kindMean (w y) x)).prod =
        slotMap ℂ⟦X⟧ a (L.map fun e => kindMean (v e) x ^ (bundle e).length).prod
  | [] => by simp [slotMap_one]
  | e :: L => by
    rw [List.flatMap_cons, List.map_append, List.prod_append,
      prod_crossingMean_bundles w v bundle hb a x L, List.map_cons, List.prod_cons, slotMap_mul]
    refine congrArg (· * _) ?_
    rw [List.map_congr_left (g := fun _ => slotMap ℂ⟦X⟧ a (kindMean (v e) x))
      (fun y hy => by rw [hb e y hy]), List.map_const', List.prod_replicate]
    generalize (bundle e).length = l
    induction l with
    | zero => simp [slotMap_one]
    | succ l ih => rw [pow_succ, pow_succ, ih, slotMap_mul]

variable (K : Fin g → ℕ) (v : Fin g → Bool → ℂ)

/-- The exponentials picked up along holes. -/
def bundlesExp (x : Bool × Bool) (L : List (Fin g)) : Matrix Bool Bool ℂ⟦X⟧ :=
  (L.map fun e => kindExp (v e) x (K e)).prod

/-- What a loop that passes beyond a hole picks up there: out past the earlier bundles, past
the bundle of the hole, and back past all of these. -/
def holeExp (e : Fin g) : Matrix Bool Bool ℂ⟦X⟧ :=
  bundlesExp K v (false, true) ((List.finRange g).take e) * kindExp (v e) (true, true) (K e) *
    bundlesExp K v (true, false) ((List.finRange g).take e ++ [e]).reverse

variable (hv : ∀ e, star (v e) ⬝ᵥ v e = 1)

include hv in
/-- A loop against whole bundles, entry by entry. -/
theorem entryTop_bundles (a : Fin k) (x : Bool × Bool) (L : List (Fin g))
    (bundle : ∀ m, Fin g → List (BundleStrand fun e => K e * m))
    (hb : ∀ m e, ∀ y ∈ bundle m e, y.1 = e) (hlen : ∀ m e, (bundle m e).length = K e * m) :
    EntryTop (fun m => ((L.flatMap (bundle m)).map
        fun y => slotMap ℂ⟦X⟧ a (kindMean (v y.1) x)).prod)
      (slotTensor (Function.update 1 a (bundlesExp K v x L))) := by
  have e : ∀ m, ((L.flatMap (bundle m)).map fun y => slotMap ℂ⟦X⟧ a (kindMean (v y.1) x)).prod =
      slotTensor (Function.update 1 a (L.map fun e => kindMean (v e) x ^ (K e * m)).prod) :=
    fun m => by
    rw [slotTensor_update, prod_crossingMean_bundles (fun y => v y.1) v (bundle m)
      (fun e y hy => congrArg v (hb m e y hy)) a x L]
    simp [hlen]
  simp only [e]
  clear e hb hlen
  have hprod : EntryTop (fun m => (L.map fun e => kindMean (v e) x ^ (K e * m)).prod)
      (bundlesExp K v x L) := by
    induction L with
    | nil => exact EntryTop.const_one _ (Matrix.map_one _ (map_zero _) (map_one _))
    | cons e L ih =>
      simpa [bundlesExp] using (entryTop_kindMean_pow (hv e) x (K e)).mul ih
  have h := entryTop_slotTensor (k := k)
    (F := fun b m => Function.update (1 : Fin k → Matrix Bool Bool ℂ⟦X⟧) a
      (L.map fun e => kindMean (v e) x ^ (K e * m)).prod b)
    (G := Function.update 1 a (bundlesExp K v x L)) fun b => by
      rcases eq_or_ne b a with rfl | hb'
      · simpa using hprod
      · simpa [Function.update_of_ne hb'] using
          EntryTop.const_one (ι := Bool) 1 (Matrix.map_one _ (map_zero _) (map_one _))
  exact h

/-- The strands for `m`. -/
def scaledBundles (m : ℕ) : Fin g → List (BundleStrand fun e => K e * m) :=
  bundleList fun e => K e * m

/-- The mean of a crossing in the states of the holes. -/
def holeMean (m : ℕ) : (Fin k ⊕ BundleStrand fun e => K e * m) ×
    (Fin k ⊕ BundleStrand fun e => K e * m) × Bool → Matrix (LoopState k) (LoopState k) ℂ⟦X⟧ :=
  crossingMean fun y => v y.1

/-- The slots of a list, one at a time. -/
theorem slotTensor_mul_update {R : Type*} [CommRing R] (p : Fin k → Prop) [DecidablePred p]
    (a : Fin k) (ha : ¬ p a) (E : Matrix Bool Bool R) :
    slotTensor (fun b => if p b then E else 1) * slotTensor (Function.update 1 a E) =
        slotTensor (fun b => if b = a ∨ p b then E else 1) ∧
      slotTensor (Function.update 1 a E) * slotTensor (fun b => if p b then E else 1) =
        slotTensor (fun b => if b = a ∨ p b then E else 1) := by
  constructor <;>
  · rw [← slotTensor_mul]
    refine congrArg _ (funext fun b => ?_)
    rcases eq_or_ne b a with rfl | h
    · simp [ha]
    · simp [h]

/-- Loops crossing loops are one at `0`. -/
theorem map_constantCoeff_loops (a b : Fin k) (h : a ≠ b) (o : Bool) :
    (twoSlot ℂ⟦X⟧ a b (strandLetters seriesParameter o)).map constantCoeff = 1 := by
  have e : letterKind (o, true) = strandLetters seriesParameter o := rfl
  rw [← e, twoSlot_map, map_constantCoeff_letterKind, twoSlot_one h]

include hv in
/-- The rise at a hole. -/
theorem entryTop_rise (e : Fin g) (L : List (Fin g)) : ∀ l : List (Fin k), l.Nodup →
    EntryTop (fun m => ((riseCrossings (passesBeyond S e)
        ((L.flatMap (scaledBundles K m)).map Sum.inr) (l.map Sum.inl)).map (holeMean K v m)).prod)
      (slotTensor fun b => if b ∈ l ∧ e ∈ S b then bundlesExp K v (false, true) L else 1)
  | [], _ => by
    simpa [riseCrossings, ← Pi.one_def, slotTensor_one] using
      EntryTop.const_one (ι := LoopState k) 1
        (Matrix.map_one _ (map_zero _) (map_one _))
  | a :: l, hl => by
    have ih := entryTop_rise e L l (List.nodup_cons.1 hl).2
    have hal := (List.nodup_cons.1 hl).1
    by_cases ha : e ∈ S a
    · have hloop : EntryTop (fun _ => ((l.filter fun b => decide (e ∉ S b)).map fun b =>
          twoSlot ℂ⟦X⟧ a b (strandLetters seriesParameter false)).prod) 1 :=
        EntryTop.const_list_prod _ fun M hM => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hM
          exact map_constantCoeff_loops a b (fun q => hal (q ▸ (List.mem_filter.1 hb).1)) _
      have h := ih.mul (hloop.mul (entryTop_bundles K v hv a (false, true) L
        (scaledBundles K) (fun m f y hy => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy; rfl) (fun m f => by simp [scaledBundles,
            bundleList])))
      rw [one_mul, (slotTensor_mul_update (fun b => b ∈ l ∧ e ∈ S b) a (fun q => hal q.1)
        (bundlesExp K v (false, true) L)).1] at h
      convert h using 1
      · funext m
        simp [riseCrossings, passesBeyond, ha, List.filter_map, Function.comp_def, holeMean,
          crossingMean]
      · refine congrArg _ (funext fun b => if_congr ?_ rfl rfl)
        simp only [List.mem_cons]
        exact ⟨fun h => h.1.imp_right fun q => ⟨q, h.2⟩, fun h => h.elim
          (fun q => ⟨.inl q, q ▸ ha⟩) fun q => ⟨.inr q.1, q.2⟩⟩
    · convert ih using 1
      · funext m
        simp [riseCrossings, passesBeyond, ha]
      · refine congrArg _ (funext fun b => if_congr ?_ rfl rfl)
        simp only [List.mem_cons]
        exact ⟨fun h => ⟨h.1.resolve_left fun q => ha (q ▸ h.2), h.2⟩,
          fun h => ⟨.inr h.1, h.2⟩⟩

include hv in
/-- The return at a hole. -/
theorem entryTop_return (e : Fin g) (L : List (Fin g)) : ∀ l : List (Fin k), l.Nodup →
    EntryTop (fun m => ((returnCrossings (passesBeyond S e)
        ((L.flatMap (scaledBundles K m)).map Sum.inr) (l.map Sum.inl)).map (holeMean K v m)).prod)
      (slotTensor fun b =>
        if b ∈ l ∧ e ∈ S b then bundlesExp K v (true, false) L.reverse else 1)
  | [], _ => by
    simpa [returnCrossings, ← Pi.one_def, slotTensor_one] using
      EntryTop.const_one (ι := LoopState k) 1
        (Matrix.map_one _ (map_zero _) (map_one _))
  | a :: l, hl => by
    have ih := entryTop_return e L l (List.nodup_cons.1 hl).2
    have hal := (List.nodup_cons.1 hl).1
    by_cases ha : e ∈ S a
    · have hloop : EntryTop (fun _ => ((l.filter fun b => decide (e ∉ S b)).reverse.map fun b =>
          twoSlot ℂ⟦X⟧ b a (strandLetters seriesParameter true)).prod) 1 :=
        EntryTop.const_list_prod _ fun M hM => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hM
          exact map_constantCoeff_loops b a
            (fun q => hal (q ▸ (List.mem_filter.1 (List.mem_reverse.1 hb)).1)) _
      have h := ((entryTop_bundles K v hv a (true, false) L.reverse
        (fun m f => (scaledBundles K m f).reverse) (fun m f y hy => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy); rfl)
        (fun m f => by simp [scaledBundles, bundleList])).mul hloop).mul ih
      rw [mul_one, (slotTensor_mul_update (fun b => b ∈ l ∧ e ∈ S b) a (fun q => hal q.1)
        (bundlesExp K v (true, false) L.reverse)).2] at h
      convert h using 1
      · funext m
        simp [returnCrossings, passesBeyond, ha, List.filter_map, Function.comp_def, holeMean,
          crossingMean, mul_assoc]
        rw [← List.map_reverse, List.reverse_flatMap]
        rfl
      · refine congrArg _ (funext fun b => if_congr ?_ rfl rfl)
        simp only [List.mem_cons]
        exact ⟨fun h => h.1.imp_right fun q => ⟨q, h.2⟩, fun h => h.elim
          (fun q => ⟨.inl q, q ▸ ha⟩) fun q => ⟨.inr q.1, q.2⟩⟩
    · convert ih using 1
      · funext m
        simp [returnCrossings, passesBeyond, ha]
      · refine congrArg _ (funext fun b => if_congr ?_ rfl rfl)
        simp only [List.mem_cons]
        exact ⟨fun h => ⟨h.1.resolve_left fun q => ha (q ▸ h.2), h.2⟩,
          fun h => ⟨.inr h.1, h.2⟩⟩

include hv in
/-- The pass of the bundle of a hole. -/
theorem entryTop_pass (e : Fin g) :
    EntryTop (fun m => ((((scaledBundles K m e).map Sum.inr).flatMap fun h =>
        (((List.finRange k).map Sum.inl).filter (passesBeyond S e)).reverse.map
          fun a => (a, h, true)).map (holeMean K v m)).prod)
      (slotTensor fun b => if e ∈ S b then kindExp (v e) (true, true) (K e) else 1) := by
  set P := kindMean (v e) (true, true)
  have hone : ∀ l : List (Fin k), l.Nodup → (l.map fun a => slotMap ℂ⟦X⟧ a P).prod =
      slotTensor fun b => if b ∈ l then P else 1 := by
    intro l hl
    induction l with
    | nil => simp [← Pi.one_def, slotTensor_one]
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih (List.nodup_cons.1 hl).2, ← slotTensor_update,
        (slotTensor_mul_update (fun b => b ∈ l) a (List.nodup_cons.1 hl).1 P).2]
      simp
  have hpow : ∀ (f : Fin k → Matrix Bool Bool ℂ⟦X⟧) (j : ℕ),
      slotTensor f ^ j = slotTensor fun b => f b ^ j := fun f j => by
    induction j with
    | zero => simp [← Pi.one_def, slotTensor_one]
    | succ j ih =>
      rw [pow_succ, ih, ← slotTensor_mul]
      exact congrArg _ (funext fun b => (pow_succ _ _).symm)
  have h := entryTop_slotTensor (k := k) (F := fun b m => (if e ∈ S b then P else 1) ^ (K e * m))
    (G := fun b => if e ∈ S b then kindExp (v e) (true, true) (K e) else 1) fun b => by
      by_cases hb : e ∈ S b
      · simpa [hb] using entryTop_kindMean_pow (hv e) (true, true) (K e)
      · simpa [hb] using
          EntryTop.const_one (ι := Bool) 1 (Matrix.map_one _ (map_zero _) (map_one _))
  convert h using 1
  funext m
  simp only [List.map_flatMap, List.flatMap_map, List.map_reverse, List.map_map]
  rw [← hpow, List.flatMap, List.prod_flatten, List.map_map,
    List.prod_eq_pow_card _ (slotTensor fun b => if e ∈ S b then P else 1) fun M hM => ?_]
  · simp [scaledBundles, bundleList]
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hM
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    have hnd : ((List.finRange k).filter fun b => decide (e ∈ S b)).reverse.Nodup :=
      List.nodup_reverse.2 ((List.nodup_finRange k).filter _)
    simpa [List.filter_map, Function.comp_def, passesBeyond, holeMean, crossingMean,
      List.map_reverse, P] using hone _ hnd

include hv in
/-- The means of all crossings, entry by entry. -/
theorem entryTop_allCrossings :
    EntryTop (fun m => ((allCrossings S (scaledBundles K m)).map (holeMean K v m)).prod)
      (slotTensor fun b =>
        (((List.finRange g).filter fun e => e ∈ S b).map (holeExp K v)).prod) := by
  have key : ∀ es : List (Fin g),
      EntryTop (fun m =>
          ((es.flatMap (bundleCrossings S (scaledBundles K m))).map (holeMean K v m)).prod)
        (slotTensor fun b => ((es.filter fun e => e ∈ S b).map (holeExp K v)).prod) := by
    intro es
    induction es with
    | nil =>
      simpa [← Pi.one_def, slotTensor_one] using EntryTop.const_one (ι := LoopState k) 1
        (Matrix.map_one _ (map_zero _) (map_one _))
    | cons e es ih =>
      have h := ((entryTop_rise S K v hv e ((List.finRange g).take e) _
        (List.nodup_finRange k)).mul (entryTop_pass S K v hv e)).mul
          (entryTop_return S K v hv e ((List.finRange g).take e ++ [e]) _ (List.nodup_finRange k))
      have h' := h.mul ih
      convert h' using 1
      · funext m
        simp [bundleCrossings, bundlesBelow, List.flatMap_append, mul_assoc]
      · rw [← slotTensor_mul, ← slotTensor_mul, ← slotTensor_mul]
        refine congrArg _ (funext fun b => ?_)
        by_cases hb : e ∈ S b <;> simp [hb, holeExp]
  exact key (List.finRange g)

/-- The number of crossings of given bundles is linear in their sizes. -/
theorem length_allCrossings_le (bundle : Fin g → List σ) :
    (allCrossings S bundle).length ≤ g * (k * (2 * k + 3 * ∑ e, (bundle e).length)) := by
  have hrise : ∀ (e : Fin g) (B v : List (Fin k ⊕ σ)), v.length ≤ k →
      (riseCrossings (passesBeyond S e) B v).length ≤ v.length * (k + B.length) := by
    intro e B v
    induction v with
    | nil => simp [riseCrossings]
    | cons a v ih =>
      intro hk
      rw [List.length_cons] at hk
      have h1 := ih (by omega)
      have h2 := List.length_filter_le (fun y => !passesBeyond S e y) v
      simp only [riseCrossings, List.length_append, List.length_cons, Nat.add_mul, one_mul]
      split <;> simp <;> omega
  have hret : ∀ (e : Fin g) (B v : List (Fin k ⊕ σ)), v.length ≤ k →
      (returnCrossings (passesBeyond S e) B v).length ≤ v.length * (k + B.length) := by
    intro e B v
    induction v with
    | nil => simp [returnCrossings]
    | cons a v ih =>
      intro hk
      rw [List.length_cons] at hk
      have h1 := ih (by omega)
      have h2 := List.length_filter_le (fun y => !passesBeyond S e y) v
      simp only [returnCrossings, List.length_append, List.length_cons, Nat.add_mul, one_mul]
      split <;> simp <;> omega
  set T := ∑ e, (bundle e).length
  have hbelow : ∀ e : Fin g, (bundlesBelow bundle e ++ bundle e).length ≤ T := fun e => by
    have hsub : ((List.finRange g).take ((e : ℕ) + 1)).Sublist (List.finRange g) :=
      List.take_sublist _ _
    have h := (hsub.map fun i => (bundle i).length).sum_le_sum fun _ _ => Nat.zero_le _
    rw [← Fin.sum_univ_def] at h
    refine le_of_eq_of_le ?_ h
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp)]
    simp [bundlesBelow, List.length_flatMap]
  have hone : ∀ e, (bundleCrossings S bundle e).length ≤ k * (2 * k + 3 * T) := fun e => by
    have hb := hbelow e
    rw [List.length_append] at hb
    have h1 := hrise e ((bundlesBelow bundle e).map Sum.inr) _
      (by simp : ((List.finRange k).map (Sum.inl : Fin k → Fin k ⊕ σ)).length ≤ k)
    have h3 := hret e ((bundlesBelow bundle e ++ bundle e).map Sum.inr) _
      (by simp : ((List.finRange k).map (Sum.inl : Fin k → Fin k ⊕ σ)).length ≤ k)
    have h2 : (((bundle e).map (Sum.inr : σ → Fin k ⊕ σ)).flatMap fun h => (((List.finRange k).map
        (Sum.inl : Fin k → Fin k ⊕ σ)).filter (passesBeyond S e)).reverse.map
          fun a => (a, h, true)).length ≤ (bundle e).length * k := by
      simp only [List.length_flatMap, List.length_map, List.length_reverse, List.map_map,
        Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul]
      exact Nat.mul_le_mul_left _ ((List.length_filter_le _ _).trans (by simp))
    simp only [List.length_map, List.length_finRange, List.length_append] at h1 h2 h3
    simp only [bundleCrossings, List.length_append]
    nlinarith
  rw [allCrossings, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ (k * (2 * k + 3 * T)) fun x hx => ?_).trans_eq (by simp)
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
  exact hone e

include hv in
/-- The leading part of the value of the loops. -/
theorem hasTop_loopValue :
    HasTop (fun m => loopValue S v fun e => K e * m)
      (∏ b, -(((List.finRange g).filter fun e => e ∈ S b).map (holeExp K v)).prod.trace) := by
  set σm : ℕ → Type := fun m => BundleStrand fun e => K e * m
  set w : ∀ m, σm m → Bool → ℂ := fun m y => v y.1
  set l : ∀ m, List (Letter k (σm m) (Bool × Bool)) := fun m =>
    (allCrossings S (scaledBundles K m)).map crossingLetter
  set loops : List (Matrix (LoopState k) (LoopState k) ℂ⟦X⟧) :=
    (allCrossings S fun _ : Fin g => ([] : List Empty)).map (crossingMean (fun y => y.elim))
  set G := slotTensor fun b => (((List.finRange g).filter fun e => e ∈ S b).map (holeExp K v)).prod
    with hGdef
  have hkeep : ∀ m, keepCrossings (fun _ => false) (allCrossings S (scaledBundles K m)) =
      (allCrossings S fun _ : Fin g => ([] : List Empty)).map
        fun x => (x.1.map id Empty.elim, x.2.1.map id Empty.elim, x.2.2) := fun m => by
    rw [← allCrossings_filter, ← allCrossings_map]
    simp
  have hloops : ∀ m, (l m).filterMap Sum.getLeft? = loops := fun m => by
    have h := congrArg (List.map (crossingMean (w m))) (hkeep m)
    rw [List.map_map] at h
    have e : ∀ L : List ((Fin k ⊕ σm m) × (Fin k ⊕ σm m) × Bool),
        (∀ x ∈ L, x.1.isLeft ∨ x.2.1.isLeft) →
        (L.map crossingLetter).filterMap Sum.getLeft? =
          (keepCrossings (fun _ => false) L).map (crossingMean (w m)) := by
      intro L hL
      induction L with
      | nil => rfl
      | cons x L ih =>
        have hx := hL x (by simp)
        have ih' := ih fun y hy => hL y (by simp [hy])
        rcases x with ⟨a | s, b | t, o⟩ <;>
          simp_all [keepCrossings, crossingLetter, crossingMean, List.filterMap_cons,
            List.filterMap_map]
    refine (e _ (isLeft_of_mem_allCrossings S _)).trans (h.trans ?_)
    refine List.map_congr_left fun x _ => ?_
    rcases x with ⟨a | s, b | t, o⟩
    · rfl
    all_goals exact Empty.elim (by assumption)
  have hsite : ∀ m (s : σm m), ((l m).countP fun y => decide (Letter.site y = some s)) ≤
      g * (k * (2 * k + 3)) := fun m s => by
    rw [List.countP_map]
    refine le_trans ?_ ((length_allCrossings_le S fun e =>
      (scaledBundles K m e).filter fun y => decide (y = s)).trans ?_)
    · rw [allCrossings_filter, keepCrossings, ← List.countP_eq_length_filter]
      refine List.countP_mono_left fun x hx => ?_
      have h := isLeft_of_mem_allCrossings S _ x hx
      rcases x with ⟨a | t, b | u, o⟩ <;>
        simp_all [crossingLetter, Letter.site, Function.comp_apply]
    · refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
      have h1 : ∑ e, ((scaledBundles K m e).filter fun y => decide (y = s)).length ≤ 1 := by
        rw [Finset.sum_eq_single s.1]
        · have hnd : (scaledBundles K m s.1).Nodup :=
            (List.nodup_finRange _).map fun a b h => eq_of_heq (Sigma.mk.inj h).2
          rw [← List.countP_eq_length_filter]
          refine le_of_eq_of_le (List.countP_congr fun y _ => ?_)
            (List.nodup_iff_count_le_one.1 hnd s)
          simp
        · intro e _ he
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro y hy
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
          simp only [decide_eq_true_eq]
          exact fun q => he (congrArg Sigma.fst q)
        · simp
      omega
  set c := g * (k * (2 * k + 3)) + g * (k * (2 * k + 3 * ∑ e, K e))
  have hlen : ∀ m, ((l m).countP fun y => (Letter.site y).isSome) ≤ c * (m + 1) := fun m => by
    refine List.countP_le_length.trans ?_
    rw [List.length_map]
    refine (length_allCrossings_le S _).trans ?_
    have : ∑ e, (scaledBundles K m e).length = (∑ e, K e) * m := by
      simp [scaledBundles, bundleList, Finset.sum_mul]
    rw [this]
    have h1 : 2 * k + 3 * ((∑ e, K e) * m) ≤ (2 * k + 3 * ∑ e, K e) * (m + 1) := by
      nlinarith [Nat.zero_le (k * m), Nat.zero_le (∑ e, K e)]
    refine (Nat.mul_le_mul_left g (Nat.mul_le_mul_left k h1)).trans ?_
    rw [← mul_assoc k, ← mul_assoc g]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hG : HasTop (fun m => ((l m).map (letterMean letterKind (w m))).prod)
      (matrixSeries _ ℂ G) := by
    refine HasTop.congr' (EntryTop.hasTop_matrixSeries (entryTop_allCrossings S K v hv))
      (Eventually.of_forall fun m => ?_)
    rw [map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun x _ =>
      (letterMean_crossingLetter (w m) x).symm)
  have h := hasTop_compress letterKind map_constantCoeff_letterKind w (fun m y => hv y.1) l loops
    hloops c (fun m s => (hsite m s).trans (Nat.le_add_right _ _)) hlen hG
  have hsum := HasTop.sum (univ : Finset (LoopState k)) fun a _ =>
    (HasTop.const (positionWeight seriesParameter k a)).mul
      (h.map (Matrix.entryLinearMap ℝ ℂ a a).toContinuousLinearMap)
  have hval : ∀ m, loopValue S v (fun e => K e * m) = ∑ a : LoopState k,
      positionWeight seriesParameter k a * PowerSeries.mk fun d =>
        (Matrix.entryLinearMap ℝ ℂ a a).toContinuousLinearMap (coeff d
          ((letterSystem letterKind fun y => hv y.1).stateSeries
            ((l m).map (letterSeries letterKind)).prod)) := fun m => by
    refine sum_congr rfl fun a _ => congrArg _ (congrArg PowerSeries.mk (funext fun d => ?_))
    simp only [bundleProd, l, List.map_map, Centred.coeff_stateSeries]
    rfl
  simp only [hval]
  convert hsum using 1
  have hG' : ∀ a : LoopState k, (PowerSeries.mk fun d =>
      (Matrix.entryLinearMap ℝ ℂ a a).toContinuousLinearMap
        (coeff d (matrixSeries _ ℂ G))) = G a a := fun a => PowerSeries.ext fun d => by
    simp [coeff_matrixSeries]
  simp only [hG']
  simp only [hGdef, slotTensor, Matrix.of_apply, constantCoeff_positionWeight, map_pow,
    map_neg, map_one, ← mul_sum]
  rw [← Fintype.prod_sum (f := fun b y => (((List.finRange g).filter fun e => e ∈ S b).map
    (holeExp K v)).prod y y), Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  rfl

end Canon.LoopOperator
