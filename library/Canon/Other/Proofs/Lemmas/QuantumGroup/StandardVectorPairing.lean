import Canon.Other.Proofs.Lemmas.QuantumGroup.TwistedShapovalovForm
import Mathlib.Data.List.Perm.Basic

/-!
# Pairings of standard vectors

The weight of a standard vector, the action of `E_j` on it, and the two recursions of the twisted
Shapovalov form on standard vectors, at a last black and at a last red strand. Vectors of
different colour content are orthogonal.

Lists of strands run from left to right; `none` is a red strand and `some b` a black one.

## Main statements

* `Canon.QuantumGroup.HighestWeightTensor.E_smul_standardVector`
* `Canon.QuantumGroup.HighestWeightTensor.quasiRTwistedForm_standardVector_black`
* `Canon.QuantumGroup.HighestWeightTensor.quasiRTwistedForm_standardVector_red`
* `Canon.QuantumGroup.HighestWeightTensor.quasiRTwistedForm_standardVector_eq_zero`
-/

noncomputable section

open TensorProduct MulOpposite

namespace Canon.QuantumGroup.HighestWeightTensor

universe u

variable {I : Type u} {D : CartanDatum I} {ℓ : ℕ}

/-- The number of red strands in a list. -/
abbrev redStrands (z : List (Option I)) : ℕ := z.countP Option.isNone

/-- The value on the coroot of `j` of the weight with index `m`, zero out of range. -/
def factorValue (n : Fin ℓ → I → ℕ) (m : ℕ) (j : I) : ℤ :=
  if h : m < ℓ then (n ⟨m, h⟩ j : ℤ) else 0

variable (D) in
/-- The value on the coroot of `j` of the weight right of a list of strands. -/
def strandWeight (n : Fin ℓ → I → ℕ) (z : List (Option I)) (j : I) : ℤ :=
  (∑ m ∈ Finset.range (redStrands z), factorValue n m j) -
    (z.map fun s => s.elim 0 (D.a j)).sum

/-- No strands have weight zero. -/
@[simp] lemma strandWeight_nil (n : Fin ℓ → I → ℕ) (j : I) : strandWeight D n [] j = 0 := by
  simp [strandWeight]

/-- A black strand subtracts its root. -/
lemma strandWeight_append_some (n : Fin ℓ → I → ℕ) (z : List (Option I)) (i j : I) :
    strandWeight D n (z ++ [some i]) j = strandWeight D n z j - D.a j i := by
  simp [strandWeight, redStrands]
  ring

/-- A red strand adds the weight of its factor. -/
lemma strandWeight_append_none (n : Fin ℓ → I → ℕ) (z : List (Option I)) (j : I) :
    strandWeight D n (z ++ [none]) j = strandWeight D n z j + factorValue n (redStrands z) j := by
  simp [strandWeight, redStrands, Finset.sum_range_succ]
  ring

/-- The weight only sees the factors of the red strands present. -/
lemma strandWeight_init {m : ℕ} (n : Fin (m + 1) → I → ℕ) {z : List (Option I)}
    (h : redStrands z ≤ m) (j : I) : strandWeight D (Fin.init n) z j = strandWeight D n z j := by
  refine congrArg (· - _) (Finset.sum_congr rfl fun k hk => ?_)
  have hk' : k < m := (Finset.mem_range.1 hk).trans_le h
  simp only [factorValue, dif_pos hk', dif_pos (hk'.trans m.lt_succ_self)]
  rfl

/-- The standard vector of no strands. -/
lemma standardVector_nil (n : Fin 0 → I → ℕ) : standardVector D n [] = empty D n 1 := by
  simp [standardVector, doubleStandardVector, standardVectorFromRight]

/-- A red strand on the right tensors with a highest weight vector. -/
lemma standardVector_append_none {m : ℕ} (n : Fin (m + 1) → I → ℕ) (z : List (Option I)) :
    standardVector D n (z ++ [none]) =
      snoc D n (standardVector D (Fin.init n) z ⊗ₜ highestWeightVector D (n (Fin.last m))) := by
  simp [standardVector, doubleStandardVector, standardVectorFromRight]

/-- A black strand on the right lowers. -/
lemma standardVector_append_some (n : Fin ℓ → I → ℕ) (z : List (Option I)) (i : I) :
    standardVector D n (z ++ [some i]) =
      (F i : QuantumGroup D.rootLattice qVar) • standardVector D n z := by
  cases ℓ <;> simp [standardVector, doubleStandardVector, standardVectorFromRight]

/-- A list with the wrong number of red strands gives zero. -/
lemma standardVector_eq_zero : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ) {z : List (Option I)},
    redStrands z ≠ ℓ → standardVector D n z = 0 := by
  intro ℓ n z
  induction z using List.reverseRecOn generalizing ℓ with
  | nil =>
    intro h
    cases ℓ with
    | zero => simp at h
    | succ m => simp [standardVector, doubleStandardVector, standardVectorFromRight]
  | append_singleton z s ih =>
    intro h
    cases s with
    | some i =>
      rw [standardVector_append_some, ih n (by simpa [redStrands] using h), smul_zero]
    | none =>
      cases ℓ with
      | zero => simp [standardVector, doubleStandardVector, standardVectorFromRight]
      | succ m =>
        rw [standardVector_append_none,
          ih (Fin.init n) (by simpa [redStrands] using h), zero_tmul, map_zero]

/-- A standard vector has the weight right of its strands. -/
lemma Ki_smul_standardVector (j : I) : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ) (z : List (Option I)),
    (Ki j : QuantumGroup D.rootLattice qVar) • standardVector D n z =
      (((qVar ^ D.d j) ^ strandWeight D n z j : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        standardVector D n z := by
  intro ℓ n z
  induction z using List.reverseRecOn generalizing ℓ with
  | nil =>
    cases ℓ with
    | zero => simp [standardVector_nil, smul_empty, Ki_eq, counitHom_K]
    | succ m => simp [standardVector_eq_zero n (z := []) (by simp)]
  | append_singleton z s ih =>
    cases s with
    | some i =>
      rw [standardVector_append_some, strandWeight_append_some, ← mul_smul, Ki_mul_F,
        smul_assoc, mul_smul, ih, smul_comm (F i : QuantumGroup D.rootLattice qVar), smul_smul,
        ← Units.val_mul, ← zpow_add]
      congr 3
      ring
    | none =>
      cases ℓ with
      | zero => simp [standardVector_eq_zero n (z := z ++ [none]) (by simp [redStrands])]
      | succ m =>
        by_cases hz : redStrands z = m
        · rw [standardVector_append_none, Ki_eq, K_smul_snoc, ← Ki_eq, ih,
            Ki_smul_highestWeightVector, smul_tmul_smul, map_smul, strandWeight_append_none,
            strandWeight_init n hz.le, ← Units.val_mul, ← zpow_add]
          simp [factorValue, hz]
          rfl
        · simp [standardVector_eq_zero n (z := z ++ [none]) (by simpa [redStrands] using hz)]

/-- A standard vector lies in the weight line of its strands. -/
lemma mem_weightLine_standardVector (n : Fin ℓ → I → ℕ) (z : List (Option I)) (j : I) :
    standardVector D n z ∈
      weightLine D (HighestWeightTensor D n) j (strandWeight D n z j) :=
  (mem_weightLine j).2 (Ki_smul_standardVector j n z)

open scoped Classical in
/-- `E_j` on a standard vector: a sum over the black strands of colour `j`, each erased with the
bracket of the weight left of it. -/
theorem E_smul_standardVector (j : I) : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ) (z : List (Option I)),
    (E j : QuantumGroup D.rootLattice qVar) • standardVector D n z =
      ∑ d ∈ Finset.range z.length, if z[d]? = some (some j) then
        weightBracket D j (strandWeight D n (z.take d) j) • standardVector D n (z.eraseIdx d)
      else 0 := by
  intro ℓ n z
  induction z using List.reverseRecOn generalizing ℓ with
  | nil =>
    cases ℓ with
    | zero => simp [standardVector_nil, smul_empty, counitHom_E]
    | succ m => simp [standardVector_eq_zero n (z := []) (by simp)]
  | append_singleton z s ih =>
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
    cases s with
    | some i =>
      have hleft : ∀ d ∈ Finset.range z.length,
          (if (z ++ [some i])[d]? = some (some j) then
            weightBracket D j (strandWeight D n ((z ++ [some i]).take d) j) •
              standardVector D n ((z ++ [some i]).eraseIdx d) else 0) =
          (F i : QuantumGroup D.rootLattice qVar) • (if z[d]? = some (some j) then
            weightBracket D j (strandWeight D n (z.take d) j) •
              standardVector D n (z.eraseIdx d) else 0) := fun d hd => by
        rw [Finset.mem_range] at hd
        rw [List.getElem?_append_left hd, List.take_append_of_le_length hd.le,
          List.eraseIdx_append_of_lt_length hd]
        split_ifs
        · rw [standardVector_append_some, smul_comm]
        · rw [smul_zero]
      rw [Finset.sum_congr rfl hleft, ← Finset.smul_sum, ← ih, standardVector_append_some]
      rcases eq_or_ne i j with rfl | h
      · rw [if_pos (by simp)]
        rw [show (z ++ [some i]).take z.length = z by simp,
          show (z ++ [some i]).eraseIdx z.length = z by
            rw [List.eraseIdx_append_of_length_le le_rfl]; simp]
        exact E_F_weightLine (D := D) (V := HighestWeightTensor D n) i _
          (mem_weightLine_standardVector n z i)
      · rw [if_neg (by simp [h]), add_zero, ← mul_smul, E_mul_F_of_ne h.symm, mul_smul]
    | none =>
      rw [if_neg (by simp), add_zero]
      cases ℓ with
      | zero =>
        rw [standardVector_eq_zero n (by simp [redStrands]), smul_zero]
        refine (Finset.sum_eq_zero fun d hd => ?_).symm
        rw [Finset.mem_range] at hd
        split_ifs
        · rw [List.eraseIdx_append_of_lt_length hd,
            standardVector_eq_zero n (by simp [redStrands]), smul_zero]
        · rfl
      | succ m =>
        rw [standardVector_append_none, E_smul_snoc, E_smul_highestWeightVector, tmul_zero,
          map_zero, add_zero, ih, sum_tmul, map_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_range] at hd
        rw [List.getElem?_append_left hd, List.take_append_of_le_length hd.le,
          List.eraseIdx_append_of_lt_length hd]
        split_ifs with hj
        · rw [standardVector_append_none, ← smul_tmul', map_smul]
          by_cases hc : redStrands (z.take d) ≤ m
          · rw [strandWeight_init n hc]
          · have hlt : m < redStrands (z.eraseIdx d) := by
              refine (Nat.lt_of_not_le hc).trans_le (List.Sublist.countP_le ?_)
              rw [List.eraseIdx_eq_take_drop_succ]
              exact List.sublist_append_left _ _
            simp [standardVector_eq_zero (Fin.init n) hlt.ne']
        · rw [zero_tmul, map_zero]

/-- Removing a black strand of colour `j` adds two at `j`. -/
lemma strandWeight_eraseIdx (n : Fin ℓ → I → ℕ) {z : List (Option I)} {d : ℕ} {j : I}
    (h : z[d]? = some (some j)) : strandWeight D n (z.eraseIdx d) j = strandWeight D n z j + 2 := by
  obtain ⟨hd, he⟩ := List.getElem?_eq_some_iff.1 h
  have hz : z = z.take d ++ some j :: z.drop (d + 1) := by
    rw [← he, ← List.drop_eq_getElem_cons, List.take_append_drop]
  have e := congrArg (fun l => strandWeight D n l j) hz
  simp only [strandWeight, redStrands, List.eraseIdx_eq_take_drop_succ, List.countP_append,
    List.map_append, List.sum_append, List.countP_cons, List.map_cons, List.sum_cons,
    Option.isNone_some, Option.elim_some, D.a_self] at e ⊢
  simp only [Bool.false_eq_true, if_false, add_zero] at e
  rw [e]
  ring

open scoped Classical in
/-- The recursion at a last black strand of colour `j`. -/
theorem quasiRTwistedForm_standardVector_black (n : Fin ℓ → I → ℕ) (w z : List (Option I))
    (j : I) :
    quasiRTwistedForm D n (standardVector D n (w ++ [some j])) (standardVector D n z) =
      (((qVar ^ D.d j) ^ (strandWeight D n z j + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        ∑ d ∈ Finset.range z.length, if z[d]? = some (some j) then
          weightBracket D j (strandWeight D n (z.take d) j) *
            quasiRTwistedForm D n (standardVector D n w) (standardVector D n (z.eraseIdx d))
        else 0 := by
  rw [standardVector_append_some, quasiRTwistedForm_smul, tau_F, unop_op, smul_assoc,
    mul_smul, E_smul_standardVector, Finset.smul_sum, Finset.smul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs with h
  · rw [smul_comm (Ki j : QuantumGroup D.rootLattice qVar), Ki_smul_standardVector,
      strandWeight_eraseIdx n h, smul_smul, smul_smul, map_smul, smul_eq_mul,
      show strandWeight D n z j + 2 = strandWeight D n z j + 1 + 1 by ring, zpow_add _ _ (1 : ℤ),
      zpow_one, Units.val_mul]
    have hq := Units.inv_mul (qVar ^ D.d j)
    linear_combination (quasiRTwistedForm D n (standardVector D n w)
      (standardVector D n (z.eraseIdx d)) * weightBracket D j (strandWeight D n (z.take d) j) *
      (((qVar ^ D.d j) ^ (strandWeight D n z j + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) * hq
  · simp

open scoped Classical in
/-- The recursion at a last black strand, cleared of the denominator `1 - q_j ^ 2`. -/
theorem one_sub_mul_quasiRTwistedForm_standardVector_black (n : Fin ℓ → I → ℕ)
    (w z : List (Option I)) (j : I) :
    (1 - ((qVar ^ D.d j : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2) *
        quasiRTwistedForm D n (standardVector D n (w ++ [some j])) (standardVector D n z) =
      ∑ d ∈ Finset.range z.length, if z[d]? = some (some j) then
        (((qVar ^ D.d j) ^ (strandWeight D n z j + 2 - strandWeight D n (z.take d) j) :
            (RatFunc ℚ)ˣ) : RatFunc ℚ) *
          (1 - (((qVar ^ D.d j) ^ (2 * strandWeight D n (z.take d) j) : (RatFunc ℚ)ˣ) :
            RatFunc ℚ)) *
          quasiRTwistedForm D n (standardVector D n w) (standardVector D n (z.eraseIdx d))
        else 0 := by
  rw [quasiRTwistedForm_standardVector_black, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs
  · have hne : ((qVar ^ D.d j : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        ((qVar ^ D.d j)⁻¹ : (RatFunc ℚ)ˣ) ≠ 0 :=
      qi_sub_inv_ne_zero D (fun k hk e => by
        rw [← zpow_natCast, ← zpow_zero qVar] at e
        have := qVar_zpow_injective e
        omega) j
    have hu : ((qVar ^ D.d j : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 := Units.ne_zero _
    have hc : (1 - ((qVar ^ D.d j : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2) *
        VermaModule.commutatorScalar D j = -((qVar ^ D.d j : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
      rw [VermaModule.commutatorScalar, mul_inv_eq_iff_eq_mul₀ hne, Units.val_inv_eq_inv_val,
        mul_sub, neg_mul, neg_mul, mul_inv_cancel₀ hu]
      ring
    simp only [weightBracket, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, zpow_neg,
      zpow_add₀ hu, zpow_sub₀ hu, zpow_one, two_mul]
    generalize quasiRTwistedForm D n (standardVector D n w)
      (standardVector D n (z.eraseIdx d)) = G
    have hP : ((qVar ^ D.d j : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ strandWeight D n (z.take d) j ≠ 0 :=
      zpow_ne_zero _ hu
    generalize ((qVar ^ D.d j : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ strandWeight D n (z.take d) j = P
      at hP ⊢
    rw [zpow_two]
    linear_combination (norm := skip) ((qVar ^ D.d j : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
      strandWeight D n z j * ((qVar ^ D.d j : (RatFunc ℚ)ˣ) : RatFunc ℚ) * (P - P⁻¹) * G * hc
    field_simp
    ring
  · simp

/-- The recursion at a last red strand. -/
theorem quasiRTwistedForm_standardVector_red {m : ℕ} (n : Fin (m + 1) → I → ℕ)
    (z₁ : List (Option I)) : ∀ (bs : List I) (x : HighestWeightTensor D (Fin.init n)),
    quasiRTwistedForm D n (snoc D n (x ⊗ₜ highestWeightVector D (n (Fin.last m))))
        (standardVector D n (z₁ ++ none :: bs.map some)) =
      ((qVar ^ (bs.map fun b => (D.d b : ℤ) * n (Fin.last m) b).sum : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        quasiRTwistedForm D (Fin.init n) x
          (standardVector D (Fin.init n) (z₁ ++ bs.map some)) := by
  intro bs
  induction bs using List.reverseRecOn with
  | nil =>
    intro x
    simp [standardVector_append_none, quasiRTwistedForm_tmul_highestWeightVector]
  | append_singleton bs b ih =>
    intro x
    set u : QuantumGroup D.rootLattice qVar := (((qVar ^ D.d b)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      (E b * (K (-D.rootLattice.root b) : QuantumGroup D.rootLattice qVar)) with hu
    have hτ : (tau D.rootLattice u).unop = F b := by
      rw [hu, tau_smul, map_mul, unop_mul, tau_E, tau_K, unop_op, unop_op, neg_neg,
        mul_smul_comm, ← mul_assoc, K_mul_K_neg, one_mul, smul_smul]
      rw [show barQ (((qVar ^ D.d b)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
        ((qVar ^ D.d b : (RatFunc ℚ)ˣ) : RatFunc ℚ) by simp, Units.mul_inv, one_smul]
    have hx : u • snoc D n (x ⊗ₜ highestWeightVector D (n (Fin.last m))) =
        ((qVar ^ (-((D.d b : ℤ) * n (Fin.last m) b)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          snoc D n ((u • x) ⊗ₜ highestWeightVector D (n (Fin.last m))) := by
      have hK : (K (-D.rootLattice.root b) : QuantumGroup D.rootLattice qVar) •
          highestWeightVector D (n (Fin.last m)) =
          ((qVar ^ (-((D.d b : ℤ) * n (Fin.last m) b)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
            highestWeightVector D (n (Fin.last m)) := by
        rw [K_smul_highestWeightVector, map_neg, VermaModule.weightExp_root]
      rw [hu, smul_assoc, mul_smul, K_smul_snoc, hK, tmul_smul, map_smul,
        smul_comm (E b : QuantumGroup D.rootLattice qVar),
        smul_comm (((qVar ^ D.d b)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ), E_smul_snoc,
        E_smul_highestWeightVector, tmul_zero, map_zero, add_zero,
        ← map_smul (snoc D n) (((qVar ^ D.d b)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ), smul_tmul',
        ← mul_smul, ← smul_assoc]
    rw [List.map_append, List.map_singleton, ← List.cons_append, ← List.append_assoc,
      standardVector_append_some, ← hτ, ← quasiRTwistedForm_smul, hx, map_smulₛₗ,
      LinearMap.smul_apply, ih, quasiRTwistedForm_smul, hτ, ← standardVector_append_some,
      List.append_assoc]
    rw [RingHom.coe_coe, barQ_qVar_zpow, smul_eq_mul,
      neg_neg, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    simp [add_comm]

/-- A list with a red strand splits at the last one. -/
lemma exists_eq_append_none : ∀ {z : List (Option I)}, redStrands z ≠ 0 →
    ∃ z₁ bs, z = z₁ ++ none :: List.map some bs := by
  intro z
  induction z using List.reverseRecOn with
  | nil => simp
  | append_singleton z s ih =>
    cases s with
    | none => exact fun _ => ⟨z, [], rfl⟩
    | some i =>
      intro h
      obtain ⟨z₁, bs, rfl⟩ := ih (by simpa [redStrands] using h)
      exact ⟨z₁, bs ++ [i], by simp⟩

/-- Standard vectors of different colour content are orthogonal. -/
theorem quasiRTwistedForm_standardVector_eq_zero : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ)
    (w z : List (Option I)), ¬ (w.filterMap id).Perm (z.filterMap id) →
      quasiRTwistedForm D n (standardVector D n w) (standardVector D n z) = 0 := by
  intro ℓ n w
  induction w using List.reverseRecOn generalizing ℓ with
  | nil =>
    intro z h
    cases ℓ with
    | succ m => simp [standardVector_eq_zero n (z := []) (by simp)]
    | zero =>
      rcases List.eq_nil_or_concat z with rfl | ⟨z, s, rfl⟩
      · simp at h
      · cases s with
        | none => simp [standardVector_eq_zero n (z := z ++ [none]) (by simp [redStrands])]
        | some i =>
          obtain ⟨c, hc⟩ := (empty D n).surjective (standardVector D n z)
          simp [standardVector_append_some, ← hc, smul_empty, counitHom_F]
  | append_singleton w s ih =>
    intro z h
    classical
    cases s with
    | some j =>
      rw [quasiRTwistedForm_standardVector_black, Finset.sum_eq_zero fun d _ => ?_, mul_zero]
      split_ifs with hd
      · rw [ih n _ fun hp => h ?_, mul_zero]
        obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hd
        rw [List.eraseIdx_eq_take_drop_succ, List.filterMap_append] at hp
        conv_rhs => rw [← List.take_append_drop d z, List.drop_eq_getElem_cons hlt, he]
        simp only [List.filterMap_append, List.filterMap_cons, id_eq, List.filterMap_nil]
        exact ((hp.append_right [j]).trans (List.perm_append_singleton _ _)).trans
          List.perm_middle.symm
      · rfl
    | none =>
      cases ℓ with
      | zero => simp [standardVector_eq_zero n (z := w ++ [none]) (by simp [redStrands])]
      | succ m =>
        by_cases hz : redStrands z = m + 1
        · obtain ⟨z₁, bs, rfl⟩ := exists_eq_append_none (z := z) (by omega)
          rw [standardVector_append_none, quasiRTwistedForm_standardVector_red, ih _ _ ?_,
            mul_zero]
          intro hp
          exact h (by simpa using hp)
        · simp [standardVector_eq_zero n hz]

end Canon.QuantumGroup.HighestWeightTensor

end
