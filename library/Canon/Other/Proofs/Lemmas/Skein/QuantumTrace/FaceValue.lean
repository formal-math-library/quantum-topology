import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.BiangleValue
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.CornerRow

/-!
# The face functional of a biangle value

A matrix indexed by the signs at the bottom and at the top of a biangle gives, for signs at the
bottom, ends with signs along the top and `RowWeights` in an algebra, an element of the algebra:
the sum over the top signs of the entry times the product of the values of the ends. With the
corner matrices this is an element of the torus of the ideal triangle.

A minimum or a crossing put on top of the biangle at two ends of one side is the same operation
on the signs of these ends, a maximum is their contraction, and a crossing at ends on different
sides exchanges their heights.
-/

noncomputable section

namespace Canon.QuantumTrace

open Finset VertexModel PlanarMatching BasedQuantumTorus

variable {R : Type*} [CommRing R] (ω : Rˣ) {a m : ℕ}

/-- The function on words given by one line of a matrix. -/
def topState (M : Matrix (Fin a → ℤˣ) (Fin m → ℤˣ) R) (s : Fin a → ℤˣ) : State R ℤˣ :=
  fun v => if h : v.length = m then M s fun i => v[(i : ℕ)]'(h ▸ i.isLt) else 0

/-- At a word of the right length the function is the entry. -/
@[simp] theorem topState_ofFn (M : Matrix (Fin a → ℤˣ) (Fin m → ℤˣ) R) (s : Fin a → ℤˣ)
    (t : Fin m → ℤˣ) : topState M s (List.ofFn t) = M s t := by
  rw [topState, dif_pos List.length_ofFn]
  simp

/-- A word is the list of its letters. -/
theorem exists_eq_ofFn {L : Type*} {v : List L} {k : ℕ} (hv : v.length = k) :
    ∃ t : Fin k → L, v = List.ofFn t :=
  ⟨fun j => v.get (j.cast hv.symm), by subst hv; simp⟩

/-- An operator behind the first letters acts on what follows them. -/
theorem shiftN_take_append {r : List ℤˣ} {k : ℕ} (hk : k ≤ r.length)
    (F : State R ℤˣ →ₗ[R] State R ℤˣ) (f : State R ℤˣ) (w : List ℤˣ) :
    shiftN k F f (r.take k ++ w) = F (fun v => f (r.take k ++ v)) w := by
  have h := shiftN_append F f (r.take k) w
  rwa [List.length_take, min_eq_left hk] at h

section Layers

variable (i : Fin (m + 1))

/-- The entries of a minimum put on top. -/
theorem mul_cupAt_apply (M : Matrix (Fin a → ℤˣ) (Fin m → ℤˣ) R) (s : Fin a → ℤˣ) (x y : ℤˣ)
    (r : Fin m → ℤˣ) :
    (M * weightMatrix (cupWeight ω) (capWeight ω) (cupAt i)) s (insertColours i x y r) =
      cupWeight ω x y * M s r := by
  simp only [Matrix.mul_apply, cupAt, weightMatrix_reflect, Matrix.transpose_apply, capAt,
    weightMatrix_insertCap, weightMatrix_id, Matrix.one_apply, insertColours_skip, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq univ r, if_pos (mem_univ _), mul_comm]

/-- The entries of a maximum put on top. -/
theorem mul_capAt_apply (M : Matrix (Fin a → ℤˣ) (Fin (m + 2) → ℤˣ) R) (s : Fin a → ℤˣ)
    (r : Fin m → ℤˣ) :
    (M * weightMatrix (cupWeight ω) (capWeight ω) (capAt i)) s r =
      ∑ x, ∑ y, capWeight ω x y * M s (insertColours i x y r) := by
  rw [Matrix.mul_apply, sum_insertColours i]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [capAt, weightMatrix_insertCap, weightMatrix_id, Matrix.one_apply, insertColours_skip,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, mul_ite, mul_one,
    mul_zero]
  rw [sum_ite_eq' univ r, if_pos (mem_univ _), mul_comm]

/-- The entries of a crossing put on top. -/
theorem mul_crossMatrix_apply (o : Bool) (M : Matrix (Fin a → ℤˣ) (Fin (m + 2) → ℤˣ) R)
    (s : Fin a → ℤˣ) (x y : ℤˣ) (r : Fin m → ℤˣ) :
    (M * crossMatrix ω o i) s (insertColours i x y r) =
      ∑ u, ∑ v, crossWeight ω o x y u v * M s (insertColours i u v r) := by
  rw [sum_crossWeight_mul, crossMatrix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, ← Matrix.mul_assoc, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    mul_cupAt_apply, mul_capAt_apply, Units.smul_def, smul_eq_mul, smul_eq_mul]

/-- A minimum on top acts as the operator of a minimum. -/
theorem agreeAt_topState_mul_cupAt (M : Matrix (Fin a → ℤˣ) (Fin m → ℤˣ) R) (s : Fin a → ℤˣ) :
    AgreeAt (m + 2) (topState (M * weightMatrix (cupWeight ω) (capWeight ω) (cupAt i)) s)
      (shiftN (i : ℕ) ((biangleModel ω).genOp .cup) (topState M s)) := by
  intro v hv
  obtain ⟨t, rfl⟩ := exists_eq_ofFn hv
  rw [topState_ofFn, ← insertColours_self i t, mul_cupAt_apply, ofFn_insertColours]
  rw [shiftN_take_append (by simp; omega)]
  simp [biangleModel]

/-- A maximum on top acts as the operator of a maximum. -/
theorem agreeAt_topState_mul_capAt (M : Matrix (Fin a → ℤˣ) (Fin (m + 2) → ℤˣ) R)
    (s : Fin a → ℤˣ) :
    AgreeAt m (topState (M * weightMatrix (cupWeight ω) (capWeight ω) (capAt i)) s)
      (shiftN (i : ℕ) ((biangleModel ω).genOp .cap) (topState M s)) := by
  intro v hv
  obtain ⟨t, rfl⟩ := exists_eq_ofFn hv
  rw [topState_ofFn, mul_capAt_apply]
  conv_rhs => rw [← List.take_append_drop i (List.ofFn t), shiftN_take_append (by simp; omega)]
  simp only [genOp_cap, biangleModel, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [← ofFn_insertColours, topState_ofFn]

/-- A crossing on top acts as the operator of a crossing. -/
theorem agreeAt_topState_mul_crossMatrix (o : Bool)
    (M : Matrix (Fin a → ℤˣ) (Fin (m + 2) → ℤˣ) R) (s : Fin a → ℤˣ) :
    AgreeAt (m + 2) (topState (M * crossMatrix ω o i) s)
      (shiftN (i : ℕ) ((biangleModel ω).genOp (.crossing o)) (topState M s)) := by
  intro v hv
  obtain ⟨t, rfl⟩ := exists_eq_ofFn hv
  rw [topState_ofFn, ← insertColours_self i t, mul_crossMatrix_apply, ofFn_insertColours]
  rw [shiftN_take_append (by simp; omega)]
  simp only [genOp_crossing_cons, biangleModel, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [← ofFn_insertColours, topState_ofFn]

end Layers

variable {ω} {A : Type*} [Ring A] [Algebra R A] (W : RowWeights ω A)

/-- The face functional: the value of the row of the ends `E`, lowest first, at the line of the
matrix at the bottom signs `s`. -/
def faceValue (M : Matrix (Fin a → ℤˣ) (Fin m → ℤˣ) R) (s : Fin a → ℤˣ)
    (E : Fin m → Bool × ℤˣ) : A :=
  rowValue W (List.ofFn E) (topState M s)

/-- An operation on the bottom signs passes through the face functional. -/
theorem faceValue_mul {b : ℕ} (X : Matrix (Fin b → ℤˣ) (Fin a → ℤˣ) R)
    (M : Matrix (Fin a → ℤˣ) (Fin m → ℤˣ) R) (s : Fin b → ℤˣ) (E : Fin m → Bool × ℤˣ) :
    faceValue W (X * M) s E = ∑ r, X s r • faceValue W M r E := by
  have h : topState (X * M) s = ∑ r, X s r • topState M r := by
    funext v
    simp only [topState, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [Matrix.mul_apply]
  simp only [faceValue, h, map_sum, map_smul]

/-- The face functional is additive. -/
theorem faceValue_add (M M' : Matrix (Fin a → ℤˣ) (Fin m → ℤˣ) R) (s : Fin a → ℤˣ)
    (E : Fin m → Bool × ℤˣ) :
    faceValue W (M + M') s E = faceValue W M s E + faceValue W M' s E := by
  rw [faceValue, faceValue, faceValue, ← map_add]
  congr 1
  funext v
  simp only [topState, Pi.add_apply]
  split_ifs <;> simp

/-- The face functional commutes with scalars. -/
theorem faceValue_smul (c : R) (M : Matrix (Fin a → ℤˣ) (Fin m → ℤˣ) R) (s : Fin a → ℤˣ)
    (E : Fin m → Bool × ℤˣ) : faceValue W (c • M) s E = c • faceValue W M s E := by
  rw [faceValue, faceValue, ← map_smul]
  congr 1
  funext v
  simp only [topState, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

variable (i : Fin (m + 1))

/-- A minimum on two ends of one side is an arc with their signs, inserted there. -/
theorem faceValue_mul_cupAt (M : Matrix (Fin a → ℤˣ) (Fin m → ℤˣ) R) (s : Fin a → ℤˣ)
    (b : Bool) (p q : ℤˣ) (E : Fin m → Bool × ℤˣ) :
    faceValue W (M * weightMatrix (cupWeight ω) (capWeight ω) (cupAt i)) s
        (insertColours i (b, p) (b, q) E) =
      cupWeight ω p q • faceValue W M s E := by
  rw [faceValue, rowValue_congr W (g := shiftN (i : ℕ) ((biangleModel ω).genOp .cup)
    (topState M s)) (by simpa using agreeAt_topState_mul_cupAt ω i M s), ofFn_insertColours]
  have h := rowValue_shiftN_cup W ((List.ofFn E).take i) ((List.ofFn E).drop i) b p q
    (topState M s)
  rw [List.length_take, List.length_ofFn, min_eq_left (by omega), List.take_append_drop] at h
  exact h

/-- A maximum on top is the contraction, with its weight, of two ends on one side. -/
theorem faceValue_mul_capAt (M : Matrix (Fin a → ℤˣ) (Fin (m + 2) → ℤˣ) R) (s : Fin a → ℤˣ)
    (b : Bool) (E : Fin m → Bool × ℤˣ) :
    faceValue W (M * weightMatrix (cupWeight ω) (capWeight ω) (capAt i)) s E =
      ∑ p, ∑ q, capWeight ω p q • faceValue W M s (insertColours i (b, p) (b, q) E) := by
  rw [faceValue, rowValue_congr W (g := shiftN (i : ℕ) ((biangleModel ω).genOp .cap)
    (topState M s)) (by simpa using agreeAt_topState_mul_capAt ω i M s)]
  have h := rowValue_shiftN_cap W ((List.ofFn E).take i) ((List.ofFn E).drop i) b (topState M s)
  rw [List.length_take, List.length_ofFn, min_eq_left (by omega), List.take_append_drop] at h
  simpa only [faceValue, ofFn_insertColours] using h

/-- An end flagged `false` moved above one flagged `true` is the other crossing on top. -/
theorem faceValue_exchange' (M : Matrix (Fin a → ℤˣ) (Fin (m + 2) → ℤˣ) R) (s : Fin a → ℤˣ)
    (x y : ℤˣ) (E : Fin m → Bool × ℤˣ) :
    faceValue W M s (insertColours i (false, y) (true, x) E) =
      faceValue W (M * crossMatrix ω false i) s (insertColours i (true, x) (false, y) E) := by
  rw [faceValue, faceValue,
    rowValue_congr W (f := topState (M * crossMatrix ω false i) s)
      (by simpa using agreeAt_topState_mul_crossMatrix ω i false M s),
    ofFn_insertColours, ofFn_insertColours]
  have h := rowValue_exchange' W ((List.ofFn E).take i) ((List.ofFn E).drop i) x y
    (topState M s)
  rw [List.length_take, List.length_ofFn, min_eq_left (by omega)] at h
  exact h

omit i

/-- Side by side the face functional is multiplicative, the lower factor first. -/
theorem faceValue_append {a' m' : ℕ} {M : Matrix (Fin a → ℤˣ) (Fin m → ℤˣ) R}
    {M' : Matrix (Fin a' → ℤˣ) (Fin m' → ℤˣ) R}
    {N : Matrix (Fin (a + a') → ℤˣ) (Fin (m + m') → ℤˣ) R}
    (hN : ∀ s s' t t', N (Fin.append s s') (Fin.append t t') = M s t * M' s' t')
    (s : Fin a → ℤˣ) (s' : Fin a' → ℤˣ) (E : Fin m → Bool × ℤˣ) (E' : Fin m' → Bool × ℤˣ) :
    faceValue W N (Fin.append s s') (Fin.append E E') =
      faceValue W M s E * faceValue W M' s' E' := by
  rw [faceValue, List.ofFn_fin_append]
  refine rowValue_append W fun v w hv hw => ?_
  simp only [List.length_ofFn] at hv hw
  obtain ⟨t, rfl⟩ := exists_eq_ofFn hv
  obtain ⟨t', rfl⟩ : ∃ t' : Fin m' → ℤˣ, w = List.ofFn t' :=
    ⟨fun j => w[(j : ℕ)]'(hw ▸ j.isLt), List.ext_getElem (by simp [hw]) (by simp)⟩
  rw [← List.ofFn_fin_append, topState_ofFn, topState_ofFn, topState_ofFn, hN]

/-- One strand from the bottom to an end is the value of the arc to it. -/
theorem faceValue_one (e : Bool × ℤˣ) (t : ℤˣ) :
    faceValue W (1 : Matrix (Fin 1 → ℤˣ) (Fin 1 → ℤˣ) R) ![t] ![e] = W.mat e t := by
  rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp [faceValue, rowValue_cons, topState, Matrix.one_apply, funext_iff]

variable (ω) (n : Fin 3)

/-- With balanced entries the face functional is a multiple of one monomial. -/
theorem faceValue_mem_span_monomial {M : Matrix (Fin a → ℤˣ) (Fin m → ℤˣ) R}
    (hM : ∀ s t, ∑ i, (s i : ℤ) ≠ ∑ j, (t j : ℤ) → M s t = 0) (s : Fin a → ℤˣ)
    (E : Fin m → Bool × ℤˣ) :
    faceValue (cornerWeights ω n) M s E ∈ Submodule.span R {monomial ω faceMatrix
      (rowExponent n (List.ofFn E) + Pi.single n (∑ i, (s i : ℤ)))} := by
  refine rowValue_mem_span_monomial ω n _ fun v hv hne => ?_
  simp only [List.length_ofFn] at hv
  obtain ⟨t, rfl⟩ := exists_eq_ofFn hv
  rw [topState_ofFn] at hne
  rw [List.map_ofFn, List.sum_ofFn]
  exact (not_imp_comm.1 (hM s t) hne).symm

/-- An arc between neighbouring ends on the two sides of the row is the third corner. -/
theorem faceValue_turn (p q : ℤˣ) :
    faceValue (cornerWeights ω n) (weightMatrix (cupWeight ω) (capWeight ω) (cupAt (0 : Fin 1))) ![]
        ![(true, p), (false, q)] = cornerMatrix ω (n + 1) p q := by
  rw [← rowValue_turn ω n p q, faceValue]
  refine rowValue_congr _ fun v hv => ?_
  have h := agreeAt_topState_mul_cupAt ω (0 : Fin 1) (1 : Matrix (Fin 0 → ℤˣ) (Fin 0 → ℤˣ) R) ![]
    v hv
  rw [Matrix.one_mul] at h
  rw [h]
  obtain ⟨t, rfl⟩ := exists_eq_ofFn hv
  simp [topState, biangleModel, Matrix.one_apply, Subsingleton.elim _ (![] : Fin 0 → ℤˣ)]

end Canon.QuantumTrace
