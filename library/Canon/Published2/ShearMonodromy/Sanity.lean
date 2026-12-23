import Canon.Published2.ShearMonodromy
import Mathlib.Data.List.Chain

/-!
# Tests of the classical trace in shear coordinates

* All matrices have determinant `1`.
* The itinerary of a tight closed curve on an ideal triangulation is a crossing word, and its
  classical trace is that of the Fock–Goncharov monodromy with two by two matrices.
* Neither the crossing word nor the trace depends on where the curve starts; the trace does not
  depend on its direction.
* Values: a curve around a puncture, a simple closed curve on the once-punctured torus, a list of
  passages that is no crossing word.
-/

namespace Published2.ShearMonodromy.ShearMonodromySanity

open Surface

variable {R : Type*} [CommRing R] {F E : Type*}

/-- The turn matrices and the shear matrices have determinant `1`. -/
theorem det_eq_one (left : Bool) (z : Rˣ) :
    (turnMatrix R left).det = 1 ∧ (shearMatrix z).det = 1 := by
  cases left <;> simp [turnMatrix, shearMatrix, Matrix.det_fin_two]

/-! ### Tight curves on an ideal triangulation -/

/-- A cyclic chain in terms of the places in a list. -/
theorem chain_coe_iff {α : Type*} (r : α → α → Prop) (l : List α) :
    Cycle.Chain r (l : Cycle α) ↔ ∀ (i : ℕ) (hi : i < l.length),
      r l[i] (l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) := by
  cases l with
  | nil => simp
  | cons a l =>
    have e (i : ℕ) (hi : i < (a :: l).length) (h : i + 1 < (a :: (l ++ [a])).length) :
        (a :: (l ++ [a]))[i]'(Nat.lt_of_succ_lt h) = (a :: l)[i] ∧
        (a :: (l ++ [a]))[i + 1] = (a :: l)[(i + 1) % (a :: l).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
      refine ⟨List.getElem_append_left (as := a :: l) hi, ?_⟩
      rcases Nat.lt_or_ge (i + 1) (a :: l).length with h1 | h1
      · simp only [Nat.mod_eq_of_lt h1]
        exact List.getElem_append_left (as := a :: l) h1
      · have h2 : i + 1 = (a :: l).length := le_antisymm hi h1
        simp only [h2, Nat.mod_self]
        exact List.getElem_concat_length (l := a :: l) rfl _
    rw [Cycle.chain_coe_cons, List.isChain_iff_getElem]
    have hl : (a :: (l ++ [a])).length = (a :: l).length + 1 := by simp
    refine forall_congr' fun i => ⟨fun h hi => ?_, fun h hi => ?_⟩
    · have := h (by omega)
      rwa [(e i hi (by omega)).1, (e i hi (by omega)).2] at this
    · rw [(e i (by omega) hi).1, (e i (by omega) hi).2]
      exact h (by omega)

/-- The itinerary of a tight closed curve is a crossing word. -/
theorem isCrossingWord_of_isTightLoop {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)
    {α : C(AddCircle (1 : ℝ), S)} {l : List (F × Fin 3 × Bool)} (h : T.IsTightLoop α l) :
    IsCrossingWord T.side l := by
  obtain ⟨hl, t, η, -, h⟩ := h
  exact ⟨hl, (chain_coe_iff _ l).2 fun i hi => (h i hi).2.2.2.2.2.2.2⟩

/-- The middle of the side `a` of a triangle. -/
def midpoint (a : Fin 3) : SmallVertex 2 :=
  ⟨fun k => if k = a + 2 then 0 else 1, by revert a; decide⟩

/-- The classical trace is that of the Fock–Goncharov monodromy for two by two matrices, whose
coordinates `x` are at the midpoints of the edges. -/
theorem classicalTrace_eq_trace_monodromy {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)
    (x : T.smallVertices 2 → Rˣ) (z : E → Rˣ)
    (hx : ∀ f a, x (T.smallVertex f (midpoint a)) = z (T.side f a))
    (l : List (F × Fin 3 × Bool)) : classicalTrace T.side z l =
      (T.monodromy 2 x (l.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace := by
  have hc (f : F) (a : Fin 3) :
      T.coordinateAt x f (fun k => if k = a then 1 else if k = a + 1 then 1 else 0) =
        z (T.side f a) := by
    have h : (fun k => if k = a then 1 else if k = a + 1 then 1 else 0) =
        fun k => ((midpoint a).1 k : ℕ) := by
      revert a
      decide
    rw [h, ← hx]
    exact dif_pos ⟨fun k => ((midpoint a).1 k).isLt, (midpoint a).2⟩
  have hr : List.range 1 = [0] := rfl
  have hs (f : F) (a : Fin 3) (left : Bool) :
      shearMatrix (z (T.side f a)) * turnMatrix R left =
        T.crossingMatrix x f a * T.passageMatrix x f a (some left) 0 := by
    simp only [IdealTriangulation.passageMatrix, Option.elim_some, mul_zero, zpow_zero, Units.val_one,
      one_smul, IdealTriangulation.crossingMatrix, IdealTriangulation.turnMatrix, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, hr, List.reverse_singleton,
      Nat.add_one_sub_one, zero_add, Nat.sub_zero, hc]
    generalize z (T.side f a) = y
    ext r c
    cases left <;> fin_cases r <;> fin_cases c <;>
      simp [IdealTriangulation.edgeSnake, IdealTriangulation.leftSnake, IdealTriangulation.rightSnake,
        Matrix.mul_apply, Fin.sum_univ_two, pow_two, shearMatrix, turnMatrix]
  rw [classicalTrace, IdealTriangulation.monodromy, List.map_map]
  simp only [hs]
  rfl

/-! ### The start and the direction of the curve -/

/-- A crossing word stays one when the curve starts elsewhere. -/
theorem isCrossingWord_rotate (side : F → Fin 3 → E) (l l' : List (F × Fin 3 × Bool)) :
    IsCrossingWord side (l ++ l') ↔ IsCrossingWord side (l' ++ l) := by
  rw [IsCrossingWord, IsCrossingWord, Cycle.coe_eq_coe.2 List.isRotated_append]
  simp only [ne_eq, List.append_eq_nil_iff, and_comm]

/-- The classical trace does not depend on where the curve starts. -/
theorem classicalTrace_rotate (side : F → Fin 3 → E) (z : E → Rˣ) (l l' : List (F × Fin 3 × Bool)) :
    classicalTrace side z (l ++ l') = classicalTrace side z (l' ++ l) := by
  rw [classicalTrace, classicalTrace, List.map_append, List.map_append, List.prod_append,
    List.prod_append, Matrix.trace_mul_comm]

/-- The passage in the opposite direction. -/
def reversed (s : F × Fin 3 × Bool) : F × Fin 3 × Bool :=
  (s.1, exitSide s.2.1 s.2.2, !s.2.2)

/-- The side at which a reversed passage leaves. -/
theorem exitSide_exitSide (a : Fin 3) (left : Bool) : exitSide (exitSide a left) (!left) = a := by
  revert a left
  decide

/-- The crossing word of the reversed curve. -/
theorem isCrossingWord_reverse {side : F → Fin 3 → E} {l : List (F × Fin 3 × Bool)}
    (h : IsCrossingWord side l) : IsCrossingWord side (l.map reversed).reverse := by
  obtain ⟨hl, h⟩ := h
  refine ⟨by simpa using hl, ?_⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons a l =>
    rw [Cycle.chain_coe_cons] at h
    have hr : (((a :: l).map reversed).reverse : Cycle (F × Fin 3 × Bool)) =
        (reversed a :: (l.map reversed).reverse : List (F × Fin 3 × Bool)) := by
      rw [List.map_cons, List.reverse_cons]
      exact Cycle.coe_eq_coe.2 List.isRotated_append
    have hl : reversed a :: ((l.map reversed).reverse ++ [reversed a]) =
        ((a :: (l ++ [a])).map reversed).reverse := by simp
    rw [hr, Cycle.chain_coe_cons, hl, List.isChain_reverse, List.isChain_map]
    refine h.imp fun s s' hs => ?_
    simp only [reversed, exitSide_exitSide]
    exact ⟨hs.1.symm, hs.2.symm⟩

/-- The classical trace does not depend on the direction of the curve. -/
theorem classicalTrace_reverse {side : F → Fin 3 → E} (z : E → Rˣ) {l : List (F × Fin 3 × Bool)}
    (h : IsCrossingWord side l) :
    classicalTrace side z (l.map reversed).reverse = classicalTrace side z l := by
  let A (s : F × Fin 3 × Bool) : Matrix (Fin 2) (Fin 2) R := shearMatrix (z (side s.1 s.2.1))
  let M (s : F × Fin 3 × Bool) : Matrix (Fin 2) (Fin 2) R := A s * turnMatrix R s.2.2
  have step (s s' : F × Fin 3 × Bool) (hs : side s.1 (exitSide s.2.1 s.2.2) = side s'.1 s'.2.1) :
      M (reversed s) * A s = A s' * (M s).transpose := by
    have ht (left : Bool) (y : Rˣ) : turnMatrix R (!left) * shearMatrix y =
        (shearMatrix y * turnMatrix R left).transpose := by
      ext r c
      cases left <;> fin_cases r <;> fin_cases c <;> simp [turnMatrix, shearMatrix]
    simp only [M, A, reversed, hs, mul_assoc, ht]
  have key (u : F × Fin 3 × Bool) (l : List (F × Fin 3 × Bool)) : ∀ a,
      List.IsChain (fun s s' => side s.1 (exitSide s.2.1 s.2.2) = side s'.1 s'.2.1 ∧
        (s.1, exitSide s.2.1 s.2.2) ≠ (s'.1, s'.2.1)) (a :: (l ++ [u])) →
      (((a :: l).map reversed).reverse.map M).prod * A a =
        A u * ((a :: l).map M).prod.transpose := by
    induction l with
    | nil =>
      intro a h
      simpa using step a u (List.isChain_pair.1 h).1
    | cons b l ih =>
      intro a h
      rw [List.cons_append, List.isChain_cons_cons] at h
      rw [List.map_cons, List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, mul_assoc, step a b h.1.1, ← mul_assoc, ih b h.2]
      simp only [List.map_cons, List.prod_cons, Matrix.transpose_mul, mul_assoc]
  obtain ⟨hl, h⟩ := h
  cases l with
  | nil => exact absurd rfl hl
  | cons a l =>
    have hA : A a * shearMatrix (z (side a.1 a.2.1))⁻¹ = 1 ∧
        shearMatrix (z (side a.1 a.2.1))⁻¹ * A a = 1 := by
      constructor <;> ext r c <;> fin_cases r <;> fin_cases c <;> simp [A, shearMatrix]
    have h1 := congrArg (fun N => (N * shearMatrix (z (side a.1 a.2.1))⁻¹).trace)
      (key a l a ((Cycle.chain_coe_cons _ a l).1 h))
    simp only [mul_assoc, hA.1, mul_one] at h1
    rw [Matrix.trace_mul_comm, mul_assoc, hA.2, mul_one, Matrix.trace_transpose] at h1
    exact h1

/-- A homomorphism of rings sends the trace to the trace at the images of the square roots. So the
trace at the variables of a ring of Laurent polynomials gives all values. -/
theorem map_classicalTrace {R' : Type*} [CommRing R'] (φ : R →+* R') (side : F → Fin 3 → E) (z : E → Rˣ)
    (l : List (F × Fin 3 × Bool)) :
    φ (classicalTrace side z l) = classicalTrace side (fun e => Units.map (φ : R →* R') (z e)) l := by
  have h (s : F × Fin 3 × Bool) : φ.mapMatrix (shearMatrix (z (side s.1 s.2.1)) * turnMatrix R s.2.2) =
      shearMatrix (Units.map (φ : R →* R') (z (side s.1 s.2.1))) * turnMatrix R' s.2.2 := by
    obtain ⟨f, a, left⟩ := s
    ext r c
    cases left <;> fin_cases r <;> fin_cases c <;>
      simp [turnMatrix, shearMatrix, Matrix.mul_apply, Fin.sum_univ_two, ← map_inv]
  rw [classicalTrace, classicalTrace, AddMonoidHom.map_trace φ]
  change (φ.mapMatrix _).trace = _
  rw [map_list_prod, List.map_map]
  exact congrArg (fun M : _ → Matrix (Fin 2) (Fin 2) R' => (l.map M).prod.trace) (funext h)

/-! ### Values -/

/-- A curve that only turns left goes around a puncture. Its trace is `x + x⁻¹`, where `x` is the
product of the square roots of the shear coordinates along the curve. -/
theorem classicalTrace_of_forall_left (side : F → Fin 3 → E) (z : E → Rˣ) (l : List (F × Fin 3 × Bool))
    (h : ∀ s ∈ l, s.2.2 = true) : classicalTrace side z l =
      ((l.map fun s => z (side s.1 s.2.1)).prod : Rˣ) +
        (((l.map fun s => z (side s.1 s.2.1)).prod⁻¹ : Rˣ) : R) := by
  have key : ∃ y : R, (l.map fun s => shearMatrix (z (side s.1 s.2.1)) * turnMatrix R s.2.2).prod =
      !![(((l.map fun s => z (side s.1 s.2.1)).prod : Rˣ) : R), y;
        0, (((l.map fun s => z (side s.1 s.2.1)).prod⁻¹ : Rˣ) : R)] := by
    induction l with
    | nil => exact ⟨0, by simp [Matrix.one_fin_two]⟩
    | cons s l ih =>
      obtain ⟨y, hy⟩ := ih fun t ht => h t (List.mem_cons_of_mem s ht)
      have hs := h s List.mem_cons_self
      refine ⟨z (side s.1 s.2.1) * (y + ((l.map fun s => z (side s.1 s.2.1)).prod⁻¹ : Rˣ)), ?_⟩
      rw [List.map_cons, List.prod_cons, hy, hs]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [turnMatrix, shearMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_add, mul_comm]
  obtain ⟨y, hy⟩ := key
  rw [classicalTrace, hy, Matrix.trace_fin_two_of]

/-- The once-punctured torus: two triangles glued along all three sides. -/
def torus : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- A simple closed curve on the once-punctured torus which crosses the edges `0` and `2`. -/
def curve : List (Fin 2 × Fin 3 × Bool) := [(0, 0, true), (1, 2, false)]

/-- The passages of the simple closed curve form a crossing word. -/
theorem isCrossingWord_curve : IsCrossingWord torus curve := by
  simp [IsCrossingWord, curve, torus, Cycle.chain_coe_cons, exitSide]

/-- The trace of the simple closed curve is `z₀ z₂ + z₀ z₂⁻¹ + z₀⁻¹ z₂⁻¹`. -/
theorem classicalTrace_curve (z : Fin 3 → Rˣ) : classicalTrace torus z curve =
    z 0 * z 2 + z 0 * ((z 2)⁻¹ : Rˣ) + ((z 0)⁻¹ : Rˣ) * ((z 2)⁻¹ : Rˣ) := by
  simp [classicalTrace, curve, torus, turnMatrix, shearMatrix, Matrix.trace_fin_two]

/-- After it has left the triangle `0` through the side `2`, a curve on the torus is in the triangle
`1` and cannot enter the triangle `0` through the same side. -/
theorem not_isCrossingWord : ¬ IsCrossingWord torus [(0, 0, true), (0, 2, false)] := by
  simp [IsCrossingWord, torus, Cycle.chain_coe_cons, exitSide]

/-- A curve on the torus that has passed through the triangles `0` and `1` and has turned left in
both is not where it has started. -/
theorem not_isCrossingWord_open : ¬ IsCrossingWord torus [(0, 0, true), (1, 2, true)] := by
  simp [IsCrossingWord, torus, Cycle.chain_coe_cons, exitSide]

end Published2.ShearMonodromy.ShearMonodromySanity
